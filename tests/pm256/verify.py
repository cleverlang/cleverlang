#!/usr/bin/env python3
"""Cross-check emitted pseudo-Mersenne kernels and measure Apple Silicon cycles."""
import ctypes
import json
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "limbs"))
from check import ARM, CC, CLEVER, WORD, as_array, limbs, run, signatures

OUT = Path("out/pm256")
N = 1 << 256
MASK = N - 1
SECP_C = 0x1000003D1
BINARY = ("addModPM256", "subModPM256", "mulModPM256")
OPS = (*BINARY, "halfModPM256", "sqrModPM256", "sqrNModPM256")


def fixture(op):
    b = ", b: &Array<Secret<U64>, 4>" if op in BINARY else ""
    count = ", count: U64" if op == "sqrNModPM256" else ""
    args = [f"a[{i}]" for i in range(4)]
    if b:
        args += [f"b[{i}]" for i in range(4)]
    args += ["c"]
    if count:
        args += ["count"]
    return f"""@noabort(strict)
export fun test_{op}(out: &mut Array<Secret<U64>, 4>, a: &Array<Secret<U64>, 4>{b}, c: Secret<U64>{count}) {{
  val (x0, x1, x2, x3) = {op}({', '.join(args)})
  out[0] = x0
  out[1] = x1
  out[2] = x2
  out[3] = x3
}}
"""


def expected(op, a, b, c, count):
    p = N - c

    def fold(x):
        return (x & MASK) + c * (x >> 256)

    if op == "addModPM256":
        t = fold(a + b)
        lo = t & MASK
        out = (lo & -WORD) | ((lo + c * (t >> 256)) % WORD)
        oracle = a + b
    elif op == "subModPM256":
        lo = (a - b) & MASK
        t = lo - c * (a < b)
        lo = t & MASK
        out = (lo & -WORD) | ((lo - c * (t < 0)) % WORD)
        oracle = a - b
    elif op == "halfModPM256":
        out = (a + p * (a & 1)) // 2
        oracle = a * ((p + 1) // 2)
    elif op == "mulModPM256":
        out = fold(fold(fold(a * b)))
        oracle = a * b
    else:
        count = count if op == "sqrNModPM256" else 1
        out = a
        for _ in range(count):
            out = fold(fold(fold(out * out)))
        oracle = pow(a, 1 << count, p)
    assert 0 <= out < N
    if 0 < c < 1 << 40 and (op != "halfModPM256" or c & 1):
        assert out % p == oracle % p, (op, hex(a), hex(b), hex(c), count)
    return limbs(out, 4)


def cases():
    rng = random.Random(0x504D323536)
    grid = []
    for c in (0, 1, 2, 19, SECP_C, (1 << 40) - 1, WORD - 1):
        p = N - c
        edge = [0, 1, 2, c, WORD - 1, WORD, 1 << 128, 1 << 192, p - 1, min(p, MASK), MASK - 1, MASK]
        grid += [(a, b, c, (i + j) % 5) for i, a in enumerate(edge) for j, b in enumerate(edge)]
    grid += [
        (rng.getrandbits(256), rng.getrandbits(256),
         (19, SECP_C, rng.randrange(1, 1 << 40), rng.getrandbits(64))[i % 4], i % 5)
        for i in range(3072)
    ]
    # The last fold of these products carries from the first word into the second.
    for c in (SECP_C, (1 << 40) - 1):
        b = ((WORD // c) * N + c - 1) // (c - 1)
        grid.append((MASK, b, c, 0))
    grid += [(MASK, MASK, c, count) for c in (19, SECP_C, (1 << 40) - 1) for count in (44, 88, 255)]
    for a, b, c, count in grid:
        for op in OPS:
            args = [limbs(a, 4)] + ([limbs(b, 4)] if op in BINARY else []) + [c]
            if op == "sqrNModPM256":
                args += [count]
            yield op, args, expected(op, a, b, c, count)


def check_native(source, tests):
    ptr = ctypes.POINTER(ctypes.c_uint64)
    for label, flags in [("native", []), ("portable", ["-DCLEVER_NO_HW"])]:
        obj = OUT / f"{label}.o"
        lib = OUT / f"{label}.so"
        run(CC, "-O3", "-fPIC", *flags, "-c", source, "-o", obj)
        run(CC, "-shared", obj, "-o", lib)
        loaded = ctypes.CDLL(str(lib))
        functions = {op: getattr(loaded, "test_" + op) for op in OPS}
        for op, fn in functions.items():
            fn.argtypes = [ptr, ptr] + ([ptr] if op in BINARY else []) + [ctypes.c_uint64] * (
                2 if op == "sqrNModPM256" else 1)
            fn.restype = None
        for op, inputs, want in tests:
            out = (ctypes.c_uint64 * 4)()
            args = [(ctypes.c_uint64 * 4)(*x) if isinstance(x, list) else x for x in inputs]
            functions[op](out, *args)
            assert list(out) == want, (label, op, inputs, list(out), want)
        print(f"{label} C: {len(tests)} cases agree", flush=True)


def check_asm():
    objdump = shutil.which("llvm-objdump") or "/opt/homebrew/opt/llvm/bin/llvm-objdump"
    prefix = "_" if sys.platform == "darwin" else ""
    symbols = ",".join(prefix + "test_" + op for op in OPS)
    asm = run(objdump, "-d", "--no-show-raw-insn", "--disassemble-symbols=" + symbols, OUT / "native.o")
    (OUT / "instructions.txt").write_text(asm)
    funcs = re.split(r"^[0-9a-f]+ <_?(\w+)>:\s*$", asm, flags=re.M)
    bodies = dict(zip(funcs[1::2], funcs[2::2]))
    kernel_sizes = {}
    for op in OPS:
        body = bodies["test_" + op]
        assert not re.search(r"\b(?:sp|x29|x30)\b", body), (op, body)
        insns = re.findall(r"^[ \t]*([0-9a-f]+):[ \t]+(\S+)[ \t]*(.*?)$", body, re.M)
        arith = [(int(pc, 16), mn, operands) for pc, mn, operands in insns
                 if mn not in ("ldr", "ldp", "str", "stp", "ret")]
        mn = [mn for _, mn, _ in arith]
        assert set(mn).isdisjoint({"bl", "blr", "br"}), (op, body)
        branches = [(name, args) for _, name, args in arith if name.startswith(("b.", "cb", "tb")) or name == "b"]
        if op == "sqrNModPM256":
            assert [name for name, _ in branches] == ["cbz", "b.ne"], (op, body)
            loop_head = int(branches[1][1].split()[0], 16)
            assert loop_head % 64 == 0, body
            kernel_sizes[op] = sum(pc >= loop_head for pc, _, _ in arith)
        else:
            assert not branches, (op, body)
            kernel_sizes[op] = len(mn)
        if op in ("addModPM256", "subModPM256", "halfModPM256"):
            assert kernel_sizes[op] == (12 if op == "halfModPM256" else 11), (op, body)
        else:
            product_pairs = 16 if op == "mulModPM256" else 10
            assert mn.count("mul") == mn.count("umulh") == product_pairs + 5, (op, body)
    assert kernel_sizes["sqrNModPM256"] == kernel_sizes["sqrModPM256"] + 6, kernel_sizes
    print("ARM64 instructions, zero stack accesses: " +
          ", ".join(f"{op}={n}" for op, n in kernel_sizes.items()), flush=True)


def check_models(src, tests):
    inputs = [[as_array([0] * 4)] + [as_array(x) if isinstance(x, list) else str(x) for x in args]
              for _, args, _ in tests]
    want = [f"out = {v}" for _, _, v in tests]
    calls = OUT / "calls.txt"
    calls.write_text("\n".join(f"test_{case[0]} {' '.join(args)}" for case, args in zip(tests, inputs)) + "\n")
    ref = run(CLEVER, "run", src, "--interp=spec", "--calls", calls)
    assert re.findall(r"^out = .*", ref, re.M) == want, "reference evaluator"
    print(f"reference evaluator: {len(tests)} cases agree", flush=True)
    model = OUT / "PMModel.lean"
    run(CLEVER, "lean", src, "-o", model)
    data = OUT / "lean-input.txt"
    data.write_text("\n".join(" ".join(map(str, [OPS.index(op)] + [v for x in args
                    for v in (x if isinstance(x, list) else [x])])) for op, args, _ in tests) + "\n")
    code = model.read_text().replace("import Std.Tactic.BVDecide",
        "import Std.Tactic.BVDecide\nimport Clever.Prim.PseudoMersenne")
    # Check definitional equality between the standalone emitted arithmetic and the proved model.
    code += """
open Clever.PseudoMersenne in
theorem emittedReduction (a b c : Nat) :
    PMModel.clvPMReduce c a = reduce PMModel.clvPMN c a ∧
    PMModel.clvPMAdd a b c = add PMModel.clvPMBase PMModel.clvPMN a b c ∧
    PMModel.clvPMSub a b c = sub PMModel.clvPMBase PMModel.clvPMN a b c := by
  exact ⟨rfl, rfl, rfl⟩

def pmCall (words : Array UInt64) : Vector UInt64 4 :=
  let out : Vector UInt64 4 := #v[0, 0, 0, 0]
  let a := #v[words[1]!, words[2]!, words[3]!, words[4]!]
  let b := #v[words[5]?.getD 0, words[6]?.getD 0, words[7]?.getD 0, words[8]?.getD 0]
  match words[0]!.toNat with
"""
    for i, op in enumerate(OPS):
        args = "out a b words[9]!" if op in BINARY else "out a words[5]!"
        if op == "sqrNModPM256":
            args += " words[6]!"
        code += f"  | {i} => PMModel.test_{op} {args}\n"
    code += f'''  | _ => out

#eval do
  for line in ← IO.FS.lines "{data}" do
    let words := (line.splitOn " ").toArray.map fun (x : String) => UInt64.ofNat (x.toNat?.getD 0)
    IO.println ("out = " ++ toString ((pmCall words).toList.map UInt64.toNat))
'''
    model.write_text(code)
    got = run("lake", "env", "lean", model)
    assert re.findall(r"^out = .*", got, re.M) == want, "emitted Lean"
    print(f"emitted Lean: {len(tests)} cases agree", flush=True)
    if shutil.which("node"):
        wasm = OUT / "pm.wasm"
        run(CLEVER, "wasm", "--direct", src, "--require-noabort", "-o", wasm)
        spec = OUT / "wasm.json"
        sigs = signatures(src.read_text())
        spec.write_text(json.dumps({"wasm": str(wasm), "sigs": {k: v.json() for k, v in sigs.items()},
            "calls": [["test_" + case[0], args] for case, args in zip(tests, inputs)]}))
        got = run("node", "tools/wasm_run.mjs", spec).splitlines()
        assert got == ["R () ; " + w for w in want], "direct Wasm"
        print(f"direct Wasm: {len(tests)} cases agree", flush=True)


def check_gate(src):
    receipt = OUT / "gate.json"
    run(CLEVER, "gate", src, "--wasm-route", "direct", "-o", receipt)
    checks = {c["id"]: c for c in json.loads(receipt.read_text())["checks"]}
    assert checks["c-traps"]["status"] == "pass" and checks["c-traps"]["summary"].startswith("0 trap sites"), checks
    assert checks["noabort"]["status"] == "pass" and "6 strict" in checks["noabort"]["summary"], checks
    assert checks["wasm-unreachable"]["status"] == "pass", checks
    for item in ("unsafe", "sorry", "axiom"):
        assert checks[item]["status"] == "pass", checks
    print("strict gate: six exports, zero C trap sites, Wasm unreachables or unsafe uses", flush=True)
    leak = OUT / "count.clvr"
    leak.write_text("""export fun leak(n: Secret<U64>): Secret<U64> {
  val (a, b, c, d) = sqrNModPM256(1, 2, 3, 4, 19, n)
  a
}
""")
    checked = subprocess.run([CLEVER, "check", leak], text=True, capture_output=True)
    assert checked.returncode and "requires a public iteration count" in checked.stderr, checked.stderr
    print("secrecy: secret limbs and c accepted, secret count rejected", flush=True)


def benchmark_source(op):
    name = "bench_" + op
    state = "\n".join(f"  var x{i} = a[{i}]" for i in range(4))
    args = [f"x{i}" for i in range(4)] + ([f"b[{i}]" for i in range(4)] if op in BINARY else [])
    args += ["c"]
    if op == "sqrNModPM256":
        args += ["88"]
    updates = "\n".join(f"    x{i} = r{i}" for i in range(4))
    return f"""@noabort(strict)
export fun {name}(n: U64, a: &Array<U64, 4>, b: &Array<U64, 4>, c: U64): U64 {{
{state}
  for (i in 0u64 until n) {{
    val (r0, r1, r2, r3) = {op}({', '.join(args)})
{updates}
  }}
  x0 ^ x1 ^ x2 ^ x3
}}
"""


def benchmark():
    if not ARM or sys.platform != "darwin":
        return
    src = OUT / "bench.clvr"
    src.write_text("\n".join(benchmark_source(op) for op in OPS))
    c = OUT / "bench.c"
    run(CLEVER, "c", src, "--require-noabort", "-o", c)
    digests = {}
    report = []
    for label, flags in [("ARM64", []), ("portable", ["-DCLEVER_NO_HW"])]:
        exe = OUT / f"bench_{label}"
        run(CC, "-O3", "-mcpu=native", *flags, c, "tests/pm256/bench.c", "-o", exe)
        for line in run(exe).splitlines():
            op, median, best, digest = line.split()
            assert digests.setdefault(op, digest) == digest, (label, op, digest)
            report.append(f"{label:8} {op}: {median} median cycles/op, {best} best")
    (OUT / "cycles.txt").write_text("\n".join(report) + "\n")
    print("\n".join(report))


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    src = OUT / "pm.clvr"
    src.write_text("\n".join(map(fixture, OPS)))
    c = OUT / "pm.c"
    run(CLEVER, "c", src, "--require-noabort", "--no-zeroize-secrets", "-o", c)
    tests = list(cases())
    check_native(c, tests)
    if ARM:
        check_asm()
    check_models(src, tests)
    check_gate(src)
    benchmark()


if __name__ == "__main__":
    main()
