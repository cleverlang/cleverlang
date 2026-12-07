#!/usr/bin/env python3
"""Verify four-limb arithmetic and measure a dependent multiply and square chain."""
import ctypes
import json
import os
from pathlib import Path
import platform
import random
import re
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from clvsig import signatures

OUT = Path("out/limbs")
CLEVER = os.environ.get("CLEVER", ".lake/build/bin/clever")
CC = os.environ.get("CC", "clang")
ARM = platform.machine() in ("arm64", "aarch64")
WORD = 1 << 64
MASK = (1 << 256) - 1
OPS = {"add256c": (5, 4), "sub256b": (5, 4), "mulAdd4x1": (5, 5),
       "mul256": (8, 4), "sqr256": (8, 0)}


def run(*args):
    result = subprocess.run(args, text=True, capture_output=True)
    if result.returncode:
        output = "\n".join((result.stderr + result.stdout).splitlines()[:30])
        sys.exit(f"{' '.join(map(str, args))}\n{output}")
    return result.stdout


def limbs(x, n):
    return [(x >> (64 * i)) % WORD for i in range(n)]


def fixture(op, outputs, rhs_words):
    name = "test_" + op
    lhs = ", ".join(f"a[{i}]" for i in range(4))
    rhs = "".join(f", b[{i}]" for i in range(rhs_words))
    b = f", b: &Array<Secret<U64>, {rhs_words}>" if rhs_words else ""
    rs = ", ".join(f"r{i}" for i in range(outputs))
    stores = "\n".join(f"  out[{i}] = r{i}" for i in range(outputs))
    return f"""@noabort(strict)
export fun {name}(out: &mut Array<Secret<U64>, {outputs}>, a: &Array<Secret<U64>, 4>{b}) {{
  val ({rs}) = {op}({lhs}{rhs})
{stores}
}}
"""


def benchmark_source(op, export):
    x = ", ".join(f"x{i}" for i in range(4))
    inputs = x + (", " + ", ".join(f"b[{i}]" for i in range(4)) if op == "mul256" else "")
    ps = ", ".join(f"p{i}" for i in range(8))
    state = "\n".join(f"  var x{i} = a[{i}]" for i in range(4))
    update = "\n".join(f"    x{i} = p{i} ^ p{i + 4}" for i in range(4))
    return f"""@noabort(strict)
export fun {export}(n: U64, a: &Array<U64, 4>, b: &Array<U64, 4>): U64 {{
{state}
  for (i in 0u64 until n) {{
    val ({ps}) = {op}({inputs})
{update}
  }}
  x0 ^ x1 ^ x2 ^ x3
}}
"""


def square_law():
    words = ", ".join(f"a{i}" for i in range(4))
    squares = ", ".join(f"s{i}" for i in range(8))
    products = ", ".join(f"p{i}" for i in range(8))
    agrees = " && ".join(f"s{i} == p{i}" for i in range(8))
    return f"""law limb_square_agrees(a0: U64, a1: U64, a2: U64, a3: U64): {{
  val ({squares}) = sqr256({words})
  val ({products}) = mul256({words}, {words})
  {agrees}
}}
  proof by lean:
    intro a0 a1 a2 a3
    simp
"""


def expected(op, a, b, k):
    if op == "add256c":
        return limbs(a + b, 5)
    if op == "sub256b":
        return limbs((a - b) & MASK, 4) + [int(a < b)]
    if op == "mulAdd4x1":
        return limbs(a * k + b, 5)
    if op == "mul256":
        return limbs(a * b, 8)
    return limbs(a * a, 8)


def cases(extra=0):
    rng = random.Random(0x4C36344D)
    edge = [0, 1, WORD - 1, WORD, WORD ** 2, 1 << 192, 1 << 255, MASK - 1, MASK]
    grid = [(a, b, (0, 1, WORD - 1)[(i + j) % 3])
            for i, a in enumerate(edge) for j, b in enumerate(edge)]
    grid += [(MASK, MASK, WORD - 1), (MASK, 1, WORD - 1), (0, MASK, WORD - 1)]
    grid += [(rng.getrandbits(256), rng.getrandbits(256), rng.getrandbits(64)) for _ in range(40 + extra)]
    for op in OPS:
        for a, b, k in grid:
            inputs = [limbs(a, 4)]
            if op == "mulAdd4x1":
                inputs += [[k] + limbs(b, 4)]
            elif op != "sqr256":
                inputs += [limbs(b, 4)]
            yield "test_" + op, inputs, expected(op, a, b, k)


def as_array(words):
    return "[" + ",".join(map(str, words)) + "]"


def check_models(src, tests):
    calls = OUT / "calls.txt"
    inputs = [[as_array([0] * len(want))] + [as_array(x) for x in args] for _, args, want in tests]
    calls.write_text("\n".join(f"{case[0]} {' '.join(args)}" for case, args in zip(tests, inputs)) + "\n")
    want = [f"out = {v}" for _, _, v in tests]
    ref = run(CLEVER, "run", src, "--interp=spec", "--calls", calls)
    assert re.findall(r"^out = .*", ref, re.M) == want, "reference evaluator"
    model = OUT / "LimbModel.lean"
    run(CLEVER, "lean", src, "-o", model, "--calls", calls)
    got = run("lake", "env", "lean", model)
    assert re.findall(r"^out = .*", got, re.M) == want, "Lean model"
    if shutil.which("node"):
        wasm = OUT / "limbs.wasm"
        run(CLEVER, "wasm", "--direct", src, "--require-noabort", "-o", wasm)
        spec = OUT / "wasm.json"
        sigs = signatures(src.read_text())
        spec.write_text(json.dumps({"wasm": str(wasm), "sigs": {k: v.json() for k, v in sigs.items()},
                                    "calls": [[case[0], args] for case, args in zip(tests, inputs)]}))
        got = run("node", "tools/wasm_run.mjs", spec).splitlines()
        expected = ["R () ; " + w for w in want]
        assert got == expected, next(((c, w, g) for c, w, g in zip(tests, expected, got) if w != g), len(got))
        print(f"direct Wasm: {len(tests)} cases agree")
    print(f"reference and Lean: {len(tests)} cases each agree")


def check_asm(obj):
    objdump = os.environ.get("LLVM_OBJDUMP") or shutil.which("llvm-objdump")
    if not objdump and Path("/opt/homebrew/opt/llvm/bin/llvm-objdump").is_file():
        objdump = "/opt/homebrew/opt/llvm/bin/llvm-objdump"
    if not objdump:
        sys.exit("ARM64 instruction verification requires llvm-objdump")
    prefix = "_" if platform.system() == "Darwin" else ""
    symbols = ",".join(prefix + "test_" + op for op in OPS)
    asm = run(objdump, "-d", "--no-show-raw-insn", "--disassemble-symbols=" + symbols, obj)
    (OUT / "instructions.txt").write_text(asm)
    funcs = re.split(r"^[0-9a-f]+ <_?(\w+)>:\s*$", asm, flags=re.M)
    bodies = dict(zip(funcs[1::2], funcs[2::2]))
    for op in OPS:
        body = bodies["test_" + op]
        instructions = re.findall(r"^\s*[0-9a-f]+:\s+(\S+)\s*(.*?)$", body, re.M)
        assert instructions and not re.search(r"\b(?:sp|x29|x30)\b", body), (op, body)
        mnemonics = [mn for mn, _ in instructions]
        assert not any(mn.startswith(("b.", "cb", "tb")) or mn in ("b", "bl", "blr", "br")
                       for mn in mnemonics), (op, body)
        if op in ("add256c", "sub256b"):
            arith = [mn for mn in mnemonics if mn not in ("ldr", "ldp", "str", "stp", "ret")]
            expected = ["adds", "adcs", "adcs", "adcs", "cset"] if op == "add256c" else ["subs", "sbcs", "sbcs", "sbcs", "cset"]
            assert arith == expected, (op, body)
        else:
            count = {"mulAdd4x1": 4, "mul256": 16, "sqr256": 10}[op]
            assert mnemonics.count("mul") == mnemonics.count("umulh") == count, (op, body)
    print("ARM64: 5-instruction add/sub and 4/16/10 MUL–UMULH pairs, zero stack accesses in all five kernels")


def check_native(c, tests):
    for label, flags in [("default", []), ("portable", ["-DCLEVER_NO_HW"])]:
        obj = OUT / f"{label}.o"
        lib = OUT / f"{label}.so"
        run(CC, "-O3", "-fPIC", *flags, "-c", c, "-o", obj)
        run(CC, "-shared", obj, "-o", lib)
        if ARM and label == "default":
            check_asm(obj)
        loaded = ctypes.CDLL(str(lib))
        for op, (_, rhs_words) in OPS.items():
            fn = getattr(loaded, "test_" + op)
            fn.argtypes = [ctypes.POINTER(ctypes.c_uint64)] * (3 if rhs_words else 2)
            fn.restype = None
        for name, inputs, want in tests:
            out = (ctypes.c_uint64 * len(want))()
            args = [(ctypes.c_uint64 * len(words))(*words) for words in inputs]
            getattr(loaded, name)(out, *args)
            assert list(out) == want, (label, name, inputs, list(out), want)
        print(f"{label} C: {len(tests)} cases agree")


def benchmark():
    if not ARM or platform.system() != "Darwin":
        return
    src = OUT / "bench.clvr"
    src.write_text(benchmark_source("mul256", "benchMul") + benchmark_source("sqr256", "benchSqr"))
    c = OUT / "bench.c"
    run(CLEVER, "c", src, "--require-noabort", "-o", c)
    digests = {}
    report = []
    for label, flags in [("ARM64 asm", []), ("portable C", ["-DCLEVER_NO_HW"])]:
        exe = OUT / ("bench_native" if not flags else "bench_portable")
        run(CC, "-O3", "-mcpu=native", *flags, c, "tests/limbs/bench.c", "-o", exe)
        for line in run(exe).splitlines():
            op, median, best, digest = line.split()
            assert digests.setdefault(op, digest) == digest, (label, op, digest)
            report.append(f"{label:10} {op}: {median} median cycles/op, {best} best (dependent chain)")
    (OUT / "cycles.txt").write_text("\n".join(report) + "\n")
    print("\n".join(report))


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    src = OUT / "limbs.clvr"
    src.write_text("\n".join(fixture(op, *spec) for op, spec in OPS.items()) + "\n" + square_law())
    c = OUT / "limbs.c"
    run(CLEVER, "c", src, "--require-noabort", "--no-zeroize-secrets", "-o", c)
    leak = OUT / "leak.clvr"
    leak.write_text("""export fun leak(x: Secret<U64>): U64 {
  val (r0, r1, r2, r3, carry) = add256c(x, 0, 0, 0, 0, 0, 0, 0)
  carry
}
""")
    check = subprocess.run([CLEVER, "check", leak], text=True, capture_output=True)
    assert check.returncode and "no leak by typing" in check.stderr, check.stderr
    check_native(c, list(cases(extra=4096)))
    check_models(src, list(cases()))
    receipt = OUT / "gate.json"
    run(CLEVER, "gate", src, "--wasm-route", "direct", "-o", receipt)
    checks = {c["id"]: c for c in json.loads(receipt.read_text())["checks"]}
    assert checks["c-traps"]["status"] == "pass" and checks["c-traps"]["summary"].startswith("0 trap sites"), checks
    print("CScan: zero trap sites, five strict exports")
    benchmark()


if __name__ == "__main__":
    main()
