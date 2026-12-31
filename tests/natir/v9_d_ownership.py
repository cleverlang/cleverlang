#!/usr/bin/env python3
"""Check what lib/nat and the Flow lowering do with owners of blocks: v9_d_ownership.clvr at each level, the
end of the heap, and the code.

    CLEVER_STD=lib/std python3 tests/natir/v9_d_ownership.py path/to/cleverc

The results come from unoptimized code (and agree with the LLVM backend).
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "lib/cleverc/tests/mirror"))
import exe_cases  # noqa: E402

exe_cases.SIG = re.compile(exe_cases.SIG.pattern.replace("^export fun", "^(?:export |partial )*fun"), re.M)
# (the wrappers may call `partial` functions)
program = exe_cases.program
exe_cases.program = lambda src, vs: re.sub(r"^fun (zz\d|main\()", r"partial fun \1", program(src, vs), flags=re.M)

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("compiler", type=Path)
ap.add_argument("--levels", default="-O0,-O1,-O2,-O3", type=lambda s: s.split(","))
ap.add_argument("--work", type=Path, default=ROOT / "lib/cleverc/out/v9-d-ownership")
o = ap.parse_args()
o.compiler, o.work = o.compiler.resolve(), o.work.resolve()
o.backend, o.platform, o.docker, o.vectors, o.traps = "nat", "darwin-arm64", None, 1000, 1000
o.work.mkdir(parents=True, exist_ok=True)
rel = o.work.relative_to(ROOT)
case = Path(__file__).with_suffix(".clvr")
bad = False


def say(ok, what):
    global bad
    bad |= not ok
    print(("pass " if ok else "fail ") + what)


def sh(*cmd):
    p = subprocess.run([str(c) for c in cmd], cwd=ROOT, capture_output=True, text=True)
    if p.returncode:
        sys.exit(f"{cmd[1]}: {p.stdout[-400:]}{p.stderr[-400:]}")
    return p.stdout


name, status, results, traps, why = exe_cases.check(case, o)
say(status == "pass", f"{name}: {results} results and {traps} traps compared {why}")

# ---- the end of the heap: growth that fails traps, and what is dropped comes back ----
HEAP = case.read_text() + """
@limits(heap = 1 MiB)
partial fun main(io: Io) {
  io.out.printU64(noLeak(300u64 + io.args.len()))
  var b = Buf<U64>()
  val keep = b.share()
  while (true) { pushOnto(b, b.len); if (b.len % 16384u64 == 0u64) { io.out.printU64(b.len) } }
  io.out.printU64(keep.len)
}
"""
(o.work / "heap.clvr").write_text(HEAP)


def heap(level):
    exe = o.work / f"heap{level}"
    sh(o.compiler, "exe", rel / "heap.clvr", "-o", rel / exe.name, "--backend=nat", level, "--toolchain", ".")
    p = subprocess.run([exe], capture_output=True, text=True, timeout=60)
    return p.returncode, p.stdout, p.stderr


with ThreadPoolExecutor(4) as pool:
    ends = list(pool.map(heap, o.levels))
say(all(e == ends[0] for e in ends) and ends[0][0] == 3 and "16384" in ends[0][1], f"heap of 1 MiB: {ends[0]} at each level")

# ---- the code ----
ARENA = ROOT / "tests/cleverlibc/mem_arena_stress.clvr"
SECRET = """
@cold
partial fun secretPush(b: &mut Buf<U64>, n: U64, x: Secret<U64>): Secret<U64> { b.push(n); x ^ n }
partial fun main(io: Io) {
  var b = Buf<U64>()
  for (i in 0u64 until io.args.len() + 9u64) { val x = secretPush(b, i, i) }
  io.out.printU64(b.len)
}
"""
calls = "".join(f"  io.out.printU64({c})\n" for c in (
    "pushCalls(n)", "dropEach(n)", "dropEach(n + 1u64)", "dropDeep(n)", "ownPlain(n)", "ownArena(n)", "ownShared(n)", "ownStored(n)"))
(o.work / "ir.clvr").write_text(case.read_text() + "\npartial fun main(io: Io) {\n  val n = io.args.len()\n" + calls + "}\n")
(o.work / "arena.clvr").write_text(ARENA.read_text())
sh(o.compiler, "exe", "lib/nat/src/main.clvr", "--backend=nat", "-O2", "-o", rel / "nat", "--toolchain", ".")


def functions(prog, target):
    sh(o.compiler, "natir", rel / f"{prog}.clvr", "-o", rel / f"{prog}.{target}.natir", "--toolchain", ".")
    ir = sh(o.work / "nat", "compile-ir", rel / f"{prog}.{target}.natir", "-o", rel / f"{prog}.{target}.out",
            *(["--target", "x64"] if target == "x64" else []), "--opt", "--verify", "--no-rt-cache", "--rt", "lib/nat/rt/natrt.clvr")
    return {f: b for f, b in re.findall(r"^fun @f\d+_([\w.]+)(\(.*?^})", ir, re.M | re.S)}


# tests `count == 1`
def counts(body):
    defs = dict(re.findall(r"^\s+(%\d+) = (.*)$", body, re.M))
    return sum(defs.get(a, "").startswith("load i64 #0 ") and defs.get(b) == "const i64 #1"
               for a, b in re.findall(r"= icmp i1 (?:eq|ne) (%\d+), (%\d+)", body))


for t in ("arm64", "x64"):
    fs = functions("ir", t)
    # clv_buf_reserve's test: `and` of two (one ccmp) on arm64, two branches on x86-64
    b = fs["pushOnto"]
    both = len(re.findall("= and i1", b))
    say(both == (0 if t == "x64" else 1) and counts(b) == 1, f"{t} pushOnto: {both} `and`, {counts(b)} tests of a count")
    # Val holds buffers of bytes: nothing to put on the worklist. Tree does.
    drops = {f: b for f, b in fs.items() if re.match(r"clv_hdrop_\d+$", f)}
    leaf = [f for f, b in drops.items() if "cells_drain" not in b and "_hrel_" not in b]
    say(bool(leaf) and len(leaf) < len(drops), f"{t} drops without the worklist: {len(leaf)} of {len(drops)}")
    for f, low, high in (("ownPlain", 0, 0), ("ownArena", 0, 0), ("ownShared", 1, 99), ("ownStored", 1, 99)):
        n = counts(fs[f])
        say(low <= n <= high, f"{t} {f}: {n} tests of a count (expected {low}..{high})")
    fs = functions("arena", t)
    n = sum(counts(fs[f]) for f in fs if f in ("main", "nested"))
    say(n == 0, f"{t} mem_arena_stress: {n} tests of a count")
# a function with secrets gets no new branch (NatIR text does not say which those are, so this is an image):
# behind `cmp qword [b], 1` comes sete, and je in the same function without them
for kind, text, want in (("secret", SECRET, b"\x0f\x94"), ("public", SECRET.replace("Secret<U64>", "U64"), b"\x74")):
    (o.work / f"{kind}.clvr").write_text(text)
    sh(o.compiler, "exe", rel / f"{kind}.clvr", "-o", rel / kind, "--backend=nat", "-O2", "--platform", "linux-x86_64", "--toolchain", ".")
    image = (o.work / kind).read_bytes()
    after = [image[m.end():m.end() + 3] for m in re.finditer(rb"[\x48\x49]\x83[\x38-\x3f]\x01", image)]
    say(len(after) == 1 and want in after[0], f"x64 {kind} push: {[x.hex() for x in after]} behind the count's compare")
sys.exit(bad)
