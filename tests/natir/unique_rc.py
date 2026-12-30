#!/usr/bin/env python3
"""Check lib/nat's reference count elision: unique_rc.clvr at each level, and what is left of its tests.

    CLEVER_STD=lib/std python3 tests/natir/unique_rc.py path/to/cleverc

The results come from unoptimized code (and agree with the LLVM backend). Then the optimized NatIR of the
functions: a buffer that nobody else has is written without a look at its count, a shared one is not.
"""
import argparse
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
ap.add_argument("--work", type=Path, default=ROOT / "lib/cleverc/out/unique-rc")
o = ap.parse_args()
o.compiler, o.work = o.compiler.resolve(), o.work.resolve()
o.backend, o.platform, o.docker, o.vectors, o.traps = "nat", "darwin-arm64", None, 1000, 1000
o.work.mkdir(parents=True, exist_ok=True)
case = Path(__file__).with_suffix(".clvr")
name, status, results, traps, why = exe_cases.check(case, o)
print(f"{status} {name}: {results} results and {traps} traps compared {why}")
bad = status != "pass"


def sh(*cmd):
    p = subprocess.run([str(c) for c in cmd], cwd=ROOT, capture_output=True, text=True)
    if p.returncode:
        sys.exit(f"{cmd[1]}: {p.stdout[-400:]}{p.stderr[-400:]}")
    return p.stdout


# tests `count == 1` of function f in optimized NatIR
def tests(ir, f):
    body = re.search(rf"^fun @f\d+_{f}\(.*?^}}", ir, re.M | re.S).group()
    defs = dict(re.findall(r"^\s+(%\d+) = (.*)$", body, re.M))
    return sum(defs.get(a, "").startswith("load i64 #0 ") and defs.get(b) == "const i64 #1"
               for a, b in re.findall(r"= icmp i1 (?:eq|ne) (%\d+), (%\d+)", body))


src = o.work / "ir.clvr"
main = "\npartial fun main(io: Io) {\n  val n = io.args.len()\n"
src.write_text(case.read_text() + main + "".join(f"  io.out.println(\"${{{c}}}\")\n" for c in (
    "local(n, 5u64)", "local(n + 1u64, 6u64)", "worklist(n)", "worklist(n + 1u64)", "shareThenSet(n)", "shareThenSet(n + 1u64)",
    "shareInLoop(n)", "shareInLoop(n + 1u64)", "recordAlone(n)", "recordShared(n, 0u64)", "sameTwice(n, 0u64)",
    "ipFresh(n, 5u64)", "ipDeep(n, 5u64)", "ipLook(n, 5u64)", "ipMaybePush(n, 2u64)", "ipMaybeClear(n, 2u64)", "ipMore(n, n)", "ipRenewWith(n, n)", "ipRenewFrom(n, n)", "ipMaybeCut(n, 0u64)", "ipShared(n, 0u64)", "ipEither(n, n == 1u64)", "ipKept(n)",
    "ipStash(n)", "ipRound(n)", "ipReload(n, 3u64)", "ipGuard(n, 1u64)")) + "}\n")
rel = o.work.relative_to(ROOT)
sh(o.compiler, "exe", "lib/nat/src/main.clvr", "--backend=nat", "-O2", "-o", rel / "nat", "--toolchain", ".")
sh(o.compiler, "natir", rel / "ir.clvr", "-o", rel / "ir.natir", "--toolchain", ".")
ir = sh(o.work / "nat", "compile-ir", rel / "ir.natir", "-o", rel / "ir.out", "--opt", "--verify", "--no-rt-cache", "--rt", "lib/nat/rt/natrt.clvr")
for f, low, high in (("local", 0, 1), ("worklist", 0, 0), ("shareThenSet", 1, 99), ("shareInLoop", 1, 99), ("put", 2, 4),
                     ("ipFresh", 0, 0), ("ipDeep", 0, 0), ("ipLook", 0, 1), ("filledTwice", 0, 0), ("ipMaybePush", 0, 1),
                     ("ipMore", 0, 0), ("ipRenewWith", 1, 99), ("ipRenewFrom", 1, 99), ("ipShared", 1, 99), ("ipEither", 1, 99), ("ipKept", 1, 99), ("ipStash", 1, 99), ("ipRound", 1, 99)):
    n = tests(ir, f)
    ok = low <= n <= high
    print(f"{'pass' if ok else 'fail'} {f}: {n} tests of a count (expected {low}..{high})")
    bad |= not ok
sys.exit(bad)
