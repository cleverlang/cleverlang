#!/usr/bin/env python3
"""Check that lib/nat makes compares again where they are branched on: sink_compares.clvr at each level, and
that no branch or trap of its functions takes the result of a compare with a constant from another block.

    CLEVER_STD=lib/std python3 tests/natir/sink_compares.py path/to/cleverc

The results come from the LLVM backend.
"""
import argparse
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "lib/cleverc/tests/mirror"))
import exe_cases  # noqa: E402

exe_cases.SIG = re.compile(exe_cases.SIG.pattern.replace("^export fun", "^export (?:partial )?fun"), re.M)
# (the wrappers may call `partial` functions)
program = exe_cases.program
exe_cases.program = lambda src, vs: re.sub(r"^fun (zz\d|main\()", r"partial fun \1", program(src, vs), flags=re.M)

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("compiler", type=Path)
ap.add_argument("--levels", default="-O0,-O1,-O2,-O3", type=lambda s: s.split(","))
ap.add_argument("--work", type=Path, default=ROOT / "lib/cleverc/out/sink-compares")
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


# conditions of function f that are compares with a constant in another block
def far(ir, f):
    body = re.search(rf"^fun @f\d+_{f}\(.*?^}}", ir, re.M | re.S).group()
    const = set(re.findall(r"^\s+(%\d+) = const ", body, re.M))
    where, n, block = {}, 0, None
    for line in body.splitlines():
        if m := re.match(r"\s+(b\d+):$", line):
            block = m[1]
        elif m := re.match(r"\s+(%\d+) = icmp i1 \w+ %\d+, (%\d+)$", line):
            where[m[1]] = block if m[2] in const else None
        elif m := re.match(r"\s+(?:cbr|trapif #\d+) (%\d+)", line):
            n += where.get(m[1]) not in (None, block)
    return n


src = o.work / "ir.clvr"
main = "\npartial fun main(io: Io) {\n  val n = io.args.len()\n"
src.write_text(case.read_text() + main + "".join(f"  io.out.println(\"${{{c}}}\")\n" for c in (
    "dispatch(n, 5u64)", "dispatch(n + 1u64, 6u64)", "signed(n.truncI64(), 5u64)", "signed(3i64 - n.truncI64(), 6u64)",
    "bytes(n.truncU8(), 5i8, n)", "bytes(9u8, 6i8, n + 1u64)")) + "}\n")
rel = o.work.relative_to(ROOT)
sh(o.compiler, "exe", "lib/nat/src/main.clvr", "--backend=nat", "-O2", "-o", rel / "nat", "--toolchain", ".")
sh(o.compiler, "natir", rel / "ir.clvr", "-o", rel / "ir.natir", "--toolchain", ".")
ir = sh(o.work / "nat", "compile-ir", rel / "ir.natir", "-o", rel / "ir.out", "--opt", "--verify", "--no-rt-cache", "--rt", "lib/nat/rt/natrt.clvr")
for f in ("dispatch", "signed", "bytes"):
    n = far(ir, f)
    print(f"{'pass' if n == 0 else 'fail'} {f}: {n} conditions from another block")
    bad |= n != 0
sys.exit(bad)
