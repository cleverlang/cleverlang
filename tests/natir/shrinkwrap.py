#!/usr/bin/env python3
"""Check functions that return before their frame is made: shrinkwrap.clvr at each level.

    CLEVER_STD=lib/std python3 tests/natir/shrinkwrap.py path/to/cleverc
"""
import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "lib/cleverc/tests/mirror"))
import exe_cases  # noqa: E402

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("compiler", type=Path)
ap.add_argument("--backend", default="nat", choices=("nat", "llvm"))
ap.add_argument("--platform", default="darwin-arm64")
ap.add_argument("--levels", default="-O0,-O1,-O2,-O3", type=lambda s: s.split(","))
ap.add_argument("--work", type=Path, default=ROOT / "lib/cleverc/out/shrinkwrap")
o = ap.parse_args()
o.compiler, o.work = o.compiler.resolve(), o.work.resolve()
o.docker, o.vectors, o.traps = None, 1000, 1000
o.work.mkdir(parents=True, exist_ok=True)
exe_cases.SIG = exe_cases.re.compile(exe_cases.SIG.pattern.replace("^export fun", "^export (?:partial )?fun"), exe_cases.re.M)
# (the wrappers may call `partial` functions)
program = exe_cases.program
exe_cases.program = lambda src, vs: exe_cases.re.sub(r"^fun (zz\d|main\()", r"partial fun \1", program(src, vs), flags=exe_cases.re.M)
name, status, results, traps, why = exe_cases.check(Path(__file__).with_suffix(".clvr"), o)
print(f"{status} {name}: {results} results compared {why}")
sys.exit(status != "pass")
