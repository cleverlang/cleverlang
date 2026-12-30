#!/usr/bin/env python3
"""Check that lib/nat removes no check that can fire: bce_facts.clvr and lib/cleverc/tests/range.

    CLEVER_STD=lib/std python3 tests/natir/bce_facts.py path/to/cleverc

Every call that traps runs in a process of its own, at each optimization level.
"""
import argparse
from pathlib import Path
import re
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
ap.add_argument("--work", type=Path, default=ROOT / "lib/cleverc/out/bce-facts")
o = ap.parse_args()
o.compiler, o.work = o.compiler.resolve(), o.work.resolve()
o.backend, o.platform, o.docker, o.vectors, o.traps = "nat", "darwin-arm64", None, 1000, 1000
o.work.mkdir(parents=True, exist_ok=True)
bad = 0
for case in (Path(__file__).with_suffix(".clvr"), ROOT / "lib/cleverc/tests/range/range_traps.clvr"):
    name, status, results, traps, why = exe_cases.check(case, o)
    print(f"{status} {name}: {results} results and {traps} traps compared {why}")
    bad |= status != "pass"
sys.exit(bad)
