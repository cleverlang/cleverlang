#!/usr/bin/env python3
"""A borrow that is read in a block written before the block that makes it: borrow_order.natir returns 1.
(x86-64 took the register the reader had asked for as a sign that the borrow was already computed, and
never computed it.) Builds lib/nat's own command, compiles for this machine at each level, and runs the program.

    python3 tests/natir/borrow_order.py path/to/cleverc
"""
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
TARGET = {("Darwin", "arm64"): "darwin-arm64", ("Linux", "x86_64"): "linux-x86_64", ("Linux", "aarch64"): "linux-arm64"}[platform.system(), platform.machine()]
compiler = Path(sys.argv[1]).resolve()
bad = 0
(ROOT / "lib/cleverc/out").mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(prefix="borrow", dir=ROOT / "lib/cleverc/out") as d:
    d = Path(d).relative_to(ROOT)
    nat = d / "nat"
    subprocess.run([compiler, "exe", "lib/nat/src/main.clvr", "-o", nat, "--toolchain", "."], cwd=ROOT, check=True)
    (ROOT / nat).chmod(0o755)
    for level in ("-O0", "-O1", "-O2", "-O3"):
        exe = d / f"t{level}"
        subprocess.run([ROOT / nat, "compile-ir", "tests/natir/borrow_order.natir", "-o", exe, "--target", TARGET, level,
                        "--no-rt-cache", "--rt", "lib/nat/rt/natrt.clvr"], cwd=ROOT, check=True)
        (ROOT / exe).chmod(0o755)
        code = subprocess.run([ROOT / exe]).returncode
        print(f"{TARGET} {level}: {code}{'' if code == 1 else ', expected 1'}")
        bad += code != 1
sys.exit(bad != 0)
