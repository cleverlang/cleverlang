"""Run from the repository root after building Lean clever and cleverc-nat."""
import os
from pathlib import Path
import subprocess
import tempfile

src = Path("tests/regression/issues")
lean = ".lake/build/bin/clever"
native = "lib/cleverc/out/cleverc-nat"


def build(case, mode):
    file = src / (case + ".clvr")
    if mode in ("nat", "llvm"):
        cmd = [native, "exe", file, "--toolchain", ".", "--backend=" + mode]
    else:
        cmd = [lean, "c", file, "--exe"]
        if mode != "default":
            cmd.append("--" + mode)
    subprocess.run([*cmd, "-o", exe], check=True)


with tempfile.TemporaryDirectory(dir="lib/cleverc/out") as tmp:
    exe = Path(os.path.relpath(tmp)) / "test"
    for compiler in (lean, native):
        cmd = [compiler, "check", src / "shadow.clvr"]
        if compiler == native:
            cmd.extend(["--toolchain", "."])
        result = subprocess.run(cmd, capture_output=True, text=True)
        assert result.returncode and "would hide the record `T`" in result.stderr, result
        print(compiler, "rejected local shadowing")

    for mode in ("default", "release", "via-c", "nat", "llvm"):
        for case, status, expected in (
            ("clash", 1, ""),
            ("share", 0, "a 0, b 0, c 0; next() ran 1 times\n"),
            ("nested", 0, "0 box0 1 2 3 4 5 6\n"),
        ):
            build(case, mode)
            result = subprocess.run([exe], capture_output=True, text=True, timeout=10)
            assert (result.returncode, result.stdout) == (status, expected), result
            print(mode, case, result.returncode, result.stdout.strip())

    build("timer", "via-c")
    for threads in (2, 64):
        env = dict(os.environ, CLEVER_THREADS=str(threads))
        times = [int(subprocess.check_output([exe], env=env, timeout=5)) for _ in range(5)]
        print("via-c", threads, "workers, ms", times)
        # Allow scheduling jitter while catching a wait for the 300 ms blocker.
        assert all(5 <= ms < 50 for ms in times), times
