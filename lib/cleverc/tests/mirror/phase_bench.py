"""Time a cold build, one-line edit and clean rebuild on identical inputs.

Run from lib/cleverc. Use --self-dir with an archived compiler package when
comparing compilers that accept different source languages. A baseline must
support --time but need not support --dev, --cache or --jobs.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--ref", type=Path, required=True, help="Clever 0.4.0 root")
    parser.add_argument("--self-dir", type=Path, default=Path("."))
    parser.add_argument("--sat", type=Path, help="sat directory containing main.clvr")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    parser.add_argument("--only", choices=["small", "sat", "self"])
    args = parser.parse_args()
    if args.only == "sat" and not args.sat:
        parser.error("--only sat requires --sat")
    root = Path(os.path.commonpath([Path.cwd(), args.ref.resolve()]))
    Path("out").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir="out") as folder:
        work = Path(folder).resolve()
        if args.only in (None, "small"):
            src = work / "expr.clvr"
            shutil.copy(args.ref / "tests/cases/adt_rec_expr.clvr", src)
            bench(args, root, work, "small", src, "Env.Nil -> 0u64", "Env.Nil -> 1u64")
        if args.sat and args.only in (None, "sat"):
            shutil.copytree(args.sat, work / "sat")
            bench(args, root, work, "sat", work / "sat/main.clvr",
                  "BUDGET: U64 = 4194304u64", "BUDGET: U64 = 4194305u64")
        if args.only in (None, "self"):
            shutil.copytree(args.self_dir / "src", work / "self/src")
            shutil.copy(args.self_dir / "clever.toml", work / "self")
            bench(args, root, work, "self", work / "self/src/main.clvr",
                  "var cgu = 1u64", "var cgu = 2u64")


def bench(args, root, work, name, src, old, new):
    original = src.read_text()
    assert original.count(old) == 1, f"update benchmark edit for {src}"
    output = work / "result.flow"
    hashes = {}

    def measure(mode, edit=False, cache=False, baseline=False, jobs=None):
        src.write_text(original.replace(old, new) if edit else original)
        output.unlink(missing_ok=True)
        exe = args.baseline if baseline else args.compiler
        command = [exe.resolve(), "flow", src.relative_to(root), "--time", mode,
                   "--toolchain", args.ref.resolve().relative_to(root), "-o", output.relative_to(root)]
        if not baseline:
            command.extend(["--jobs", str(jobs or args.jobs)])
        if cache:
            command.extend(["--cache", (work / (name + mode)).relative_to(root)])
        start = time.monotonic_ns()
        run = subprocess.run(command, cwd=root, stderr=subprocess.PIPE, text=True)
        elapsed = (time.monotonic_ns() - start) / 1e6
        if run.returncode:
            raise RuntimeError(run.stderr)
        digest = hashlib.sha256(output.read_bytes()).hexdigest()
        key = (mode, edit)
        assert hashes.setdefault(key, digest) == digest, (name, key, "different Flow output")
        phases = {k: float(v) for k, v in re.findall(r"\[time\] (\S+) (\S+) ms", run.stderr)}
        assert phases, f"missing --time output from {exe}"
        print(json.dumps(dict(program=name, compiler=str(exe), mode=mode, edit=edit,
                              jobs=None if baseline else jobs or args.jobs, cache=cache,
                              wall_ms=round(elapsed, 3), sha256=digest, phases_ms=phases,
                              counts=dict(re.findall(r"(\w+)=(\d+)", run.stderr)))), flush=True)

    for mode in ("--dev", "--standalone-opt"):
        for edit in (False, True):
            measure(mode, edit, cache=True)
            if args.baseline:
                measure("--no-opt" if mode == "--dev" else mode, edit, baseline=True)
        measure(mode, edit=True)
    measure("--standalone-opt", edit=True, jobs=1)
    measure("--no-opt", jobs=1)


if __name__ == "__main__":
    main()
