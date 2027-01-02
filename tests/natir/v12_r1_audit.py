#!/usr/bin/env python3
"""Check optimizer and selector decisions and replay every fixture on both targets.

python3 tests/natir/v12_r1_audit.py CLEVERC [REPLAY_COMPILER] [--orb]
"""
import argparse
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
NATIVE = {("Darwin", "arm64"): "darwin-arm64", ("Linux", "x86_64"): "linux-x86_64",
          ("Linux", "aarch64"): "linux-arm64"}[platform.system(), platform.machine()]


def run(*cmd, status=0):
    proc = subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True, timeout=240)
    if proc.returncode != status:
        raise RuntimeError(f"{cmd} exited {proc.returncode}, expected {status}\n"
                           f"{proc.stdout}\n{proc.stderr}")
    return proc.stdout


def check_writes(command, work):
    file = work / "output"
    dest = ROOT / file
    stamp = 1000000000000000000
    run(*command, file)
    assert dest.read_bytes() == b""
    for args in ((), ("A",), ("B",)):
        if args:
            run(*command, file, *args)
            assert dest.read_bytes() == bytes(131072) + args[0].encode()
        os.utime(dest, ns=(stamp, stamp))
        before = dest.stat()
        run(*command, file, *args)
        after = dest.stat()
        assert (before.st_ino, before.st_mtime_ns) == (after.st_ino, after.st_mtime_ns)
        if args == ("A",):
            dest.chmod(0o444)
            try:
                run(*command, file, "A")
                if os.geteuid() != 0:
                    run(*command, file, "B", status=7)
                assert dest.stat().st_mtime_ns == stamp
            finally:
                dest.chmod(0o644)
            run(*command, file, "B")
            assert dest.stat().st_mtime_ns != stamp
            assert dest.read_bytes() == bytes(131072) + b"B"
    link = work / "link"
    (ROOT / link).symlink_to(dest.name)
    run(*command, link, "C", status=7)
    assert dest.read_bytes() == bytes(131072) + b"B"
    run(*command, file)
    assert dest.read_bytes() == b""
    run(*command, work, status=7)


def exercise(command, name, work):
    assert run(*command) == name + " ok\n"
    if name == "swap":
        for arg in ("1", "2"):
            assert run(*command, arg, status=3) == "trap: index out of bounds\n"
    if name == "nat":
        check_writes(command, work)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("compiler", type=Path)
    ap.add_argument("replay", nargs="?", type=Path)
    ap.add_argument("--orb", action="store_true", help="also run Linux x86-64 images via OrbStack")
    args = ap.parse_args()
    with tempfile.TemporaryDirectory(dir=ROOT) as folder:
        base = Path(folder).relative_to(ROOT)
        replay = args.replay.resolve() if args.replay else ROOT / base / "replay"
        if not args.replay:
            run(sys.executable, HERE / "v9_a_replay.py", args.compiler.resolve(), replay)
        for name in ("swap", "nat", "edges", "zero"):
            package = base / name
            (ROOT / package).mkdir()
            (ROOT / package / "clever.toml").write_text(
                '[deps]\nnat = { path = "../../lib/nat/src" }\n'
                'cleverc = { path = "../../lib/cleverc" }\n')
            src = package / "main.clvr"
            (ROOT / src).write_bytes((HERE / f"v12_r1_{name}.clvr").read_bytes())
            for target in dict.fromkeys((NATIVE, "darwin-arm64", "linux-x86_64")):
                work = package / target
                (ROOT / work).mkdir()
                exe = work / "driver"
                run(replay, "exe", src, "--toolchain", ".", "--platform", target, "-O3",
                    "--backend=nat", "--jobs", "6", "--rt-cache", work / "rt", "-o", exe)
                executed = target == NATIVE or (args.orb and target == "linux-x86_64")
                if executed:
                    exercise([exe] if target == NATIVE else ["orb", exe], name, work)
                print("pass", name, target, "final-byte replay", "and execution" if executed else "",
                      flush=True)


if __name__ == "__main__":
    main()
