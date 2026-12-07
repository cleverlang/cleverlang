#!/usr/bin/env python3
"""SPEC-v2 §10 `sched`: the X25519 ladder in textbook order against the hand-ordered one,
each with and without the scheduler, in one alternating run.

Builds (all `clever c` + clang -O3, linked into bench/crypto/x25519/driver.c):
  hand+sched       tests/sched/x25519_hand.clvr
  hand             tests/sched/x25519_hand.clvr, --opt-off sched
  textbook+sched   lib/crypto/src/ec/x25519.clvr
  textbook         lib/crypto/src/ec/x25519.clvr, --opt-off sched

Fresh processes, order alternating and reversed every other round, one discarded warm-up
round; medians and the median of paired ratios. All four must print the RFC 7748 value
after 1000 iterations (checksum 684cf59ba8330955). The load average is printed; a ratio
within 5% of 1 is a tie. Works on Linux and macOS.

  python3 tests/sched/bench.py [--samples 15] [--iters 1000]
"""
import argparse
import os
import platform
import statistics
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
OUT = os.path.join(ROOT, "out", "bench-sched")
DRIVER = os.path.join(ROOT, "bench", "crypto", "x25519", "driver.c")
RFC_1000 = "684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51"
BUILDS = [
    ("hand+sched", "tests/sched/x25519_hand.clvr", []),
    ("hand", "tests/sched/x25519_hand.clvr", ["--opt-off", "sched"]),
    ("textbook+sched", "lib/crypto/src/ec/x25519.clvr", []),
    ("textbook", "lib/crypto/src/ec/x25519.clvr", ["--opt-off", "sched"]),
]
PAIRS = [("textbook+sched", "hand+sched"), ("textbook+sched", "hand"),
         ("textbook", "hand"), ("hand+sched", "hand"), ("textbook+sched", "textbook")]


def sh(cmd):
    p = subprocess.run(cmd, capture_output=True, text=True)
    if p.returncode != 0:
        sys.exit(f"command failed: {' '.join(cmd)}\n{p.stdout}\n{p.stderr}")
    return p.stdout


def machine():
    s = f"{platform.system()} {platform.machine()}"
    if platform.system() == "Linux" and "orbstack" in platform.release():
        s = "OrbStack Linux VM (" + platform.machine() + ")"
    return s


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--samples", type=int, default=15)
    ap.add_argument("--iters", type=int, default=1000)
    ap.add_argument("--clever", default=os.path.join(ROOT, ".lake", "build", "bin", "clever"))
    ap.add_argument("--cc", default=os.environ.get("CC", "clang"))
    o = ap.parse_args(argv)
    os.makedirs(OUT, exist_ok=True)
    exes = {}
    for name, src, flags in BUILDS:
        slug = name.replace("+", "-")
        c = os.path.join(OUT, slug + ".c")
        sh([o.clever, "c", os.path.join(ROOT, src), "-o", c, *flags])
        obj = os.path.join(OUT, slug + ".o")
        sh([o.cc, "-std=c11", "-O3", "-c", c, "-o", obj])
        exe = os.path.join(OUT, slug)
        sh([o.cc, "-O2", "-DFN=x25519", DRIVER, obj, "-o", exe])
        exes[name] = exe
    load = os.getloadavg()
    print(f"machine: {machine()}; {sh([o.cc, '--version']).splitlines()[0]}")
    print(f"load average at start: {load[0]:.1f} {load[1]:.1f} {load[2]:.1f}")
    names = [b[0] for b in BUILDS]
    times = {n: [] for n in names}
    for rnd in range(o.samples + 1):
        order = names if rnd % 2 == 0 else list(reversed(names))
        for n in order:
            k, t = sh([exes[n], str(o.iters)]).split()
            if o.iters == 1000 and k != RFC_1000:
                sys.exit(f"{n}: wrong result after 1000 iterations: {k}")
            if rnd > 0:
                times[n].append(float(t))
    load = os.getloadavg()
    print(f"load average at end:   {load[0]:.1f} {load[1]:.1f} {load[2]:.1f}")
    print(f"{o.samples} samples of {o.iters} scalar multiplications")
    for n in names:
        print(f"  {n:<15} median {statistics.median(times[n]):8.0f} ns  fastest {min(times[n]):8.0f} ns")
    for a, b in PAIRS:
        r = statistics.median(x / y for x, y in zip(times[a], times[b]))
        verdict = "tie" if abs(r - 1) < 0.05 else ("faster" if r < 1 else "slower")
        print(f"  {a:<15} / {b:<11} paired median {r:.3f}  ({verdict})")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
