#!/usr/bin/env python3
"""What lib/nat decides per target (v9_e_policy.clvr), at each level and with each --cpu of this machine:

    python3 tests/natir/v9_e_policy.py path/to/cleverc

The functions of one value are compared with Python, the others with -O0. On arm64 the code of the vector
classifier must have its two constants once for all four vectors. For x86-64 (also from another machine) the
tests of one value must be masks, and no condition may be a compare with a constant from another block, but in
a function with a secret everything stays where it is.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import platform
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument("compiler", type=Path)
ap.add_argument("--work", type=Path, default=ROOT / "lib/cleverc/out/v9-e-policy")
o = ap.parse_args()
CC, WORK = o.compiler.resolve(), o.work.resolve()
WORK.mkdir(parents=True, exist_ok=True)
SRC = Path(__file__).with_suffix(".clvr")
X64 = platform.machine() in ("x86_64", "AMD64")
bad = 0


def check(ok, what, more=""):
    global bad
    bad += not ok
    print("pass" if ok else "FAIL", what, "" if ok else str(more)[:400], flush=True)


def sh(*cmd):
    p = subprocess.run([str(c) for c in cmd], cwd=ROOT, capture_output=True, text=True, timeout=300)
    if p.returncode:
        sys.exit(f"{' '.join(map(str, cmd[:3]))}: exit {p.returncode} {p.stdout[-300:]}{p.stderr[-300:]}")
    return p.stdout


rel = lambda p: os.path.relpath(p, ROOT)

# ---- results ----
M64 = 2**64 - 1


def fold(vs):
    h = 0
    for v in vs:
        h = (h * 3 + v) & M64
    return h


def mix(h, x):
    return ((h ^ x) * 0x100000001B3 & M64) ^ (h >> 29)


blank = {32, 10, 9, 13}
top = {M64 - 63, M64 - 58, M64 - 1, M64}
b16 = lambda c: (lambda s: mix(s, 300) if c & 1 else s)((c >> 15) + (0 if c & 256 else 20))
want = {
    "blank": fold(c in blank for c in range(256)),
    "notBlank": fold(c not in blank for c in range(256)),
    "far8": fold(c in {190, 191, 200, 253} for c in range(256)),
    "bits8": fold((c & 1) + (0 if c & 8 else 20) + (300 if c & 128 else 0) + (0 if c & 0x60 else 4000) for c in range(256)),
    "top64": fold((-i & M64 in top) + (i in top) for i in range(400)),
    "mixed": fold(i in {0, 1, 5, 63, 1000} or i % 90 == 7 for i in range(1100)),
    "bits16": fold(b16(c) for c in range(65536)),
}


def run(job):
    level, cpu = job
    exe = WORK / f"run{level}{cpu}"
    sh(CC, "exe", rel(SRC), "-o", rel(exe), "--backend=nat", level, "--toolchain", ".", *([cpu] if cpu else []))
    return dict(line.split() for line in sh(exe).splitlines())


jobs = [(l, c) for l in ("-O0", "-O1", "-O2", "-O3") for c in (("", "--cpu=v3") if X64 else ("",))]
with ThreadPoolExecutor(4) as ex:
    got = dict(zip(jobs, ex.map(run, jobs)))
first = got[jobs[0]]
for name, w in want.items():
    check(first.get(name) == str(w), f"{name} of -O0 is what Python says", f"{first.get(name)}, not {w}")
for j in jobs[1:]:
    check(got[j] == first, f"{' '.join(j).strip()} agrees with -O0", {k: (v, first.get(k)) for k, v in got[j].items() if v != first.get(k)})

# ---- code ----
sh(CC, "exe", "lib/nat/src/main.clvr", "--backend=nat", "-O2", "-o", rel(WORK / "nat"), "--toolchain", ".")


def ir(target):
    natir = WORK / f"p.{target}.natir"
    sh(CC, "natir", rel(SRC), "-o", rel(natir), "--toolchain", ".", "--platform", target)
    text = sh(WORK / "nat", "compile-ir", rel(natir), "-o", rel(WORK / "p.out"), "--opt", "--verify", "--no-rt-cache",
              "--rt", "lib/nat/rt/natrt.clvr", "--target", target)
    return text


def body(text, f):
    m = re.search(rf"^fun @f\d+_\w*?{f}\(.*?^}}", text, re.M | re.S)
    return m.group() if m else ""


# conditions that are compares with a constant in another block (as in sink_compares.py)
def far(text):
    const = set(re.findall(r"^\s+(%\d+) = const ", text, re.M))
    where, n, block = {}, 0, None
    for line in text.splitlines():
        if m := re.match(r"\s+(b\d+):$", line):
            block = m[1]
        elif m := re.match(r"\s+(%\d+) = icmp i1 \w+ %\d+, (%\d+)$", line):
            where[m[1]] = block if m[2] in const else None
        elif m := re.match(r"\s+(?:cbr|trapif #\d+) (%\d+)", line):
            n += where.get(m[1]) not in (None, block)
    return n


x = ir("linux-x86_64")
check(body(x, "steps") != "" and far(body(x, "steps")) == 0, "x86-64: the compares of steps are at their branches", far(body(x, "steps")))
check(re.search(r"const i64 #4294977024\b", x), "x86-64: blank is a mask")
objdump = next((p for p in ("/opt/homebrew/opt/llvm/bin/llvm-objdump", "/usr/bin/llvm-objdump", "/usr/bin/objdump") if Path(p).exists()), None)
if objdump and (X64 or "llvm" in objdump):
    # (compiled in one go: NatIR as text does not say what is secret)
    sh(CC, "exe", rel(SRC), "-o", rel(WORK / "x64"), "--backend=nat", "-O2", "--toolchain", ".", "--platform", "linux-x86_64")
    code = sh(objdump, "-d", "--no-show-raw-insn", "-Mintel", WORK / "x64")
    kept = len(re.findall(r"\bcmp\s+\w+, ?0x1\n.*\bsete\s.*\n.*\bjne\s", code))
    check(kept == 1, "x86-64: hidden, with a secret, keeps its compare, and steps does not", kept)
if not X64 and platform.system() == "Darwin":
    if objdump:
        code = sh(objdump, "-d", "--no-show-raw-insn", WORK / "run-O2")
        # (a run of 16 instructions never makes the same constant twice in one register)
        lines = [m[1].split() for m in re.finditer(r"^[0-9a-f]+:\s+(.*)$", code, re.M)]
        twice = 0
        for i, a in enumerate(lines):
            if a[0].startswith("movi"):
                for b in lines[i + 1:i + 16]:
                    if b == a:
                        twice += 1
                        break
                    if len(b) < 2 or b[1] == a[1] or b[0][0] == "b" or b[0][:3] in ("cbz", "cbn", "tbz", "tbn", "ret"):
                        break
        check(twice == 0, "arm64: no vector constant is made again in its register", twice)
sys.exit(bad > 0)
