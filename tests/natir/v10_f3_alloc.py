#!/usr/bin/env python3
"""Long blocks, loop guards and crowded loops (v10_f3_alloc.clvr), at each level and with each --cpu of this machine:

    python3 tests/natir/v10_f3_alloc.py path/to/cleverc

Every value is compared with Python. The code for x86-64 (also from another machine) must have the rounds
of the cipher without a three-operand lea for each sum, and no loop test that puts two flags together.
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
ap.add_argument("--work", type=Path, default=ROOT / "lib/cleverc/out/v10-f3-alloc")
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

# ---- the same in Python ----
M = 2**64 - 1
W = 2**32 - 1
mix = lambda h, x: ((h ^ x) * 0x100000001B3 & M) ^ (h >> 29)
rot = lambda x, n: ((x << n) | (x >> (64 - n))) & M if n else x
rot32 = lambda x, n: ((x << n) | (x >> (32 - n))) & W


def double():
    x = [(i * 0x9E3779B9 & W) ^ 0x61707865 for i in range(16)]
    for _ in range(50):
        y = x[:]
        for r in range(80):
            k = r % 4
            a, b, c, d = (k, 4 + k, 8 + k, 12 + k) if r % 8 < 4 else (k, 4 + (k + 1) % 4, 8 + (k + 2) % 4, 12 + (k + 3) % 4)
            for p, q in ((16, 12), (8, 7)):
                y[a] = y[a] + y[b] & W
                y[d] = rot32(y[d] ^ y[a], p)
                y[c] = y[c] + y[d] & W
                y[b] = rot32(y[b] ^ y[c], q)
        x = [p + q & W for p, q in zip(x, y)]
    h = 0
    for v in x:
        h = mix(h, v)
    return h


def long_way(*p):
    v = list(p[:8])

    def step(a, b, c, d, k):
        v[a] = (v[a] + rot(v[b], v[c] & 63) & M) ^ v[d]
        v[d] = v[d] * 0x9E3779B97F4A7C15 + (v[a] >> 7) & M
        v[b] ^= v[a] + k & M
        v[c] = rot(v[c] + v[b] & M, 29) - v[d] & M

    for r in range(8):
        step(0, 1, 2, 3, p[8] + r & M)
        step(4, 5, 6, 7, p[0] ^ r)
        step(0, 5, 2, 7, p[4] + r & M)
        step(4, 1, 6, 3, p[6] ^ r)
    h = 0
    for x in v:
        h ^= x
    return h


def many_long():
    h = 0
    for i in range(200):
        h = mix(h, long_way(i, h, 3, i * i, ~i & M, h >> 3, 77, i << 40, 5 + i))
    return h


def both(n, m):
    i, j, s = 0, m, 7
    while i < n and j > 3:
        s = mix(s, i + j)
        j -= 1 if s & 3 else 2
        i += 1
    return mix(mix(s, i), j)


def either(n, m):
    i, j, s = 0, m * 977, 9
    while not (i == n or j == 0):
        s = mix(s, j)
        i += 1
        j >>= s & 1
    return mix(mix(s, i), j)


def tight(n, m):
    i, j = 0, 1
    while i < n and j < m * 13:
        i += 1
        j += (j >> 1) + 1
    return i * 1000000 + j


def nested(n, m):
    s, i = 1, 0
    while i < n and s != 0:
        j = i
        while j < m and s & 31 != 5:
            s = mix(s, j)
            j += 1
        s = s + 3 & M if j == m else mix(s, 77)
        i += 1
    return s


def grid(f):
    h = 0
    for n in range(24):
        for m in range(24):
            h = mix(h, f(n, m))
    return h


def refill(src, at):
    return at * 0x9E3779B97F4A7C15 & M if at + 8 > len(src) else int.from_bytes(src[at:at + 8], "little")


def crowded(out, src, n, a, b, c, lim):
    for k, stop in enumerate((not src, n > 100000, a > 4095, b > 4095, c > 4095, lim > 1000000, n > lim or n > len(out), len(src) > 1000000)):
        if stop:
            return k + 1
    r1, r2, r3, at, bits, win, left, w, s, far = 1, 4, 8, 8, 64, refill(src, 0), n, 0, 0, 0
    while left > 0 and at < lim:
        x, y, z = win & 15, win >> 4 & 7, win >> 7 & 31
        win >>= 12
        bits -= 12
        a = a * 5 + x & 4095
        b = b * 3 + y + a & 4095
        c = c + z ^ b & 255
        if y == 0:
            r1, r2 = r2, r1
        elif y == 1:
            r1, r2, r3 = r3, r1, r2
        elif y > 5:
            r1, r2, r3 = z + 1, r1, r2
        if r1 > w:
            far = far + long_way(x, y, z, a, b, c, r1, r2, r3) & M
            out[w] = x ^ z
        else:
            out[w] = out[w - r1] ^ x
        w += 1
        s = mix(s, a ^ b << 12 ^ c << 24 ^ r1 << 48)
        if bits < 12:
            win, at, bits = refill(src, at), at + 7, 64
        left -= 1
    h = s
    for v in (a, b, c, r1, r2, r3):
        h = mix(h, v)
    if left == 1:
        h ^= crowded(out, src, 9, a, b, c, lim)
    return mix(mix(mix(h, at), left), far)


def all_crowded():
    src, q = bytearray(), 12345
    for i in range(3000):
        q = mix(q, i)
        src.append(q >> 11 & 255)
    h = 0
    for k in range(12):
        to = bytearray(3300)
        h = mix(h, crowded(to, src, 300 * k, k, 17 * k, 4095 - k, 2500 + 100 * k))
        for v in to:
            h = mix(h, v)
    return mix(h, crowded(bytearray(), b"", 1, 1, 1, 1, 1))


want = {"double": double(), "longWay": many_long(), "both": grid(both), "either": grid(either), "tight": grid(tight),
        "nested": grid(nested), "crowded": all_crowded()}


def run(job):
    level, cpu = job
    exe = WORK / f"run{level}{cpu}"
    sh(CC, "exe", rel(SRC), "-o", rel(exe), "--backend=nat", level, "--toolchain", ".", *([cpu] if cpu else []))
    return dict(line.split() for line in sh(exe).splitlines())


jobs = [(l, c) for l in ("-O0", "-O1", "-O2", "-O3") for c in (("", "--cpu=v3") if X64 else ("",))]
with ThreadPoolExecutor(4) as ex:
    for j, got in zip(jobs, ex.map(run, jobs)):
        wrong = {k: (got.get(k), v) for k, v in want.items() if got.get(k) != str(v)}
        check(not wrong, f"{' '.join(j).strip()} is what Python says", wrong)

# ---- code for x86-64 ----
objdump = next((p for p in ("/opt/homebrew/opt/llvm/bin/llvm-objdump", "/usr/bin/llvm-objdump", "/usr/bin/objdump") if Path(p).exists()), None)
if objdump and (X64 or "llvm" in objdump):
    sh(CC, "exe", rel(SRC), "-o", rel(WORK / "x64"), "--backend=nat", "-O3", "--toolchain", ".", "--platform", "linux-x86_64")
    code = [m[1] for m in re.finditer(r"^\s*[0-9a-f]+:\s+(.*)$", sh(objdump, "-d", "--no-show-raw-insn", "-Mintel", WORK / "x64"), re.M)]
    text = "\n".join(re.sub(r"\s+", " ", c) for c in code)
    turns = [m.start() for m in re.finditer(r"^rol \w+, (?:0x)?(?:10|16)$", text, re.M)]
    rounds = text[turns[0]:turns[-1]] if turns else ""
    sums = re.findall(r"^lea e?\w+, \[\w+ ?\+ ?\w+\]$", rounds, re.M)
    adds = re.findall(r"^add \w+, \w+$", rounds, re.M)
    check(len(turns) == 80 and len(adds) > 4 * len(sums), "x86-64: sums of the cipher are plain adds", (len(turns), len(adds), len(sums)))

# the loops with two tests: a branch for each, no AND or OR of conditions
sh(CC, "exe", "lib/nat/src/main.clvr", "--backend=nat", "-O2", "-o", rel(WORK / "nat"), "--toolchain", ".")
sh(CC, "natir", rel(SRC), "-o", rel(WORK / "p.natir"), "--toolchain", ".", "--platform", "linux-x86_64")
ir = sh(WORK / "nat", "compile-ir", rel(WORK / "p.natir"), "-o", rel(WORK / "p.out"), "--opt", "--verify", "--no-rt-cache",
        "--rt", "lib/nat/rt/natrt.clvr", "--target", "linux-x86_64")
for f in ("both", "either", "nested"):
    m = re.search(rf"^fun @f\d+_\w*?{f}\(.*?^}}", ir, re.M | re.S)
    joined = re.findall(r"= (?:and|or) i1 .*", m.group()) if m else ["not there"]
    check(not joined, f"x86-64: {f} has a branch for each of its two tests", joined)
sys.exit(bad > 0)
