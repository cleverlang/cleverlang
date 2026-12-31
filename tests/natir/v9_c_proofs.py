#!/usr/bin/env python3
"""Check scans for one byte, bounds of scaled indices, runs of checks, decided edges and unread zeros.

    python3 tests/natir/v9_c_proofs.py path/to/cleverc

v9_c_proofs.clvr runs at each level against the same functions in Python; every call that traps runs in a
process of its own and what it printed before counts. The IR then shows that lib/nat did transform them.
"""
import argparse
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
M = (1 << 64) - 1
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("compiler", type=Path)
ap.add_argument("--levels", default="-O0,-O1,-O2,-O3", type=lambda s: s.split(","))
ap.add_argument("--work", type=Path, default=ROOT / "lib/cleverc/out/v9-c-proofs")
o = ap.parse_args()
o.compiler, o.work = o.compiler.resolve(), o.work.resolve()
o.work.mkdir(parents=True, exist_ok=True)


def at(b, i):
    return b[i] if i < len(b) else 0


def runs(b, s0, s1):
    h, k = 0, s0
    while k < s1:
        if at(b, k) == 96:
            st = k
            while k < s1 and at(b, k) == 96:
                k += 1
            h = (h * 31 + st * 7 + k - st) & M
        else:
            k += 1
    return (h * 31 + k) & M


def fuel(b, k, most):
    it = 0
    while it < most and k < len(b):
        if b[k] == 0:
            return k * 1000 + it
        k += 1
        it += 1
    return k * 1000 + it + 500000


def find(b, k, c):
    while k < len(b) and b[k] != c:
        k += 1
    return k


def wipe(b, c):
    n = 0
    for k in range(len(b)):
        if b[k] == 96:
            b[k] = 97
            n += 1
            if k + c < len(b):
                b[k + c] = 96
    return n


def word(ws, i):
    return int.from_bytes(ws[i:i + 8], "little") if i + 8 <= len(ws) else 77


def table(ws, a, b):
    return 1 if len(ws) < 4096 else word(ws, (a & 255) * 8) ^ word(ws, 2048 + (b & 255) * 8)


def past(ws, a):
    return 1 if len(ws) < 4095 else word(ws, 2048 + (a & 255) * 8)


def narrow(ws, a):
    return 1 if len(ws) < 4096 else word(ws, (((a & 0x3FFFFFFF) << 3) + 16) & 0xFFFFFFFF)


def wrapped(ws, a):
    return 1 if len(ws) < 4096 else word(ws, ((a & 511) * 8 - 2048) & M)


def be(d, off):
    h = 0
    for t in range(16):
        h = (h * 1099511628211 + int.from_bytes(d[off + 4 * t:off + 4 * t + 4], "big")) & M
    return h


def run8(d, i):
    h = 0
    for x in d[i:i + 8]:
        h = (h * 257 + x) & M
    return h


def cand(a, c1, c2, ip):
    n = start = 0
    if 4 < c1 < ip and at(a, c1) == at(a, ip):
        n, start = 4 + (c1 & 3), c1
    elif 4 < c2 < ip and at(a, c2) == at(a, ip):
        n, start = c2 & 7, c2 + 1
    return ip + start * 3 if n < 4 else n * 1000 + start


def edges(a, h):
    ip = 9
    while ip < len(a):
        r = cand(a, h % (ip + 3), (h >> 9) % (ip + 5), ip)
        ip += 1 if r & 1 == 0 else 3 if r & 2 == 0 else 2
        h = ((h ^ r) * 0x100000001B3 + ip) & M
    return h


def zeros(way, x):
    if way == 0:
        return 0
    if way == 1:
        return x % 24 * x + x + 1
    if way == 2:
        return 9 * 3 ** (39 - x % 40) & M
    t = []
    for k in range(3):
        v = [0] * 20
        v[(k + x) % 20] = x + 1
        t.append(v[0] + v[19] * 5 + v[x % 20])
    return t[0] + t[1] * 7 + t[2] * 49


def lead(x, way):
    if x % 11 == 3:
        return x
    v = [x, x + 1, x ^ 5, x * 3, x >> 1, x << 1, x + 6, x ^ 7, 0, x if way else 0] + [0] * 6
    return v[x % 16] + v[(x >> 4) % 16] * 7


def mix(x):
    a = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9 & M
    b = (a ^ (a >> 27)) * 0x94D049BB133111EB & M
    return b ^ (b >> 31)


def filled(n, seed, one, every):
    b = bytearray(n)
    for i in range(n):
        r = mix((seed + i) & M)
        other = (one + 1) & 255 if r & 48 == 0 else one ^ 128 if r & 48 == 16 else (r >> 8) & 255 | 1
        b[i] = one if every and (r >> 20) % every == 0 else (one + 1) & 255 if other == one else other
    return b


def expected():
    for every in (0, 1, 2, 7, 40, 300):
        h = 0

        def add(x):
            nonlocal h
            h = (h * 31 + x) & M
        for n in range(60):
            b = filled(n, n * 977 + every, 96, every)
            for s0 in range(n + 2):
                add(runs(b, s0, n))
                add(runs(b, s0, s0 + 11))
                if s0 % 5 == 0:
                    add(runs(b, s0, s0 // 2))
            z = filled(n, n, 0, every)
            for m in range(30):
                add(fuel(z, m % (n + 1), m))
            f, g = filled(n, n + 1, 255, every), filled(n, n + 2, 128, every)
            for k in range(n + 1):
                add(find(f, k, 255) * 3 + find(g, k, 128))
            for c in range(1, 12):
                w = bytearray(b)
                add(wipe(w, c))
                for x in w:
                    add(x)
        big = filled(70000, every, 96, every * 100)
        add(runs(big, 0, len(big)))
        add(runs(big, 4090, 65541))
        yield f"scan {every} {h}"
    for n in (4094, 4095, 4096, 4097, 9000):
        ws, h = filled(n, n, 1, 3), 0
        for i in range(600):
            for x in table(ws, i, i * 7), past(ws, i), narrow(ws, i * 0x20000001 & 0xFFFFFFFF), wrapped(ws, i):
                h = (h * 31 + x) & M
        yield f"scaled {n} {h}"
    e = 1
    for n in (0, 9, 10, 64, 3000):
        e = edges(filled(n, n, 1, 2), (e + n) & M)
        yield f"edges {n} {e}"
    for way in range(4):
        h = 0
        for x in range(50):
            h = (h * 31 + zeros(way, x)) & M
        yield f"zeros {way} {h}"
    h = 0
    for x in range(512):
        h = (h * 31 + lead(x, x & 256)) & M
    yield f"lead {h}"


def sh(*cmd):
    p = subprocess.run([str(c) for c in cmd], cwd=ROOT, capture_output=True, text=True)
    if p.returncode:
        sys.exit(f"{cmd[1]}: {p.stdout[-400:]}{p.stderr[-400:]}")
    return p.stdout


d = filled(200, 5, 96, 9)
OUT = "trap: index out of bounds\n"
want = {(): ("\n".join(expected()) + "\n", 0), ("0",): (f"{be(d, 136)}\n", 0),
        ("5",): ("".join(f"{x}\n" for x in d[196:]) + OUT, 3)} | {(w,): (OUT, 3) for w in "12347"}
want[("6",)] = f"{run8(d, 0)}\n", 0
want[("8",)] = "trap: overflow\n", 3
want[("9",)] = f"{(2 * run8(d, 192) + d[194] + 3 * d[195] + 6 + sum(d[196:200])) & M}\n", 0
rel, src, bad = o.work.relative_to(ROOT), "tests/natir/v9_c_proofs.clvr", False
for level in o.levels:
    sh(o.compiler, "exe", src, "--backend=nat", level, "-o", rel / f"p{level}", "--toolchain", ".")
    for args, w in want.items():
        p = subprocess.run([o.work / f"p{level}", *args], capture_output=True, text=True)
        if (p.stdout, p.returncode) != w:
            bad = True
            print(f"fail {level} {args}: exit {p.returncode} {p.stderr.strip()}")
            for a, b in zip(p.stdout.splitlines(), w[0].splitlines()):
                if a != b:
                    print(f"  {a}, expected {b}")
    print(f"done {level}: {len(want)} runs")


def body(ir, f):
    return re.search(rf"^fun @f\d+_{f}\(.*?^}}", ir, re.M | re.S).group()


sh(o.compiler, "exe", "lib/nat/src/main.clvr", "--backend=nat", "-O2", "-o", rel / "nat", "--toolchain", ".")
for target in "darwin-arm64", "linux-x86_64":
    ir = {}
    for name, path, *level in ("p", src), ("sha", "lib/nat/bench/kernels/sha256.clvr", "-O3"):
        sh(o.compiler, "natir", path, *level, "-o", rel / f"{name}.natir", "--toolchain", ".")
        ir[name] = sh(o.work / "nat", "compile-ir", rel / f"{name}.natir", "-o", rel / f"{name}.o", "--target", target, "-O3",
                      "--opt", "--verify", "--no-rt-cache", "--rt", "lib/nat/rt/natrt.clvr")
    checks = {f"{f} scans words": len(re.findall(r"= ctz ", body(ir["p"], f))) == 1 for f in ("runs", "fuel", "top", "high", "wipe")}
    checks["table tests its length alone"] = body(ir["p"], "table").count(" cbr ") == 1
    checks["past, narrow and wrapped still test"] = all(body(ir["p"], f).count(" cbr ") == 2 for f in ("past", "narrow", "wrapped"))
    checks["sha256 tests its 64 reads at once"] = len(re.findall(r"^\s+trapif", body(ir["sha"], "compress"), re.M)) <= 2
    checks["edges skips a compare it has the answer to"] = len(re.findall(r" cbr ", body(ir["p"], "edges"))) <= 8
    checks["lead stores no zero twice"] = len(re.findall(r"^\s+store ", body(ir["p"], "lead"), re.M)) <= 17
    for what, ok in checks.items():
        print(f"{'pass' if ok else 'fail'} {target}: {what}")
        bad |= not ok
sys.exit(bad)
