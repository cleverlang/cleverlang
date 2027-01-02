#!/usr/bin/env python3
"""Inlining decisions in incremental builds: python3 tests/natir/v12_r3_inline_replay.py path/to/cleverc

M.inlinable decides from facts of the callee (size, cost of the hot path, loops, calls, number of callers) and from
one of the caller (how many call it). An incremental build takes them from records of earlier builds (Incr.replay)
for the functions that it does not compile again. Here one fact after the other is moved across the limits for
functions with loops (INLINE_LOOP_*, INLINE_BUSY): a body grows line by line, callers come and go, a call moves into
a loop, the callee gets a call of its own, others call the caller. After every edit the image has to be that of a
clean build, byte for byte; the incremental one is made by 18 jobs, the clean one by 1. On the host the program runs,
and has to print what a model of it in Python says.

A sweep proves something only if a decision changed on the way. Every version has the same number of calls in its
source, so the largest number in the code is that of a build where nothing was inlined: two versions or more must
have it, and one must have less. And the builds must be incremental: functions have to come from the records."""
import argparse, concurrent.futures as cf, os, platform, re, shutil, struct, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument("compiler", type=Path)
ap.add_argument("--work", default=f"lib/nat/out/v12-r3-replay-{os.getpid()}")
ap.add_argument("--keep", action="store_true")
ap.add_argument("--show", action="store_true", help="the number of calls in the code of every version")
o = ap.parse_args()
C = str(o.compiler.resolve())
HOST = sys.platform == "darwin" and platform.machine() == "arm64"
M64 = (1 << 64) - 1
# (-O3 inlines over the whole program before, and has no records)
TARGETS = [None, "linux-arm64", "linux-x86_64"]
SITES, CALLERS, HUBS = 24, 2, 7         # calls in useA, in useB, and of hub in main: what is not one of those is one of deep

BASE = dict(leaf=6, once=6, sites=2, callers=1, hubs=1, crowd=0, calls=False, looped=False)


def line(j): return 3 + 2 * j, j % 13 + 1           # h = (h *% a) ^ (h >> b)


def text(p):
    """p: lines of leaf / of once, sites of leaf in useA / of once in useB, calls of hub (which calls leaf twice), functions
    that call leaf once each, a call in leaf, the calls of leaf in useA in a loop. (deep, useA, hub and
    c<k> call themselves: they are never inlined.)"""
    body = lambda n: " ".join(f"h = (h *% {line(j)[0]}) ^ (h >> {line(j)[1]});" for j in range(n))
    call = "h = h +% deep(h % 3, h)" if p["calls"] else ""
    def site(k):
        f = f"leaf(h +% {k}, 3 + h % 4)" if k < p["sites"] else f"deep(2, h +% {k})"
        return f"  for (r in 0u64 until 2 + h % 3) {{ h = (h ^ {f}) +% r }}\n" if p["looped"] else f"  h = h ^ {f}\n"
    return f"""package lab
partial fun deep(n: U64, h: U64): U64 = if (n == 0) h else deep(n - 1, h *% 31 +% n) ^ 5
partial fun leaf(x: U64, n: U64): U64 {{
  var h = x
  for (i in 0u64 until n) {{ {body(p['leaf'])} h = h +% i; {call} }}
  h
}}
partial fun once(x: U64, n: U64): U64 {{
  var h = x
  for (i in 0u64 until n) {{ {body(p['once'])} if (h % 7 == i) {{ h = h ^ 99 }} }}
  h
}}
partial fun useA(x: U64, n: U64): U64 {{
  var h = x
{''.join(site(k) for k in range(SITES))}  if (n == 0) deep(3, h) else useA(h, n - 1) ^ 1
}}
partial fun useB(x: U64): U64 {{
  var h = x ^ 77
{''.join(f'  h = h +% ' + (f'once(h ^ {k}, 2 + h % 5)' if k < p['callers'] else f'deep(2, h ^ {k})') + chr(10) for k in range(CALLERS))}  deep(4, h)
}}
partial fun hub(x: U64, n: U64): U64 = if (n == 0) leaf(x ^ 3, 3 + x % 4) +% leaf(x +% 9, 2 + x % 3) else hub(x *% 5, n - 1) ^ 1
{''.join(f'partial fun c{k}(x: U64, n: U64): U64 = if (n == 0) leaf(x +% {k}, 2 + x % 2) else c{k}(x *% 7, n - 1) ^ {k + 1}{chr(10)}' for k in range(p['crowd']))}partial fun main(io: Io) {{
  var x = 5u64
  for (k in 0u64 until 9u64) {{ x = useA(x, 1) ^ useB(x +% k) }}
{''.join(f'  x = x ^ ' + (f'hub(x +% {k}, 1)' if k < p['hubs'] else f'deep(1, x +% {k})') + chr(10) for k in range(HUBS))}{''.join(f'  x = x +% c{k}(x, 1){chr(10)}' for k in range(p['crowd']))}  io.out.println("${{x}}".utf8)
}}
"""


def model(p):
    def deep(n, h): return h if n == 0 else deep(n - 1, (h * 31 + n) & M64) ^ 5
    def lines(h, n):
        for j in range(n):
            a, b = line(j)
            h = ((h * a) & M64) ^ (h >> b)
        return h
    def leaf(h, n):
        for i in range(n):
            h = (lines(h, p["leaf"]) + i) & M64
            if p["calls"]: h = (h + deep(h % 3, h)) & M64
        return h
    def once(h, n):
        for i in range(n):
            h = lines(h, p["once"])
            if h % 7 == i: h ^= 99
        return h
    def use_a(h, n):
        for k in range(SITES):
            f = lambda h: leaf((h + k) & M64, 3 + h % 4) if k < p["sites"] else deep(2, (h + k) & M64)
            if p["looped"]:
                for r in range(2 + h % 3): h = ((h ^ f(h)) + r) & M64
            else: h ^= f(h)
        return deep(3, h) if n == 0 else use_a(h, n - 1) ^ 1
    def use_b(x):
        h = x ^ 77
        for k in range(CALLERS): h = (h + (once(h ^ k, 2 + h % 5) if k < p["callers"] else deep(2, h ^ k))) & M64
        return deep(4, h)
    def hub(x, n): return (leaf(x ^ 3, 3 + x % 4) + leaf((x + 9) & M64, 2 + x % 3)) & M64 if n == 0 else hub((x * 5) & M64, n - 1) ^ 1
    def c(k, x, n): return leaf((x + k) & M64, 2 + x % 2) if n == 0 else c(k, (x * 7) & M64, n - 1) ^ (k + 1)
    x = 5
    for k in range(9): x = use_a(x, 1) ^ use_b((x + k) & M64)
    for k in range(HUBS): x ^= hub((x + k) & M64, 1) if k < p["hubs"] else deep(1, (x + k) & M64)
    for k in range(p["crowd"]): x = (x + c(k, x, 1)) & M64
    return x


def sweep(**fixed):
    (name, values), = [(k, v) for k, v in fixed.items() if isinstance(v, list)]
    return [dict(BASE, **{k: v for k, v in fixed.items() if k != name}, **{name: v}) for v in values]


UP = list(range(1, 27)) + [34, 20, 9, 3]
SOME = list(range(1, 15)) + [20, 9, 3]
# (with a crowd of 30 the copies of a leaf of more than 35 units are too much code: what is left is a call in a loop or in
# a busy function)
FAMILIES = {
    "body of a leaf with few callers": sweep(leaf=UP),
    "body of a leaf that many call, here in a loop": sweep(leaf=SOME, crowd=30, looped=True),
    "body of a leaf that many call, here in a busy function": sweep(leaf=SOME, crowd=30, hubs=6),
    "body of a loop with one caller": sweep(once=UP),
    "callers of a leaf": sweep(leaf=10, sites=[2, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 24, 12, 8, 18, 4]),
    "callers of a loop": sweep(once=13, callers=[1, 2, 1, 2]),
    "callers of a caller": sweep(leaf=6, crowd=30, hubs=[1, 2, 3, 4, 5, 6, 4, 3, 2, 3, 4, 1, 6]),
    "a call in the leaf": sweep(leaf=8, calls=[False, True, False, True]),
    "the call moves into a loop": sweep(leaf=6, crowd=30, looped=[False, True, False, True]),
}
# (there the number of calls in the source changes too)
LOOSE = {"a call in the leaf"}


def calls(b):
    """the `bl` in the text of an arm64 Mach-O image"""
    n, at = struct.unpack_from("<I", b, 16)[0], 32
    for _ in range(n):
        cmd, size = struct.unpack_from("<II", b, at)
        if cmd == 0x19:
            for s in range(struct.unpack_from("<I", b, at + 64)[0]):
                q = at + 72 + 80 * s
                if b[q:q + 16].rstrip(b"\0") == b"__text":
                    length, off = struct.unpack_from("<Q", b, q + 40)[0], struct.unpack_from("<I", b, q + 48)[0]
                    return sum(w >> 26 == 0x25 for w, in struct.iter_unpack("<I", b[off:off + length // 4 * 4]))
        at += size
    raise AssertionError("no __text")


def lane(name, target):
    d = ROOT / o.work / re.sub(r"\W", "", name + (target or "host"))
    (d / "p").mkdir(parents=True)
    (d / "p/clever.toml").write_text('[package]\nname = "lab"\n')
    rel = lambda p: str(p.relative_to(ROOT))
    def build(out, jobs, *more):
        r = subprocess.run([C, "exe", rel(d / "p/main.clvr"), "-o", rel(d / out), "--toolchain", ".", "--backend=nat", "-O2", "--time", "--jobs", str(jobs),
                            "--rt-cache", rel(ROOT / o.work / f"rt-{target}"), *(["--platform", target] if target else []), *more],
                           cwd=ROOT, capture_output=True, text=True, timeout=120)
        if r.returncode: raise AssertionError(f"build failed: {r.stdout[-300:]} {r.stderr[-300:]}")
        return (d / out).read_bytes(), r.stderr
    bad, seen, reused = [], {}, 0
    for k, p in enumerate(FAMILIES[name]):
        (d / "p/main.clvr").write_text(text(p))
        try:
            a, log = build("a", 18, "--cache", rel(d / "c"))
            b, _ = build("b", 1)
            if a != b: raise AssertionError(f"not the image of a clean build ({len(a)} and {len(b)} bytes)")
            m = re.search(r"\[incr\] funcs=\d+ hits=(\d+) reused=(\d+)", log)
            reused += k > 0 and m is not None and int(m[2]) > 0
            if not target and HOST:
                seen[tuple(p.items())] = calls(a)
                (d / "a").chmod(0o755)
                got = subprocess.run([str(d / "a")], capture_output=True, text=True, timeout=20).stdout.strip()
                if got != str(model(p)): raise AssertionError(f"printed {got}, not {model(p)}")
        except AssertionError as e:
            bad.append(f"{p}: {e}")
    n = len(FAMILIES[name])
    if reused < (n - 1) * 3 // 4: bad.append(f"only {reused} of {n - 1} edits were built from records")
    counts = list(seen.values())
    if counts and name not in LOOSE and (counts.count(max(counts)) < (2 if len(counts) > 2 else 1) or min(counts) == max(counts)):
        bad.append(f"no decision changed, the sweep misses the limits: {counts}")
    if o.show and counts: print(name, [(dict(q)[w], c) for w in [next(w for w in BASE if len({dict(q)[w] for q in seen}) > 1)] for q, c in seen.items()])
    return f"{target or 'host'}: {name}", n, bad, counts


def main():
    shutil.rmtree(ROOT / o.work, ignore_errors=True)
    (ROOT / o.work).mkdir(parents=True)
    # (the runtime first, once for each target)
    failed = 0
    with cf.ThreadPoolExecutor(3) as pool: first = list(pool.map(lambda t: lane("callers of a loop", t), TARGETS))
    with cf.ThreadPoolExecutor(8) as pool:
        jobs = [pool.submit(lane, n, t) for n in FAMILIES if n != "callers of a loop" for t in TARGETS]
        for title, n, bad, seen in first + [j.result() for j in jobs]:
            print("BAD" if bad else "ok ", title, f"({n} builds" + (f", {min(seen)}..{max(seen)} calls)" if seen else ")"), flush=True)
            for b in bad[:4]: print("     ", b)
            failed += bool(bad)
    if not o.keep: shutil.rmtree(ROOT / o.work, ignore_errors=True)
    print(f"FAIL {failed}" if failed else "PASS")
    sys.exit(bool(failed))


main()
