#!/usr/bin/env python3
"""Cached code and what it relies on of its callees: exe_keep_cache.py COMPILER [--work DIR], from the repository root.

At -O2 a function is compiled after those it calls, and keeps values in registers that they do not change. So when an
edit makes a callee change more registers, its cached callers are wrong although their own source is the same.
The same goes for what is known of a callee's buffers: that it returns one nobody else has, or keeps none it is given.
After every edit here the image must be that of a clean build, byte for byte, must print what the same program
prints at -O0, and the callers must have been compiled again (or not, where the edit changes nothing they rely on)."""
import argparse, concurrent.futures, os, pathlib, platform, re, shutil, subprocess, sys

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("compiler")
ap.add_argument("--work", default=f"lib/cleverc/out/keep-{os.getpid()}")
opts = ap.parse_args()
C, W = os.path.abspath(opts.compiler), pathlib.Path(opts.work)
RUNS = sys.platform == "darwin" and platform.machine() == "arm64"

# Loops keep a function out of its callers. SMALL needs few registers, LARGE nearly all.
SMALL = "  var h = x\n  for (i in 0u64 until x % 7 + 2) { h = (h *% 31) ^ (h >> 7) }\n  h\n"
OTHER = SMALL.replace("31", "37")
def large(n=14):
    v = [f"v{k}" for k in range(n)]
    return ("".join(f"  var {a} = x *% {2 * k + 3}\n" for k, a in enumerate(v)) + "  for (i in 0u64 until x % 7 + 2) {\n"
            + "".join(f"    {a} = ({a} *% {2 * k + 5}) ^ ({v[(k + 1) % n]} >> {k % 9 + 1})\n" for k, a in enumerate(v))
            + "  }\n  " + " ^ ".join(v) + "\n")
LARGE = large()
# values that live across two calls of f
def caller(name, f, k):
    vs = "abcdef"
    return (f"partial fun {name}(x: U64): U64 {{\n" + "".join(f"  var {v} = x *% {k + 2 * j + 1}\n" for j, v in enumerate(vs))
            + f"  for (i in 0u64 until x % 3 + 2) {{\n    val r = {f}(a +% i)\n    val s = {f}(r ^ b)\n"
            + "".join(f"    {v} = ({v} ^ {'r' if j % 2 else 's'}) *% {2 * j + 3}\n" for j, v in enumerate(vs)) + "  }\n  " + " +% ".join(vs) + "\n}\n")
DEPTH = 9
PAD = "".join(f"    h = (h ^ (h >> {k % 9 + 1})) +% (h << {k % 5 + 1})\n" for k in range(14))     # too large to inline, and no constants
LOW = SMALL.replace("31", "29")      # (functions with the same body would be one)
# `owner` writes to a buffer from `give` that it lent to `look`: without a test of its count, if both let it
KEEP, NONE = "  t.b = b.share()\n", ""
BUFS = """data Kept(val b: Buf<U64>)
@cold
partial fun give(n: U64, t: &mut Kept): Buf<U64> {{
  var b = Buf<U64>()
  b.push(n)
  for (i in 0u64 until n) {{ b.push(i *% 3) }}
{give}  b
}}
@cold
partial fun look(b: &Buf<U64>, t: &mut Kept): U64 {{
  var s = b.len
  for (i in 0u64 until b.len) {{ s = s *% 31 +% b[i] }}
{look}  s
}}
@cold
partial fun lend(b: &Buf<U64>, t: &mut Kept): U64 = look(b, t) *% 7
@cold
partial fun owner(n: U64): U64 {{
  var t = Kept(Buf<U64>())
  var b = give(n, t)
  b[0u64] = 77u64
  var s = lend(b, t)
  s = s +% b[0u64]
  b[0u64] = 78u64
  b.push(s)
  for (i in 0u64 until b.len) {{ s = s *% 31 +% b[i] }}
  for (i in 0u64 until t.b.len) {{ s = s *% 31 +% t.b[i] }}
  s
}}
"""
def source(leaf=SMALL, even="odd(n - 1, h *% 3)", low=LOW, give=NONE, look=NONE):
    s = f"partial fun leaf(x: U64): U64 {{\n{leaf}}}\npartial fun low(x: U64): U64 {{\n{low}}}\n" + caller("near", "leaf", 3)
    s += "".join(caller(f"up{k}", f"up{k - 1}" if k else "low", 5 + k) for k in range(DEPTH))
    # a chain that uses few registers itself: what `low` changes shows at its top
    s += "".join(f"partial fun thin{k}(x: U64): U64 {{\n  var h = x\n  for (i in 0u64 until x % 2 + 1) {{ h = {f'thin{k - 1}' if k else 'low'}(h) ^ {k + 3}\n{PAD} }}\n  h\n}}\n" for k in range(DEPTH))
    s += caller("above", f"thin{DEPTH - 1}", 6)
    # two functions that call each other, a callee of theirs and a caller
    s += (f"partial fun even(n: U64, h: U64): U64 {{\n  var g = h\n  for (i in 0u64 until n % 3 + 1) {{ g = g ^ leaf(g) }}\n  if (n == 0) g else {even}\n}}\n"
          "partial fun odd(n: U64, h: U64): U64 {\n  var g = h\n  for (i in 0u64 until n % 2 + 1) { g = g *% 5 }\n  if (n == 0) g else even(n - 1, g ^ 9)\n}\n")
    s += caller("around", "even2", 7) + "partial fun even2(x: U64): U64 = even(x % 5, x)\n"
    s += "".join(f"partial fun other{k}(x: U64): U64 {{\n{SMALL.replace('31', str(2 * k + 41))}}}\n" for k in range(40))
    s += BUFS.format(give=give, look=look)
    return s + ("partial fun main(io: Io) {\n  val n = io.args.len() +% 5\n" + "".join(
        f'  io.out.println("{f} ${{{f}(n)}} ${{{f}(n +% 6)}}".utf8)\n' for f in ["near", f"up{DEPTH - 1}", "above", "around", "owner", *(f"other{k}" for k in range(40))]) + "}\n")

# what, source, least and most functions compiled (None: any; BUF: at least 2, on every target). `leaf` is inlined in one place.
BUF = -2
STEPS = [
    ("cold", source(), None, None),
    ("a body, the same registers", source(OTHER), 1, 2),
    ("leaf changes more registers", source(LARGE), 3, None),
    ("and fewer again", source(SMALL), 3, None),
    ("the end of a deep chain changes more", source(low=LARGE), 7, None),
    ("both", source(LARGE, low=large(11)), 3, None),
    ("the circle is cut", source(LARGE, even="g ^ h", low=large(11)), 2, None),
    ("and closed", source(LARGE, low=large(11)), 2, None),
    ("a leaf of the circle", source(SMALL, low=large(11)), 3, None),
    ("a vector register", source("  val v = Vec<U64, 2>.splat(x) +% Vec<U64, 2>(1, 2)\n  var h = v.lane(1)\n  for (i in 0u64 until x % 7 + 2) { h = (h *% 31) ^ (h >> 7) }\n  h\n"), 1, None),
    ("the original", source(), 3, None),
    ("a returned buffer is kept too", source(give=KEEP), BUF, None),
    ("and no longer", source(), BUF, None),
    ("a lent buffer is kept, two calls down", source(look=KEEP), BUF, None),
    ("both are", source(give=KEEP, look=KEEP), BUF, None),
    ("and none", source(), BUF, None),
]

def exe(out, src, flags):
    r = subprocess.run([C, "exe", str(src), "-o", str(out), "--backend", "nat", "--toolchain", ".", "--jobs", "2", "--time", *flags], capture_output=True, text=True)
    if r.returncode: raise AssertionError(f"exit {r.returncode}: {(r.stderr + r.stdout)[:200]}")
    return r.stderr

def lane(target):
    d = W / (target or "host")
    d.mkdir(parents=True)
    lines, bad, src = [], 0, d / "p.clvr"
    flags = ["--rt-cache", str(d / "rt")] + (["--platform", target] if target else [])
    for why, text, least, most in STEPS:
        try:
            src.write_text(text)
            log = exe(d / "a", src, ["-O2", *flags, "--cache", str(d / "c")])
            exe(d / "b", src, ["-O2", *flags])
            m = re.search(r"\[incr\] funcs=(\d+) hits=(\d+) reused=(\d+) compiled=(\d+)", log)
            if not m: raise AssertionError("no [incr] line")
            n = int(m[4])
            if (d / "a").read_bytes() != (d / "b").read_bytes(): raise AssertionError(f"not the clean image ({n} compiled)")
            if target is None and RUNS:
                exe(d / "z", src, ["-O0", *flags])
                a, z = (subprocess.run([str(d / x)], capture_output=True, timeout=20) for x in "az")
                if (a.returncode, a.stdout) != (z.returncode, z.stdout) or a.returncode: raise AssertionError("prints something else than at -O0")
            # x86-64 has no keep sets: a change of registers concerns the function alone
            if target == "linux-x86_64" and least != BUF: least = None
            if least is not None and n < abs(least): raise AssertionError(f"{n} compiled, expected at least {least}")
            if most is not None and n > most: raise AssertionError(f"{n} compiled, expected at most {most}")
            lines.append(f"ok  {target or 'host'}: {why}: {n} of {m[1]} compiled")
        except AssertionError as e:
            bad += 1
            lines.append(f"BAD {target or 'host'}: {why}: {e}")
    return lines, bad

shutil.rmtree(W, ignore_errors=True)
with concurrent.futures.ThreadPoolExecutor(3) as pool:
    results = list(pool.map(lane, [None, "linux-arm64", "linux-x86_64"]))
bad = sum(b for _, b in results)
for ls, _ in results: print("\n".join(ls))
if not bad: shutil.rmtree(W)
sys.exit(bad != 0)
