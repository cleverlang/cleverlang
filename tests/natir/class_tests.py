#!/usr/bin/env python3
"""Tests of one value and the bottoms of loops (opt_switch.clvr, emit_a64.clvr of lib/nat/src), at each level.

Classes: random functions of one integer made of `==`, `!=`, `<`, `>=`, `&&`, `||`, `!`, nested `if`s and
if-expressions, some under conditions on other values; every U8, and for the wider types the values
around each constant, against the same function in Python. Loops: random loops over the fields of
`&mut` parameters, with calls, conditional stores, early exits and traps, against -O0.

    CLEVER_STD=lib/std python3 tests/natir/class_tests.py path/to/cleverc [--seeds N] [--first SEED]
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import random
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument("compiler", type=Path)
ap.add_argument("--levels", default="-O0,-O1,-O2,-O3", type=lambda s: s.split(","))
ap.add_argument("--seeds", type=int, default=12)
ap.add_argument("--first", type=int, default=1)
ap.add_argument("--jobs", type=int, default=4)
ap.add_argument("--work", type=Path, default=ROOT / "lib/cleverc/out/class-tests")
o = ap.parse_args()
CC, WORK = o.compiler.resolve(), o.work.resolve()
WORK.mkdir(parents=True, exist_ok=True)
env = dict(os.environ, CLEVER_STD=os.environ.get("CLEVER_STD", str(ROOT / "lib/std")))
M64 = 2**64 - 1


class Class:
    """A function of c (type U<bits>) and the Bool p: its source, and what it returns in Python."""

    def __init__(self, r, bits):
        self.r, self.bits, self.used = r, bits, {0}
        self.base = r.choice([0, 9, 32, 60, 97, 190, r.randrange(2**bits)])

    def key(self):
        r = self.r
        k = self.base + r.randrange(r.choice([6, 64, 64, 130])) if r.random() < .9 else r.randrange(2**self.bits)
        k %= 2**self.bits
        self.used.add(k)
        return k

    def cond(self, d):
        r = self.r
        x = r.random()
        if d == 0 or x < .15:
            k = self.key()
            op = r.choice(["==", "==", "==", "!=", "<", ">="])
            return f"c {op} {k}u{self.bits}", f"(c {op} {k})"
        if x < .2:
            return "p", "p"
        if x < .3:
            a, b = self.cond(d - 1)
            return f"!({a})", f"(not {b})"
        op = r.choice(["||", "||", "||", "&&"])
        cs = [self.cond(d - 1) for _ in range(r.randrange(2, 5))]
        return "(" + f" {op} ".join(a for a, _ in cs) + ")", "(" + {"||": " or ", "&&": " and "}[op].join(b for _, b in cs) + ")"

    def value(self, d):
        r = self.r
        if d == 0 or r.random() < .3:
            k = r.randrange(6)
            return r.choice([(f"{k}u64", f"{k}"), ("v", "v"), (f"(v +% {k}u64)", f"((v + {k}) & M64)")])
        a, b = self.cond(r.randrange(3))
        (x, x2), (y, y2) = self.value(d - 1), self.value(d - 1)
        return f"(if ({a}) {x} else {y})", f"({x2} if {b} else {y2})"

    def body(self, d, pad, py):
        """statements that change v"""
        r, out, res = self.r, [], []
        for _ in range(r.randrange(1, 4)):
            a, b = self.cond(r.randrange(3))
            if d > 0 and r.random() < .6:
                (s, s2), (t, t2) = self.body(d - 1, pad + "  ", py + "    "), self.body(d - 1, pad + "  ", py + "    ")
                out.append(f"{pad}if ({a}) {{\n{s}{pad}}} else {{\n{t}{pad}}}\n")
                res.append(f"{py}if {b}:\n{s2}{py}else:\n{t2}")
            elif r.random() < .3:
                x, x2 = self.value(1)
                out.append(f"{pad}if ({a}) {{ return {x} }}\n")
                res.append(f"{py}if {b}: return {x2}\n")
            else:
                x, x2 = self.value(2)
                k = r.randrange(3, 99)
                out.append(f"{pad}v = v *% {k}u64 +% {x}\n")
                res.append(f"{py}v = (v * {k} + {x2}) & M64\n")
        return "".join(out), "".join(res)


def classes(seed):
    r = random.Random(seed)
    fs, main, want = [], [], []
    for n in range(24):
        bits = r.choice([8, 8, 8, 16, 32, 64])
        c = Class(r, bits)
        s, s2 = c.body(2, "  ", "    ")
        fs.append(f"partial fun f{n}(c: U{bits}, p: Bool, v0: U64): U64 {{\n  var v = v0\n{s}  v\n}}\n")
        env2 = {"M64": M64}
        exec(f"def f(c, p, v):\n{s2}    return v\n", env2)
        f = env2["f"]
        vs = range(256) if bits == 8 else sorted({(k + d) % 2**bits for k in c.used for d in (-65, -64, -63, -1, 0, 1, 63, 64, 65)})
        cut = "" if bits == 64 else f".truncU{bits}()"
        if bits == 8:
            calls = "  for (i in 0u64 until 256u64) {\n    val c = i.truncU8()\n"
        else:
            calls = "  var vs = Buf<U64>()\n" + "".join(f"  vs.push({v}u64)\n" for v in vs) + f"  for (i in 0u64 until vs.len) {{\n    val c = vs[i]{cut}\n"
        calls += f"    h = h *% 1099511628211u64 +% f{n}(c, (i & k) == 0u64, i)\n  }}\n"
        main.append(f"partial fun t{n}(k: U64): U64 {{\n  var h = 0u64\n{calls}  h\n}}\n")
        for k in (0, 1):
            h = 0
            for i, v in enumerate(vs):
                h = (h * 1099511628211 + f(v, (i & k) == 0, i)) & M64
            want.append(h)
    src = "import std.io.*\n" + "".join(fs) + "".join(main) + "partial fun main(io: Io): U8 {\n"
    src += "".join(f"  for (k in 0u64 until 2u64) {{ io.out.printU64(t{n}(k)) }}\n" for n in range(24)) + "  0u8\n}\n"
    return src, "".join(f"{h}\n" for h in want)


def loops(seed):
    """loops over fields; the result of -O0 is what the others must give (a trap included)"""
    r = random.Random(seed)
    F = ["a", "b", "c", "d"]
    fs, main = [], []

    def place():
        x = r.random()
        return f"{r.choice('st')}.{r.choice(F)}" if x < .75 else f"b[{r.choice(['i % b.len', '3u64', 's.a % b.len'])}]" if x < .85 else "g"

    def expr(d=2):
        if d == 0 or r.random() < .25:
            return r.choice([place(), place(), "i", "j", f"{r.randrange(1, 40)}u64"])
        return f"({expr(d - 1)} {r.choice(['+%', '-%', '*%', '^', '&', '|'])} {expr(d - 1)})"

    def stmts(d, pad, loop):
        out = ""
        for _ in range(r.randrange(1, 5)):
            x = r.random()
            if x < .5:
                out += f"{pad}{place()} = {expr()}\n"
            elif x < .7 and d:
                out += f"{pad}if ({expr(1)} % {r.randrange(2, 9)}u64 == {r.randrange(3)}u64) {{\n{stmts(d - 1, pad + '  ', loop)}{pad}}}\n"
            elif x < .78 and d:
                out += f"{pad}for (j in 0u64 until {r.randrange(1, 9)}u64) {{\n{stmts(d - 1, pad + '  ', True)}{pad}}}\n"
            elif x < .84 and loop:
                out += f"{pad}if ({expr(1)} % 61u64 == {r.randrange(9)}u64) {{ {r.choice(['break', 'return g', 'return s.b'])} }}\n"
            elif x < .88:
                out += f"{pad}g = g +% note({r.choice('st')}, g)\n"
            elif x < .9:
                out += f"{pad}s.d = s.d + {r.choice(['1u64', 't.c'])}\n"     # (may overflow)
            else:
                out += f"{pad}g = g ^ {expr()}\n"
        return out

    for n in range(8):
        fs.append(f"partial fun f{n}(s: &mut P, t: &mut P, b: &mut Buf<U64>, n: U64): U64 {{\n  var g = n\n  val j = n\n"
                  f"  for (i in 0u64 until n) {{\n{stmts(2, '    ', True)}  }}\n  g\n}}\n")
        main.append("".join(f"  io.out.printU64(f{n}(s, t, b, {k}u64))\n  io.out.printU64(hash(s))\n  io.out.printU64(hash(t))\n" for k in (0, 1, 50)))
    return f"""import std.io.*
data P(val a: U64, val b: U64, val c: U64, val d: U64)
partial fun note(p: &mut P, x: U64): U64 {{ if (x % 5u64 == 1u64) {{ p.a = p.a +% x }}; p.b ^ x }}
partial fun hash(p: &P): U64 = p.a ^ (p.b *% 3u64) ^ (p.c *% 5u64) ^ (p.d *% 7u64)
{''.join(fs)}partial fun main(io: Io): U8 {{
  var s = P(1u64, 2u64, 3u64, 4u64)
  var t = P(5u64, 6u64, 7u64, 8u64)
  var b = Buf<U64>.zeros(17)
  val kept = b.share()
{''.join(main)}  var h = 0u64
  for (i in 0u64 until 17u64) {{ h = h *% 31u64 +% b[i] +% kept[i] *% 7u64 }}
  io.out.printU64(h)
  0u8
}}
""", None


def one(job):
    kind, seed, level = job
    p = WORK / f"{kind.__name__}{seed}.clvr"
    exe = p.with_suffix(f".{level[1:]}")
    c = subprocess.run([CC, "exe", os.path.relpath(p, ROOT), "-o", os.path.relpath(exe, ROOT), "--backend=nat", level, "--toolchain", "."],
                       capture_output=True, text=True, env=env, cwd=ROOT)
    if c.returncode:
        return None, "does not compile: " + (c.stdout + c.stderr)[-600:]
    try:
        x = subprocess.run([exe], capture_output=True, text=True, timeout=60)
    except subprocess.TimeoutExpired:
        return None, "runs for more than a minute"
    return (x.returncode, x.stdout), ""


seeds = range(o.first, o.first + o.seeds)
jobs, wants = [], {}
for kind in (classes, loops):
    for s in seeds:
        src, want = kind(s)
        (WORK / f"{kind.__name__}{s}.clvr").write_text(src)
        wants[kind, s] = None if want is None else (0, want)
        jobs += [(kind, s, l) for l in o.levels]
with ThreadPoolExecutor(o.jobs) as ex:
    got = dict(zip(jobs, ex.map(one, jobs)))
bad = traps = 0
for kind, s, l in jobs:
    g, why = got[kind, s, l]
    want = wants[kind, s] or got[kind, s, o.levels[0]][0]
    traps += g is not None and g[0] == 3
    if why or g != want:
        bad += 1
        print(f"FAIL {kind.__name__}{s} {l}: {why or f'{g[0]} {g[1][:80]!r}, not {want[0]} {want[1][:80]!r}'}")
print(f"{'FAIL' if bad else 'pass'} class_tests: {len(jobs) - bad} of {len(jobs)} programs agree ({traps} end in a trap)")
sys.exit(bad > 0)
