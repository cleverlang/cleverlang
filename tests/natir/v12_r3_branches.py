#!/usr/bin/env python3
"""What branches say about later tests (opt_sccp.clvr, opt_switch.clvr of lib/nat/src), against a model in Python:

    python3 tests/natir/v12_r3_branches.py path/to/cleverc [--seeds N] [--first SEED] [--docker]

Random programs of four kinds, at each level:
  paths     flags and result codes set on some ways and tested again on others, and tests of two values in all
            orders, signed and unsigned, next to constants, in `if`, `&&`, `||` and `when` with sparse keys
  machines  loops over bytes with a state that is set to a constant and tested in the next turn
  reads     words and bytes of a buffer behind tests like `at + 8 <= len`, right ones and wrong ones, with sums that
            wrap and sums that trap
  bufs      local buffers that grow, shrink, are shared and written
Every function gets the values around its constants and the ends of its types. The ones that trap run in a process of their
own, and have to end with status 3. Then the code of a few small functions: the tests that are decided before are gone, and
those of a function with secrets are not. --docker: also the images for Linux, on arm64 and x86-64."""
import argparse, collections, os, random, re, shutil, struct, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument("compiler", type=Path)
ap.add_argument("--seeds", type=int, default=6)
ap.add_argument("--first", type=int, default=1)
ap.add_argument("--kinds", default="paths,machines,reads,bufs", type=lambda s: s.split(","))
ap.add_argument("--levels", default="-O0,-O1,-O2,-O3", type=lambda s: s.split(","))
ap.add_argument("--docker", action="store_true")
ap.add_argument("--work", type=Path, default=ROOT / f"lib/nat/out/v12-r3-branches-{os.getpid()}")
ap.add_argument("--keep", action="store_true")
o = ap.parse_args()
CC, WORK = o.compiler.resolve(), o.work.resolve()
M64 = 2**64 - 1
FUNCS, CASES, TRAPS = 8, 120, 10      # functions of a program, cases of each, and how many of the cases that trap are run


class Trap(Exception): pass


def signed(x, bits): return x - (1 << bits) if x >> (bits - 1) else x
def checked(x):
    if not 0 <= x <= M64: raise Trap("trap: overflow")
    return x
def load(d, at, n):
    if at + n > len(d): raise Trap("trap: index out of bounds")
    return int.from_bytes(bytes(d[at:at + n]), "little")


MODEL = dict(M64=M64, S=signed, C=checked, ld=load, Trap=Trap)
OPS = ["<", "<=", ">", ">=", "==", "!="]


class Fn:
    """A random function: lines of its source, and lines of the same in Python."""

    def __init__(self, r, n):
        self.r, self.n = r, n
        self.src, self.py = [], []
        self.bits = r.choice([8, 16, 32, 32, 64, 64])
        self.sbits = r.choice([8, 32, 64])              # of the state
        top = 1 << self.bits
        self.near = [0, top - 1, top // 2, top // 2 - 1, r.randrange(top), r.randrange(min(top, 300)), r.randrange(min(top, 40))]
        self.used = collections.Counter()

    def put(self, d, a, b): self.src.append("  " * (d + 1) + a); self.py.append("    " * (d + 1) + b)
    def key(self, bits=None):
        bits = bits or self.bits
        k = (self.r.choice(self.near) + self.r.choice([0, 0, 1, 2, 5, -1, -3])) % (1 << bits)
        self.used[k % (1 << self.bits)] += 1
        return k
    def word(self, d=1):
        """a U64"""
        r, t = self.r, "" if self.bits == 64 else ".toU64()"
        x = r.random()
        if d == 0 or x < .5:
            return r.choice([("v", "v"), ("c", "c"), (f"a{t}", "a"), (f"b{t}", "b"), (f"{(k := r.randrange(99))}u64", f"{k}"), (f"st{'' if self.sbits == 64 else '.toU64()'}", "st")])
        (p, p2), (q, q2) = self.word(d - 1), self.word(d - 1)
        op = r.choice(["+%", "-%", "^", "*%"])
        return f"({p} {op} {q})", f"(({p2} {op[0]} {q2}) & M64)"

    def test(self, d=2):
        """a condition"""
        r, n, m = self.r, self.bits, (1 << self.bits) - 1
        x = r.random()
        if d and x < .3:
            op = r.choice(["&&", "||"])
            cs = [self.test(d - 1) for _ in range(r.randrange(2, 4))]
            return "(" + f" {op} ".join(a for a, _ in cs) + ")", "(" + {"&&": " and ", "||": " or "}[op].join(b for _, b in cs) + ")"
        if d and x < .36:
            a, b = self.test(d - 1)
            return f"!({a})", f"(not {b})"
        op = r.choice(OPS)
        if x < .5: return r.choice([("p", "p"), ("q", "q"), ("!p", "(not p)")])
        if x < .68:
            k = r.choice(self.codes)
            op = r.choice(["==", "==", "!=", "<", ">"])
            return f"st {op} {k}u{self.sbits}", f"(st {op} {k})"
        a, b = r.sample(["a", "b"], 2)
        if x < .8:                                       # two values
            if r.random() < .4: return f"{a}.truncI{n}() {op} {b}.truncI{n}()", f"(S({a}, {n}) {op} S({b}, {n}))"
            return f"{a} {op} {b}", f"({a} {op} {b})"
        k = self.key()
        if x < .87:                                      # a sum
            j = r.randrange(1, 9)
            s = r.choice(["+%", "-%"])
            return f"({a} {s} {j}u{n}) {op} {k}u{n}", f"((({a} {s[0]} {j}) & {m}) {op} {k})"
        if x < .9: return f"({a} -% {b}) {op} {k}u{n}", f"((({a} - {b}) & {m}) {op} {k})"
        if r.random() < .35: return f"{a}.truncI{n}() {op} {k}u{n}.truncI{n}()", f"(S({a}, {n}) {op} S({k}, {n}))"
        return f"{a} {op} {k}u{n}", f"({a} {op} {k})"

    def head(self, sig, pysig): self.src.append(f"partial fun f{self.n}({sig}): U64 {{"); self.py.append(f"def f{self.n}({pysig}):")
    def foot(self, a="v", b="v"): self.src += [f"  {a}", "}"]; self.py.append(f"    return {b}")

    def steps(self, d, count, loop=False):
        r = self.r
        for _ in range(count):
            x = r.random()
            if x < .2:
                (w, w2), k = self.word(), r.randrange(3, 99)
                self.put(d, f"v = v *% {k}u64 +% {w}", f"v = (v * {k} + {w2}) & M64")
            elif x < .36: self.put(d, f"st = {(k := r.choice(self.codes))}u{self.sbits}", f"st = {k}")
            elif x < .44:
                t, t2 = r.choice([("true", "True"), ("false", "False"), self.test(1)])
                z = r.choice("pq")
                self.put(d, f"{z} = {t}", f"{z} = {t2}")
            elif x < .52:
                h, z, cut = r.randrange(HELPERS), r.choice("pq"), {8: ".truncU8()", 32: ".truncU32()", 64: ""}[self.sbits]
                self.put(d, f"st = code{h}(v ^ c, {z}){cut}", f"st = code{h}(v ^ c, {z})")
            elif x < .6 and d < 4:
                ks = r.sample(self.codes, min(len(self.codes), r.randrange(2, 9)))
                self.put(d, "when (st) {", "if False: pass")
                for k in ks:
                    self.put(d, f"  {k}u{self.sbits} -> {{", f"elif st == {k}:")
                    self.steps(d + 1, r.randrange(1, 3), loop)
                    self.put(d, "  }", "")
                self.put(d, "  else -> { v = v +% 1u64 }", "else: v = (v + 1) & M64")
                self.put(d, "}", "")
            elif x < .9 and d < 4:
                t, t2 = self.test()
                self.put(d, f"if ({t}) {{", f"if {t2}:")
                self.steps(d + 1, r.randrange(1, 4), loop)
                if r.random() < .6:
                    self.put(d, "} else {", "else:")
                    self.steps(d + 1, r.randrange(1, 4), loop)
                self.put(d, "}", "")
            elif r.random() < .5:
                t, t2 = self.test()
                w, w2 = self.word(0)
                if loop and r.random() < .5: self.put(d, f"if ({t}) {{ break }}", f"if {t2}: break")
                else: self.put(d, f"if ({t}) {{ return {w} }}", f"if {t2}: return {w2}")
            else:
                w, w2 = self.word(0)
                self.put(d, f"v = v ^ {w}", f"v = v ^ {w2}")


HELPERS = 4


def helpers(r, codes):
    """functions that return one of a few codes"""
    src, py = [], []
    for h in range(HELPERS):
        ks = [r.choice(codes) for _ in range(4)]
        a, b, m = r.randrange(200), r.randrange(2, 9), r.randrange(2, 7)
        src.append(f"partial fun code{h}(x: U64, p: Bool): U64 {{\n  if (x % {m}u64 == 0u64) {{ return {ks[0]}u64 }}\n  if (p && (x & 255u64) > {a}u64) {{ return {ks[1]}u64 }}\n"
                   f"  for (i in 0u64 until {b}u64) {{ if (((x >> i) & 7u64) == 5u64) {{ return {ks[2]}u64 }} }}\n  {ks[3]}u64\n}}\n")
        py.append(f"def code{h}(x, p):\n    if x % {m} == 0: return {ks[0]}\n    if p and (x & 255) > {a}: return {ks[1]}\n"
                  f"    for i in range({b}):\n        if (x >> i) & 7 == 5: return {ks[2]}\n    return {ks[3]}\n")
    return "".join(src), "".join(py)


def paths(r, n, codes):
    f = Fn(r, n)
    f.codes = codes
    t = f"U{f.bits}"
    f.head(f"a: {t}, b: {t}, c: U64, d: &Bytes", "a, b, c, d")
    f.put(0, "var v = c", "v = c")
    f.put(0, f"var st = {codes[0]}u{f.sbits}", f"st = {codes[0]}")
    f.put(0, "var p = c % 3u64 == 0u64", "p = c % 3 == 0")
    f.put(0, "var q = false", "q = False")
    f.steps(0, r.randrange(5, 10))
    f.foot("v ^ st" if f.sbits == 64 else "v ^ st.toU64()", "v ^ st")
    return f


def machines(r, n, codes):
    f = Fn(r, n)
    f.codes, f.bits = codes, 8
    f.near = [r.randrange(8) for _ in range(4)] + [255, 128]
    f.head("a0: U8, b: U8, c: U64, d: &Bytes", "a0, b, c, d")
    for a, b in (("var v = c", "v = c"), (f"var st = {codes[0]}u{f.sbits}", f"st = {codes[0]}"), ("var p = false", "p = False"), ("var q = c % 2u64 == 0u64", "q = c % 2 == 0"),
                 ("var i = a0.toU64() % 7u64", "i = a0 % 7"), ("while (i < d.len) {", "while i < len(d):")): f.put(0, a, b)
    f.put(1, "val a = d[i]", "a = d[i]")
    f.put(1, "i = i + 1u64", "i = i + 1")
    f.steps(1, r.randrange(3, 7), True)
    f.put(0, "}", "")
    f.foot("v ^ st" if f.sbits == 64 else "v ^ st.toU64()", "v ^ st")
    return f


def reads(r, n, codes):
    f = Fn(r, n)
    f.bits = r.choice([32, 32, 64])
    L = 53                                                  # (the length of d)
    f.near = [0, L, L - 4, L - 8, 2**f.bits - 4, 2**f.bits - 8, 2**f.bits - L]
    t = f"U{f.bits}"
    f.head(f"a: {t}, b: {t}, c: U64, d: &Bytes", "a, b, c, d")
    f.put(0, "var v = c", "v = c")
    for j in range(r.randrange(1, 4)):
        x, o = r.choice("ab"), f"o{j}"
        k = r.choice([0, 0, 4, 8, 12, 3])
        m = (1 << f.bits) - 1
        up = "" if f.bits == 64 else ".toU64()"
        # the place
        s = r.random()
        if s < .5 or not k: f.put(0, f"val {o} = {x}{up}", f"{o} = {x}")
        elif s < .75: f.put(0, f"val {o} = ({x} +% {k}{t.lower()}){up}", f"{o} = ({x} + {k}) & {m}")
        elif s < .9: f.put(0, f"val {o} = {x}{up} +% {k}u64", f"{o} = ({x} + {k}) & M64")
        else: f.put(0, f"val {o} = {x}{up} + {k}u64", f"{o} = C({x} + {k})")
        for _ in range(r.randrange(1, 3)):
            w = r.choice([4, 8, 8, 1])                      # bytes that the test allows for, mostly those that are read
            near = w if r.random() < .8 else r.choice([w - 1, w + 1, 1, 4])
            e = r.choice([0, 0, 0, 4, 8, 1])
            form = r.randrange(9)
            g = [(f"{o} +% {near + e}u64 <= d.len", f"(({o} + {near + e}) & M64) <= len(d)"), (f"{o} + {near + e}u64 <= d.len", f"C({o} + {near + e}) <= len(d)"),
                 (f"{o} < d.len && d.len - {o} >= {near + e}u64", f"{o} < len(d) and len(d) - {o} >= {near + e}"),
                 (f"{o} <= d.len && d.len -% {o} > {near + e - 1 if near + e else 0}u64", f"{o} <= len(d) and len(d) - {o} > {near + e - 1 if near + e else 0}"),
                 (f"d.len >= {near + e}u64 && {o} <= d.len - {near + e}u64", f"len(d) >= {near + e} and {o} <= len(d) - {near + e}"),
                 (f"!({o} >= d.len || d.len - {o} < {near + e}u64)", f"not ({o} >= len(d) or len(d) - {o} < {near + e})"),
                 (f"d.len -% {o} >= {near + e}u64", f"((len(d) - {o}) & M64) >= {near + e}"),
                 (f"({x} +% {near + e}{t.lower()}){up} <= d.len", f"(({x} + {near + e}) & {m}) <= len(d)"),
                 (f"{o} +% {near + e}u64 > {o} && {o} +% {near + e}u64 <= d.len", f"(({o} + {near + e}) & M64) > {o} and (({o} + {near + e}) & M64) <= len(d)")][form]
            at, at2 = (f"{o} +% {e}u64", f"(({o} + {e}) & M64)") if e else (o, o)
            get = {1: f"d[{at}].toU64()", 4: f"d.loadLe32({at}).toU64()", 8: f"d.loadLe64({at})"}[w]
            f.put(0, f"if ({g[0]}) {{", f"if {g[1]}:")
            f.put(1, f"v = v *% 31u64 +% {get}", f"v = (v * 31 + ld(d, {at2}, {w})) & M64")
            if r.random() < .5:                             # the same again, or a part of it
                w2 = r.choice([z for z in (1, 4, 8) if z <= w])
                get = {1: f"d[{at}].toU64()", 4: f"d.loadLe32({at}).toU64()", 8: f"d.loadLe64({at})"}[w2]
                f.put(1, f"if ({o} < d.len) {{ v = v ^ {get} }}", f"if {o} < len(d): v = v ^ ld(d, {at2}, {w2})")
            if r.random() < .4: f.put(0, f"}} else if ({o} > d.len) {{ v = v +% 7u64 }} else {{ v = v +% 9u64 }}", f"elif {o} > len(d): v = (v + 7) & M64"); f.put(0, "", "else: v = (v + 9) & M64")
            else: f.put(0, "}", "")
    f.foot()
    return f


def bufs(r, n, codes):
    f = Fn(r, n)
    f.bits = 64
    f.near = [0, 1, 2, 3, 5, 9]
    T, m, cut, up = ("U64", M64, "", "") if r.random() < .6 else ("U8", 255, ".truncU8()", ".toU64()")
    gives = r.random() < .6                                 # returns x: nothing is freed in the function then, if x is the only one
    names = "xyz"[:r.choice([1, 1, 2]) if gives else r.randrange(1, 4)]
    # (the caller has `keep`, and looks at it once more when the function is done)
    f.head("a: U64, b: U64, c: U64, d: &Bytes", "a, b, c, d")
    f.put(0, f"val keep = made{T}(a % 5u64 + 1u64, c)", f"keep = made_(a % 5 + 1, c, {m})")
    f.put(0, f"val h = sum{T}(keep)", "h = sum_(keep)")
    if gives:
        f.put(0, "var w = 0u64", "")
        for k in "bc":
            f.put(0, f"val got{k} = g{n}(keep, a, b, {k}, w)", f"got{k}, w{k} = g{n}(keep[:], a, b, {k})")
            f.put(0, f"val v{k} = w *% 3u64 +% sum{T}(got{k}) +% got{k}.len", f"v{k} = (w{k} * 3 + sum_(got{k}) + len(got{k})) & M64")
        f.foot(f"(vb ^ vc) +% (sum{T}(keep) ^ h)", "vb ^ vc")
    else:
        f.put(0, f"val v = g{n}(keep, a, b, c)", f"v = g{n}(keep[:], a, b, c)")
        f.foot(f"v +% (sum{T}(keep) ^ h)")
    f.src.append(f"partial fun g{n}(keep: &Buf<{T}>, a: U64, b: U64, c: U64" + (f", w: &mut U64): Buf<{T}> {{" if gives else "): U64 {"))
    f.py.append(f"def g{n}(keep, a, b, c):")
    if gives: f.put(0, f"if (c == 77u64) {{ return g{n}(keep, b, a, 76u64, w) }}", f"if c == 77: return g{n}(keep, b, a, 76)")    # (so it stays a function)
    f.put(0, "var v = c", "v = c")
    for z in names:
        t, k = r.choice([("a % 2u64 == 0u64", "a % 2 == 0"), ("b > a", "b > a")])
        x, x2 = r.choice([("keep.share()", "keep[:]"), (f"made{T}(b % 5u64, c)", f"made_(b % 5, c, {m})")])
        if r.random() < .5: f.put(0, f"var {z} = Buf<{T}>()", f"{z} = []")
        else: f.put(0, f"var {z} = if ({t}) {{ {x} }} else {{ Buf<{T}>() }}", f"{z} = {x2} if {k} else []")
    def ops(d, count):
        for _ in range(count):
            z, y, s = r.choice(names), r.choice(names), r.random()
            e, e2 = r.choice([("v", "v"), ("a", "a"), ("i", "i"), ("(v +% i)", "((v + i) & M64)")])
            if s < .34: f.put(d, f"{z}.push({e}{cut})", f"{z}.append({e2} & {m})")
            elif s < .46: f.put(d, f"if ({z}.len > 0u64) {{ v = v *% 31u64 +% {z}[{z}.len - 1u64]{up} }}", f"if {z}: v = (v * 31 + {z}[-1]) & M64")
            elif s < .56: f.put(d, f"if ({z}.len > 0u64) {{ val j = v % {z}.len; {z}[j] = {e}{cut} }}", f"if {z}: {z}[v % len({z})] = {e2} & {m}")
            elif s < .61 and z != y: f.put(d, f"{z} = {y}.share()", f"{z} = {y}[:]")
            elif s < .64: f.put(d, f"{z} = keep.share()", f"{z} = keep[:]")
            elif s < .66: f.put(d, f"{z} = made{T}({e} % 4u64, v)", f"{z} = made_({e2} % 4, v, {m})")
            elif s < .70 and z != y: f.put(d, f"if ({z}.len < 200u64) {{ {z}.append({y}) }}", f"if len({z}) < 200: {z} = {z} + {y}")
            elif s < .75: f.put(d, f"{z}.clear()", f"{z} = []")
            elif s < .80: f.put(d, f"if ({z}.len > 2u64) {{ {z}.truncate({z}.len / 2u64) }}", f"if len({z}) > 2: {z} = {z}[:len({z}) // 2]")
            elif s < .86: f.put(d, f"v = v ^ sum{T}({z})", f"v = v ^ sum_({z})")
            elif s < .92: f.put(d, f"more{T}({z}, {e}{cut})", f"more_({z}, {e2} & {m})")
            elif d < 3:
                t, k = r.choice([("i % 3u64 == 1u64", "i % 3 == 1"), ("v % 2u64 == 0u64", "v % 2 == 0"), (f"{z}.len > 4u64", f"len({z}) > 4"), (f"{z}.len == {y}.len", f"len({z}) == len({y})")])
                f.put(d, f"if ({t}) {{", f"if {k}:")
                ops(d + 1, r.randrange(1, 4))
                f.put(d, "}", "")
            else: f.put(d, "v = v +% 1u64", "v = (v + 1) & M64")
    f.put(0, "for (i in 0u64 until a % 11u64) {", "for i in range(a % 11):")
    ops(1, r.randrange(3, 9))
    f.put(0, "}", "")
    for z in names[gives:]: f.put(0, f"v = v *% 131u64 +% sum{T}({z}) +% {z}.len", f"v = (v * 131 + sum_({z}) + len({z})) & M64")
    if gives: f.put(0, "w = v", "")
    if gives: f.foot("x", "x, v")
    else: f.foot()
    return f


COMMON = """import std.io.*
partial fun sumU64(b: &Buf<U64>): U64 { var h = 7u64; for (i in 0u64 until b.len) { h = h *% 33u64 +% b[i] }; h }
partial fun sumU8(b: &Buf<U8>): U64 { var h = 7u64; for (i in 0u64 until b.len) { h = h *% 33u64 +% b[i].toU64() }; h }
partial fun madeU64(n: U64, x: U64): Buf<U64> { var b = Buf<U64>(); for (i in 0u64 until n) { b.push(x +% i) }; b }
partial fun madeU8(n: U64, x: U64): Buf<U8> { var b = Buf<U8>(); for (i in 0u64 until n) { b.push((x +% i).truncU8()) }; b }
partial fun moreU64(b: &mut Buf<U64>, x: U64) { b.push(x); if (x % 2u64 == 0u64) { b.push(x ^ 1u64) } }
partial fun moreU8(b: &mut Buf<U8>, x: U8) { b.push(x); if (x % 2u8 == 0u8) { b.push(x ^ 1u8) } }
"""
MODELS = """
def sum_(b):
    h = 7
    for x in b: h = (h * 33 + x) & M64
    return h
def made_(n, x, m): return [(x + i) & M64 & m for i in range(n)]
def more_(b, x):
    b.append(x)
    if x % 2 == 0: b.append(x ^ 1)
"""


def program(kind, seed):
    """its source, and what it prints; the cases that trap come last, one for each run"""
    r = random.Random(f"{kind}{seed}")
    codes = sorted({0, *(r.randrange(r.choice([4, 12, 60, 200])) for _ in range(r.randrange(3, 14)))})
    r.shuffle(codes)
    hs, hp = helpers(r, codes)
    fs = [globals()[kind](r, n, codes) for n in range(FUNCS)]
    data = [r.choice([r.randrange(8), r.randrange(256)]) for _ in range(53)]
    env = dict(MODEL)
    exec(MODELS + hp + "\n".join("\n".join(f.py) for f in fs), env)
    good, want, traps = [], [], []
    for f in fs:
        top = 1 << f.bits
        pool = sorted({(k + e) % top for k in [*f.used, *f.near] for e in (-1, 0, 1)}) + [r.randrange(top) for _ in range(6)]
        mine = 0
        for _ in range(CASES):
            a, b, c = r.choice(pool), r.choice(pool), r.choice([0, 1, 2, 3, 77, r.randrange(2**64)])
            if r.random() < .15: b = a
            try:
                want.append(env[f"f{f.n}"](a, b, c, data))
                good.append((f.n, a, b, c))
            except Trap as e:
                if mine < TRAPS: traps.append((f.n, a, b, c, str(e))); mine += 1
    cases = good + traps
    call = lambda f: f"f{f.n}(a{'' if f.bits == 64 else f'.truncU{f.bits}()'}, b{'' if f.bits == 64 else f'.truncU{f.bits}()'}, c, d)"
    table = "".join(f"  {z}.push({v}u64)\n" for t in cases for z, v in zip(("fs", "xs", "ys", "cs"), t))
    src = (COMMON + hs + "\n".join("\n".join(f.src) for f in fs) + f"""
partial fun run(f: U64, a: U64, b: U64, c: U64, d: &Bytes): U64 = when (f) {{
{''.join(f'  {f.n}u64 -> {call(f)}{chr(10)}' for f in fs)}  else -> 0u64
}}
partial fun fill(fs: &mut Buf<U64>, xs: &mut Buf<U64>, ys: &mut Buf<U64>, cs: &mut Buf<U64>, d: &mut Buf<U8>) {{
{table}{''.join(f'  d.push({x}u8){chr(10)}' for x in data)}}}
partial fun main(io: Io): U8 {{
  var fs = Buf<U64>()
  var xs = Buf<U64>()
  var ys = Buf<U64>()
  var cs = Buf<U64>()
  var d = Buf<U8>()
  fill(fs, xs, ys, cs, d)
  // no argument: all that do not trap. n bytes: number n of the others
  val one = io.args.len() > 0u64
  val from = if (one) {len(good)}u64 + io.args.bytes(0u64).len else 0u64
  val to = if (one) from + 1u64 else {len(good)}u64
  for (i in from until to) {{ io.out.printU64(run(fs[i], xs[i], ys[i], cs[i], d)) }}
  0u8
}}
""")
    return src, good, want, traps


def sh(cmd, **kw): return subprocess.run([str(c) for c in cmd], capture_output=True, text=True, cwd=ROOT, **kw)
rel = lambda p: os.path.relpath(p, ROOT)


def compiled(src, out, level, *more):
    c = sh([CC, "exe", rel(src), "-o", rel(out), "--backend=nat", level, "--toolchain", ".", "--jobs", "2", *more], timeout=300)
    if c.returncode: return "does not compile: " + (c.stdout + c.stderr)[-500:]
    out.chmod(0o755)
    return ""


def compare(out, good, want, traps):
    """out: the outputs, each followed by a line `#status`"""
    runs = re.split(r"#(\d+)\n", out)
    if len(runs) != 2 * (len(traps) + 1) + 1: return f"{len(runs) // 2} runs, not {len(traps) + 1}: {out[-200:]!r}"
    got = runs[0].split()
    for k, (g, w) in enumerate(zip(got, want)):
        if g != str(w): return f"f{good[k][0]}{good[k][1:]} = {g}, not {w}"
    if len(got) != len(want) or runs[1] != "0": return f"{len(got)} results of {len(want)}, status {runs[1]}" + (f" at f{good[len(got)][0]}{good[len(got)][1:]}" if len(got) < len(want) else "")
    for k, t in enumerate(traps):
        if runs[2 * k + 2].strip() != t[4] or runs[2 * k + 3] != "3": return f"f{t[0]}{t[1:4]} gives {runs[2 * k + 2].strip()!r} and status {runs[2 * k + 3]}, not {t[4]!r}"
    return ""


def one(job):
    (kind, seed), level, target = job
    d = WORK / f"{kind}{seed}"
    exe = d / f"run{level}{target or ''}"
    src, good, want, traps = PROGRAMS[kind, seed]
    why = compiled(d / "main.clvr", exe, level, *(["--platform", target] if target else []))
    if why: return job, why
    script = f"./{exe.name} 2>/dev/null; echo \"#$?\"; " + "".join(f"./{exe.name} {'x' * k or chr(39) * 2} 2>/dev/null; echo \"#$?\"; " for k in range(len(traps)))
    cmd = ["sh", "-c", script]
    if target: cmd = ["docker", "run", "--rm", "--network", "none", "--platform", f"linux/{'arm64' if 'arm64' in target else 'amd64'}", "-v", f"{d}:/w:ro", "-w", "/w", "alpine:3.20", *cmd]
    try: p = subprocess.run(cmd, cwd=d, capture_output=True, text=True, timeout=120)
    except subprocess.TimeoutExpired: return job, "runs for more than two minutes"
    return job, compare(p.stdout, good, want, traps) + (f" {p.stderr[-200:]}" if p.stderr else "")


# ---- the code ----
SHAPES = """import std.io.*
partial fun probe(x: U64, n: &mut U64): U64 {
  for (i in 0u64 until 9u64) { if (((x >> i) & 15u64) == 9u64) { n = i; return 2u64 } }
  if (x > 1000000u64) { return 1u64 }
  0u64
}
partial fun oneCode(x: U64): U64 {
  var n = 0u64
  val r = probe(x *% 0x9E3779B97F4A7C15u64, n)
  if (r == 2u64) { return n *% 77u64 }
  if (r == 1u64) { return x / 3u64 }
  x ^ 5u64
}
partial fun oneCheck(d: &Bytes, at: U32): U64 {
  val o = at.toU64()
  if (o + 8u64 <= d.len) { d.loadLe64(o) } else { 1u64 }
}
partial fun main(io: Io): U8 {
  var h = 1u64
  for (i in 0u64 until 600u64) {
    val b = [i.truncU8(); 64]
    h = h *% 31u64 +% oneCode(h) +% oneCheck(b, (i % 70u64).truncU32())
  }
  io.out.printU64(h)
  0u8
}
"""
KEYS = [33, 37, 46, 59, 61, 63, 91, 93, 94, 110, 122]       # a tenth of their range or more


def table(ty, keys):
    """a function of v: ty with one result for each key"""
    body = "".join(f"  if (c == {k}u8) {{ return (v *% {2 * k + 1}u64) ^ (v >> {j + 1}u64) }}\n" for j, k in enumerate(keys))
    return f"""import std.io.*
partial fun pick(c: U8, v: {ty}): {ty} {{\n{body}  v\n}}
partial fun main(io: Io): U8 {{
  var h: {ty} = 3u64
  for (i in 0u64 until 2560u64) {{ h = pick(i.truncU8(), h) +% i }}
  io.out.printU64({'declassify(h)' if 'Secret' in ty else 'h'})
  0u8
}}
"""


def table_model(keys):
    h = 3
    for i in range(2560):
        if i % 256 in keys: h = (h * (2 * (i % 256) + 1) & M64) ^ (h >> (keys.index(i % 256) + 1))
        h = (h + i) & M64
    return h


def text(b):
    """the code of an arm64 ELF image, as words"""
    at, size, n = struct.unpack_from("<Q", b, 32)[0], *struct.unpack_from("<HH", b, 54)
    ph = [struct.unpack_from("<IIQQQQ", b, at + k * size) for k in range(n)]
    return [w for t, flags, off, _, _, length in ph if t == 1 and flags & 1 for w, in struct.iter_unpack("<I", b[off:off + length // 4 * 4])]


def shapes():
    """`nat compile-ir --opt` prints the optimized IR of the unoptimized one of cleverc"""
    d = WORK / "shapes"
    d.mkdir(parents=True)
    (d / "main.clvr").write_text(SHAPES)
    bad = []
    nat = d / "nat"
    why = compiled(ROOT / "lib/nat/src/main.clvr", nat, "-O2")
    if why: return [why]
    for target in ("darwin-arm64", "linux-x86_64"):
        c = sh([CC, "natir", rel(d / "main.clvr"), "-o", rel(d / f"{target}.natir"), "--toolchain", ".", "--platform", target])
        if not c.returncode: c = sh([nat, "compile-ir", rel(d / f"{target}.natir"), "-o", rel(d / f"{target}.out"), "--opt", "--verify", "--no-rt-cache", "--rt", "lib/nat/rt/natrt.clvr", "--target", target])
        if c.returncode: return [f"{target}: no optimized IR: {(c.stdout + c.stderr)[-300:]}"]
        def body(name): return (re.search(rf"^fun @f\d+_\w*?{name}\(.*?^}}", c.stdout, re.M | re.S) or [""])[0]
        # one test is enough for both checks of the access
        b = body("oneCheck")
        if "load i64" not in b or "trapif" in b: bad.append(f"{target}: oneCheck checks the place twice\n{b}")
        # each way out of probe knows its result: no value that is one of several constants
        b = body("oneCode")
        consts = set(re.findall(r"(%\d+) = const ", b))
        codes = [x for x in re.findall(r"= phi \S+ (.*)", b) if set(re.findall(r": (%\d+)\]", x)) <= consts]
        if "umulh" not in b or codes: bad.append(f"{target}: oneCode tests the result of probe again: {codes}\n{b}")
    # A jump table for the public function, none for the one with a secret. (keys[:3]: too few for one, in both.)
    br = {}
    for ty in ("U64", "Secret<U64>"):
        for keys in (KEYS[:3], KEYS):
            e = WORK / f"table{ty[0]}{len(keys)}"
            e.mkdir()
            (e / "main.clvr").write_text(table(ty, keys))
            why = compiled(e / "main.clvr", e / "linux", "-O2", "--platform", "linux-arm64") or compiled(e / "main.clvr", e / "host", "-O2")
            if why: return [why]
            br[ty, len(keys)] = sum(w & 0xFFFFFC1F == 0xD61F0000 for w in text((e / "linux").read_bytes()))
            got = subprocess.run([str(e / "host")], capture_output=True, text=True, timeout=60).stdout.strip()
            if got != str(table_model(keys)): bad.append(f"{ty}, {len(keys)} keys: {got}, not {table_model(keys)}")
    if br["U64", 11] <= br["U64", 3]: bad.append(f"no jump table for {KEYS}")
    if br["Secret<U64>", 11] != br["Secret<U64>", 3]: bad.append("a jump table in a function with a secret")
    return bad


shutil.rmtree(WORK, ignore_errors=True)
PROGRAMS = {(k, s): program(k, s) for k in o.kinds for s in range(o.first, o.first + o.seeds)}
for (k, s), (src, *_) in PROGRAMS.items():
    (WORK / f"{k}{s}").mkdir(parents=True)
    (WORK / f"{k}{s}/main.clvr").write_text(src)
jobs = [(p, l, None) for p in PROGRAMS for l in o.levels]
if o.docker: jobs += [(p, l, t) for p in PROGRAMS for l in o.levels if l != "-O1" for t in ("linux-arm64", "linux-x86_64")]
bad = collections.Counter()
with ThreadPoolExecutor(8) as pool:
    extra = pool.submit(shapes)
    for ((kind, seed), level, target), why in pool.map(one, jobs):
        if why: bad[kind] += 1; print(f"FAIL {kind}{seed} {level} {target or ''}: {why}", flush=True)
    for why in extra.result(): bad["code"] += 1; print("FAIL", why)
n = {k: sum(len(p[2]) for (q, _), p in PROGRAMS.items() if q == k) for k in o.kinds}
t = {k: sum(len(p[3]) for (q, _), p in PROGRAMS.items() if q == k) for k in o.kinds}
if not o.keep: shutil.rmtree(WORK, ignore_errors=True)
print("; ".join(f"{k}: {n[k]} results, {t[k]} traps" for k in o.kinds))
print(f"FAIL {sum(bad.values()) - bad['code']} of {len(jobs)} images" + (f", code of {bad['code']} functions" if bad["code"] else "") if bad else f"PASS {len(jobs)} images")
sys.exit(bool(bad))
