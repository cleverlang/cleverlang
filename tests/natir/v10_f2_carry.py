#!/usr/bin/env python3
"""Carries that are still in the flags on arm64 (keepCarryA64, lib/nat/src/isel_a64.clvr):

    python3 tests/natir/v10_f2_carry.py path/to/cleverc [--seeds N]

1. v10_f2_carry.clvr at each level prints what the same arithmetic in Python gives.
2. Random straight-line functions of sums, differences, compares, carry chains, loads, stores, products and
   selects, with each carry used at any distance and any number of times, do so too.
3. On arm64 the -O2 and -O3 code of chains makes no carry again with a compare, and has no cset for one that
   nothing else reads. What reads a carry as a value, or needs one that is gone, still gets it.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import platform
import random
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument("compiler", type=Path)
ap.add_argument("--seeds", type=int, default=8)
ap.add_argument("--first", type=int, default=1)
ap.add_argument("--work", type=Path, default=ROOT / "lib/cleverc/out/v10-f2-carry")
o = ap.parse_args()
CC, WORK = o.compiler.resolve(), o.work.resolve()
WORK.mkdir(parents=True, exist_ok=True)
LEVELS = ["-O0", "-O1", "-O2", "-O3"]
ARM = platform.machine() in ("arm64", "aarch64")
M = 2**64 - 1
bad = 0


def check(ok, what, more=""):
    global bad
    bad += not ok
    print("pass" if ok else "FAIL", what, "" if ok else str(more)[:400], flush=True)


def sh(*cmd):
    p = subprocess.run([str(c) for c in cmd], cwd=ROOT, capture_output=True, text=True, timeout=300)
    if p.returncode:
        sys.exit(f"{' '.join(map(str, cmd[:3]))}: exit {p.returncode} {p.stdout[-300:]}{p.stderr[-600:]}")
    return p.stdout


rel = lambda p: os.path.relpath(p, ROOT)


def build(src, name, level):
    exe = WORK / f"{name}{level}"
    sh(CC, "exe", rel(src), "-o", rel(exe), "--backend=nat", level, "--toolchain", ".", "--rt-cache", rel(WORK / "rt"), "--jobs", "2")
    return exe


# ---- the model ----
def add(a, b, c=0, m=M):
    return (a + b + c) & m, int(a + b + c > m)


def sub(a, b, c=0, m=M):
    return (a - b - c) & m, int(a - b - c < 0)


mixed = lambda a, b: (a ^ b) * 0x100000001B3 & M


def chain(op, x, y):
    c, z = 0, []
    for a, b in zip(x, y):
        s, c = op(a, b, c)
        z.append(s)
    return z, c


def lost(a, b, c, d):
    (s, k), (t, k2) = add(a, b), add(c, d)
    (u, k3), (v, k4) = add(s, c, k2), add(t, d, k)
    return u ^ (v << 1 & M) ^ k3 ^ 2 * k4


def crossed(a, b, c, d):
    s, t, v = (a - b) & M, add(c, d, a < b), sub(d, b, add(a, c)[1])
    e, g = add(a, c, 1 - add(b, d)[1]), sub(a, c, a >= b)
    return s ^ t[0] ^ v[0] ^ e[0] ^ g[0] ^ t[1] ^ 2 * v[1] ^ 4 * e[1] ^ 8 * g[1]


def swapped(a, b, c, d):
    s, k = sub(a, b)
    t, k = add(c, d, k)
    u, k = sub(a, c, k)
    v, k = add(b, d, k)
    return s ^ (t << 1 & M) ^ (u << 2 & M) ^ (v << 3 & M) ^ k


def ones(a, b, c, d):
    r = (c + 3) & M if add(a, b)[1] else d
    t, k = add(r ^ 5, c, d >= 1)
    return t ^ k


def narrow(a, b, c, d):
    m = 2**32 - 1
    a, b, c, d = a & m, b & m, c & m, d & m
    (s, k0), (u, b0) = add(a, b, 0, m), sub(a, b, 0, m)
    (t, k), (v, w) = add(c, d, k0, m), sub(c, d, b0, m)
    return s ^ t ^ u ^ v ^ k ^ 2 * w


def spills(x, y):
    p = [[a * b & M for a in x] for b in y]
    (a, c), (b, d) = chain(add, p[0], p[1]), chain(add, p[2], p[3])
    e, f = chain(sub, a, b)
    s = e[0] ^ (e[1] << 1 & M) ^ (e[2] << 2 & M) ^ (e[3] << 3 & M) ^ c ^ 2 * d ^ 4 * f
    for q in range(4):
        s ^= x[q] * y[q] >> 64
        for r in range(4):
            s ^= p[r][q]
    return s


def expected(a, b, c, d):
    x, y = [a, b, c, d], [c, a, d, b]
    (z, k), (w, n) = chain(add, x, y), chain(sub, x, y)
    yield "addLoads", k, *z
    yield "subLoads", n, *w
    s, k = add(a, b)
    t, k2 = add(c, d, k)
    yield "live", 5 if k and not k2 else 6, s, t, k, 7 if k2 else 9
    yield "sumCarry", ((c * d + k) & M) ^ ((c ^ d) >> 3) ^ s
    yield "lost", lost(a, b, c, d)
    yield "called", mixed(s, c) ^ t ^ k2
    t3, k3 = add(mixed(c, d) if d > 1000 else c, d, k)
    yield "branched", t3 ^ k3 ^ s
    yield "crossed", crossed(a, b, c, d)
    yield "swapped", swapped(a, b, c, d)
    yield "ones", ones(a, b, c, d)
    yield "narrow", narrow(a, b, c, d)
    yield "spills", spills(x, y)
    yield "secretAdd", s ^ (t << 1 & M) ^ ((c * d + k2) & M)


V = [0, 1, 2, M, M - 1, 2**63, 2**32 - 1, 0x123456789ABCDEF, 0xFEDCBA9876543210]
want = [" ".join(map(str, r)) for i in range(6561) for r in expected(V[i % 9], V[i // 9 % 9], V[i // 81 % 9], V[i // 729])]


# ---- random functions ----
# A function is a list of (names, expression in CleverLang, function of the environment).
def function(rnd, name):
    nums, flags, body, steps = ["a", "b", "c", "d"], [], [], []
    num = lambda: rnd.choice(nums[-5:] if rnd.random() < 0.6 else nums)

    def put(text, names, f):
        body.append("  " + text)
        steps.append((names, f))
        for n in names:
            (flags if n[0] == "k" else nums).append(n)

    for i in range(rnd.randrange(12, 45)):
        x, y = num(), num()
        k = rnd.choice(flags[-2:] if rnd.random() < 0.7 else flags) if flags else None
        kind = rnd.choice(["sum", "sum", "dif", "addc", "addc", "addc", "subb", "subb", "load", "load", "store", "mul", "hi", "logic", "plus", "minus", "sel", "one", "not"])
        v, c = f"v{i}", f"k{i}"
        if kind == "sum":
            z = rnd.choice([x, y])
            put(f"val {v} = {x} +% {y}\n  val {c} = {v} < {z}", [v, c], lambda e, x=x, y=y: add(e[x], e[y]))
        elif kind == "dif":
            put(f"val {v} = {x} -% {y}\n  val {c} = {x} < {y}", [v, c], lambda e, x=x, y=y: sub(e[x], e[y]))
        elif kind in ("addc", "subb"):
            f, g = (add, "addCarry") if kind == "addc" else (sub, "subBorrow")
            put(f"val ({v}, {c}) = {g}({x}, {y}, {k or 'false'})", [v, c], lambda e, x=x, y=y, k=k, f=f: f(e[x], e[y], e[k] if k else 0))
        elif kind == "load":
            j = rnd.randrange(4)
            put(f"val {v} = m[{j}]", [v], lambda e, j=j: (e["m"][j],))
        elif kind == "store":
            j = rnd.randrange(4)
            put(f"m[{j}] = {x}", [], lambda e, j=j, x=x: e["m"].__setitem__(j, e[x]) or ())
        elif kind == "mul":
            put(f"val {v} = {x} *% {y}", [v], lambda e, x=x, y=y: (e[x] * e[y] & M,))
        elif kind == "hi":
            put(f"val {v} = mulHi({x}, {y})", [v], lambda e, x=x, y=y: (e[x] * e[y] >> 64,))
        elif kind == "logic":
            s = rnd.randrange(1, 64)
            put(f"val {v} = ({x} ^ {y}) >> {s}u64", [v], lambda e, x=x, y=y, s=s: ((e[x] ^ e[y]) >> s,))
        elif k and kind == "plus":
            put(f"val {v} = {x} +% (if ({k}) 1u64 else 0u64)", [v], lambda e, x=x, k=k: ((e[x] + e[k]) & M,))
        elif k and kind == "minus":
            put(f"val {v} = {x} -% (if ({k}) 1u64 else 0u64)", [v], lambda e, x=x, k=k: ((e[x] - e[k]) & M,))
        elif k and kind == "sel":
            put(f"val {v} = if ({k}) {x} else {y}", [v], lambda e, x=x, y=y, k=k: (e[x] if e[k] else e[y],))
        elif kind == "one":
            put(f"val {c} = {x} >= 1u64", [c], lambda e, x=x: (int(e[x] >= 1),))
        elif k and kind == "not":
            put(f"val {c} = !{k}", [c], lambda e, k=k: (1 - e[k],))
    r = nums[4:][-6:] + ["a"]
    f = flags[-3:]
    tail = " ^ ".join(r + [f"(if ({k}) {2**j}u64 else 0u64)" for j, k in enumerate(f)])
    text = (f"@cold\npartial fun {name}(a: U64, b: U64, c: U64, d: U64, m: &mut Array<U64, 4>): U64 {{\n" + "\n".join(body) + f"\n  {tail}\n}}\n")

    def model(a, b, c, d):
        e = {"a": a, "b": b, "c": c, "d": d, "m": [d, c, b, a]}
        for names, g in steps:
            e.update(zip(names, g(e)))
        h = 0
        for n in r:
            h ^= e[n]
        for j, k in enumerate(f):
            h ^= e[k] << j
        return [h, *e["m"]]
    return text, model


def program(seed):
    rnd = random.Random(seed)
    fs = [function(rnd, f"f{i}") for i in range(40)]
    some = V + [rnd.getrandbits(64) for _ in range(3)]
    inputs = [[rnd.choice(some) for _ in range(4)] for _ in range(60)]
    text = "import std.io.*\n\n" + "\n".join(t for t, _ in fs) + "\npartial fun main(io: Io) {\n  val (out, err, inp, fs, clock, rng, net, args) = io\n"
    text += f"  var v: Array<U64, {4 * len(inputs)}> = [{', '.join(f'{x}u64' for i in inputs for x in i)}]\n"
    text += f"  for (i in 0u64 until {len(inputs)}u64) {{\n    val a = v[4u64 * i]\n    val b = v[4u64 * i + 1u64]\n    val c = v[4u64 * i + 2u64]\n    val d = v[4u64 * i + 3u64]\n"
    for i in range(len(fs)):
        text += f'    var m{i}: Array<U64, 4> = [d, c, b, a]\n    val r{i} = f{i}(a, b, c, d, m{i})\n    out.println("{i} $r{i} ${{m{i}[0]}} ${{m{i}[1]}} ${{m{i}[2]}} ${{m{i}[3]}}")\n'
    return text + "  }\n}\n", [" ".join(map(str, [i, *f(*x)])) for x in inputs for i, (_, f) in enumerate(fs)]


def compare(job):
    src, name, level, lines = job
    got = sh(build(src, name, level)).splitlines()
    return [(g, w) for g, w in zip(got, lines) if g != w][:3] + ([f"{len(got)} lines, not {len(lines)}"] if len(got) != len(lines) else [])


jobs = [(Path(__file__).with_suffix(".clvr"), "run", level, want) for level in LEVELS]
for seed in range(o.first, o.first + o.seeds):
    text, lines = program(seed)
    src = WORK / f"seed{seed}.clvr"
    src.write_text(text)
    jobs += [(src, f"seed{seed}", level, lines) for level in LEVELS]
with ThreadPoolExecutor(6) as ex:
    for j, diff in zip(jobs, ex.map(compare, jobs)):
        check(not diff, f"{j[1]} {j[2]} is what Python says", diff)

# ---- code ----
NEUTRAL = {"mov", "movk", "movn", "movz", "cset", "csel", "csinc", "cinc", "csinv", "csneg", "add", "sub", "neg", "adc", "and", "orr", "eor", "bic", "orn", "mvn",
           "lsl", "lsr", "asr", "ror", "extr", "ubfx", "ubfiz", "sbfx", "sbfiz", "bfi", "bfxil", "sxtw", "uxtb", "uxth", "mul", "madd", "msub", "mneg", "umulh", "smulh", "umull",
           "umaddl", "ldr", "ldrb", "ldrh", "ldp", "str", "strb", "strh", "stp"}
READS_ALL = {"cbz", "cbnz", "tbz", "tbnz", "str", "strb", "strh", "stp", "cmp", "cmn", "tst", "movk", "bfi", "bfxil"}


def leftovers(exe):
    """carries made again from a register while C still has them, csets nobody reads, and the links of chains"""
    code = [l.split("\t")[1:] for l in sh("otool", "-tv", exe).splitlines()]
    again, dead, links = [], [], sum(x[:1] in (["adcs"], ["sbcs"], ["adc"]) for x in code)
    for i, x in enumerate(code):
        if len(x) < 2 or x[0] != "cset" or x[1].split(", ")[1] not in ("hs", "lo"):
            continue
        n, cond = x[1][1:].split(", ")
        flags = True
        for j in range(i + 1, min(i + 200, len(code))):
            y = code[j]
            if len(y) < 2:
                break
            # the registers it names, the written one apart
            names = re.findall(r"\b[wx](\d+)\b", y[1])
            writes = [] if y[0] in READS_ALL else re.findall(r"^[wx](\d+)", y[1]) + (re.findall(r"^\w+, [wx](\d+)", y[1]) if y[0] == "ldp" else [])
            reads = names[len(writes):]
            makes = f"x{n}, #0x1" if cond == "hs" else f"xzr, x{n}"
            if flags and y[0] in ("cmp", "negs") and (y[1] == makes or y[0] == "negs" and cond == "lo" and y[1].endswith(f"x{n}")) and code[j + 1][:1] in (["adcs"], ["sbcs"]):
                again.append(f"{i}: {' '.join(x)} .. {' '.join(y)}")
                break
            if n in reads:
                break
            if n in writes:
                dead.append(f"{i}: {' '.join(x)} .. {' '.join(y)}")
                break
            if y[0] not in NEUTRAL:
                flags = False
                if y[0] not in ("adds", "subs", "adcs", "sbcs", "cmp", "cmn", "tst", "ccmp"):
                    break
    return again, dead, links


if ARM and platform.system() == "Darwin":
    for name in ["run"] + [f"seed{s}" for s in range(o.first, o.first + o.seeds)]:
        for level in ("-O2", "-O3"):
            again, dead, links = leftovers(WORK / f"{name}{level}")
            check(links > 20, f"{name} {level} has {links} links of chains")
            check(not again, f"{name} {level} makes no carry again that is in the flags", f"{len(again)}: {again[:4]}")
            check(not dead, f"{name} {level} has no cset that nobody reads", f"{len(dead)}: {dead[:4]}")
sys.exit(bad > 0)
