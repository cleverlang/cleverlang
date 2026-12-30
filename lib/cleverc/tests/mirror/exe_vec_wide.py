#!/usr/bin/env python3
"""Vectors of 128, 256, 384 and 512 bits in lib/nat (lib/cleverc/src/flow/vec128.clvr):
exe_vec_wide.py COMPILER [--docker] [--no-programs] [--work DIR], from the repository root.

Semantics: every operation of SPEC-v1 7.1 at every shape, on random lanes and on the lanes where signs,
carries and saturation change, against the Python model below. The programs run at -O0, -O2 and -O3 on this
machine and in WebAssembly, and with --docker on Linux arm64 and x86-64 (binaries there are emulated).

Code: crypto and the hot shapes of json and pq must be SIMD. In an arm64 image that is the share of the
instructions of a kernel that work on v registers; scalarized kernels have next to none. Kernels with
Secret operands must not get a conditional branch besides their loop's.

Programs: json, pq and crypto as tests/natir/bench_nat_vs_llvm.py builds them print what LLVM's do."""
import argparse, concurrent.futures as cf, os, pathlib, platform, random, shutil, struct, subprocess, sys

ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument("compiler")
ap.add_argument("--docker", action="store_true")
ap.add_argument("--no-programs", action="store_true")
ap.add_argument("--work", default=f"lib/cleverc/out/vec-wide-{os.getpid()}")
opts = ap.parse_args()
ROOT = pathlib.Path(__file__).resolve().parents[4]
os.chdir(ROOT)
C = os.path.abspath(opts.compiler)
W = pathlib.Path(opts.work) / "vec-wide"  # emptied first, removed when all passes
HERE = pathlib.Path(__file__).parent
ROUNDS = 24
rnd = random.Random(11)

# ---- the model: a vector is a list of lanes ----
def signed(w, x): return x - (1 << w) if x >> (w - 1) else x
def bits(w): return (1 << w) - 1
def to_bytes(w, v): return b"".join(x.to_bytes(w // 8, "little") for x in v)
def of_bytes(w, b): return [int.from_bytes(b[i:i + w // 8], "little") for i in range(0, len(b), w // 8)]
def rotl(w, x, k): return ((x << k) | (x >> (w - k))) & bits(w) if k else x
def sat(w, x): return max(-(1 << (w - 1)), min((1 << (w - 1)) - 1, x)) & bits(w)
def each(f): return lambda w, a, b, c: [f(w, x, y) & bits(w) for x, y in zip(a, b)]

BINARY = {
    "a +% b": lambda w, x, y: x + y, "a -% b": lambda w, x, y: x - y, "a *% b": lambda w, x, y: x * y,
    "a & b": lambda w, x, y: x & y, "a | b": lambda w, x, y: x | y, "a ^ b": lambda w, x, y: x ^ y,
    "a.eq(b)": lambda w, x, y: -(x == y), "a.lt(b)": lambda w, x, y: -(x < y),
    "a.ltS(b)": lambda w, x, y: -(signed(w, x) < signed(w, y)),
    "min(a, b)": lambda w, x, y: min(x, y), "max(a, b)": lambda w, x, y: max(x, y),
    "minS(a, b)": lambda w, x, y: min(signed(w, x), signed(w, y)), "maxS(a, b)": lambda w, x, y: max(signed(w, x), signed(w, y)),
    "addSat(a, b)": lambda w, x, y: min(x + y, bits(w)), "subSat(a, b)": lambda w, x, y: max(x - y, 0),
    "addSatS(a, b)": lambda w, x, y: sat(w, signed(w, x) + signed(w, y)),
    "subSatS(a, b)": lambda w, x, y: sat(w, signed(w, x) - signed(w, y)),
    "~a": lambda w, x, y: ~x, "countBits(a)": lambda w, x, y: bin(x).count("1"),
}
def high(w, x, y, r): return sat(w, (2 * signed(w, x) * signed(w, y) + r) >> w)

def compress(w, v, keep):
    kept = [x for i, x in enumerate(v) if keep >> i & 1]
    return kept + [0] * (len(v) - len(kept)), len(kept)

def operations(w, n):
    """(result type, expression, model of (w, a, b, c)): a, b, c: Vec<Uw, n>, k: a U64 of random bits"""
    v = f"Vec<U{w}, {n}>"
    out = []
    out += [(v, e, each(f)) for e, f in BINARY.items()]
    # a secret condition: ctSelect, by a mask
    out += [(v, "declassify(choose(k, a, b))", lambda w, a, b, c, k: a if k & 1 else b)]
    out += [(v, "blend(a, b, c)", lambda w, a, b, c: [(x & y) | (~x & z & bits(w)) for x, y, z in zip(a, b, c)]),
            (v, "blend(a.ltS(b), b, c)", lambda w, a, b, c: [y if signed(w, x) < signed(w, y) else z for x, y, z in zip(a, b, c)]),
            (v, "select((k & 1) == 1, a, b)", lambda w, a, b, c, k: a if k & 1 else b)]
    for s in sorted({0, 1, w // 2, w - 1, rnd.randrange(w)}):
        out += [(v, f"a << {s}", each(lambda w, x, y, s=s: x << s)), (v, f"a >> {s}", each(lambda w, x, y, s=s: x >> s)),
                (v, f"sar(a, {s})", each(lambda w, x, y, s=s: signed(w, x) >> s)),
                (v, f"rotl(a, {s})", each(lambda w, x, y, s=s: rotl(w, x, s))),
                (v, f"rotr(a, {s})", each(lambda w, x, y, s=s: rotl(w, x, (w - s) % w)))]
    if w <= 32:
        out += [(v, "mulHi(a, b)", each(lambda w, x, y: x * y >> w))]
        if (w, n) != (8, 48):
            wide = f"Vec<U{2 * w}, {n // 2}>"
            out += [(wide, "mulWideLo(a, b)", lambda w, a, b, c: [x * y for x, y in zip(a, b)][:len(a) // 2]),
                    (wide, "mulWideHi(a, b)", lambda w, a, b, c: [x * y for x, y in zip(a, b)][len(a) // 2:])]
    if w in (16, 32):
        i, wide = n - 2, f"Vec<U{2 * w}, {n // 2}>"
        out += [(v, "mla(a, b, c)", lambda w, a, b, c: [(x + y * z) & bits(w) for x, y, z in zip(a, b, c)]),
                (v, "mls(a, b, c)", lambda w, a, b, c: [(x - y * z) & bits(w) for x, y, z in zip(a, b, c)]),
                (v, f"mulLane(a, b, {i})", lambda w, a, b, c: [x * b[-2] & bits(w) for x in a]),
                (v, f"mlaLane(a, b, c, {i})", lambda w, a, b, c: [(x + y * c[-2]) & bits(w) for x, y in zip(a, b)]),
                (v, f"mlsLane(a, b, c, {i})", lambda w, a, b, c: [(x - y * c[-2]) & bits(w) for x, y in zip(a, b)]),
                (v, f"mulHiDblRoundLane(a, b, {i})", lambda w, a, b, c: [high(w, x, b[-2], 1 << (w - 1)) for x in a])]
        for h, half in (("Lo", slice(0, n // 2)), ("Hi", slice(n // 2, n))):
            prod = lambda w, a, b, h: [signed(w, x) * signed(w, y) for x, y in zip(a[h], b[h])]
            out += [(wide, f"mulWideS{h}(a, b)", lambda w, a, b, c, h=half, p=prod: [x & bits(2 * w) for x in p(w, a, b, h)]),
                    (wide, f"mlaWideS{h}({wide}.from(c), a, b)", lambda w, a, b, c, h=half, p=prod:
                     [(x + y) & bits(2 * w) for x, y in zip(of_bytes(2 * w, to_bytes(w, c)), p(w, a, b, h))])]
        least = 1 << (w - 1)
        out += [(v, "mulHiDbl(a, b)", each(lambda w, x, y: high(w, x, y, 0))),
                (v, "mulHiDblRound(a, b)", each(lambda w, x, y: high(w, x, y, 1 << (w - 1)))),
                (v, f"mulHiDblRound({v}.splat(20159u{w}), a)", each(lambda w, x, y: high(w, 20159, x, 1 << (w - 1)))),
                (v, f"mulHiDblRound(a, {v}.splat({least}u{w}))", each(lambda w, x, y: high(w, x, 1 << (w - 1), 1 << (w - 1))))]
    perms = [[n - 1 - j for j in range(n)], [(j + 1) % n for j in range(n)], [n // 2] * n, [rnd.randrange(n) for _ in range(n)]]
    out += [(v, f"a.shuffle({', '.join(map(str, p))})", lambda w, a, b, c, p=p: [a[i] for i in p]) for p in perms]
    pairs = [[j // 2 + n * (j % 2) for j in range(n)], [2 * j for j in range(n)], [j + n * rnd.randrange(2) for j in range(n)],
             [j + n - 1 for j in range(n)], [rnd.randrange(2 * n) for _ in range(n)]]
    out += [(v, f"shuffle2(a, b, {', '.join(map(str, p))})", lambda w, a, b, c, p=p: [(a + b)[i] for i in p]) for p in pairs]
    at = sorted({0, n // 2, n - 1})
    out += [(v, f"a.withLane({i}, b.lane({n - 1 - i}))", lambda w, a, b, c, i=i: a[:i] + [b[len(a) - 1 - i]] + a[i + 1:]) for i in at]
    out += [(v, f"{v}.splat(a.lane({i}))", lambda w, a, b, c, i=i: [a[i]] * len(a)) for i in at]
    # half of the lanes constant
    out += [(v, f"{v}({', '.join(f'a.lane({j})' if j % 2 else f'{(j * 37 + 1) % 251}u{w}' for j in range(n))})",
             lambda w, a, b, c: [x if j % 2 else (j * 37 + 1) % 251 for j, x in enumerate(a)])]
    if (w, n) != (8, 48):
        for u in (8, 16, 32, 64):
            if u != w:
                m = w * n // u
                out += [(f"Vec<U{u}, {m}>", f"Vec<U{u}, {m}>.from(a) +% Vec<U{u}, {m}>.from(b)",
                         lambda w, a, b, c, u=u: [(x + y) & bits(u) for x, y in zip(of_bytes(u, to_bytes(w, a)), of_bytes(u, to_bytes(w, b)))])]
        if w * n <= 256:
            out += [(f"Vec<U{w}, {2 * n}>", "concat(a, b)", lambda w, a, b, c: a + b)]
        if w * n >= 256:
            half = f"Vec<U{w}, {n // 2}>"
            out += [(half, "lowHalf(a)", lambda w, a, b, c: a[:len(a) // 2]), (half, "highHalf(a)", lambda w, a, b, c: a[len(a) // 2:])]
    # reductions, as a U64
    def scalar(f): return lambda w, a, b, c: f(w, a)
    wide = "" if w == 64 else ".toU64()"
    out += [("U64", f"orLanes(a){wide}", scalar(lambda w, a: __import__("functools").reduce(int.__or__, a))),
            ("U64", f"maxLane(a){wide}", scalar(lambda w, a: max(a))), ("U64", f"minLane(a){wide}", scalar(lambda w, a: min(a))),
            ("U64", "laneMask(a)", scalar(lambda w, a: sum((x >> (w - 1)) << i for i, x in enumerate(a)))),
            ("U64", "laneMask(a.eq(b) | a.lt(c))", lambda w, a, b, c: sum((x == y or x < z) << i for i, (x, y, z) in enumerate(zip(a, b, c)))),
            ("U64", "bit(anyNonZero(a & b & c))", lambda w, a, b, c: int(any(x & y & z for x, y, z in zip(a, b, c)))),
            ("U64", "bit(anyNonZero(a ^ a))", scalar(lambda w, a: 0)),
            ("U64", "bit(allNonZero(a))", scalar(lambda w, a: int(all(a)))), ("U64", "bit(allNonZero(a | ~a))", scalar(lambda w, a: 1))]
    if w == 64:
        out += [(v, "eor3(a, b, c)", lambda w, a, b, c: [x ^ y ^ z for x, y, z in zip(a, b, c)]),
                (v, "rax1(a, b)", each(lambda w, x, y: x ^ rotl(64, y, 1))),
                (v, "xar(a, b, 19)", each(lambda w, x, y: rotl(64, x ^ y, 45))),
                (v, "bcax(a, b, c)", lambda w, a, b, c: [x ^ (y & ~z) for x, y, z in zip(a, b, c)])]
    name = {8: "compressLanes", 16: "compressU16", 32: "compressU32"}.get(w)
    if name and (w, n) != (8, 48):
        out += [(f"({v}, U64)", f"{name}(a, k)", lambda w, a, b, c, k: compress(w, a, k))]
    if w == 8:
        if n != 48:
            out += [("U64", "maskBits(a)", scalar(lambda w, a: sum((x >> i % 8 & 1) << i for i, x in enumerate(a))))]
            for m in (16, 32, 64):
                t = f"Vec<U8, {m}>"
                table = [rnd.randrange(256) for _ in range(m)]
                f = lambda w, a, b, c, t=table: [t[x] if x < len(t) else 0 for x in a]
                out += [(v, f"lookup{m}({t}({', '.join(map(str, table))}), a)", f),
                        (v, f"lookup{m}({t}({', '.join(map(str, table))}), a & {v}.splat({m - 1}))", lambda w, a, b, c, t=table: [t[x % len(t)] for x in a]),
                        # a table and indices known only when it runs
                        (v, f"lookup{m}({t}.splat(b.lane(3)) ^ {t}({', '.join(map(str, table))}), a >> 2)",
                         lambda w, a, b, c, t=table: [t[x >> 2] ^ b[3] if x >> 2 < len(t) else 0 for x in a])]
        if n == 16:
            out += [(v, "tbl16(a, b)", lambda w, a, b, c: [a[y] if y < 16 else 0 for y in b]),
                    ("Vec<U8, 48>", "interleave3(a, b, c)", lambda w, a, b, c: [x for t in zip(a, b, c) for x in t]),
                    ("Vec<U8, 64>", "interleave4(a, b, c, a ^ b)", lambda w, a, b, c: [z for x, y, t in zip(a, b, c) for z in (x, y, t, x ^ y)])]
        if n in (48, 64):
            r = n // 16
            out += [("(" + ", ".join(["Vec<U8, 16>"] * r) + ")", f"deinterleave{r}(a)", lambda w, a, b, c, r=r: tuple(a[j::r] for j in range(r)))]
    return out

SHAPES = [(w, b // w) for w in (8, 16, 32, 64) for b in (128, 256, 512)] + [(8, 48)]

def store(t, x, at):
    """statements that write x of type t at byte `at` of out, and the bytes written"""
    if t == "U64":
        return [f"Vec<U64, 2>({x}, 0).storeLe(out, {at})"], 16
    w, n = map(int, t[5:-1].split(", "))
    return [f"{x}.storeLe(out, {at})"], w * n // 8

def parts(t):
    if not t.startswith("("): return [t]
    return [p if p.endswith(">") or p == "U64" else p + ">" for p in t[1:-1].replace(">, ", ">|").split("|")]

def model_bytes(t, x):
    if t == "U64": return x.to_bytes(8, "little") + bytes(8)
    w, n = map(int, t[5:-1].split(", "))
    assert len(x) == n and all(0 <= y <= bits(w) for y in x), (t, x)
    return to_bytes(w, x)

def interesting(w):
    top = 1 << (w - 1)
    return rnd.choice([0, 1, 2, top - 1, top, top + 1, bits(w), bits(w) - 1, rnd.randrange(16), rnd.randrange(1 << w), rnd.randrange(1 << w), rnd.randrange(1 << w)])

def semantic(w, n):
    """a program that prints a line for each operation and round, and the lines the model gives"""
    v = f"Vec<U{w}, {n}>"
    ops = operations(w, n)
    size = w * n // 8
    data, rounds = b"", []
    for r in range(ROUNDS):
        vs = [[interesting(w) for _ in range(n)] for _ in range(3)]
        if r % 4 == 1: vs[1] = [x if rnd.random() < .5 else y for x, y in zip(*vs[:2])]
        if r == 2: vs = [[1 << (w - 1)] * n] * 3
        k = rnd.choice([0, bits(64), rnd.getrandbits(64)]) if r % 3 == 0 else rnd.getrandbits(64)
        rounds.append((vs, k))
        data += b"".join(to_bytes(w, x) for x in vs) + k.to_bytes(8, "little")
    stride = 3 * size + 8
    text = ["import std.*", "", f"fun choose(k: U64, a: {v}, b: {v}): Secret<{v}> {{",
            "  val s: Secret<U64> = k", "  select((s & 1) == 1, a, b)", "}", "fun bit(b: Bool): U64 = if (b) 1u64 else 0u64",
            "fun hex(o: &mut Out, b: &Bytes, n: U64) {", "  var h = 0xcbf29ce484222325u64",
            "  for (i in 0u64 until n) { h = (h ^ b[i].toU64()) *% 0x100000001b3u64 }", "  o.printU64(h)", "}"]
    want = []
    for j, (t, e, f) in enumerate(ops):
        body, at = [], 0
        ps = parts(t)
        names = [f"r{q}" for q in range(len(ps))]
        # through a function with vectors in its signature, which stays a call where it is not inlined
        text += [f"fun f{j}(a: {v}, b: {v}, c: {v}, k: U64): {t} = {e}"]
        body += [f"  val ({', '.join(names)}) = f{j}(a, b, c, k)" if len(ps) > 1 else f"  val r0 = f{j}(a, b, c, k)"]
        for p, name in zip(ps, names):
            lines, m = store(p, name, at)
            body += ["  " + x for x in lines]
            at += m
        text += [f"fun g{j}(o: &mut Out, out: &mut Bytes, a: {v}, b: {v}, c: {v}, k: U64) {{", *body, f"  hex(o, out, {at})", "}"]
        want.append([])
        for vs, k in rounds:
            x = f(w, *vs, **({"k": k} if "k" in f.__code__.co_varnames[:f.__code__.co_argcount] else {}))
            b = b"".join(model_bytes(p, y) for p, y in zip(ps, x if len(ps) > 1 else (x,)))
            h = 0xcbf29ce484222325
            for y in b: h = (h ^ y) * 0x100000001b3 & bits(64)
            want[-1].append(str(h))
    text += ["partial fun main(io: Io): U8 {", "  val (o, err, inp, fs, clock, rng, net, args) = io",
             f'  val d = b"{"".join(f"{chr(92)}x{x:02x}" for x in data)}"', "  var out = Bytes.zeros(512)",
             f"  for (r in 0u64 until {ROUNDS}u64) {{", f"    val at = r * {stride}",
             *[f"    val {x} = {v}.loadLe(d, at + {q * size})" for q, x in enumerate("abc")],
             f"    val k = Vec<U64, 2>.loadLe(d, at + {3 * size - 8}).lane(1)",
             *[f"    g{j}(o, out, a, b, c, k)" for j in range(len(ops))], "  }", "  0u8", "}"]
    return "\n".join(text) + "\n", [want[j][r] for r in range(ROUNDS) for j in range(len(ops))], [e for _, e, _ in ops]

# ---- running ----
def sh(cmd, seconds=170, **kw):
    try: p = subprocess.run(list(map(str, cmd)), capture_output=True, timeout=seconds, **kw)
    except subprocess.TimeoutExpired: return 124, b"", b"timeout"
    return p.returncode, p.stdout, p.stderr

LINUX = {"linux-arm64": "linux/arm64", "linux-x86_64": "linux/amd64"}
HOST = "darwin-arm64" if sys.platform == "darwin" else "linux-arm64" if platform.machine() in ("arm64", "aarch64") else "linux-x86_64"
boxes = {}

def build(src, target, level, exe):
    cmd = [C, "exe", src, "-o", exe, f"--backend={'wasm' if target == 'wasm32' else 'nat'}", level, "--toolchain", ".", "--rt-cache", W, "--jobs", "2"]
    if target != "wasm32": cmd += ["--platform", target]
    code, _, err = sh(cmd)
    return "" if code == 0 else f"exit {code}: {err.decode(errors='replace').strip()[:300]}"

def execute(exe, target):
    if target == "wasm32": return sh(["node", "--stack-size=4000", HERE / "wasm_host.mjs", exe])
    if target != HOST: return sh(["docker", "exec", boxes[target], f"/work/{exe.name}"])
    return sh([exe])

def shape_job(shape, target, level):
    w, n = shape
    src, want, names = PROGRAMS[shape]
    exe = W / f"v{w}x{n}.{target}{level}"
    why = build(W / f"v{w}x{n}.clvr", target, level, exe)
    if why: return why
    code, out, err = execute(exe, target)
    got = out.decode(errors="replace").split()
    if code != 0 or len(got) != len(want): return f"exit {code}, {len(got)} of {len(want)} results {err[:200]}"
    bad = sorted({names[i % len(names)] for i in range(len(want)) if got[i] != want[i]})
    return "" if not bad else f"{len(bad)} operations differ: " + "; ".join(x[:70] for x in bad[:6])

# ---- code ----
# name, least share of v-register instructions, body; each loop is the only conditional branch of its function
KERNELS = [
    ("classify, 64 lanes (json)", .5, """  var acc = 0u64
  for (i in 0u64 until n / 64) {
    val v = Vec<U8, 64>.loadLe(p, 64 * i)
    val t = lookup16(Vec<U8, 16>(16, 0, 0, 0, 0, 0, 0, 0, 0, 8, 10, 4, 1, 12, 0, 0), v & Vec<U8, 64>.splat(15))
    val u = lookup16(Vec<U8, 16>(8, 0, 17, 2, 0, 4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0), v >> 4)
    acc = acc *% 31 +% maskBits((t & u).eq(Vec<U8, 64>.splat(0))) +% laneMask(v.eq(Vec<U8, 64>.splat(34)))
  }
  acc"""),
    ("butterflies, 16 x U16 (pq)", .5, """  var a = Vec<U16, 16>.splat(1)
  for (i in 0u64 until n / 64) {
    val x = Vec<U16, 16>.loadLe(p, 64 * i)
    val y = Vec<U16, 16>.loadLe(p, 64 * i + 32)
    val m = y *% Vec<U16, 16>.splat(1729) -% mulHiDblRound(y, Vec<U16, 16>.splat(20159)) *% Vec<U16, 16>.splat(3329)
    val s = x +% m
    val d = x -% m
    a = (a ^ shuffle2(s, d, 0, 1, 16, 17, 4, 5, 20, 21, 8, 9, 24, 25, 12, 13, 28, 29)) +% sar(d, 15)
  }
  orLanes(a).toU64()"""),
    ("Keccak rows, 4 x U64 (pq)", .6, """  var a = Vec<U64, 4>.splat(1)
  var b = Vec<U64, 4>.splat(2)
  for (i in 0u64 until n / 64) {
    val x = Vec<U64, 4>.loadLe(p, 64 * i)
    a = bcax(xar(a, x, 19), rax1(b, x), eor3(a, b, x))
    b = b ^ a
  }
  orLanes(a ^ b)"""),
    ("quarter rounds of secrets (crypto)", .4, """  var a: Secret<Vec<U32, 4>> = Vec<U32, 4>.loadLe(p, 0)
  var b: Secret<Vec<U32, 4>> = Vec<U32, 4>.loadLe(p, 16)
  var c: Secret<Vec<U32, 4>> = Vec<U32, 4>.loadLe(p, 32)
  var d: Secret<Vec<U32, 4>> = Vec<U32, 4>.loadLe(p, 48)
  for (i in 0u64 until n) {
    a = a +% b
    d = rotl(d ^ a, 16)
    c = c +% d
    b = rotl(b ^ c, 12)
    a = a +% b
    d = Vec<U32, 4>.from(Vec<U8, 16>.from(d ^ a).shuffle(3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10, 15, 12, 13, 14))
    c = c +% d
    b = rotl(b ^ c, 7).shuffle(1, 2, 3, 0)
  }
  declassify(orLanes(a ^ b ^ c ^ d)).toU64()"""),
    # what has no v128 form in lib/nat goes lane by lane, without a branch
    ("lanes of secrets", 0, """  var a: Secret<Vec<U64, 4>> = Vec<U64, 4>.loadLe(p, 0)
  var b: Secret<Vec<U32, 8>> = Vec<U32, 8>.loadLe(p, 32)
  for (i in 0u64 until n) {
    a = (a *% a) +% mulWideLo(b, b)
    b = select((b.lane(3) & 1) == 1, mulHiDblRound(b, Vec<U32, 8>.from(a)), minS(b, Vec<U32, 8>.from(a)))
  }
  declassify(orLanes(a)) ^ declassify(maxLane(b)).toU64()"""),
]

def is_simd(x):
    """does the arm64 instruction x work on v registers?"""
    return (x >> 25 & 7) == 7 or ((x >> 25 & 5) == 4 and (x >> 26 & 1) == 1)

def code_words(image):
    """the instructions of a Mach-O arm64 image"""
    at, n = 32, struct.unpack_from("<I", image, 16)[0]
    for _ in range(n):
        cmd, size = struct.unpack_from("<II", image, at)
        if cmd == 0x19:
            for q in range(struct.unpack_from("<I", image, at + 64)[0]):
                s = at + 72 + 80 * q
                if image[s:s + 7] == b"__text\0":
                    count, off = struct.unpack_from("<QI", image, s + 40)
                    return struct.unpack_from(f"<{count // 4}I", image, off)
        at += size
    # an image without section headers: all of its executable segment
    at = 32
    for _ in range(n):
        cmd, size = struct.unpack_from("<II", image, at)
        if cmd == 0x19 and struct.unpack_from("<I", image, at + 60)[0] & 4:
            off, count = struct.unpack_from("<QQ", image, at + 40)
            return struct.unpack_from(f"<{count // 4}I", image, off)
        at += size
    raise ValueError("no code")

def kernel_words(image, empty):
    """the instructions of the kernel alone. An image starts with the program's functions, the kernel and then
    main; in the image of the empty kernel, which is inlined, main comes first. (The difference of the two
    images' counts is not the kernel: main itself is compiled differently around the call.)"""
    ws, main = code_words(image), code_words(empty)[:4]
    at = next((i for i in range(len(ws) - 3) if ws[i:i + 4] == main), 0)
    return [w for w in ws[:at] if w]

def kernel_source(body):
    return f"""import std.*

fun kernel(p: &Bytes, n: U64): U64 {{
{body}
}}
partial fun main(io: Io): U8 {{
  val (o, err, inp, fs, clock, rng, net, args) = io
  var d = Bytes.zeros(1024)
  for (i in 0u64 until d.len) {{ d[i] = (i *% 167).truncU8() }}
  o.printU64(kernel(d, d.len))
  0u8
}}
"""

def kernel_job(j):
    name, share, body = KERNELS[j]
    src, empty = W / f"k{j}.clvr", W / f"k{j}e.clvr"
    src.write_text(kernel_source(body))
    empty.write_text(kernel_source("  p.len ^ n"))
    text = W / f"k{j}.natir"
    code, _, err = sh([C, "natir", src, "-o", text, "--toolchain", "."])
    if code: return err.decode(errors="replace")[:300]
    fs = [f for f in text.read_text().split("\nfun ") if "kernel" in f.split("(")[0]]
    if len(fs) != 1: return f"{len(fs)} functions of the kernel"
    count = fs[0].count("  cbr ")
    if count != 1: return f"{count} conditional branches"
    if sys.platform != "darwin": return ""
    for f in (src, empty):
        why = build(f, "darwin-arm64", "-O2", f.with_suffix(""))
        if why: return why
    ws = kernel_words(src.with_suffix("").read_bytes(), empty.with_suffix("").read_bytes())
    if not 20 <= len(ws) <= 1000: return f"the kernel is not where it was expected ({len(ws)} instructions)"
    simd = sum(map(is_simd, ws))
    return "" if simd >= share * len(ws) else f"{simd} of {len(ws)} instructions are SIMD, expected {share:.0%}"

def programs_job():
    cmd = [sys.executable, "tests/natir/bench_nat_vs_llvm.py", "--compiler", C, "--only", "json,pq,crypto", "--rounds", "1", "--work", W.resolve() / "bench"]
    code, out, err = sh(cmd, 280)
    rows = [l for l in out.decode().splitlines() if l.startswith(("| json", "| pq", "| crypto"))]
    print("\n".join("     " + l for l in rows[:3]))
    return "" if code == 0 and len(rows) >= 6 else f"exit {code}, {len(rows)} rows: {(out + err).decode(errors='replace')[-300:]}"

# ---- everything ----
shutil.rmtree(W, ignore_errors=True)
W.mkdir(parents=True)
PROGRAMS = {s: semantic(*s) for s in SHAPES}
for (w, n), (src, _, _) in PROGRAMS.items(): (W / f"v{w}x{n}.clvr").write_text(src)
targets = [HOST] + (["wasm32"] if shutil.which("node") else [])
if opts.docker:
    for t, p in LINUX.items():
        boxes[t] = f"vec-wide-{os.getpid()}-{t}"
        subprocess.run(["docker", "run", "-d", "--rm", "--name", boxes[t], "--platform", p, "-v", f"{W.resolve()}:/work", "alpine", "sleep", "3600"], check=True, capture_output=True)
        targets.append(t)
jobs = [(f"{t} {l} Vec<U{s[0]}, {s[1]}>: {len(PROGRAMS[s][2])} operations", shape_job, (s, t, l))
        for t in targets for l in (("-O0", "-O2", "-O3") if t == HOST else ("-O0", "-O2")) for s in SHAPES]
jobs += [(f"code: {k[0]}", kernel_job, (j,)) for j, k in enumerate(KERNELS)]
failed = 0
try:
    with cf.ThreadPoolExecutor(max(2, (os.cpu_count() or 4) // 3)) as pool:
        for (name, _, _), why in zip(jobs, pool.map(lambda j: j[1](*j[2]), jobs)):
            print(("ok   " if not why else "FAIL ") + name + (f"  {why}" if why else ""), flush=True)
            failed += bool(why)
    # alone: it counts cycles
    if sys.platform == "darwin" and not opts.no_programs:
        why = programs_job()
        print(("ok   " if not why else "FAIL ") + "json, pq and crypto print what LLVM's do" + (f"  {why}" if why else ""))
        jobs.append(None)
        failed += bool(why)
finally:
    for b in boxes.values(): subprocess.run(["docker", "rm", "-f", b], capture_output=True)
print(f"{len(jobs) - failed} of {len(jobs)} pass")
if not failed: shutil.rmtree(W, ignore_errors=True)
sys.exit(bool(failed))
