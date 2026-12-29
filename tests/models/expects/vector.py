"""Expected outputs of the Vector cases of SPEC-v1 (§7 vectors, §8 hardware intrinsics).
Loaded by tools/gen_case_expects.py, which calls `register`.

The lane models at the top of this file are the Python reference of every vector primitive.
They are written from the table of §7.1, lane by lane over Python integers, and share no
code with the compiler (`Clever/Prim/Vec.lean`). `tests/vec/gen.py` uses the same models
for its generated per-type programs. Nothing here is derived from `clever run`.
"""
import functools
import importlib.util
import pathlib
import random


def i8mm_records(n=10000):
    """Signed extrema, both accumulator wrap directions, every lane-pair basis, random."""
    out = []
    for acc in (0, 0x7fffffff, 0x80000000, 0xffffffff):
        for a, b in ((128, 128), (127, 127), (128, 127), (255, 1), (0, 255)):
            out.append(list(acc.to_bytes(4, "little") * 4) + [a] * 16 + [b] * 16)
    # Asymmetric values expose swapped rows/columns or a mistaken RHS interleave.
    out.append(list(range(48)))
    for i in range(16):
        for j in range(16):
            a, b = [0] * 16, [0] * 16
            a[i], b[j] = 128, 127
            out.append([0] * 16 + a + b)
    rng = random.Random(0x18AA)
    while len(out) < n:
        out.append([rng.randrange(256) for _ in range(48)])
    return out[:n]


def i8mm_result(inp, dot=False):
    """Independent signed integer arithmetic, reduced only at the final 32-bit result."""
    acc = [int.from_bytes(bytes(inp[4*i:4*i+4]), "little") for i in range(4)]
    a, b = [x if x < 128 else x - 256 for x in inp[16:32]], [x if x < 128 else x - 256 for x in inp[32:48]]
    result = []
    for lane in range(4):
        ai, bi, kmax = (4*lane, 4*lane, 4) if dot else (8*(lane//2), 8*(lane%2), 8)
        value = (acc[lane] + sum(a[ai+k] * b[bi+k] for k in range(kmax))) & 0xffffffff
        result.extend(value.to_bytes(4, "little"))
    return result


def aes_model():
    """tests/models/crypto/aes_model.py (FIPS 197, checked against its published vectors)."""
    path = pathlib.Path(__file__).resolve().parents[1] / "crypto" / "aes_model.py"
    spec = importlib.util.spec_from_file_location("aes_model", path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def mask(b):
    return (1 << b) - 1


def sgn(b, x):
    """The two's-complement value of a `b`-bit lane."""
    return x - (1 << b) if x >> (b - 1) else x


def rotl(b, x, k):
    k %= b
    return ((x << k) | (x >> (b - k))) & mask(b)


def sat(b, v):
    return max(-(1 << (b - 1)), min((1 << (b - 1)) - 1, v))


# lane functions: (bits, x, y) -> lane
BIN = {
    "+%": lambda b, x, y: (x + y) & mask(b),
    "-%": lambda b, x, y: (x - y) & mask(b),
    "*%": lambda b, x, y: (x * y) & mask(b),
    "&": lambda b, x, y: x & y,
    "|": lambda b, x, y: x | y,
    "^": lambda b, x, y: x ^ y,
    "eq": lambda b, x, y: mask(b) if x == y else 0,
    "lt": lambda b, x, y: mask(b) if x < y else 0,
    "mulHi": lambda b, x, y: (x * y) >> b,
    "mulHiDbl": lambda b, x, y: sat(b, (2 * sgn(b, x) * sgn(b, y)) >> b) & mask(b),
    "mulHiDblRound":
        lambda b, x, y: sat(b, (2 * sgn(b, x) * sgn(b, y) + (1 << (b - 1))) >> b) & mask(b),
}

# the lanewise functions added on 2026-11-14: signed comparison, minimum and maximum,
# saturating sum and difference (the `S` forms read the lanes as two's complement)
BIN.update({
    "ltS": lambda b, x, y: mask(b) if sgn(b, x) < sgn(b, y) else 0,
    "min": lambda b, x, y: min(x, y),
    "max": lambda b, x, y: max(x, y),
    "minS": lambda b, x, y: min(sgn(b, x), sgn(b, y)) & mask(b),
    "maxS": lambda b, x, y: max(sgn(b, x), sgn(b, y)) & mask(b),
    "addSat": lambda b, x, y: min(x + y, mask(b)),
    "subSat": lambda b, x, y: max(x - y, 0),
    "addSatS": lambda b, x, y: sat(b, sgn(b, x) + sgn(b, y)) & mask(b),
    "subSatS": lambda b, x, y: sat(b, sgn(b, x) - sgn(b, y)) & mask(b),
})

# reductions: (bits, lanes) -> scalar
RED = {
    "anyNonZero": lambda b, a: any(x != 0 for x in a),
    "allNonZero": lambda b, a: all(x != 0 for x in a),
    "orLanes": lambda b, a: functools.reduce(lambda r, x: r | x, a, 0),
    "maxLane": lambda b, a: max(a),
    "minLane": lambda b, a: min(a),
    "laneMask": lambda b, a: sum(1 << i for i, x in enumerate(a) if x >= 1 << (b - 1)),
}


def blend(b, m, x, y):
    """Bit by bit: the bit of `x` where the bit of `m` is set, else the bit of `y`."""
    return [(mi & xi) | ((mi ^ mask(b)) & yi) for mi, xi, yi in zip(m, x, y)]


# constant shifts: (bits, x, k) -> lane
SHIFT = {
    "<<": lambda b, x, k: (x << k) & mask(b),
    ">>": lambda b, x, k: x >> k,
    "sar": lambda b, x, k: (sgn(b, x) >> k) & mask(b),
    "rotl": rotl,
    "rotr": lambda b, x, k: rotl(b, x, b - k % b),
}


def vbin(op, b, a, c):
    return [BIN[op](b, x, y) for x, y in zip(a, c)]


def vshift(op, b, a, k):
    return [SHIFT[op](b, x, k) for x in a]


def vnot(b, a):
    return [x ^ mask(b) for x in a]


def vmulwide(a, c, hi):
    h = len(a) // 2
    base = h if hi else 0
    return [a[base + i] * c[base + i] for i in range(h)]


def shuffle(a, idx):
    return [a[i] for i in idx]


def shuffle2(a, c, idx):
    n = len(a)
    return [a[i] if i < n else c[i - n] for i in idx]


def to_bytes(b, v, be=False):
    out = []
    for x in v:
        out += list(x.to_bytes(b // 8, "big" if be else "little"))
    return out


def of_bytes(b, bs, be=False):
    k = b // 8
    return [int.from_bytes(bytes(bs[i:i + k]), "big" if be else "little")
            for i in range(0, len(bs), k)]


def vfrom(b1, a, b2):
    """`Vec<b2, M>.from(a)`: reinterpret the little-endian byte image."""
    return of_bytes(b2, to_bytes(b1, a))


def eor3(a, b, c):
    return [x ^ y ^ z for x, y, z in zip(a, b, c)]


def rax1(a, b):
    return [x ^ rotl(64, y, 1) for x, y in zip(a, b)]


def xar(a, b, k):
    return [rotl(64, x ^ y, 64 - k % 64) for x, y in zip(a, b)]


def bcax(a, b, c):
    return [x ^ (y & (z ^ mask(64))) for x, y, z in zip(a, b, c)]


def lcg_bytes(seed, n):
    """`n` deterministic pseudo-random bytes (a 64-bit LCG, high byte of each step)."""
    out, s = [], (seed * 0x9E3779B97F4A7C15 + 0x1234567) & mask(64)
    for _ in range(n):
        s = (s * 6364136223846793005 + 1442695040888963407) & mask(64)
        out.append(s >> 56)
    return out


def edges(b):
    """The edge lanes of SPEC-v1 §7.6: 0, 1, 2^b - 1, 2^(b-1) and its two neighbours."""
    h = 1 << (b - 1)
    return [0, 1, mask(b), h, h - 1, h + 1]


def edge_vec(b, n, r):
    e = edges(b)
    return [e[(r + i) % len(e)] for i in range(n)]


def register(m):
    Trap, Out, OOB, OVF = m.Trap, m.Out, m.OOB, m.OVF
    add, mul = m.add, m.mul
    CASE = m.CASE
    M32, M64 = mask(32), mask(64)

    # Small committed goldens; tests/hw/i8mm.py also sweeps every basis pair.
    all_recs = i8mm_records(320)
    recs = all_recs[:21] + all_recs[277:304]
    CASE["simd_i8mm"] = [
        ("tile", lambda out, inp: Out(None, ("out", i8mm_result(inp))), [[[0]*16, r] for r in recs]),
        ("dot16", lambda out, inp: Out(None, ("out", i8mm_result(inp, True))), [[[0]*16, r] for r in recs]),
    ]

    def ld(buf, off, b, n, be=False):
        k = b // 8
        if off > len(buf) or n * k > len(buf) - off:
            raise Trap(OOB)
        return of_bytes(b, buf[off:off + n * k], be)

    def st(buf, off, b, v, be=False):
        k = b // 8
        if off > len(buf) or len(v) * k > len(buf) - off:
            raise Trap(OOB)
        buf[off:off + len(v) * k] = to_bytes(b, v, be)

    def lde(s, i, n):
        if i > len(s) or n > len(s) - i:
            raise Trap(OOB)
        return list(s[i:i + n])

    def ste(s, i, v):
        if i > len(s) or len(v) > len(s) - i:
            raise Trap(OOB)
        s[i:i + len(v)] = v

    # ------------------------------------------------------------------ vec_ops

    def cons32(out, x, y):
        out = list(out)
        st(out, 0, 32, [x, y, 7, (x + y) & M32])
        st(out, 16, 32, [y] * 4)
        return Out(None, ("out", out))

    def table(b, n, ops):
        """A function `(out, inp)`: load `a`, `b` (n lanes of b bits) from `inp` and store
        `f(a, b)` for every `(f, bits)` of `ops` at consecutive offsets of the result size."""
        def f(out, inp):
            out = list(out)
            size = b * n // 8
            a = ld(inp, 0, b, n)
            c = ld(inp, size, b, n)
            off = 0
            for g, rb in ops:
                r = g(a, c)
                st(out, off, rb, r)
                off += len(r) * rb // 8
            return Out(None, ("out", out))
        return f

    def B(op, b):
        return (lambda a, c: vbin(op, b, a, c), b)

    def S(op, b, k):
        return (lambda a, c: vshift(op, b, a, k), b)

    arith32 = table(32, 4, [B("+%", 32), B("-%", 32), B("*%", 32)])
    bits32 = table(32, 4, [B("&", 32), B("|", 32), B("^", 32), (lambda a, c: vnot(32, a), 32)])
    cmp32 = table(32, 4, [B("eq", 32), B("lt", 32)])
    mul32 = table(32, 4, [B("mulHi", 32), (lambda a, c: vmulwide(a, c, False), 64),
                          (lambda a, c: vmulwide(a, c, True), 64),
                          B("mulHiDbl", 32), B("mulHiDblRound", 32)])
    shuf32 = table(32, 4, [(lambda a, c: shuffle(a, [3, 3, 0, 1]), 32),
                           (lambda a, c: shuffle2(a, c, [0, 4, 1, 5]), 32),
                           (lambda a, c: shuffle2(a, c, [7, 7, 2, 2]), 32),
                           (lambda a, c: shuffle(a, [0, 1, 2, 3]), 32)])

    def shift32(out, inp):
        out = list(out)
        a = ld(inp, 0, 32, 4)
        for off, (op, k) in enumerate([("<<", 5), (">>", 9), ("rotl", 7), ("rotr", 13),
                                       ("sar", 4), ("<<", 0), ("sar", 31), ("rotl", 16),
                                       ("rotr", 0), (">>", 31)]):
            st(out, 16 * off, 32, vshift(op, 32, a, k))
        return Out(None, ("out", out))

    def lane32(inp, x):
        a = ld(inp, 0, 32, 4)
        w = list(a)
        w[1] = x
        return (a[3] + w[1] * 3 + a[0]) & M32

    def with_lane32(out, inp, x):
        out = list(out)
        a = ld(inp, 0, 32, 4)
        a[0] = x
        a[3] = 9
        st(out, 0, 32, a)
        return Out(None, ("out", out))

    def sel32(out, inp, c):
        out = list(out)
        a = ld(inp, 0, 32, 4)
        b = ld(inp, 16, 32, 4)
        st(out, 0, 32, a if c else b)
        st(out, 16, 32, a if a[0] < b[0] else b)
        return Out(None, ("out", out))

    def sha3(out, inp):
        out = list(out)
        a, b, c = ld(inp, 0, 64, 2), ld(inp, 16, 64, 2), ld(inp, 32, 64, 2)
        for i, r in enumerate([eor3(a, b, c), rax1(a, b), xar(a, b, 0), xar(a, b, 1),
                               xar(a, b, 63), bcax(a, b, c)]):
            st(out, 16 * i, 64, r)
        return Out(None, ("out", out))

    ops8 = table(8, 16, [B("+%", 8), B("-%", 8), B("*%", 8), S("<<", 8, 3), S(">>", 8, 3),
                         S("rotl", 8, 1), S("rotr", 8, 3), S("sar", 8, 7), B("eq", 8),
                         B("lt", 8), B("mulHi", 8), (lambda a, c: vmulwide(a, c, False), 16),
                         (lambda a, c: vmulwide(a, c, True), 16),
                         (lambda a, c: vnot(8, a), 8)])
    ops16 = table(16, 8, [B("+%", 16), B("-%", 16), B("*%", 16), S("<<", 16, 9),
                          S(">>", 16, 15), S("rotl", 16, 8), S("sar", 16, 1), B("eq", 16),
                          B("lt", 16), B("mulHi", 16),
                          (lambda a, c: vmulwide(a, c, False), 32),
                          (lambda a, c: vmulwide(a, c, True), 32),
                          B("mulHiDbl", 16), B("mulHiDblRound", 16)])
    ops64 = table(64, 2, [B("+%", 64), B("-%", 64), B("*%", 64), S("<<", 64, 63),
                          S(">>", 64, 33), S("rotl", 64, 45), S("sar", 64, 63), B("eq", 64),
                          B("lt", 64), (lambda a, c: shuffle(a, [1, 0]), 64),
                          (lambda a, c: shuffle2(a, c, [3, 0]), 64),
                          (lambda a, c: [a[1], c[0]], 64)])
    wide256 = table(32, 8, [B("+%", 32),
                            (lambda a, c: vshift("rotl", 32, vbin("^", 32, a, c), 12), 32),
                            (lambda a, c: vmulwide(a, c, False), 64),
                            (lambda a, c: vmulwide(a, c, True), 64),
                            (lambda a, c: shuffle(a, [7, 6, 5, 4, 3, 2, 1, 0]), 32),
                            B("mulHiDblRound", 32), B("mulHi", 32),
                            (lambda a, c: shuffle2(a, c, [0, 8, 1, 9, 2, 10, 3, 11]), 32)])
    wide512 = table(64, 8, [B("+%", 64), B("*%", 64), S("rotr", 64, 19), B("lt", 64),
                            (lambda a, c: vbin("mulHiDbl", 16, vfrom(64, a, 16),
                                               vfrom(64, c, 16)), 16),
                            (lambda a, c: shuffle(vfrom(64, a, 8), list(range(63, -1, -1))), 8)])

    def pairs(b, n, seeds, nedge=6):
        """Input buffers holding two vectors: random ones, then the edge lanes in every
        position of both operands."""
        size = b * n // 8
        out = [lcg_bytes(s, 2 * size) for s in seeds]
        for i in range(nedge):
            for j in range(nedge):
                out.append(to_bytes(b, edge_vec(b, n, i)) + to_bytes(b, edge_vec(b, n, j)))
        return out

    def calls(outlen, inputs):
        return [[[0] * outlen, inp] for inp in inputs]

    p32 = pairs(32, 4, [1, 2, 3])
    CASE["vec_ops"] = [
        ("cons32", cons32, [[[0] * 32, 1, 2], [[0] * 32, M32, M32], [[9] * 40, 0x80000000, 5],
                            [[0] * 31, 1, 2], [[0] * 15, 1, 2]]),
        ("arith32", arith32, calls(48, p32) + [[[0] * 47, p32[0]], [[0] * 48, p32[0][:31]]]),
        ("bits32", bits32, calls(64, p32[:8])),
        ("shift32", shift32, calls(160, p32[:9])),
        ("cmp32", cmp32, calls(32, p32)),
        ("mul32", mul32, calls(80, p32)),
        ("lane32", lane32, [[p32[0], 5], [p32[1], M32], [p32[4], 0x55555556]]),
        ("withLane32", with_lane32, [[[0] * 16, p32[0], 5], [[0] * 16, p32[1], M32]]),
        ("shuf32", shuf32, calls(64, p32[:4])),
        ("sel32", sel32, [[[0] * 32, p32[0], True], [[0] * 32, p32[0], False],
                          [[0] * 32, p32[2], True], [[0] * 32, p32[5], False]]),
        ("sha3", sha3, calls(96, [lcg_bytes(s, 48) for s in (11, 12, 13)] +
                             [[0xFF] * 48, [0] * 16 + [0xFF] * 16 + [0x80] * 16])),
        ("ops8", ops8, calls(224, pairs(8, 16, [21, 22]))),
        ("ops16", ops16, calls(224, pairs(16, 8, [31, 32]))),
        ("ops64", ops64, calls(192, pairs(64, 2, [41, 42]))),
        ("wide256", wide256, calls(256, pairs(32, 8, [51, 52], 3))),
        ("wide512", wide512, calls(384, pairs(64, 8, [61, 62], 3))),
    ]

    # ------------------------------------------------------------------ vec_mem

    def load32(inp, off):
        v = ld(inp, off, 32, 4)
        return v[0] ^ rotl(32, v[1], 8) ^ rotl(32, v[2], 16) ^ rotl(32, v[3], 24)

    def copy_le(out, inp, off):
        out = list(out)
        st(out, off, 8, ld(inp, off, 8, 16))
        return Out(None, ("out", out))

    def swap16(out, inp, off):
        out = list(out)
        st(out, off, 16, ld(inp, off, 16, 8, True))
        return Out(None, ("out", out))

    def swap32(out, inp, off):
        out = list(out)
        st(out, off, 32, ld(inp, off, 32, 4), True)
        return Out(None, ("out", out))

    def swap64(out, inp, o1, o2):
        out = list(out)
        st(out, o2, 64, ld(inp, o1, 64, 2, True))
        return Out(None, ("out", out))

    def be8(out, inp):
        out = list(out)
        st(out, 0, 8, ld(inp, 0, 8, 16, True), True)
        return Out(None, ("out", out))

    def be256(out, inp, off):
        out = list(out)
        st(out, 0, 64, ld(inp, off, 64, 4, True))
        st(out, 32, 32, ld(inp, off, 32, 8), True)
        return Out(None, ("out", out))

    def elems32(out, s, i, j):
        out = list(out)
        v = lde(s, i, 4)
        ste(out, j, [(x + 1) & M32 for x in v])
        return Out(None, ("out", out))

    def elems64(out, s, i):
        out = list(out)
        ste(out, i, shuffle(lde(s, i, 4), [3, 2, 1, 0]))
        return Out(None, ("out", out))

    def elems8(out, s, i):
        out = list(out)
        ste(out, i, lde(s, i, 16))
        return Out(None, ("out", out))

    def fixed(x, off):
        buf = [0] * 40
        st(buf, 0, 32, [x] * 4)
        st(buf, 24, 32, [1, 2, 3, 4])
        st(buf, off, 32, ld(buf, 0, 32, 4), True)
        v = ld(buf, 24, 32, 4)
        w = ld(buf, 8, 32, 4)
        return (v[0] + v[3] + w[0] + w[2]) & M32

    def fixed_words(x, i):
        ws = [1, 2, 3, 4, 5, 6]
        v = lde(ws, i, 2)
        ste(ws, 4, [(y + x) & M64 for y in v])
        return ws[4] ^ ws[5] ^ ws[0]

    def sub(buf, o, n):
        if o > len(buf) or n > len(buf) - o:
            raise Trap(OOB)
        return buf[o:o + n]

    def via_sub(out, inp, o, n, off):
        out = list(out)
        v = ld(sub(inp, o, n), off, 8, 16)
        window = sub(out, o, n)
        st(window, off, 8, v)
        out[o:o + n] = window
        return Out(None, ("out", out))

    def order(out, start):
        out = list(out)
        c = add(64, start, 1)
        v0 = c
        c = add(64, c, 1)
        v1 = c
        c = add(64, c, 1)
        st(out, c, 64, [v0, v1])
        return Out(c, ("out", out))

    def off_traps(out, a, b):
        out = list(out)
        st(out, add(64, a, b), 8, [1] * 16)
        return Out(None, ("out", out))

    R40 = lcg_bytes(71, 40)
    R80 = lcg_bytes(72, 80)
    W8 = [1, 0xFFFFFFFF, 3, 0x80000000, 5, 6, 7, 8]
    Q6 = [1, M64, 3, 1 << 63, 5, 6]
    offs = [0, 1, 2, 3, 24]
    CASE["vec_mem"] = [
        ("load32", load32, [[R40, o] for o in offs + [25, 40, 41, M64]] + [[[], 0], [R40[:15], 0]]),
        ("copyLe", copy_le, [[[0] * 40, R40, o] for o in offs + [25, M64]] +
                            [[[0] * 20, R40, 3], [[0] * 20, R40, 4], [[0] * 20, R40, 5]]),
        ("swap16", swap16, [[[0] * 40, R40, o] for o in offs + [25]]),
        ("swap32", swap32, [[[0] * 40, R40, o] for o in offs + [25]]),
        ("swap64", swap64, [[[0] * 40, R40, 0, 24], [[7] * 40, R40, 24, 1], [[0] * 40, R40, 3, 2],
                            [[0] * 40, R40, 25, 0], [[0] * 40, R40, 0, 25]]),
        ("be8", be8, [[[0] * 16, R40]]),
        ("be256", be256, [[[0] * 64, R80, o] for o in [0, 1, 2, 3, 48, 49]] + [[[0] * 63, R80, 0]]),
        ("elems32", elems32, [[[0] * 8, W8, 0, 0], [[0] * 8, W8, 4, 4], [[0] * 8, W8, 1, 3],
                              [[0] * 8, W8, 5, 0], [[0] * 8, W8, 0, 5], [[0] * 8, W8, M64, 0],
                              [[0] * 3, W8, 0, 0], [[0] * 8, W8, 8, 0]]),
        ("elems64", elems64, [[[0] * 6, Q6, 0], [[0] * 6, Q6, 2], [[0] * 6, Q6, 3]]),
        ("elems8", elems8, [[[0] * 40, R40, 0], [[0] * 40, R40, 24], [[0] * 40, R40, 25]]),
        ("fixed", fixed, [[5, 0], [0xDEADBEEF, 8], [7, 12], [7, 24], [7, 25], [7, M64]]),
        ("fixedWords", fixed_words, [[10, 0], [M64, 3], [1, 4], [1, 5], [1, M64]]),
        ("viaSub", via_sub, [[[0] * 40, R40, 0, 40, 0], [[0] * 40, R40, 4, 20, 4],
                             [[0] * 40, R40, 4, 20, 5], [[0] * 40, R40, 30, 11, 0],
                             [[0] * 40, R40, 24, 16, 0], [[0] * 30, R40, 20, 16, 0],
                             [[0] * 40, R40, 41, 0, 0]]),
        ("order", order, [[[0] * 40, 0], [[0] * 40, 21], [[0] * 40, 22], [[0] * 40, M64 - 2],
                          [[0] * 40, M64 - 1], [[0] * 40, M64]]),
        ("offTraps", off_traps, [[[0] * 20, 1, 3], [[0] * 20, 2, 3], [[0] * 20, M64, 1]]),
    ]

    # ------------------------------------------------------------------ vec_arrays

    def quarter(a, b, c, d):
        a = vbin("+%", 32, a, b)
        d = vshift("rotl", 32, vbin("^", 32, d, a), 16)
        c = vbin("+%", 32, c, d)
        b = vshift("rotl", 32, vbin("^", 32, b, c), 12)
        a = vbin("+%", 32, a, b)
        d = vshift("rotl", 32, vbin("^", 32, d, a), 8)
        c = vbin("+%", 32, c, d)
        b = vshift("rotl", 32, vbin("^", 32, b, c), 7)
        return a, b, c, d

    def quarters(out, inp, rounds):
        out = list(out)
        s = [ld(inp, 16 * i, 32, 4) for i in range(4)]
        for _ in range(rounds):
            s = quarter(*s)
        for i in range(4):
            st(out, 16 * i, 32, s[i])
        return Out(None, ("out", out))

    def state(out, inp, i, j):
        out = list(out)
        s = [ld(inp, 16 * k, 32, 4) for k in range(4)]
        s[0] = vbin("+%", 32, s[0], s[1])
        if i >= 4 or j >= 4:
            raise Trap(OOB)
        s[i] = vbin("^", 32, s[i], s[j])
        s[2], s[3] = s[3], s[2]
        for k in range(4):
            st(out, 16 * k, 32, s[k])
        return Out(None, ("out", out))

    def sum_lanes(inp, i):
        mm = [ld(inp, 0, 64, 2), ld(inp, 16, 64, 2)]
        mm.append(vbin("+%", 64, mm[0], mm[1]))
        if i >= 3:
            raise Trap(OOB)
        return (mm[i][0] + mm[i][1]) & M64

    def pick(out, inp, k):
        out = list(out)
        a, b = ld(inp, 0, 16, 8), ld(inp, 16, 16, 8)
        r = vbin("+%", 16, a, b) if k < 2 else vbin("-%", 16, a, b)
        if k == 0:
            pass
        elif k == 1:
            r = vbin("^", 16, r, a)
        elif k == 2:
            r = vnot(16, r)
        else:
            r = a if k == 3 else b
        st(out, 0, 16, r)
        return Out(None, ("out", out))

    R64 = lcg_bytes(81, 64)
    CASE["vec_arrays"] = [
        ("quarters", quarters, [[[0] * 64, R64, r] for r in (0, 1, 2, 20)] +
                               [[[0] * 64, R64[:63], 1], [[0] * 63, R64, 1]]),
        ("state", state, [[[0] * 64, R64, i, j] for i, j in
                          [(0, 0), (1, 2), (3, 0), (2, 3), (4, 0), (0, 4), (M64, 0)]]),
        ("sumLanes", sum_lanes, [[R64, i] for i in (0, 1, 2, 3, M64)]),
        ("pick", pick, [[[0] * 16, R64, k] for k in (0, 1, 2, 3, 4, M32)]),
    ]

    # ------------------------------------------------------------------ vec_from

    def from_fn(b1, b2):
        def f(out, s):
            out = list(out)
            ste(out, 0, vfrom(b1, lde(s, 0, 128 // b1), b2))
            return Out(None, ("out", out))
        return f

    def wide(out, s):
        out = list(out)
        ste(out, 0, vfrom(16, lde(s, 0, 16), 64))
        ste(out, 4, vfrom(16, lde(s, 0, 32), 64))
        return Out(None, ("out", out))

    def lanes(b, seed, n):
        return of_bytes(b, lcg_bytes(seed, n * b // 8))

    cs = []
    for b1 in (8, 16, 32, 64):
        for b2 in (8, 16, 32, 64):
            if b1 != b2:
                n1, n2 = 128 // b1, 128 // b2
                cs.append((f"from{b1}to{b2}", from_fn(b1, b2),
                           [[[0] * n2, lanes(b1, 90 + b1 + b2, n1)],
                            [[0] * n2, edge_vec(b1, n1, 1)],
                            [[0] * n2, list(range(1, n1 + 1))],
                            [[0] * (n2 - 1), list(range(1, n1 + 1))],
                            [[0] * n2, list(range(1, n1))]]))
    cs.append(("wide", wide, [[[0] * 12, lanes(16, 99, 32)], [[0] * 12, lanes(16, 98, 31)],
                              [[0] * 11, lanes(16, 97, 32)]]))
    CASE["vec_from"] = cs

    # ------------------------------------------------------------------ vec_lookup

    def lookup(t, ix):
        """`lookup64`: table lane `ix[j]`, or 0 for an index of 64 or more."""
        return [t[k] if k < 64 else 0 for k in ix]

    def lookup_fn(n):
        def f(out, table, idx):
            out = list(out)
            ste(out, 0, lookup(lde(table, 0, 64), lde(idx, 0, n)))
            return Out(None, ("out", out))
        return f

    ALPHA = list(b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/")

    def alphabet(out, idx):
        out = list(out)
        ste(out, 0, lookup(ALPHA, [k & 63 for k in lde(idx, 0, 16)]))
        return Out(None, ("out", out))

    def twice(out, table, idx):
        out = list(out)
        t = lde(table, 0, 64)
        ste(out, 0, lookup(t, lookup(t, lde(idx, 0, 16))))
        return Out(None, ("out", out))

    def idx_edges(n, r):
        # every boundary of the table: 0, 63, 64, 65, 127, 128, 255, and in-range values
        e = [0, 1, 62, 63, 64, 65, 127, 128, 255, 31, 32, 33]
        return [e[(r + 5 * i) % len(e)] for i in range(n)]

    tab1 = lcg_bytes(41, 64)
    tab2 = [(63 - i) for i in range(64)]        # in range: `twice` stays inside the table
    tab3 = [(i * 5 + 61) % 256 for i in range(64)]  # some entries are 64 or more
    cs = []
    for n, name in ((16, "from64x16"), (32, "from64x32"), (64, "from64x64")):
        cs.append((name, lookup_fn(n), [
            [[0] * n, tab1, lcg_bytes(50 + n, n)],
            [[0] * n, tab1, idx_edges(n, 0)],
            [[0] * n, tab3, idx_edges(n, 3)],
            [[0] * n, tab2, [k % 64 for k in lcg_bytes(60 + n, n)]],
            [[0] * (n + 3), tab1 + [9, 9], lcg_bytes(70 + n, n + 1)],
            [[0] * (n - 1), tab1, lcg_bytes(80 + n, n)],      # out too short
            [[0] * n, tab1[:63], lcg_bytes(90 + n, n)],       # table too short
            [[0] * n, tab1, lcg_bytes(95 + n, n - 1)],        # indices too short
        ]))
    cs.append(("alphabet", alphabet, [
        [[0] * 16, list(range(16))], [[0] * 16, list(range(48, 64))],
        [[0] * 16, lcg_bytes(7, 16)], [[0] * 16, idx_edges(16, 1)], [[0] * 15, lcg_bytes(8, 16)]]))
    cs.append(("twice", twice, [
        [[0] * 16, tab2, lcg_bytes(11, 16)], [[0] * 16, tab3, idx_edges(16, 2)],
        [[0] * 16, tab1, lcg_bytes(12, 16)], [[0] * 16, tab3, lcg_bytes(13, 16)]]))
    def small_fn(tn, n):
        def f(out, table, idx):
            out = list(out)
            t = lde(table, 0, tn)
            ste(out, 0, [t[k] if k < tn else 0 for k in lde(idx, 0, n)])
            return Out(None, ("out", out))
        return f

    def nibble_class(out, inp):
        out = list(out)
        t = [1, 1, 1, 1, 1, 1, 1, 1, 230, 174, 186, 186, 1, 1, 1, 1]
        ste(out, 0, [t[x >> 4] for x in lde(inp, 0, 16)])
        return Out(None, ("out", out))

    def small_edges(tn, n, r):
        e = [0, 1, tn - 1, tn, tn + 1, 2 * tn - 1, 2 * tn, 127, 128, 255, tn // 2, 3]
        return [e[(r + 7 * i) % len(e)] for i in range(n)]

    for name, tn, n in (("small16", 16, 16), ("small16wide", 16, 64), ("small32", 32, 32)):
        tab = lcg_bytes(100 + tn + n, tn)
        cs.append((name, small_fn(tn, n), [
            [[0] * n, tab, lcg_bytes(110 + n, n)],
            [[0] * n, tab, small_edges(tn, n, 0)],
            [[0] * n, tab, small_edges(tn, n, 5)],
            [[0] * n, tab, [k % tn for k in lcg_bytes(120 + n, n)]],
            [[0] * n, tab[:tn - 1], lcg_bytes(130 + n, n)],   # table too short
            [[0] * (n - 1), tab, lcg_bytes(140 + n, n)],      # out too short
        ]))
    cs.append(("nibbleClass", nibble_class, [
        [[0] * 16, list(range(0, 256, 16))], [[0] * 16, lcg_bytes(150, 16)],
        [[0] * 16, [0x7F, 0x80, 0xBF, 0xC0, 0xC1, 0xC2, 0xDF, 0xE0, 0xED, 0xEF, 0xF0, 0xF4, 0xF5, 0xFF, 0, 0x41]]]))
    LUT16 = [201, 17, 0, 255, 3, 99, 128, 64, 7, 250, 31, 1, 77, 190, 5, 222]
    LUT32 = [(9 * (k + 1)) & 255 for k in range(28)] + [5, 14, 23, 32]
    LUT64 = (list(range(255, 239, -1)) + list(range(16))
           + [128, 64, 32, 16, 8, 4, 2, 1, 129, 65, 33, 17, 9, 5, 3, 0]
           + list(range(100, 115)) + [200])

    def look(t, ix):
        return [t[k] if k < len(t) else 0 for k in ix]

    def const_tables(out, idx):
        out = list(out)
        i = lde(idx, 0, 64)
        ste(out, 0, look(LUT16, i))
        ste(out, 64, look(LUT32, i))
        ste(out, 128, look(LUT64, i))
        j = i[:16]
        ste(out, 192, look(LUT16, [x >> 4 for x in j]))
        ste(out, 208, look([a ^ x for a, x in zip(LUT16, j)], j))
        return Out(None, ("out", out))

    def pick_table(out, idx, which):
        out = list(out)
        i = lde(idx, 0, 16)
        t = list(range(1, 17))
        if which != 0:
            t = list(range(116, 100, -1))
        ste(out, 0, look(t, i))
        u = list(range(31, 47)) if which == 2 else list(range(61, 77))
        ste(out, 16, look(u, i))
        return Out(None, ("out", out))

    cs.append(("constTables", const_tables,
               [[[0] * 224, list(range(b, b + 64))] for b in (0, 64, 128, 192)] + [
        [[0] * 224, lcg_bytes(160, 64)], [[0] * 224, [15, 16, 31, 32, 63, 64, 127, 128] * 8],
        [[0] * 223, lcg_bytes(161, 64)], [[0] * 224, lcg_bytes(162, 63)]]))
    cs.append(("pickTable", pick_table, [
        [[0] * 32, list(range(16)), 0], [[0] * 32, list(range(16)), 1],
        [[0] * 32, list(range(16)), 2], [[0] * 32, [3, 15, 16, 17, 255, 0, 128, 14] * 2, 2],
        [[0] * 32, lcg_bytes(163, 16), 1], [[0] * 31, lcg_bytes(164, 16), 0]]))
    CASE["vec_lookup"] = cs

    # ------------------------------------------------------------------ vec_tbl16, sec_tbl16

    def t16(t, ix):
        """`tbl16`: table lane `ix[j]`, or 0 for an index of 16 or more."""
        return [t[k] if k < 16 else 0 for k in ix]

    def tbl_one(out, table, idx):
        out = list(out)
        ste(out, 0, t16(lde(table, 0, 16), lde(idx, 0, 16)))
        return Out(None, ("out", out))

    def tbl_sweep(out, table):
        out, t = list(out), lde(table, 0, 16)
        for v in range(256):
            ste(out, 16 * v, t16(t, [(37 * j + v) & 255 for j in range(16)]))
        return Out(None, ("out", out))

    def tbl_const(out):
        out = list(out)
        for v in range(256):
            ste(out, 16 * v, t16(LUT16, [v] * 16))
        return Out(None, ("out", out))

    def tbl_aliased(out, inp):
        out, x = list(out), lde(inp, 0, 16)
        v = t16(x, x)
        w = t16(v, [k & 15 for k in x])
        ste(out, 0, t16(w, [a ^ b for a, b in zip(v, w)]))
        return Out(None, ("out", out))

    def tbl_wide(out, inp):
        out = list(out)
        v = [x ^ 5 for x in lde(inp, 0, 32)]
        lo, hi = v[:16], v[16:]
        ste(out, 0, t16(lo, hi) + t16(hi, [x >> 4 for x in lo]))
        return Out(None, ("out", out))

    def eor_lit(a):
        return (a ^ 0xFFFF ^ 1) ^ (7 ^ a ^ 1 << 63)

    def eor_vec(out, inp):
        out, x = list(out), lde(inp, 0, 6)
        ste(out, 0, eor3(x[0:2], x[2:4], x[4:6]))
        return Out(None, ("out", out))

    TBLS = [lcg_bytes(200 + k, 16) for k in range(3)]
    E16 = [0, 1, 14, 15, 16, 17, 31, 32, 127, 128, 129, 143, 144, 240, 254, 255]
    U3 = [0x0123456789ABCDEF, M64, 1 << 63, 0, 0xFEDCBA9876543210, 42]
    CASE["vec_tbl16"] = [
        ("one", tbl_one, [[[0] * 16, t, ix] for t in TBLS for ix in (E16, lcg_bytes(210, 16))] + [
            [[0] * 18, TBLS[0] + [9], list(range(15, -1, -1)) + [7]],
            [[0] * 15, TBLS[0], E16], [[0] * 16, TBLS[0][:15], E16], [[0] * 16, TBLS[0], E16[:15]]]),
        ("sweep", tbl_sweep, [[[0] * 4096, TBLS[0]], [[0] * 4096, [(k * 17 + 255) & 255 for k in range(16)]]]),
        ("sweepConst", tbl_const, [[[0] * 4096]]),
        ("disagree", lambda t, i: 0, [[t, lcg_bytes(220 + k, 16)] for k, t in enumerate(TBLS)]),
        ("aliased", tbl_aliased, [[[0] * 16, x] for x in (list(range(16)), [15 - k for k in range(16)],
                                  [(7 * k + 3) % 20 for k in range(16)], lcg_bytes(230, 16))]),
        ("wide", tbl_wide, [[[0] * 32, lcg_bytes(240 + k, 32)] for k in range(2)]
            + [[[0] * 32, [(11 * k) % 19 for k in range(32)]]]),
        ("eor", lambda a, b, c: a ^ b ^ c, [[0, 0, 0], [M64, 1, 2], [U3[0], U3[4], U3[2]], [M64, M64, M64]]),
        ("eorLit", eor_lit, [[0], [M64], [U3[0]]]),
        ("eorVec", eor_vec, [[[0, 0], U3], [[0, 0], U3[::-1]], [[0, 0], U3[:5]]]),
    ]

    def sec_tbl(t, i, out):
        return Out(None, ("out", t16(t, i)))

    def sec_sbox4(x, out):
        t = [12, 5, 6, 11, 9, 0, 10, 13, 3, 14, 15, 8, 4, 7, 1, 2]
        return Out(None, ("out", [t[b & 15] | t[b >> 4] << 4 for b in x]))

    def vec64(b):
        return of_bytes(64, b)

    def sec_eor(a, b, c, out):
        return Out(None, ("out", to_bytes(64, eor3(vec64(a), vec64(b), vec64(c)))))

    def sec_keccak(a, b, c, out):
        x, y, z = vec64(a), vec64(b), vec64(c)
        r = rax1(x, y) + xar(x, y, 13) + bcax(x, y, z)
        return Out(None, ("out", to_bytes(64, r)))

    Z16 = [0] * 16
    BOTH = [[t, ix, Z16] for t in TBLS for ix in (E16, lcg_bytes(250, 16))]
    CASE["sec_tbl16"] = [
        ("tblBoth", sec_tbl, BOTH),
        ("sbox4", sec_sbox4, [[lcg_bytes(260, 16), Z16], [E16, Z16]]),
        ("secretTable", sec_tbl, BOTH),
        ("oneLane", lambda t, k: t16(t, [k])[0], [[TBLS[0], k] for k in (0, 7, 15, 16, 128, 255)]),
        ("declassified", lambda t, k: t16(t, [k])[0], [[TBLS[1], k] for k in (0, 9, 15, 16, 143, 255)]),
        ("eorScalar", lambda a, b, c: a ^ b ^ c, [[1, 2, 4], [M64, U3[0], U3[4]]]),
        ("eorVec", sec_eor, [[lcg_bytes(270, 16), lcg_bytes(271, 16), lcg_bytes(272, 16), Z16]]),
        ("keccakOps", sec_keccak, [[lcg_bytes(273, 16), lcg_bytes(274, 16), lcg_bytes(275, 16), [0] * 48]]),
    ]

    # ------------------------------------------------------------------ vec_interleave

    def split3(a, b, c, inp):
        w = lde(inp, 0, 48)
        a, b, c = list(a), list(b), list(c)
        ste(a, 0, w[0::3])
        ste(b, 0, w[1::3])
        ste(c, 0, w[2::3])
        return Out(None, ("a", a), ("b", b), ("c", c))

    def join4(out, a, b, c, d):
        out = list(out)
        vs = [lde(a, 0, 16), lde(b, 0, 16), lde(c, 0, 16), lde(d, 0, 16)]
        ste(out, 0, [vs[j % 4][j // 4] for j in range(64)])
        return Out(None, ("out", out))

    def regroup(out, inp, off):
        out = list(out)
        w = ld(inp, off, 8, 48)
        x, y, z = w[0::3], w[1::3], w[2::3]
        q = [p ^ r ^ t for p, r, t in zip(x, y, z)]
        st(out, 0, 8, [v for i in range(16) for v in (x[i], y[i], z[i], q[i])])
        return Out(None, ("out", out))

    def add48(out, a, b):
        out = list(out)
        ste(out, 0, [(p + r) & 255 for p, r in zip(lde(a, 0, 48), lde(b, 0, 48))])
        return Out(None, ("out", out))

    def split4(a, b, c, d, inp):
        w = lde(inp, 0, 64)
        a, b, c, d = list(a), list(b), list(c), list(d)
        ste(a, 0, w[0::4])
        ste(b, 0, w[1::4])
        ste(c, 0, w[2::4])
        ste(d, 0, w[3::4])
        return Out(None, ("a", a), ("b", b), ("c", c), ("d", d))

    def join3(out, a, b, c):
        out = list(out)
        vs = [lde(a, 0, 16), lde(b, 0, 16), lde(c, 0, 16)]
        ste(out, 0, [vs[j % 3][j // 3] for j in range(48)])
        return Out(None, ("out", out))

    def regroup43(out, inp, off):
        out = list(out)
        w = ld(inp, off, 8, 64)
        x, y, z, q = w[0::4], w[1::4], w[2::4], w[3::4]
        st(out, 0, 8, [v for i in range(16)
                       for v in (x[i] ^ q[i], (y[i] + q[i]) & 255, z[i])])
        return Out(None, ("out", out))

    def round_trips(inp):
        ld(inp, 0, 8, 64)
        ld(inp, 16, 8, 48)
        return Out(1)

    z16 = [0] * 16
    CASE["vec_interleave"] = [
        ("split3", split3, [
            [z16, z16, z16, list(range(48))],
            [z16, z16, z16, lcg_bytes(21, 48)],
            [[0] * 17, [0] * 18, [0] * 19, lcg_bytes(22, 50)],
            [z16, z16, z16, lcg_bytes(23, 47)],          # input too short
            [z16, [0] * 15, z16, lcg_bytes(24, 48)],     # a result too short
        ]),
        ("join4", join4, [
            [[0] * 64, list(range(16)), list(range(16, 32)), list(range(32, 48)), list(range(48, 64))],
            [[0] * 64, lcg_bytes(31, 16), lcg_bytes(32, 16), lcg_bytes(33, 16), lcg_bytes(34, 16)],
            [[0] * 66, lcg_bytes(35, 17), lcg_bytes(36, 16), lcg_bytes(37, 20), lcg_bytes(38, 16)],
            [[0] * 63, lcg_bytes(31, 16), lcg_bytes(32, 16), lcg_bytes(33, 16), lcg_bytes(34, 16)],
            [[0] * 64, lcg_bytes(31, 16), lcg_bytes(32, 15), lcg_bytes(33, 16), lcg_bytes(34, 16)],
        ]),
        ("regroup", regroup, [
            [[0] * 64, lcg_bytes(41, 48), 0], [[0] * 64, lcg_bytes(42, 60), 12],
            [[0] * 70, lcg_bytes(43, 49), 1], [[0] * 64, lcg_bytes(44, 60), 13],
            [[0] * 63, lcg_bytes(45, 48), 0],
        ]),
        ("add48", add48, [
            [[0] * 48, lcg_bytes(51, 48), lcg_bytes(52, 48)],
            [[0] * 48, [255] * 48, list(range(48))],
            [[0] * 48, lcg_bytes(53, 48), lcg_bytes(54, 47)],
        ]),
        ("split4", split4, [
            [z16, z16, z16, z16, list(range(64))],
            [z16, z16, z16, z16, lcg_bytes(61, 64)],
            [[0] * 17, [0] * 18, [0] * 19, [0] * 20, lcg_bytes(62, 67)],
            [z16, z16, z16, z16, lcg_bytes(63, 63)],          # input too short
            [z16, z16, z16, [0] * 15, lcg_bytes(64, 64)],     # a result too short
        ]),
        ("join3", join3, [
            [[0] * 48, list(range(16)), list(range(16, 32)), list(range(32, 48))],
            [[0] * 48, lcg_bytes(71, 16), lcg_bytes(72, 16), lcg_bytes(73, 16)],
            [[0] * 50, lcg_bytes(74, 17), lcg_bytes(75, 16), lcg_bytes(76, 20)],
            [[0] * 47, lcg_bytes(71, 16), lcg_bytes(72, 16), lcg_bytes(73, 16)],
            [[0] * 48, lcg_bytes(71, 16), lcg_bytes(72, 16), lcg_bytes(73, 15)],
        ]),
        ("regroup43", regroup43, [
            [[0] * 48, lcg_bytes(81, 64), 0], [[0] * 48, lcg_bytes(82, 76), 12],
            [[0] * 53, lcg_bytes(83, 65), 1], [[0] * 48, lcg_bytes(84, 76), 13],
            [[0] * 47, lcg_bytes(85, 64), 0], [[0] * 48, [255] * 64, 0],
        ]),
        ("roundTrips", round_trips, [
            [list(range(64))], [lcg_bytes(91, 64)], [lcg_bytes(92, 70)], [lcg_bytes(93, 63)],
        ]),
    ]

    # ------------------------------------------------------------------ vec_reduce

    def red(b, n):
        def f(out, inp):
            out = list(out)
            a = ld(inp, 0, b, n)
            for i, name in enumerate(["anyNonZero", "allNonZero", "orLanes", "maxLane",
                                      "minLane", "laneMask"]):
                m.chkidx(len(out), i)
                out[i] = int(RED[name](b, a))
            return Out(None, ("out", out))
        return f

    def red_inputs(b, n):
        """Random vectors; all zero; all ones; one lane set, one lane clear and one top bit
        set at every position; the edge lanes; a top bit in every other lane."""
        size = b * n // 8
        vs = [of_bytes(b, lcg_bytes(200 + b + n + k, size)) for k in range(3)]
        vs += [[0] * n, [mask(b)] * n, [1 << (b - 1)] * n, [(1 << (b - 1)) - 1] * n]
        for i in range(n):
            vs.append([1 if j == i else 0 for j in range(n)])
            vs.append([0 if j == i else 3 + j for j in range(n)])
            vs.append([(1 << (b - 1)) + j if j == i else j for j in range(n)])
        vs += [edge_vec(b, n, r) for r in range(6)]
        vs += [[(mask(b) if j % 2 else 5) for j in range(n)],
               [(mask(b) - j if j % 3 == 0 else 1 + j) for j in range(n)]]
        return [to_bytes(b, v) for v in vs]

    def find(inp, x):
        a = ld(inp, 0, 8, 64)
        mk = RED["laneMask"](8, vbin("eq", 8, a, [x] * 64))
        return 64 if mk == 0 else (mk & -mk).bit_length() - 1

    def ascii_prefix(inp):
        for i, x in enumerate(inp):
            if x >= 128:
                return i
        return len(inp)

    cs = []
    for b, n in ((8, 16), (8, 32), (8, 64), (8, 48), (16, 8), (16, 32), (32, 4), (32, 8),
                 (64, 2), (64, 8)):
        ins = red_inputs(b, n)
        cs.append((f"red{b}x{n}", red(b, n),
                   [[[0] * 6, i] for i in ins] +
                   [[[7] * 8, ins[0] + [1, 2]], [[0] * 5, ins[0]], [[0] * 6, ins[0][:-1]]]))
    b16 = red_inputs(8, 16)
    cs.append(("any8", lambda inp: RED["anyNonZero"](8, ld(inp, 0, 8, 16)),
               [[i] for i in b16[:12]] + [[b16[0][:15]]]))
    w4 = red_inputs(32, 4)
    cs.append(("all32", lambda inp: RED["allNonZero"](32, ld(inp, 0, 32, 4)), [[i] for i in w4]))
    h8 = red_inputs(16, 8)
    cs.append(("max16", lambda inp: RED["maxLane"](16, ld(inp, 0, 16, 8)), [[i] for i in h8]))

    def spread8(inp):
        a = ld(inp, 0, 8, 16)
        return max(a) - min(a)

    cs.append(("spread8", spread8, [[i] for i in b16]))
    hay = lcg_bytes(301, 64)
    cs.append(("find", find, [[hay, hay[k]] for k in (0, 1, 7, 8, 15, 16, 31, 32, 47, 62, 63)] +
               [[hay, next(x for x in range(256) if x not in hay)], [[0x80] * 64, 0x80],
                [[0] * 63 + [0xFF], 0xFF], [hay[:63], hay[0]]]))
    text = [32 + (x % 95) for x in lcg_bytes(302, 70)]
    cs.append(("asciiPrefix", ascii_prefix,
               [[text[:k]] for k in (0, 1, 15, 16, 17, 32, 70)] +
               [[text[:k] + [v] + text[k + 1:]] for k, v in
                ((0, 128), (5, 255), (15, 200), (16, 128), (17, 129), (31, 240), (47, 128),
                 (48, 128), (63, 128), (64, 128), (65, 194), (69, 255))] +
               [[[200] * 40], [text[:20] + [128, 255] + text[22:40]]]))
    CASE["vec_reduce"] = cs

    # ------------------------------------------------------------------ vec_minmax

    def minmax(b, n):
        ops = [B(op, b) for op in ("ltS", "min", "max", "minS", "maxS", "addSat", "subSat",
                                   "addSatS", "subSatS")]
        ops.append((lambda a, c: blend(b, a, c, vnot(b, c)), b))
        ops.append((lambda a, c: blend(b, vbin("lt", b, a, c), a, c), b))
        return table(b, n, ops)

    def clamp(out, inp, lo, hi):
        out = list(out)
        st(out, 0, 8, [min(max(x, lo), hi) for x in ld(inp, 0, 8, 16)])
        return Out(None, ("out", out))

    def abs_diff(out, inp):
        out = list(out)
        st(out, 0, 8, [abs(x - y) for x, y in zip(ld(inp, 0, 8, 16), ld(inp, 16, 8, 16))])
        return Out(None, ("out", out))

    def blend_bits(out, inp, mk):
        out = list(out)
        st(out, 0, 32, blend(32, [mk] * 4, ld(inp, 0, 32, 4), ld(inp, 16, 32, 4)))
        return Out(None, ("out", out))

    cs = []
    for name, b, n, seeds, nedge in (("ops8", 8, 16, [401, 402, 403], 6),
                                     ("ops16", 16, 8, [411, 412, 413], 6),
                                     ("ops32", 32, 4, [421, 422, 423], 6),
                                     ("ops64", 64, 2, [431, 432, 433], 6),
                                     ("wide8", 8, 64, [441, 442], 6),
                                     ("wide16", 16, 16, [451, 452], 6),
                                     ("wide64", 64, 8, [461, 462], 6),
                                     ("bytes48", 8, 48, [471, 472], 6)):
        size = b * n // 8
        ins = pairs(b, n, seeds, nedge)
        cs.append((name, minmax(b, n), calls(11 * size, ins) +
                   [[[0] * (11 * size - 1), ins[0]], [[0] * (11 * size), ins[0][:-1]]]))
    r32 = lcg_bytes(481, 32)
    cs.append(("clamp", clamp, [[[0] * 16, r32, 0, 255], [[0] * 16, r32, 64, 192],
                                [[0] * 16, r32, 200, 100], [[0] * 16, r32, 128, 128],
                                [[0] * 16, list(range(120, 136)), 127, 129]]))
    cs.append(("absDiff", abs_diff, [[[0] * 16, r32], [[0] * 16, [0] * 16 + [255] * 16],
                                     [[0] * 16, [255] * 16 + [0] * 16],
                                     [[0] * 16, lcg_bytes(482, 32)]]))
    cs.append(("bits", blend_bits, [[[0] * 16, r32, k] for k in
                                    (0, M32, 0x0F0F0F0F, 0x80000001, 0x00FFFF00)]))
    CASE["vec_minmax"] = cs

    # ------------------------------------------------------------------ vec_partial

    def load_partial(s, i, k, n):
        """The first `k` of `n` lanes from `s[i .. i+k-1]`, the others 0."""
        if k > n or i > len(s) or k > len(s) - i:
            raise Trap(OOB)
        return list(s[i:i + k]) + [0] * (n - k)

    def store_partial(s, i, k, v):
        if k > len(v) or i > len(s) or k > len(s) - i:
            raise Trap(OOB)
        s[i:i + k] = v[:k]

    def p_load8(out, inp, i, k):
        out = list(out)
        ste(out, 0, load_partial(inp, i, k, 16))
        return Out(None, ("out", out))

    def p_store8(out, inp, i, k):
        out = list(out)
        store_partial(out, i, k, lde(inp, 0, 16))
        return Out(None, ("out", out))

    def p_words(out, s, i, j, k):
        out = list(out)
        v = load_partial(s, i, k, 4)
        store_partial(out, j, k, vshift("rotl", 32, v, 1))
        return Out(max(v), ("out", out))

    def p_wide(out, s, i, k):
        out = list(out)
        v = load_partial(s, i, k, 8)
        store_partial(out, i, k, [(x + 1) & M64 for x in v])
        return Out(None, ("out", out))

    def p_bytes48(out, inp, k):
        out = list(out)
        store_partial(out, 1, k, load_partial(inp, 0, k, 48))
        return Out(None, ("out", out))

    def p_fixed(x, k):
        buf = [x] * 20
        v = load_partial(buf, 4, k, 16)
        store_partial(buf, 2, k, [(y + 128) & 255 for y in v])
        return m.add(64, RED["laneMask"](8, buf[:16]), m.mul(64, RED["laneMask"](8, v), 65536))

    def p_incr(buf):
        return Out(None, ("buf", [(x + 1) & 255 for x in buf]))

    def p_order(out, inp, a, b, k):
        out = list(out)
        i = m.add(64, a, b)
        c = m.add(64, k, 1)
        v = load_partial(inp, i, c, 16)
        store_partial(out, a, m.add(64, k, 1), v)
        return Out(None, ("out", out))

    P24 = lcg_bytes(501, 24)
    PW = [1, M32, 3, 0x80000000, 5, 6, 7]
    PQ = [1, M64, 3, 1 << 63, 5, 6, 7, 8, 9, 10]
    CASE["vec_partial"] = [
        ("load8", p_load8,
         [[[9] * 16, P24, 0, k] for k in range(18)] +
         [[[9] * 16, P24, i, k] for i, k in ((8, 16), (8, 17), (9, 15), (9, 16), (23, 1),
                                               (23, 2), (24, 0), (24, 1), (25, 0), (M64, 0),
                                               (M64, 1), (0, M64), (20, 4), (20, 5))] +
         [[[9] * 15, P24, 0, 3], [[], [], 0, 0], [[9] * 16, [], 0, 0], [[9] * 16, [], 0, 1]]),
        ("store8", p_store8,
         [[[9] * 20, P24, 2, k] for k in range(18)] +
         [[[9] * 20, P24, i, k] for i, k in ((4, 16), (5, 16), (5, 15), (19, 1), (19, 2),
                                               (20, 0), (20, 1), (21, 0), (M64, 0), (0, M64))] +
         [[[9] * 20, P24[:15], 0, 0], [[], P24, 0, 0], [[], P24, 0, 1]]),
        ("words", p_words,
         [[[0] * 6, PW, i, j, k] for i, j, k in ((0, 0, 0), (0, 0, 1), (0, 1, 4), (3, 2, 4),
                                                   (3, 3, 4), (4, 0, 4), (4, 0, 3), (7, 6, 0),
                                                   (6, 5, 1), (6, 6, 1), (1, 0, 5), (8, 0, 0),
                                                   (2, 3, 3), (2, 4, 3), (5, 0, 2))]),
        ("wide", p_wide,
         [[[0] * 10, PQ, i, k] for i, k in ((0, 0), (0, 1), (0, 8), (0, 9), (2, 8), (3, 8),
                                              (3, 7), (9, 1), (10, 0), (11, 0), (5, 5), (5, 6))] +
         [[[0] * 6, PQ, 0, 7], [[0] * 6, PQ, 0, 6]]),
        ("bytes48", p_bytes48,
         [[[7] * 50, lcg_bytes(502, 50), k] for k in (0, 1, 15, 16, 17, 31, 32, 33, 47, 48, 49)] +
         [[[7] * 48, lcg_bytes(503, 50), 48], [[7] * 49, lcg_bytes(503, 47), 48]]),
        ("fixed", p_fixed, [[x, k] for x in (0, 1, 127, 128, 255) for k in (0, 1, 7, 15, 16)] +
         [[200, 17], [1, M64]]),
        ("incr", p_incr, [[lcg_bytes(510 + n, n)] for n in (0, 1, 2, 15, 16, 17, 31, 32, 33, 47, 50)] +
         [[[255] * 21]]),
        ("order", p_order, [[[0] * 20, P24, 1, 2, 4], [[0] * 20, P24, M64, 1, 4],
                            [[0] * 20, P24, 1, 2, M64], [[0] * 20, P24, 30, 2, 4],
                            [[0] * 20, P24, M64, 1, M64], [[0] * 20, P24, 2, 3, 16],
                            [[0] * 20, P24, 4, 4, 15], [[0] * 20, P24, 5, 3, 15]]),
    ]

    # ------------------------------------------------------------------ vec_split

    def pc(v):
        return [bin(x).count("1") for x in v]

    def pop128(out, inp):
        out = list(out)
        for k, b in enumerate((8, 16, 32, 64)):
            st(out, 16 * k, b, pc(ld(inp, 0, b, 128 // b)))
        return Out(None, ("out", out))

    def pop_wide(out, inp):
        out = list(out)
        st(out, 0, 8, pc(ld(inp, 0, 8, 64)))
        st(out, 64, 64, pc(ld(inp, 0, 64, 8)))
        st(out, 128, 16, pc(ld(inp, 0, 16, 16)))
        st(out, 160, 8, pc(ld(inp, 0, 8, 48)))
        return Out(None, ("out", out))

    def s_join(out, inp):
        out = list(out)
        a, b = ld(inp, 0, 8, 16), ld(inp, 16, 8, 16)
        st(out, 0, 8, a + b)
        st(out, 32, 8, a + b + b + a)
        st(out, 96, 32, ld(inp, 16, 32, 4) + ld(inp, 0, 32, 4))
        st(out, 128, 64, ld(inp, 0, 64, 4) + ld(inp, 0, 64, 4, True))
        return Out(None, ("out", out))

    def s_halves(out, inp):
        out = list(out)
        w = ld(inp, 0, 8, 64)
        st(out, 0, 8, w[32:])
        st(out, 32, 8, w[:32])
        st(out, 64, 8, w[16:32])
        st(out, 80, 8, w[32:48])
        st(out, 96, 64, ld(inp, 0, 64, 8)[4:])
        st(out, 128, 32, ld(inp, 32, 32, 8)[:4])
        st(out, 144, 16, ld(inp, 0, 16, 16)[8:])
        return Out(None, ("out", out))

    def s_swap(out, inp):
        out = list(out)
        w = ld(inp, 0, 8, 32)
        st(out, 0, 8, w[16:] + w[:16])
        return Out(None, ("out", out))

    def s_bits(inp):
        return sum(pc(ld(inp, 0, 8, 64)))

    S64 = [lcg_bytes(600 + k, 64) for k in range(4)] + [[0] * 64, [255] * 64,
           [1 << (k % 8) for k in range(64)], [(255 >> (k % 9)) for k in range(64)],
           [0x80] * 64, [0x7F] * 64, list(range(64))]
    CASE["vec_split"] = [
        ("pop128", pop128, [[[0] * 64, i[:16]] for i in S64] + [[[0] * 63, S64[0][:16]],
                                                                 [[0] * 64, S64[0][:15]]]),
        ("popWide", pop_wide, [[[0] * 208, i] for i in S64] + [[[0] * 207, S64[0]]]),
        ("join", s_join, [[[0] * 192, i] for i in S64[:4] + S64[-1:]] + [[[0] * 191, S64[0]],
                                                                         [[0] * 192, S64[0][:31]]]),
        ("halves", s_halves, [[[0] * 160, i] for i in S64[:4] + S64[-1:]] + [[[0] * 159, S64[0]]]),
        ("swapHalves", s_swap, [[[0] * 32, i[:32]] for i in S64[:3] + S64[-1:]]),
        ("bits", s_bits, [[i] for i in S64] + [[S64[0][:63]]]),
    ]

    # ------------------------------------------------------------------ vec_compress

    def compress(v, keep):
        """`compressLanes`: the lanes whose bit of `keep` is set, in order, then zeros; and
        their number. Only bits 0 .. 15 of `keep` count."""
        kept = [x for i, x in enumerate(v) if keep >> i & 1]
        return kept + [0] * (16 - len(kept)), len(kept)

    def c_pack(out, inp, keep):
        out = list(out)
        r, n = compress(lde(inp, 0, 16), keep)
        ste(out, 0, r)
        return Out(n, ("out", out))

    def c_twice(out, inp, keep):
        out = list(out)
        v, n = compress(lde(inp, 0, 16), keep)
        w, k = compress(v, keep >> 16)
        ste(out, 0, w)
        return Out(n * 100 + k, ("out", out))

    def spaces_kept(v):
        return M64 ^ sum(1 << i for i, x in enumerate(v) if x == 32)

    def c_nospaces(out, inp):
        out = list(out)
        v = lde(inp, 0, 16)
        r, n = compress(v, spaces_kept(v))
        ste(out, 0, r)
        return Out(n, ("out", out))

    def c_squeeze(out, inp):
        out = list(out)
        o = 0
        for k in range(len(inp) // 16):
            v = list(inp[16 * k:16 * k + 16])
            r, n = compress(v, spaces_kept(v))
            ste(out, o, r)
            o = add(64, o, n)
        return Out(o, ("out", out))

    V16 = list(range(1, 17))
    R16 = lcg_bytes(700, 16)
    KEEPS = ([0, 0xFFFF, 1, 0x8000, 0xAAAA, 0x5555, 0x00FF, 0xFF00, 0x0FF0, 0xF00F, 0x1F0A5,
              0xFFFF0000, M64, 1 << 63, 0x12345678_9ABCDEF0] +
             [1 << i for i in range(16)] + [0xFFFF ^ (1 << i) for i in range(16)] +
             [(1 << i) - 1 for i in range(1, 16)] +
             [int.from_bytes(bytes(lcg_bytes(710 + k, 8)), "little") for k in range(8)])
    text = list(b"{ \"a\" : [1, 2 ,  3 ] ,\n \"b\":   \"x y\"   }  ") + list(b"   ") * 7
    CASE["vec_compress"] = [
        ("pack", c_pack, [[[0] * 16, V16, k] for k in KEEPS] +
         [[[0] * 16, R16, k] for k in KEEPS[:12]] +
         [[[0] * 15, V16, 1], [[0] * 16, V16[:15], 1], [[0] * 20, V16 + [99] * 4, 0x2468]]),
        ("twice", c_twice, [[[0] * 16, V16, k] for k in
                            [0xFFFFFFFF, 0x0000FFFF, 0xFFFF0000, 0x00FF00FF, 0x0F0FAAAA,
                             0x5555_5555, M64, 0x1234_5678]]),
        ("noSpaces", c_nospaces, [[[0] * 16, list(b"a b c d e f g h ")], [[0] * 16, [32] * 16],
                                  [[0] * 16, list(b"0123456789abcdef")],
                                  [[0] * 16, list(b"  x  y  z    w  ")], [[0] * 16, R16]]),
        ("squeeze", c_squeeze, [[[0] * (len(text) + 16), text],
                                [[0] * 64, list(b"no spaces at all, none, nil.....") * 1],
                                [[0] * 16, [32] * 32],
                                [[0] * 20, list(b"   a")],
                                [[0] * 31, list(b"0123456789abcdef0123456789abcdef")]]),
    ]

    # ------------------------------------------------------------------ vec_clmul

    def clm(a, b):
        """The product of two polynomials over GF(2), bit i the coefficient of x^i."""
        r = 0
        while b:
            if b & 1:
                r ^= a
            a <<= 1
            b >>= 1
        return r

    def cl_clmul(out, inp):
        out = list(out)
        a, b = ld(inp, 0, 64, 2), ld(inp, 16, 64, 2)
        p = clm(a[0], b[0])
        st(out, 0, 64, [p & M64, p >> 64])
        return Out(None, ("out", out))

    def cl_prefix(x):
        r, acc = 0, 0
        for i in range(64):
            acc ^= x >> i & 1
            r |= acc << i
        return r

    CL = [0, 1, M64, 1 << 63, 0x8000000000000001, 0xAAAAAAAAAAAAAAAA, 0x5555555555555555,
          0x0123456789ABCDEF, 0x87, 0xC200000000000000]
    rnd = [int.from_bytes(bytes(lcg_bytes(800 + k, 8)), "little") for k in range(10)]
    CASE["vec_clmul"] = [
        ("clmul", cl_clmul, [[[0] * 16, list((a).to_bytes(8, "little")) + lcg_bytes(810 + i, 8) +
                              list((b).to_bytes(8, "little")) + lcg_bytes(820 + i, 8)]
                             for i, (a, b) in enumerate(
                                 [(x, y) for x in CL[:5] for y in CL[:5]] + list(zip(CL, rnd)) +
                                 list(zip(rnd, rnd[::-1])))] +
         [[[0] * 15, [0] * 32], [[0] * 16, [0] * 31]]),
        ("prefixXor", cl_prefix, [[x] for x in CL + rnd + [1 << i for i in range(0, 64, 7)]]),
        ("high", lambda a, b, j: clm(a, b) >> 64,
         [[a, b, j] for a, b, j in zip(CL + rnd, rnd + CL, rnd[3:] + CL + rnd[:3])]),
    ]

    # ------------------------------------------------------------------ hw_aes

    aes = aes_model()

    def ae(f):
        def run(out, inp):
            if len(inp) < 32 or len(out) < 16:
                raise Trap(OOB)
            return Out(None, ("out", f(inp[:16], inp[16:32]) + out[16:]))
        return run

    def ae4(f):
        def run(out, inp):
            if len(inp) < 80 or len(out) < 64:
                raise Trap(OOB)
            return Out(None, ("out", sum([f(inp[16 * j:16 * j + 16], inp[64:80]) for j in range(4)],
                                         []) + out[64:]))
        return run

    def ae_imc(out, inp):
        return Out(None, ("out", aes.inv_mix_columns(inp[:16])))

    def ae_cipher(f):
        def run(out, key, b):
            if len(key) not in (16, 24, 32):
                return Out(0, ("out", out))
            return Out(len(key) // 4 + 6,
                       ("out", sum([list(f(bytes(key), bytes(x))) for x in aes.blocks(b)], [])))
        return run

    AE = [[0] * 80, [255] * 80, list(range(80)), [0x53] * 80] + [lcg_bytes(1200 + i, 80) for i in range(4)]
    AE32 = [[[0] * 16, x[:32]] for x in AE]
    KEYS = [bytes(lcg_bytes(1300 + n, n)) for n in (16, 24, 32)]
    KAT = [([0] * 16, list(k), list(pt), list(ct)) for k, pt, ct in aes.FIPS197]
    CASE["hw_aes"] = [
        ("encRound", ae(aes.enc_round), AE32),
        ("encLastRound", ae(aes.enc_last), AE32),
        ("decRound", ae(aes.dec_round), AE32),
        ("decLastRound", ae(aes.dec_last), AE32),
        ("invMixColumns", ae_imc, [[[0] * 16, x[:16]] for x in AE]),
        ("encRound4", ae4(aes.enc_round), [[[0] * 64, x] for x in AE]),
        ("encLastRound4", ae4(aes.enc_last), [[[0] * 64, x] for x in AE]),
        ("subWord", aes.sub_word, [[0], [0xFFFFFFFF], [0x00010253], [0x53CAED01]]),
        ("sbox", lambda out: Out(None, ("out", aes.SBOX)), [[[0] * 256]]),
        ("cipher", ae_cipher(aes.encrypt),
         [[o, k, p] for o, k, p, _ in KAT] + [[[0] * 16, list(k), lcg_bytes(1400, 16)] for k in KEYS] +
         [[[7] * 16, [0] * 20, [0] * 16], [[7] * 16, [], [0] * 16]]),
        ("invCipher", ae_cipher(aes.decrypt),
         [[o, k, c] for o, k, _, c in KAT] + [[[0] * 16, list(k), lcg_bytes(1410, 16)] for k in KEYS]),
        ("cipher4", ae_cipher(aes.encrypt), [[[0] * 64, list(k), list(aes.SP_PT)] for k in aes.SP_KEYS]),
    ]

    # ------------------------------------------------------------------ vec_maskbits

    def maskbits(v):
        """`maskBits`: bit i is bit i % 8 of lane i."""
        r = 0
        for i, x in enumerate(v):
            if x >> (i % 8) & 1:
                r |= 1 << i
        return r

    def mb_fn(n):
        return lambda inp: maskbits(ld(inp, 0, 8, n))

    def mb_spaces(inp):
        v = ld(inp, 0, 8, 64)
        m = [255 if x in (9, 10, 13, 32) else 0 for x in v]
        return maskbits(m)

    MB = [lcg_bytes(900 + k, 64) for k in range(6)] + [[0] * 64, [255] * 64,
          [1 << (k % 8) for k in range(64)], [(1 << (k % 8)) ^ 255 for k in range(64)],
          [0x80] * 64, [0x7F] * 64, list(range(64)), [255 if k % 3 == 0 else 0 for k in range(64)]]
    text = list(b'{"a" : [1,\t2 ,\n 3],\r\n  "b c": "x"  }' + b" " * 24)[:64]
    CASE["vec_maskbits"] = [
        ("bits16", mb_fn(16), [[v[:16]] for v in MB] + [[MB[0][:15]]]),
        ("bits32", mb_fn(32), [[v[:32]] for v in MB] + [[MB[0][:31]]]),
        ("bits64", mb_fn(64), [[v] for v in MB] + [[MB[0][:63]]]),
        ("spaces", mb_spaces, [[text], [lcg_bytes(950, 64)], [[32] * 64], [[9, 10, 13, 32] * 16]]),
    ]

    # ------------------------------------------------------------------ data_scaled

    T16 = [1, 0x8000, 0xFFFF, 3, 0x1234, 0, 7, 0xABCD]
    T32 = [0xDEADBEEF, 1, 0x80000000, 42]
    T64 = [0x0123456789ABCDEF, M64, 0, 1, 1 << 63, 99]

    def at(t):
        def f(i):
            if i >= len(t):
                raise Trap(OOB)
            return t[i]
        return f

    T8 = [10, 20, 30, 40, 50, 60, 70, M64]

    def by_field(k):
        return T8[(k >> 8) & 7] ^ T8[k & 7]

    def sum64(lo, n):
        s = 0
        for j in range(n):
            if lo + j >= len(T64):
                raise Trap(OOB)
            s = (s + T64[lo + j]) & M64
        return s

    CASE["data_scaled"] = [
        ("at16", at(T16), [[i] for i in range(9)] + [[M64]]),
        ("at32", at(T32), [[i] for i in range(5)] + [[1 << 32]]),
        ("at64", at(T64), [[i] for i in range(7)] + [[M64]]),
        ("byField", by_field, [[k] for k in (0, 0x0102, 0xFFFF, 0x1234_5678, M64, 0x0305)]),
        ("sum64", sum64, [[0, 6], [2, 3], [5, 1], [0, 0], [4, 3], [6, 0]]),
    ]

    # ------------------------------------------------------------------ vec_lanemask_u64
    # laneMask: bit i is the top bit of lane i (little-endian lanes of `bytes` bytes)
    def lane_mask(b, size):
        bits = 8 * size
        lanes = [int.from_bytes(bytes(b[i:i + size]), "little") for i in range(0, 16, size)]
        return sum(((x >> (bits - 1)) & 1) << i for i, x in enumerate(lanes))

    def lm_case(size, post):
        return lambda b: 0 if len(b) < 16 else post(lane_mask(b, size))

    LMB = [[255, 0, 128, 1, 0, 0, 0, 128, 9, 9, 9, 255, 0, 0, 0, 200, 7], [255] * 16, [0x7F] * 16,
           list(range(16)), [0x80] * 16, [1, 2, 3], []]
    CASE["vec_lanemask_u64"] = [
        ("m8", lm_case(1, lambda x: x), [[b] for b in LMB]),
        ("m16", lm_case(2, lambda x: (x + 2**32) & M64), [[b] for b in LMB]),
        ("m32", lm_case(4, lambda x: (x << 40) & M64), [[b] for b in LMB]),
        ("m64", lm_case(8, lambda x: (x * M64) & M64), [[b] for b in LMB]),
    ]
