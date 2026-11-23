"""Expected outputs of the Core cases of SPEC-v1: tuples (§4), slices and chunk loops (§3),
carries (§5), contracts (§6). Loaded by tools/gen_case_expects.py, which calls `register`.

Like the v0 models, each function mirrors the Clever source operation by operation, in
Clever's evaluation order, and raises `Trap` where the program traps. Nothing here is
derived from `clever run`.
"""

M8, M16, M32, M64, M128 = (2**w - 1 for w in (8, 16, 32, 64, 128))


def register(m):
    Trap, Out, Tup = m.Trap, m.Out, m.Tup
    OVF, DIV0, OOB = m.OVF, m.DIV0, m.OOB
    add, sub, mul, wadd, wsub, wmul, div, rem = m.add, m.sub, m.mul, m.wadd, m.wsub, m.wmul, m.div, m.rem
    CASE = m.CASE

    # ------------------------------------------------------------------ tuples (§4)

    def div_mod(a, b):
        return Tup((div(a, b), rem(a, b)))

    def use_div_mod(x, y):
        q, r = div_mod(x, y)
        return wadd(64, wmul(64, q, 1000), r)

    def split(x):
        return Tup((x & M32, (x >> 32) & M32))

    def discard(x):
        lo, _ = split(x)
        _, hi = split(x)
        return add(64, lo, hi)

    def mixed(a, b, c, d, e, f):
        return Tup((not f, wadd(8, a, 1), wadd(16, b, 2), wadd(32, c, 3), wadd(64, d, 4),
                    wadd(128, e, 5), f, a))

    def via_if(c, x):
        return Tup((add(64, x, 1), True)) if c else Tup((x, False))

    def via_when(k):
        if k < 10:
            return Tup((k, 0))
        if k < 20:
            return Tup((sub(32, k, 10), 1))
        return Tup((div(100, sub(32, k, 20)), 2))

    def early(x):
        if x == 0:
            return Tup((1, 2))
        q, r = div_mod(100, x)
        return Tup((r, q))

    def order(a, b):
        first = add(64, a, 1)
        return Tup((first, div(a, b)))

    def nested(x):
        a, b = via_if(x > 5, x)
        p, q = div_mod(a, 3)
        c, d = add(64, p, q), b
        return c if d else add(64, c, 100)

    def eight(x):
        return Tup(tuple(wadd(64, x, k) for k in range(8)))

    def use_eight(x):
        t = 0
        for v in eight(x):
            t = wadd(64, t, v)
        return t

    CASE["tup_basic"] = [
        ("useDivMod", use_div_mod, [[17, 5], [M64, 1], [5, 0]]),
        ("pair", div_mod, [[17, 5], [0, 7], [M64, M64], [1, 0]]),
        ("discard", discard, [[0], [0x0000000500000007], [M64]]),
        ("mixed", mixed, [[255, 65535, M32, M64, M128, True], [0, 0, 0, 0, 0, False],
                          [7, 300, 70000, 2**40, 2**100, True]]),
        ("wide", lambda x, y: Tup((wadd(128, x, y), x < y, x ^ y)),
         [[1, 2], [M128, 1], [2**100, 2**64], [0, 0]]),
        ("viaIf", via_if, [[True, 1], [False, 1], [True, M64], [False, M64]]),
        ("viaWhen", via_when, [[0], [9], [10], [19], [25], [20]]),
        ("early", early, [[0], [7], [100], [101]]),
        ("order", order, [[1, 1], [M64, 0], [5, 0], [M64, 1]]),
        ("secondTraps", lambda a, b: Tup((a, div(a, b))), [[9, 3], [9, 0]]),
        ("nested", nested, [[0], [5], [6], [M64]]),
        ("eight", eight, [[0], [M64 - 3]]),
        ("useEight", use_eight, [[0], [1], [M64]]),
        ("snapshot", lambda x: Tup((x, wadd(64, x, 1))), [[0], [41], [M64]]),
    ]

    # ------------------------------------------------------------------ slices (§3)

    def at(s, i):
        if i >= len(s):
            raise Trap(OOB)
        return s[i]

    def sub_of(s, off, n):
        if off > len(s) or n > len(s) - off:
            raise Trap(OOB)
        return s[off:off + n]

    def sum_w(xs):
        t = 0
        for x in xs:
            t = add(64, t, x)
        return t

    TABLE = [10, 20, 30, 40, 50]

    def set8(b, i, v):
        b = list(b)
        at(b, i)
        b[i] = v
        return Out(None, ("b", b))

    def bump16(s, i):
        s = list(s)
        v = add(16, at(s, i), 1)
        s[i] = v
        return Out(at(s, i), ("s", s))

    def word(b, off):
        x = sub_of(b, off, 4)
        return x[0] | (x[1] << 8) | (x[2] << 16) | (x[3] << 24)

    def inc_word(b, off):
        b = list(b)
        sub_of(b, off, 4)
        for i in range(4):
            b[off + i] = wadd(8, b[off + i], 1)
        return Out(None, ("b", b))

    def arr_sub(i):
        a = [1, 2, 3, 4, 5, 6, 7, 8]
        for k in range(4, 8):
            a[k] = wadd(8, a[k], 1)
        first = sum_w(sub_of(a, 2, 6))
        return add(64, first, sum_w(sub_of(a, i, 2)))

    def copy_all(dst, src):
        if len(dst) != len(src):
            raise Trap(OOB)
        return Out(None, ("dst", list(src)))

    def copy_part(dst, src, off, n):
        dst = list(dst)
        sub_of(dst, off, n)
        part = sub_of(src, 0, n)
        dst[off:off + n] = part
        return Out(None, ("dst", dst))

    def fill_part(dst, off, n, v):
        dst = list(dst)
        sub_of(dst, off, n)
        dst[off:off + n] = [v] * n
        return Out(None, ("dst", dst))

    def order_store(b, i, x):
        b = list(b)
        at(b, i)                       # the place (and its check) first
        b[i] = add(8, x, 1)            # then the value
        return Out(None, ("b", b))

    def self_dot(b):
        t = 0
        for x in b:
            t = add(64, t, mul(64, x, x))
        return t

    def reborrow(b):
        b = list(b)
        at(b, 0)
        b[0] = 9
        return Out(sum_w(b), ("b", b))

    B5 = [1, 2, 3, 4, 5]
    B8 = [10, 20, 30, 40, 50, 60, 70, 80]
    W4 = [1, 2, 3, 4000000000]
    HUGE = M64
    CASE["sl_basic"] = [
        ("len8", lambda b: len(b), [[[]], [B5]]),
        ("len32", lambda s: len(s), [[[]], [W4]]),
        ("at8", at, [[B5, 0], [B5, 4], [B5, 5], [B5, 6], [B5, HUGE], [[], 0]]),
        ("at16", at, [[[1, 65535], 1], [[1, 65535], 2]]),
        ("at32", at, [[W4, 3], [W4, 4], [W4, M32]]),
        ("at64", at, [[[M64, 7], 0], [[M64, 7], 1], [[M64, 7], 2], [[M64, 7], 255]]),
        ("sum32", sum_w, [[[]], [W4], [[M32] * 3]]),
        ("sumTable", lambda: sum_w(TABLE), [[]]),
        ("tableLen", lambda: len(TABLE), [[]]),
        ("sumLocal", lambda x: add(64, sum_w([x, wadd(32, x, 1), wadd(32, x, 2)]), 3),
         [[0], [M32]]),
        ("set8", set8, [[B5, 0, 99], [B5, 4, 99], [B5, 5, 99], [[], 0, 1]]),
        ("bump16", bump16, [[[1, 2], 1], [[1, 65535], 1], [[1, 2], 2]]),
        ("subSum", lambda b, o, n: sum_w(sub_of(b, o, n)),
         [[B5, 0, 5], [B5, 0, 0], [B5, 5, 0], [B5, 4, 1], [B5, 4, 2], [B5, 5, 1], [B5, 6, 0],
          [B5, HUGE, 0], [B5, 0, HUGE], [B5, 1, HUGE], [B5, HUGE, HUGE], [[], 0, 0], [[], 0, 1]]),
        ("subLen", lambda b, o, n: len(sub_of(b, o, n)), [[B5, 1, 3], [B5, 5, 0], [B5, 3, 3]]),
        ("subAt", lambda b, o, n, i: at(sub_of(b, o, n), i),
         [[B5, 1, 3, 0], [B5, 1, 3, 2], [B5, 1, 3, 3], [B5, 1, 5, 0], [B5, 2, 0, 0]]),
        ("subSub", lambda b, o1, n1, o2, n2: sum_w(sub_of(sub_of(b, o1, n1), o2, n2)),
         [[B8, 1, 6, 2, 3], [B8, 1, 6, 0, 6], [B8, 1, 6, 6, 0], [B8, 1, 6, 4, 3], [B8, 4, 5, 0, 0]]),
        ("word", word, [[B8, 0], [B8, 4], [B8, 5], [B8, 8], [B8, HUGE], [[1, 2, 3], 0]]),
        ("incWord", inc_word, [[B8, 0], [B8, 4], [B8, 5], [[255, 0, 255, 0], 0]]),
        ("arrSub", arr_sub, [[0], [6], [7], [8], [HUGE]]),
        ("copyAll", copy_all, [[B5, [9, 8, 7, 6, 5]], [B5, [1, 2]], [[], []], [[], [1]]]),
        ("copy32", copy_all, [[W4, [4, 3, 2, 1]], [W4, [1, 2, 3]]]),
        ("copyPart", copy_part, [[B8, B5, 2, 3], [B8, B5, 8, 0], [B8, B5, 4, 5], [B8, B5, 0, 6],
                                 [B8, B5, 9, 0]]),
        ("copyArr", lambda x: sum_w([x, 2, 3, 4]), [[1], [255]]),
        ("fill8", lambda dst, v: Out(None, ("dst", [v] * len(dst))), [[B5, 7], [[], 7]]),
        ("fill64", lambda dst, v: Out(None, ("dst", [v] * len(dst))), [[[1, 2, 3], M64], [[], 1]]),
        ("fillPart", fill_part, [[[1, 2, 3, 4], 1, 2, 9], [[1, 2, 3, 4], 4, 0, 9],
                                 [[1, 2, 3, 4], 3, 2, 9]]),
        ("orderStore", order_store, [[B5, 1, 5], [B5, 5, 255], [B5, 1, 255]]),
        ("selfDot", self_dot, [[B5], [[]], [[255] * 4]]),
        ("reborrow", reborrow, [[B5], [[]]]),
    ]

    # ---- load / store helpers ----

    def load(b, off, nbytes, be):
        if off > len(b) or nbytes > len(b) - off:
            raise Trap(OOB)
        chunk = b[off:off + nbytes]
        return int.from_bytes(bytes(chunk), "big" if be else "little")

    def store(b, off, v, nbytes, be):
        b = list(b)
        if off > len(b) or nbytes > len(b) - off:
            raise Trap(OOB)
        b[off:off + nbytes] = list(v.to_bytes(nbytes, "big" if be else "little"))
        return b

    BUF = [0x10 + 7 * k & 0xFF for k in range(16)]
    BUF = [(0x10 + 7 * k) & 0xFF for k in range(16)]
    ZERO = [0] * 16
    cases = []
    for name, nb, be in (("Le16", 2, False), ("Le32", 4, False), ("Le64", 8, False),
                         ("Be16", 2, True), ("Be32", 4, True), ("Be64", 8, True)):
        offs = list(range(9)) + [16 - nb, 16 - nb + 1, 16, 17, M64]
        cases.append(("ld" + name, (lambda b, off, nb=nb, be=be: load(b, off, nb, be)),
                      [[BUF, o] for o in offs] + [[[], 0]]))
    for name, nb, be in (("Le16", 2, False), ("Le32", 4, False), ("Le64", 8, False),
                         ("Be16", 2, True), ("Be32", 4, True), ("Be64", 8, True)):
        offs = list(range(9)) + [16 - nb, 16 - nb + 1, 16, M64]
        v = 0x0102030405060708 & ((1 << (8 * nb)) - 1)
        cases.append(("st" + name,
                      (lambda b, off, v, nb=nb, be=be: Out(None, ("b", store(b, off, v, nb, be)))),
                      [[ZERO, o, v] for o in offs] + [[[1, 2], 0, (1 << (8 * nb)) - 1]]
                      if nb > 2 else [[ZERO, o, v] for o in offs] + [[[1, 2], 0, 0xFFFF], [[1], 0, 1]]))

    def arr_loads(a, off):
        r = load(a, 0, 8, False) ^ load(a, 8, 8, True)
        r ^= load(a, off, 4, False)
        return r ^ load(a, 14, 2, True)

    def arr_stores(off, v):
        a = [0] * 12
        a = store(a, 0, v, 4, True)
        a = store(a, 4, 0xBEEF, 2, False)
        return store(a, off, v, 4, False)

    def st_order(b, off, v):
        o = add(64, off, 1)            # off, then v, then the check
        x = add(32, v, 1)
        return Out(None, ("b", store(b, o, x, 4, False)))

    cases += [
        ("arrLoads", arr_loads, [[BUF, 0], [BUF, 12], [BUF, 13], [BUF, M64]]),
        ("arrStores", arr_stores, [[6, 0x11223344], [8, M32], [9, 1], [M64, 1]]),
        ("stOrder", st_order, [[ZERO, 0, 5], [ZERO, M64, M32], [ZERO, 12, M32], [ZERO, 12, 5],
                               [ZERO, 11, 5]]),
        ("subLoad", lambda b, at_, off: load(sub_of(b, at_, 6), off, 4, True),
         [[BUF, 0, 0], [BUF, 10, 2], [BUF, 10, 3], [BUF, 11, 0], [BUF, 2, M64]]),
    ]
    CASE["sl_loadstore"] = cases

    # ---- chunk loops ----

    def chunks(s, n):
        return [s[i * n:(i + 1) * n] for i in range(len(s) // n)]

    def same_count(*counts):
        if any(c != counts[0] for c in counts):
            raise Trap(OOB)
        return counts[0]

    def word4(c):
        return c[0] | (c[1] << 8) | (c[2] << 16) | (c[3] << 24)

    def xor_words(msg):
        acc = 0
        for c in chunks(msg, 4):
            acc ^= word4(c)
        return acc

    def weighted(msg):
        acc = 0
        for i, c in enumerate(chunks(msg, 4)):
            acc = add(64, acc, mul(64, add(64, i, 1), c[0]))
        return acc

    def reverse_each(buf):
        buf = list(buf)
        for i in range(len(buf) // 3):
            buf[3 * i], buf[3 * i + 2] = buf[3 * i + 2], buf[3 * i]
        return Out(None, ("buf", buf))

    def pack(out, msg):
        out = list(out)
        n = same_count(len(out), len(msg) // 4)
        for i in range(n):
            out[i] = word4(msg[4 * i:4 * i + 4])
        return Out(None, ("out", out))

    def add_into(out, a, b):
        out = list(out)
        n = same_count(len(out) // 2, len(a) // 2, len(b) // 2)
        cnt = 0
        for i in range(n):
            out[2 * i] = wadd(16, a[2 * i], b[2 * i])
            out[2 * i + 1] = wadd(16, a[2 * i + 1], b[2 * i + 1])
            cnt = add(64, cnt, 1)
        return Out(cnt, ("out", out))

    def find_word(needle):
        table = [1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0]
        for i, c in enumerate(chunks(table, 4)):
            if word4(c) == needle:
                return i
        return 99

    def paint(buf, stop):
        buf = list(buf)
        for i in range(len(buf) // 2):
            v = add(64, i, 1) & 0xFF
            buf[2 * i] = v
            buf[2 * i + 1] = v
            if i == stop:
                return Out(i, ("buf", buf))
        return Out(1000, ("buf", buf))

    def tail_words(msg, skip):
        rest = sub_of(msg, skip, sub(64, len(msg), skip)) if skip <= len(msg) else None
        if rest is None:
            # `msg.len - skip` is evaluated as an argument of `sub`, after `skip`
            sub(64, len(msg), skip)
        acc = 0
        for c in chunks(rest, 4):
            acc = wadd(32, acc, word4(c))
        return acc

    def div_each(buf, d):
        buf = list(buf)
        n = same_count(len(buf), len(d))
        for i in range(n):
            buf[i] = div(buf[i], d[i])
        return Out(None, ("buf", buf))

    M12 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
    CASE["sl_chunks"] = [
        ("xorWords", xor_words, [[M12], [M12[:11]], [M12[:3]], [[]], [M12[:4]]]),
        ("weighted", weighted, [[M12], [M12[:7]], [[]], [[255] * 8]]),
        ("reverseEach", reverse_each, [[M12], [M12[:8]], [M12[:2]], [[]]]),
        ("pack", pack, [[[0, 0, 0], M12], [[0, 0], M12[:11]], [[0, 0, 0], M12[:11]], [[], []],
                        [[], M12[:3]], [[7], []], [[0, 0], M12]]),
        ("addInto", add_into, [[[0] * 4, [1, 2, 3, 4], [10, 20, 30, 65535]],
                               [[0] * 5, [1, 2, 3, 4, 5], [1, 1, 1, 1]],
                               [[0] * 4, [1, 2, 3, 4], [1, 1]],
                               [[0] * 2, [1, 2, 3, 4], [1, 1, 1, 1]],
                               [[], [], []], [[9], [8], [7]]]),
        ("findWord", find_word, [[1], [2], [3], [4], [0]]),
        ("paint", paint, [[[0] * 6, 1], [[0] * 6, 9], [[0] * 5, 0], [[], 0]]),
        ("tailWords", tail_words, [[M12, 0], [M12, 4], [M12, 5], [M12, 12], [M12, 13]]),
        ("divEach", div_each, [[[100, 200, 300], [1, 2, 3]], [[100, 200, 300], [1, 0, 3]],
                               [[100, 200], [1, 2, 3]], [[], []]]),
    ]

    # ------------------------------------------------------------------ carries (§5)
    import random

    def add_carry(w, a, b, c):
        t = a + b + int(c)
        return Tup((t % (1 << w), t >= (1 << w)))

    def sub_borrow(w, a, b, c):
        return Tup(((a - b - int(c)) % (1 << w), a < b + int(c)))

    def bswap(w, x):
        return int.from_bytes(x.to_bytes(w // 8, "little"), "big")

    def grid(w):
        """The edge grid of SPEC-v1 §5.3 and 200 fixed random triples."""
        edges = [0, 1, (1 << w) - 2, (1 << w) - 1, 1 << (w - 1)]
        out = [[a, b, c] for a in edges for b in edges for c in (False, True)]
        rng = random.Random(0xC1E7E5 + w)
        out += [[rng.getrandbits(w), rng.getrandbits(w), bool(rng.getrandbits(1))] for _ in range(200)]
        return out

    def limbs(x, n, w=64):
        return [(x >> (w * i)) & ((1 << w) - 1) for i in range(n)]

    def value(ls, w=64):
        return sum(v << (w * i) for i, v in enumerate(ls))

    def add_n(n, w=64):
        def f(r, a, b):
            t = value(a, w) + value(b, w)
            return Out(t >> (w * n) != 0, ("r", limbs(t, n, w)))
        return f

    def sub_n(n, w=64):
        def f(r, a, b):
            t = value(a, w) - value(b, w)
            return Out(t < 0, ("r", limbs(t % (1 << (w * n)), n, w)))
        return f

    def sel_trap(c, x, y):
        first = add(64, x, 1)
        second = div(y, x)
        return first if c else second

    def add_slices(r, a, b):
        if not (len(a) == len(r)):
            raise Trap("precondition failed")
        if not (len(b) == len(r)):
            raise Trap("precondition failed")
        return add_n(len(r), 32)(r, a, b)

    rng = random.Random(0xADD)
    def rand_limbs(n):
        return [rng.getrandbits(64) for _ in range(n)]
    F4 = [M64] * 4
    F6 = [M64] * 6
    lim4 = [[[0] * 4, F4, [1, 0, 0, 0]], [[0] * 4, F4, F4], [[0] * 4, [0] * 4, [0] * 4],
            [[0] * 4, [M64, M64, 0, 0], [1, 0, 0, 0]], [[0] * 4, [0, 0, 0, 1 << 63], [0, 0, 0, 1 << 63]],
            [[0] * 4, [0] * 4, [1, 0, 0, 0]], [[0] * 4, [0, 1, 0, 0], [1, 0, 0, 0]]] + \
           [[[0] * 4, rand_limbs(4), rand_limbs(4)] for _ in range(12)]
    lim6 = [[[0] * 6, F6, [1, 0, 0, 0, 0, 0]], [[0] * 6, F6, F6], [[0] * 6, [0] * 6, [1] + [0] * 5],
            [[0] * 6, [0] * 5 + [1], [1] + [0] * 5]] + \
           [[[0] * 6, rand_limbs(6), rand_limbs(6)] for _ in range(12)]
    CASE["carry_basic"] = [
        ("ac64", lambda a, b, c: add_carry(64, a, b, c), grid(64)),
        ("sb64", lambda a, b, c: sub_borrow(64, a, b, c), grid(64)),
        ("ac32", lambda a, b, c: add_carry(32, a, b, c), grid(32)),
        ("sb32", lambda a, b, c: sub_borrow(32, a, b, c), grid(32)),
        ("bs16", lambda x: bswap(16, x), [[0], [1], [0x1234], [0xFF00], [M16]]),
        ("bs32", lambda x: bswap(32, x), [[0], [1], [0x12345678], [0xFF000000], [M32]]),
        ("bs64", lambda x: bswap(64, x), [[0], [1], [0x0102030405060708], [1 << 63], [M64]]),
        ("sel64", lambda c, x, y: x if c else y, [[True, 1, 2], [False, 1, 2], [True, M64, 0]]),
        ("sel8", lambda c, x, y: x if c else y, [[True, 255, 0], [False, 255, 0]]),
        ("sel128", lambda c, x, y: x if c else y, [[True, M128, 1], [False, M128, 1 << 100]]),
        ("selBool", lambda c, x, y: x if c else y,
         [[True, True, False], [False, True, False], [True, False, True]]),
        ("selTrap", sel_trap, [[True, 4, 20], [False, 4, 20], [True, 0, 20], [False, 0, 20],
                               [False, M64, 20], [True, M64, 20]]),
        ("lits", lambda a: add_carry(64, a, 1, True), [[0], [M64 - 1], [M64]]),
        ("folded", lambda: sub_borrow(32, 5, 7, True), [[]]),
        ("add4", add_n(4), lim4),
        ("sub4", sub_n(4), lim4),
        ("add6", add_n(6), lim6),
        ("sub6", sub_n(6), lim6),
        ("addN", add_slices, [[[0, 0, 0], [M32, M32, 1], [1, 0, 0]], [[0], [M32], [1]], [[], [], []],
                              [[0, 0], [1, 2, 3], [1, 2]], [[0, 0], [1, 2], [1]],
                              [[0] * 5, [M32] * 5, [M32] * 5]]),
    ]

    def tz(w, x):
        return w if x == 0 else (x & -x).bit_length() - 1

    def lz(w, x):
        return w - x.bit_length()

    def vals(w):
        m = (1 << w) - 1
        return [[0], [1], [2], [3], [1 << (w - 1)], [m], [m - 1], [0x40 & m], [(0xF0 << (w - 8)) & m],
                [0x0123456789ABCDEF & m]]

    CASE["bitcount"] = [
        (f"{f}{w}", (lambda w, g: lambda x: g(w, x))(w, g), vals(w))
        for w in (64, 32, 16, 8) for f, g in (("ctz", tz), ("clz", lz))
    ] + [
        ("bitLen", lambda x: x.bit_length(), [[0], [1], [255], [1 << 63], [M64]]),
        ("lowBit", lambda x: x & -x, [[0], [1], [12], [1 << 63], [M64]]),
        ("folded", lambda: 3 + 63, [[]]),
    ]

    # ------------------------------------------------------------------ contracts (§6)
    PRE = "precondition failed"
    P = 0xFFFF_FFFF_0000_0001

    def need(c):
        if not c:
            raise Trap(PRE)

    def gl_add(a, b):
        need(a < P)
        need(b < P)
        s_ = wadd(64, a, b)
        return wsub(64, s_, P) if (s_ < a or s_ >= P) else s_

    def direct(a, b):
        need(a < P)
        need(b < P)
        return gl_add(a, b)

    def order_req(a, b):
        need(div(10, a) > 0)
        need(add(64, b, 1) > a)
        need(a != 3)
        return add(64, a, b)

    def args_first(a, b):
        x = add(64, a, 1)
        y = sub(64, b, 1)
        return gl_add(x, y)

    def table(t, i):
        need(i < 4)
        need(t[0] < 100)
        need(t[3] != 0)
        return div(t[i], t[3])

    def div_mod_req(a, b):
        need(b != 0)
        return Tup((a // b, a % b))

    def bump(x, d):
        need(d < 16)
        return Out(None, ("x", [wadd(64, x[0], d), x[1]]))

    def dot(a, b):
        need(len(a) <= len(b))
        t = 0
        for i in range(len(a)):
            t = wadd(64, t, mul(64, a[i], b[i]))
        return t

    def aggregate(a):
        need(a != 0)
        return wadd(64, a, wadd(64, a, 1))

    def unit_result(buf, i):
        need(i < len(buf))
        buf = list(buf)
        buf[i] = 7
        return Out(None, ("buf", buf))

    def call_host(x):
        if x >= 5:
            need(x < 5)
        return x

    CASE["req_basic"] = [
        ("viaInternal", gl_add, [[1, 2], [P - 1, P - 1], [P, 0], [0, P], [P, P], [M64, 1]]),
        ("direct", direct, [[1, 2], [P - 1, 1], [P, 0], [0, P], [M64, M64]]),
        ("order", order_req, [[1, 5], [0, 5], [20, 30], [5, 3], [5, M64], [3, 9], [10, M64 - 5]]),
        ("argsFirst", args_first, [[1, 2], [M64, 0], [5, 0], [P - 1, 5], [5, P + 1], [P - 2, P]]),
        ("table", table, [[[1, 2, 3, 4], 2], [[1, 2, 3, 4], 4], [[100, 2, 3, 4], 0],
                          [[1, 2, 3, 0], 0], [[100, 2, 3, 0], 9], [[99, 8, 7, 3], 0]]),
        ("divMod", div_mod_req, [[17, 5], [5, 0], [M64, 1]]),
        ("bump", bump, [[[1, 2], 3], [[M64, 2], 15], [[1, 2], 16]]),
        ("wrongEnsures", lambda x: x, [[0], [7]]),
        ("dot", dot, [[[1, 2, 3], [4, 5, 6]], [[1, 2], [4, 5, 6]], [[1, 2, 3], [4, 5]], [[], []],
                      [[M32, M32], [M32, M32, 1]]]),
        ("aggregate", aggregate, [[1], [M64], [0]]),
        ("unitResult", unit_result, [[[1, 2, 3], 0], [[1, 2, 3], 2], [[1, 2, 3], 3], [[], 0]]),
        ("callHost", call_host, [[0], [4], [5], [M64]]),
    ]

    # ------------------------------------------------------------------ inline fun (§4.7)
    def sum_sq(a, b):
        return add(64, mul(64, a, a), mul(64, b, b))

    def fold(x):
        a = [x, 1, 2, 3, 4, 5, 6, 7]
        for ln in (4, 2, 1):
            tmp = [wadd(32, a[i], a[i + ln]) for i in range(ln)]
            a[:ln] = tmp
        return a[0]

    def in_loop(n):
        s_ = 0
        for i in range(n):
            if i >= 4:
                raise Trap(OOB)
            s_ = add(32, s_, i + 1)
        return s_

    def clamp_sum(x, y):
        a, ca = (100, True) if x > 100 else (x, False)
        b, cb = (100, True) if y > 100 else (y, False)
        return a + b + int(ca) + int(cb)

    def nested_inl(x):
        q = mul(64, x, x)
        return add(64, add(64, q, q), 1)

    CASE["inl_basic"] = [
        ("sumSq", sum_sq, [[3, 4], [2**32, 1], [2**31, 2**32 - 1], [M32, M32], [2**32 - 1, 2**32]]),
        ("sumSqPlain", sum_sq, [[3, 4], [2**32, 1], [M32, M32]]),
        ("fold", fold, [[0], [100], [M32]]),
        ("inLoop", in_loop, [[0], [1], [4], [5]]),
        ("clampSum", clamp_sum, [[1, 2], [100, 101], [M64, M64], [0, 100]]),
        ("nested", nested_inl, [[0], [3], [2**31], [2**32], [3037000500]]),
    ]

    # ------------------------------------------------------------------ lean_names_order
    def names_total(x, n):
        s = 0
        for i in range(n):
            s = wadd(64, s, wadd(64, x, i))
        return s

    CASE["lean_names_order"] = [
        ("total", names_total, [[5, 4], [2**64 - 1, 3], [0, 0]]),
        ("bag", lambda x: wadd(64, 9, wadd(64, x, 1)), [[10], [2**64 - 1]]),
    ]
