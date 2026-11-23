"""Expected outputs of the `generics` cases of SPEC-v2 §3 (`tests/cases/gen_*`): modules
instantiated with different constants, and constants computed by `const fun`s at compile
time. Loaded by tools/gen_case_expects.py, which calls `register`.

Each instance is modelled as the module's functions applied to that instance's parameters,
operation by operation in Clever's evaluation order, raising `Trap` where the program traps.
Constants that the compiler computes with a `const fun` are computed here from their
mathematical definition (Python's `pow`), not by running the `const fun`. Nothing here is
derived from `clever run`.
"""

M64 = 2**64 - 1
PRE = "precondition failed"


def register(m):
    Trap = m.Trap
    add, mul, wadd, wsub, wmul = m.add, m.mul, m.wadd, m.wsub, m.wmul
    idx, CASE = m.idx, m.CASE
    Out = m.Out

    def rem(a, b):
        if b == 0:
            raise Trap(m.DIV0)
        return a % b

    # ------------------------------------------------------------- gen_instances
    SMALL = (7, 3, [1, 2, 3])
    BIG = (1000003, 5, [5, 6, M64])

    def add_mod(inst, a, b):
        mod = inst[0]
        if not (a < mod and b < mod):
            raise Trap(PRE)
        s = add(64, a, b)
        return s - mod if s >= mod else s

    def dot(inst, xs):
        mod, n, w = inst
        acc = 0
        for i in range(n):
            acc = add_mod(inst, acc, rem(wmul(64, idx(xs, i), idx(w, i % 3)), mod))
        return acc

    def last(inst, xs):
        return idx(xs, inst[1] - 1)

    def mix(inst, a, b):
        return (a ^ b) & (inst[0] | inst[2][0])

    CASE["gen_instances"] = [
        ("addSmall", lambda a, b: add_mod(SMALL, a, b),
         [[0, 0], [3, 3], [6, 6], [6, 1], [7, 0], [0, 7], [M64, 1]]),
        ("addBig", lambda a, b: add_mod(BIG, a, b),
         [[6, 6], [1000002, 1000002], [1000002, 1], [1000003, 0], [500000, 500003]]),
        ("dotSmall", lambda xs: dot(SMALL, xs),
         [[[1, 2, 3]], [[6, 6, 6]], [[M64, M64, M64]], [[0, 0, 0]]]),
        ("dotBig", lambda xs: dot(BIG, xs),
         [[[1, 2, 3, 4, 5]], [[M64, M64, M64, M64, M64]], [[10**9, 7, 2**63, 0, 1]]]),
        ("lasts", lambda a, b: wadd(64, last(SMALL, a), last(BIG, b)),
         [[[1, 2, 3], [4, 5, 6, 7, 8]], [[0, 0, M64], [0, 0, 0, 0, 1]]]),
        ("mixes", lambda a, b: wadd(64, mix(SMALL, a, b), mix(BIG, a, b)),
         [[0, 0], [M64, 0], [0x123456789, 0xFEDCBA987], [M64, M64]]),
        ("params", lambda: [7, 1000003, M64, 4], [[]]),
    ]

    # ------------------------------------------------------------- gen_constfun
    PM = 0xFFFFFFFF00000001
    QM = 1000000007

    def mont(mod):
        """(NINV, ONE, R2) of `module Mont` for modulus `mod`, from their definitions."""
        return [(-pow(mod, -1, 2**64)) % 2**64, 2**64 % mod, 2**128 % mod]

    def pow2_mod(k, mod):
        x = rem(1, mod)
        for _ in range(k):
            y = x + x
            x = (y - mod) % 2**64 if y > M64 or y >= mod else y
        return x

    def neg_inv64(m0):
        x = 1
        for _ in range(6):
            x = wmul(64, x, wsub(64, 2, wmul(64, m0, x)))
        return wsub(64, 0, x)

    big = 0x0123456789ABCDEFFEDCBA9876543210
    CASE["gen_constfun"] = [
        # the Montgomery product of the Montgomery forms, converted back: a b mod M
        ("pmul", lambda a, b: a * b % PM,
         [[0, 0], [1, 1], [2, 3], [PM - 1, PM - 1], [PM, 5], [M64, M64],
          [M64, 12345678901234567]]),
        ("qmul", lambda a, b: a * b % QM,
         [[2, 3], [QM - 1, QM - 1], [M64, M64], [123456789, 987654321]]),
        ("consts", lambda: mont(PM) + mont(QM) + [big % 2**64, big >> 64], [[]]),
        ("runtimePow", pow2_mod,
         [[0, 7], [3, 7], [64, 1000000007], [128, PM], [200, M64], [5, 1], [5, 0]]),
        ("runtimeInv", neg_inv64, [[1], [PM], [QM], [M64], [2]]),
    ]
    # the compile-time constants agree with the run-time `const fun`s
    assert [pow2_mod(64, PM), pow2_mod(128, PM), neg_inv64(PM)] == \
        [mont(PM)[1], mont(PM)[2], mont(PM)[0]]

    # ------------------------------------------------------------- gen_nested
    def fadd(mod, a, b):
        return rem(add(64, rem(a, mod), rem(b, mod)), mod)

    def fmul(mod, a, b):
        return rem(mul(128, rem(a, mod), rem(b, mod)), mod)

    def ev(n, c, x):
        acc = 0
        for i in range(n):
            acc = fadd(97, fmul(97, acc, x), idx(c, n - 1 - i))
        return acc

    CASE["gen_nested"] = [
        ("ev3", lambda c, x: ev(3, c, x), [[[1, 2, 3], 10], [[96, 96, 96], 96], [[M64, 0, 1], 5]]),
        ("ev4", lambda c, x: ev(4, c, x), [[[1, 2, 3, 4], 10], [[0, 0, 0, 1], M64]]),
        ("swapped", lambda c, x: ev(3, c, x), [[[5, 6, 7], 2], [[0, 0, 0], 0]]),
        ("f17", lambda a, b: wadd(64, fadd(17, a, b), (fmul(17, a, b) << 8) % 2**64),
         [[3, 5], [16, 16], [M64, M64]]),
        ("ones", lambda: wadd(64, wadd(64, 1, 1), ev(4, [1, 1, 1, 1], 2)), [[]]),
        ("twice", lambda n: mul(64, n, 2), [[21], [2**63 - 1], [2**63]]),
        ("local", lambda x: wadd(64, 3, x), [[1], [M64]]),
    ]

    # ------------------------------------------------------------- gen_functor
    # SPEC-v3 §16.1: Quad over Fld(2, [7, 11]) adds componentwise modulo 7 and 11, Quad
    # over that instance does the same on four pairs; Shift adds a constant.
    MODS = [7, 11]

    def fld_add(a, b):
        return [rem(add(64, x, y), m) for x, y, m in zip(a, b, MODS)]

    def quad_n(n, a, b):
        if n == 2:
            return fld_add(a, b)
        h = n // 2
        return quad_n(h, a[:h], b[:h]) + quad_n(h, a[h:], b[h:])

    CASE["gen_functor"] = [
        ("quad", lambda a, b: quad_n(4, a, b), [[[1, 2, 3, 4], [6, 10, 6, 10]], [[M64, M64, 0, 0], [1, 0, 0, 0]]]),
        ("quart", lambda a, b: quad_n(8, a, b),
         [[[1, 2, 3, 4, 5, 6, 7, 8], [6, 10, 6, 10, 6, 10, 6, 10]]]),
        ("shift1", lambda a: fld_add(a, [3, 4]), [[[5, 9]], [[0, 0]]]),
        ("shift2", lambda a: quad_n(4, a, [1, 2, 3, 4]), [[[5, 9, 5, 9]]]),
        ("widths", lambda: [2, 4, 8], [[]]),
    ]

    # ------------------------------------------------------------- gen_constfun_calls
    # SPEC-v3 §16.9.3: constants computed by `const fun`s that call run-time functions
    def fib(n):
        return n if n < 2 else fib(n - 1) + fib(n - 2)

    G5 = [pow(3, 5, 97), pow(5, 5, 97)]

    def g5(i):
        if i >= 2:
            raise Trap(m.OOB)
        return G5[i]
    CASE["gen_constfun_calls"] = [
        ("g5", g5, [[0], [1], [2]]),
        ("g2", lambda i: [9, 25][i], [[0], [1]]),
        ("f20", lambda: fib(20) + 1, [[]]),
        ("fibPlusAt", lambda n, k: add(64, fib(n), k), [[10, 2], [0, 0], [3, M64]]),
        ("picked", lambda: 24, [[]]),
    ]

    # ------------------------------------------------------------- gen_type_member
    # SPEC-v3 §16.9.2: Limbs(N, P) has `type E = Array<U64, N>` (limb i of ofU64(x) is
    # (x + i) mod P); Quad(F) is F[u] / (u^2 - 1) with `data E(c0: F.E, c1: F.E)`, and
    # stacks. Every operation is checked arithmetic.
    class Lim:
        def __init__(self, n, p):
            self.n, self.p = n, p

        def of(self, x):
            return [rem(add(64, x, i), self.p) for i in range(self.n)]

        def add(self, a, b):
            return [rem(add(64, x, y), self.p) for x, y in zip(a, b)]

        def mul(self, a, b):
            return [rem(mul(64, x, y), self.p) for x, y in zip(a, b)]

        def sum(self, a):
            t = 0
            for v in a:
                t = add(64, mul(64, t, self.p), v)
            return t

    class Qd:
        def __init__(self, f):
            self.f = f

        def of(self, x):
            return (self.f.of(x), self.f.of(add(64, x, 1)))

        def add(self, a, b):
            return (self.f.add(a[0], b[0]), self.f.add(a[1], b[1]))

        def mul(self, a, b):
            f = self.f
            t = f.mul(a[1], b[1])
            c0 = f.add(f.mul(a[0], b[0]), t)
            return (c0, f.add(f.mul(a[0], b[1]), f.mul(a[1], b[0])))

        def sum(self, a):
            return add(64, mul(64, self.f.sum(a[0]), 1000), self.f.sum(a[1]))

    F7, F13 = Lim(2, 7), Lim(3, 13)
    Q7, Q13 = Qd(F7), Qd(F13)
    QQ7 = Qd(Q7)

    def tower_both(a, b):
        x, y = QQ7.of(a), QQ7.of(b)
        s, p = QQ7.add(x, y), QQ7.mul(x, y)
        return rem(add(64, QQ7.sum(s), QQ7.sum(p)), 1000000007)

    CASE["gen_type_member"] = [
        ("baseMul", lambda a, b: F13.sum(F13.mul(F13.of(a), F13.of(b))), [[3, 5], [12, 12], [M64, 0]]),
        ("quadMul", lambda a, b: Q7.sum(Q7.mul(Q7.of(a), Q7.of(b))), [[3, 5], [0, 6], [100, 200]]),
        ("quad13", lambda a, b: Q13.sum(Q13.add(Q13.of(a), Q13.of(b))), [[4, 9], [M64 - 1, 1]]),
        ("towerMul", lambda a, b: rem(QQ7.sum(QQ7.mul(QQ7.of(a), QQ7.of(b))), 1000000007),
         [[2, 3], [6, 6], [M64 - 2, 5]]),
        ("towerBoth", tower_both, [[2, 3], [5, 1]]),
    ]

    # ------------------------------------------------------------- gen_functor_order
    # The same Fld(2, [7, 11]), with the instances declared in reverse dependency order.
    CASE["gen_functor_order"] = [
        ("twice", lambda a: fld_add(a, a), [[[5, 9]], [[6, 10]]]),
        ("thrice", lambda a: fld_add(fld_add(a, a), a), [[[5, 9]], [[0, 1]]]),
    ]

    # ------------------------------------------------------------- gen_safegcd
    # lib/crypto/safegcd.clv's `Safegcd(M)`: 1 / a mod m in [0, m), 0 for a = 0, and the
    # constants it derives from M at compile time
    def limbs(x, n):
        return [(x >> (64 * i)) & M64 for i in range(n)]

    def signed62(x):
        return [(x >> (62 * i)) & (2**62 - 1) for i in range(4)] + [x >> 248]

    def inv_case(mod):
        def f(a):
            x = sum(v << (64 * i) for i, v in enumerate(a))
            return limbs(pow(x, -1, mod) if x else 0, 4)
        rng = __import__("random").Random(f"safegcd-{mod}")
        vals = [0, 1, 2, 3, mod - 1, mod - 2, mod // 2, 2**64 - 1, 2**64, 2**126 + 7, 2**62]
        vals = [v for v in vals if v < mod] + [rng.randrange(1, mod) for _ in range(8)]
        return f, [[limbs(v, 4)] for v in vals]

    P25519 = 2**255 - 19
    Q = 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001
    M127 = 2**127 - 1
    f25519, a25519 = inv_case(P25519)
    fq, aq = inv_case(Q)
    fs, asm = inv_case(M127)
    CASE["gen_safegcd"] = [
        ("inv25519", f25519, a25519),
        ("invq", fq, aq),
        ("invsmall", fs, asm),
        ("consts25519", lambda: [pow(P25519, -1, 2**62)] + signed62(P25519), [[]]),
        ("constsq", lambda: [pow(Q, -1, 2**62)] + signed62(Q), [[]]),
    ]

    # ------------------------------------------------------------- gen_trait_sub
    # a trait method `sub` on a record: Wrap(x).sub(Wrap(y)) = Wrap(x - y), wrapping
    def gl_nested(x, y):
        a = wadd(64, x, wsub(64, x, 1))
        return wsub(64, a, wsub(64, y, x))

    def view2(b, x):
        if len(b) < 3:
            raise Trap(m.OOB)
        return wadd(64, wadd(64, b[1], b[2]), x)

    CASE["gen_trait_sub"] = [
        ("gTail", lambda x, y: wsub(64, x, y), [[10, 3], [3, 10], [0, M64]]),
        ("gNested", gl_nested, [[10, 3], [0, 0], [M64, 5]]),
        ("local", lambda x, y: wadd(64, x, wsub(64, x, y)), [[10, 3], [1, M64]]),
        ("view", view2, [[[1, 2, 3, 4], 100], [[M64, M64, 2], 0], [[1, 2], 0]]),
    ]

    # ------------------------------------------------------------- gen_par_for
    # `par for` in generic code: each chunk loop is the sequential loop of SPEC-v3 §10.3
    def chunks(xs, n):
        count = len(xs) // n + (1 if len(xs) % n != 0 else 0)
        return [(i, i * n, min(n, len(xs) - i * n)) for i in range(count)]

    def go(src, out):
        out = list(out)
        if len(src) == len(out):
            for c, off, ln in chunks(out, 4):
                for j in range(ln):
                    i = wadd(64, wmul(64, c, 4), j)
                    x = src[i] if i < len(src) else 0
                    out[off + j] = wadd(64, x, 5)
        return Out(0, ("out", out))

    def go_elems(out):
        return Out(None, ("out", [wadd(64, i, wadd(64, x, 7)) for i, x in enumerate(out)]))

    def go_nested(out):
        out = list(out)
        for c, off, ln in chunks(out, 4):
            for d, doff, dln in chunks(out[off:off + ln], 2):
                for j in range(dln):
                    k = off + doff + j
                    out[k] = wadd(64, wadd(64, wmul(64, c, 10), d), wadd(64, out[k], 1))
        return Out(None, ("out", out))

    def go_default(out):
        out = list(out)
        for c, off, ln in chunks(out, 3):
            for j in range(ln):
                out[off + j] = wadd(64, wmul(64, out[off + j], 3), c)
        return Out(None, ("out", out))

    def go_stamp(out):
        out = list(out)
        for c, off, ln in chunks(out, 2):
            for j in range(ln):
                out[off + j] = wadd(64, wmul(64, c, 100), j)
        return Out(None, ("out", out))

    SEQ7 = [1, 2, 3, 4, 5, 6, 7]
    CASE["gen_par_for"] = [
        ("go", go, [[[1, 2, 3, 4, 5, 6], [0] * 6], [SEQ7, [0] * 7], [[M64] * 9, [0] * 9],
                    [[1, 2], [0]], [[], []]]),
        ("goElems", go_elems, [[[1, 2, 3]], [[M64, M64 - 6]], [[]]]),
        ("goNested", go_nested, [[SEQ7], [[M64] * 9], [[]]]),
        ("goDefault", go_default, [[SEQ7], [[M64, 1]], [[]]]),
        ("goStamp", go_stamp, [[[9] * 5], [[0]], [[]]]),
    ]
