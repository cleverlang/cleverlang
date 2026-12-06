"""Expected outputs of the `poly` cases of SPEC-v3 §3 (tests/cases/poly_*.clvr). Loaded by
tools/gen_case_expects.py, which calls `register`.

Each model follows the Clever source operation by operation, in Clever's evaluation order
(arguments left to right, then the measure check, then the call), and raises `Trap` where
the program traps. Recursion with `decreases` is modelled by `rec_check` below, which is
SPEC-v3 §3.7 written out: the callee's measure on the new arguments must be
lexicographically below the caller's measure on its own parameters. Nothing here is
derived from `clever run`.
"""

import sys

M8, M16, M32, M64 = (2**w - 1 for w in (8, 16, 32, 64))
REC = "recursion measure did not decrease"


def register(m):
    Trap = m.Trap
    add, sub, mul, rem, div = m.add, m.sub, m.mul, m.rem, m.div
    wadd, wsub = m.wadd, m.wsub
    CASE = m.CASE
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 50000))

    def rec_check(new, old):
        """Lexicographic `new < old` over tuples, else the `recMeasure` trap."""
        if not tuple(new) < tuple(old):
            raise Trap(REC)

    # ------------------------------------------------------------- poly_rec_measure

    def gcd(a, b):
        if b == 0:
            return a
        a2, b2 = b, rem(a, b)
        rec_check([b2], [b])
        return gcd(a2, b2)

    def fact(n):
        if n == 0:
            return 1
        n2 = sub(64, n, 1)
        rec_check([n2], [n])
        return mul(64, n, fact(n2))

    def sum_to(n):
        if n == 0:
            return 0
        n2 = sub(32, n, 1)
        rec_check([n2], [n])
        return add(64, n, sum_to(n2))

    def is_even(n):
        if n == 0:
            return True
        n2 = sub(32, n, 1)
        rec_check([n2], [n])
        return is_odd(n2)

    def is_odd(n):
        if n == 0:
            return False
        n2 = sub(32, n, 1)
        rec_check([n2], [n])
        return is_even(n2)

    def ack(mm, n):
        if mm == 0:
            return add(64, n, 1)
        if n == 0:
            a = sub(64, mm, 1)
            rec_check([a, 1], [mm, n])
            return ack(a, 1)
        a = sub(64, mm, 1)
        b = sub(64, n, 1)
        rec_check([mm, b], [mm, n])
        inner = ack(mm, b)
        rec_check([a, inner], [mm, n])
        return ack(a, inner)

    def down(n, step):
        if n < step or (step == 0 and n == 0):
            return n
        n2 = sub(64, n, step)
        rec_check([n2], [n])
        return add(64, 1, down(n2, step))

    def climb(n, k):
        if k == n:
            return k
        k2 = wadd(8, k, 2)
        rec_check([wsub(8, n, k2)], [wsub(8, n, k)])
        return climb(n, k2)

    def bits(x):
        if x == 0:
            return 0
        h = div(x, 2)
        rec_check([h], [x])
        return add(32, 1, bits(h))

    def count(n):
        # iterative: the recursion is `count(n - 1) + 1` with a measure that always
        # decreases, so the result is n (no overflow below 2^64)
        return n

    CASE["poly_rec_measure"] = [
        ("gcd", gcd, [[12, 18], [18, 12], [0, 0], [7, 0], [0, 7], [M64, M64 - 1],
                      [1071, 462], [2**63, 2**62 + 2**61]]),
        ("fact", fact, [[0], [1], [5], [20], [21]]),
        ("sumTo", sum_to, [[0], [1], [100], [5000]]),
        ("isEven", is_even, [[0], [7], [1000], [3001]]),
        ("isOdd", is_odd, [[0], [7], [1000]]),
        ("ack", ack, [[0, 0], [1, 2], [2, 3], [3, 3], [0, M64]]),
        ("down", down, [[10, 3], [9, 3], [5, 0], [0, 0], [M64, 2**62], [3, 5]]),
        ("climb", climb, [[10, 2], [9, 2], [0, 0], [M8, 1], [7, 7]]),
        ("bits", bits, [[0], [1], [255], [256], [M64]]),
        ("count", count, [[0], [1], [10000]]),
    ]

    register_generic(m)
    register_generic_rec(m)
    register_generic_adt(m)
    register_trait(m)
    register_operator(m)
    register_generic_data(m)
    register_template(m)
    register_template_once(m)
    register_trait_more(m)
    register_derive(m)
    register_by(m)
    register_eq_values(m)
    register_tuple_values(m)
    register_eq_more(m)
    register_defaults(m)
    register_show(m)
    register_stored(m)
    register_codec(m)
    register_receiver_lambda(m)
    register_std_receiver_lambda(m)


def register_generic(m):
    """poly_generic_fun: generic functions are ordinary functions of their instances; the
    models below are written per instance, from the source."""
    Trap, CASE = m.Trap, m.CASE
    OOB = m.OOB
    M8, M16, M32, M64 = (2**w - 1 for w in (8, 16, 32, 64))

    def choose(c, a, b):
        return a if c else b

    def rotate(xs):
        return [xs[1], xs[2], xs[3], xs[0]]

    def at(xs, i):
        if i >= len(xs):
            raise Trap(OOB)
        return xs[i]

    def swapped(a, b, i, j):
        xs = [a, b, (a + 1) % 2**16, (b + 1) % 2**16]
        t = at(xs, i)
        at(xs, j)                      # the read of xs[j] (place before value)
        xs[i] = xs[j]
        xs[j] = t
        return xs

    def points(x, y, c):
        p = choose(c, (x, y), (y, x))
        return ("Point",) + p

    def nested(x):
        row = [(x + k) % 2**64 for k in range(4)]
        return rotate([row, rotate(row), rotate(rotate(row)), rotate(rotate(rotate(row)))])

    CASE["poly_generic_fun"] = [
        ("chooseU64", choose, [[True, 1, 2], [False, 1, 2], [False, 0, M64]]),
        ("chooseBool", choose, [[True, True, False], [False, True, False]]),
        ("chooseI8", choose, [[True, 1, -3], [False, 1, -3], [False, 127, -128]]),
        ("pairMixed", lambda c, a, b, x, y: choose(not c, x, y),
         [[True, 1, 2, 3, 4], [False, 1, 2, 3, 2**128 - 1]]),
        ("thirdOf", lambda a, b, c: c, [[1, True, 7], [M8, False, M16]]),
        ("firstOf", lambda a, b: a, [[5, 6], [M32, 0]]),
        ("rotated", lambda a, b, c, d: rotate([a, b, c, d]), [[1, 2, 3, 4], [M64, 0, 1, 2]]),
        ("swapped", swapped, [[1, 2, 0, 3], [1, 2, 2, 2], [M16, 2, 1, 2], [1, 2, 0, 4],
                              [1, 2, 4, 0], [1, 2, M64, 0]]),
        ("points", points, [[3, 4, False], [3, 4, True], [M32, 0, True]]),
        ("nested", nested, [[10], [M64 - 1]]),
        ("literals", lambda c: choose(c, 7, 9), [[True], [False]]),
        ("literalArray", lambda c: rotate([1, 2, 3, 1 if c else 0]), [[True], [False]]),
    ]


def register_generic_rec(m):
    """poly_generic_rec: recursive generic functions, per instance, with the measure checks of
    SPEC-v3 §3.7 written out (`rec_check`)."""
    Trap, CASE = m.Trap, m.CASE
    M8, M16, M32, M64 = (2**w - 1 for w in (8, 16, 32, 64))

    def rec_check(new, old):
        if not tuple(new) < tuple(old):
            raise Trap(REC)

    def nth(xs, i, k):
        while k != 0:
            k2 = k - 1                      # k > 0: no overflow
            rec_check([k2], [k])
            i, k = (i + 1) % 2**64, k2
        return xs[i % 8]

    def nth_u32(a, i, k):
        return nth([(a + j) % 2**32 for j in range(8)], i, k)

    def nth_bool(i, k):
        return nth([True, False, False, True, True, True, False, True], i, k)

    def pp(a, b, n, mm):
        # ping(a, b, n, m) / pong(b, a, n, m), iteratively; the result is always `b`
        state = ("ping", n, mm)
        while True:
            f, n, mm = state
            if f == "ping":
                if n == 0:
                    return b
                n2 = m.sub(32, n, 1)
                m2 = (mm + 3) % 2**32
                rec_check([n2, m2], [n, mm])
                state = ("pong", n2, m2)
            else:
                if mm == 0:
                    return b
                m2 = m.sub(32, mm, 1)
                rec_check([n, m2], [n, mm])
                state = ("ping" if mm % 2 == 0 else "pong", n, m2)

    def filled(v, w):
        xs = [w] * 6
        i = 2
        while True:
            if i >= 6:
                return xs
            xs[i] = v
            i2 = m.add(64, i, 1)
            rec_check([(6 - i2) % 2**64], [(6 - i) % 2**64])
            i = i2

    def stuck(x, n):
        if n == 0:
            return x
        rec_check([n], [n])

    CASE["poly_generic_rec"] = [
        ("nthU32", nth_u32, [[10, 3, 20], [0, 0, 0], [M32, 7, 1], [5, M64, 2], [1, 2, 10000]]),
        ("nthBool", nth_bool, [[1, 6], [0, 0], [3, 13]]),
        ("pp", pp, [[1, 2, 3, 2], [1, 2, 0, 0], [1, 2, 5, M32], [9, M16, 40, 7]]),
        ("filledU8", filled, [[7, 1], [0, M8]]),
        ("stuckU64", stuck, [[5, 0], [5, 1], [M64, M8]]),
    ]


def register_generic_adt(m):
    """poly_generic_adt: generic functions over `T?` (None is Python's None)."""
    CASE = m.CASE
    M32 = 2**32 - 1

    def find(x):
        return x * 2 if x < 10 else None

    def find_pair(x):
        return ("Pair", x, x + 1) if x < 10 else None

    def or_else(x, d):
        return d if x is None else x

    def first_some(a, b):
        return a if a is not None else b

    def last_found(a, b, c, d):
        acc = None
        for v in (find(a), find(b), find(c), find(d)):   # measure 4 -% i: 4, 3, 2, 1, 0
            acc = v if v is not None else acc
        return or_else(acc, 99)

    CASE["poly_generic_adt"] = [
        ("orElseU32", lambda x, d: or_else(find(x), d), [[3, 9], [30, 9], [9, M32]]),
        ("orElsePair", lambda x: or_else(find_pair(x), ("Pair", 0, 0)), [[4], [40]]),
        ("firstOf", lambda x, y: or_else(first_some(find(x), find(y)), 77), [[20, 3], [20, 30], [1, 2]]),
        ("counted", lambda x, y, z: sum(1 for v in (find(x), find(y), find(z)) if v is not None),
         [[1, 2, 3], [11, 2, 30], [10, 11, 12]]),
        ("lastFound", last_found, [[1, 2, 30, 40], [10, 20, 30, 40], [1, 20, 3, 40], [0, 0, 0, 9]]),
    ]


def register_trait(m):
    """poly_trait: traits with impls for Rect, Square and U64, modelled as Python classes;
    every arithmetic step is checked like Clever's (`m.mul`, `m.add`)."""
    CASE = m.CASE
    M64, M32 = 2**64 - 1, 2**32 - 1
    mul, add = m.mul, m.add

    class Rect:
        def __init__(s, w, h): s.w, s.h = w, h
        def area(s): return mul(64, s.w, s.h)
        def scaled(s, k): return Rect(mul(64, s.w, k), mul(64, s.h, k))
        @staticmethod
        def unit(): return Rect(1, 1)
        def doubled(s): return s.scaled(2)            # the trait's default
        def tag(s): return 7
        def tagPlus(s, k): return add(32, s.tag(), k)  # the trait's default

    class Square:
        def __init__(s, x): s.s = x
        def area(s): return mul(64, s.s, s.s)
        def scaled(s, k): return Square(mul(64, s.s, k))
        @staticmethod
        def unit(): return Square(1)
        def doubled(s): return Square(add(64, s.s, s.s))   # the override
        def tag(s): return 9
        def tagPlus(s, k): return mul(32, k, 100)

    class Word:                                       # impl Shape for U64
        def __init__(s, v): s.v = v
        def area(s): return s.v
        def scaled(s, k): return Word(mul(64, s.v, k))
        @staticmethod
        def unit(): return Word(1)
        def doubled(s): return s.scaled(2)

    def grow_area(x, k):
        return x.scaled(k).doubled().area()

    def label(x, k):
        return add(64, x.area(), x.tagPlus(k))

    CASE["poly_trait"] = [
        ("rects", lambda w, h: add(64, Rect(w, h).area(), Rect(h, w).area()), [[2, 3], [0, M64], [2**32, 2**32]]),
        ("squares", lambda s, k: grow_area(Square(s), k), [[3, 2], [2**31, 1], [2**31, 2]]),
        ("rectGrow", lambda w, h, k: grow_area(Rect(w, h), k), [[1, 2, 3], [M32, 1, 2]]),
        ("scalars", lambda a, k: grow_area(Word(a), k), [[5, 3], [2**62, 1], [2**62, 2]]),
        ("units", lambda: add(64, add(64, Rect.unit().area(), Square.unit().area()), Word.unit().area()), [[]]),
        ("labels", lambda w, s, k: add(64, label(Rect(w, w), k), label(Square(s), k)),
         [[2, 3, 4], [0, 0, M32 - 6], [0, 0, M32 - 7]]),
        ("direct", lambda w, h: add(64, Rect(w, h).doubled().area(), Rect.unit().area()), [[2, 3], [2**31, 2**31]]),
    ]


def register_operator(m):
    """poly_operator: arithmetic in GF(2^61 - 1) and GF(Goldilocks) with Python integers;
    `pow` is square-and-multiply with the `while` measure `k` (always decreasing)."""
    CASE = m.CASE
    P61, PGL = 2**61 - 1, 2**64 - 2**32 + 1
    M64 = 2**64 - 1

    def m61_ops(a, b):
        x, y = a % P61, b % P61
        t = (x * y) % P61                  # times
        t = (t + x) % P61                  # plus: x + y < 2^62, no overflow
        t = (t + P61 - y) % P61            # minus
        nx = (P61 - x) % P61               # unaryMinus
        return (t + nx) % P61

    def pow_(x, e, p):
        # the same steps as the Clever loop (r, b, k), so the overflow-free U128 products
        # and the reductions match
        r, b, k = 1, x, e
        while k > 0:
            if k & 1 == 1:
                r = (r * b) % p
            b = (b * b) % p
            k >>= 1
        return r

    CASE["poly_operator"] = [
        ("m61Ops", m61_ops, [[5, 7], [0, 0], [P61 - 1, P61 - 1], [M64, 2**61], [2**61 - 2, 1]]),
        ("m61Pow", lambda a, e: pow_(a % P61, e, P61), [[3, 10], [2, 61], [0, 0], [M64, M64], [123456789, P61 - 2]]),
        ("glPow", lambda a, e: pow_(a % PGL, e, PGL), [[3, 100], [7, PGL - 2], [M64, 2**63], [0, 5], [5, 0]]),
        ("fermat", lambda a: pow_(a % P61, P61 - 1, P61) == 1 and pow_(a % PGL, PGL - 1, PGL) == 1,
         [[12345], [1], [P61], [P61 * 3]]),
    ]


def register_generic_data(m):
    """poly_generic_data: generic records are tuples ("Pair", first, second), enums are
    ("Left", l) / ("Right", r) and None / ("Just", x); checked arithmetic as in Clever."""
    CASE = m.CASE
    add, mul = m.add, m.mul

    def swapped(a, b):
        p = ("Pair", a, b)
        q = ("Pair", p[2], p[1])                  # swap
        return add(64, q[1], q[2])

    def either(x, left):
        if left:
            return x                              # Left(x), pick: e.l.toU64()
        return mul(64, x, 2)                      # Right(x * 2), pick: e.r

    def maybe(x, has):
        j = 100 if has else 0                     # isJust(m)
        return add(32, x if has else 7, j)        # orDefault(m, 7) + j

    def named(a, b):
        p = ("Pair", b, a)                        # second = a, first = b
        q = ("Pair", p[1], 1)                     # copy(second = 1)
        return add(32, add(32, mul(32, p[1], 10), q[2]), 2)   # + ORIGIN.second

    def triple(a, b, c):
        k = 1000 if c else 0
        return add(64, add(64, a, b), k)

    def found(x):
        p = ("Pair", x, mul(32, x, x)) if x < 10 else None
        return (p if p is not None else ("Pair", 0, 0))[2]

    CASE["poly_generic_data"] = [
        ("swapped", swapped, [[3, 4], [0, 2**64 - 1], [2**32 - 1, 2**64 - 2**32]]),
        ("boxed", lambda x: x, [[9], [2**16 - 1]]),
        ("nested", lambda x: x, [[5], [255]]),
        ("either", either, [[5, True], [4000000000, False], [2**32 - 1, True]]),
        ("maybe", maybe, [[5, True], [5, False], [2**32 - 100, True], [2**32 - 1, True]]),
        ("named", named, [[2, 3], [0, 0], [5, 429496729]]),
        ("triple", triple, [[1, 2, True], [255, 65535, False]]),
        ("found", found, [[4], [11], [9], [0]]),
        ("mk", lambda a: ("Pair", a, a > 3), [[4], [2], [2**32 - 1]]),
        ("ext", lambda x, y: add(32, x, y), [[5, 7], [2**32 - 1, 0], [2**32 - 1, 1]]),
    ]


def register_template(m):
    """poly_template: templates are Python functions taking Python functions; captured
    `var`s are cells (one-element lists) the lambdas update; checked arithmetic as in
    Clever, in its evaluation order."""
    CASE = m.CASE
    add, mul, sub = m.add, m.mul, m.sub

    def repeat(n, f):
        for i in range(n):
            f(i)

    def apply_twice(x, f):
        return f(f(x))

    def fold(xs, init, f):
        acc = init
        for x in xs:
            acc = f(acc, x)
        return acc

    def sum_mapped(xs, g):
        s = fold(xs, 0, lambda a, x: add(64, a, g(x)))
        return add(64, s, fold(xs, 0, lambda a, x: add(64, a, x)))

    def sum_to(n):
        t = [0]
        def body(i):
            t[0] = add(64, t[0], i)
        repeat(n, body)
        return t[0]

    def folds(a, b):
        xs = [a, b, add(64, a, b), 1, 2, 3]
        mx = fold(xs, 1, lambda acc, x: x if x > acc else acc)
        return add(64, mx, sum_mapped(xs, lambda x: mul(64, x, 2)))

    def weighted(x, y, z):
        w = 0
        for i, v in enumerate([x, y, z]):
            w = add(64, w, mul(64, add(64, i, 1), v))
        return w

    def countdown(n):
        s, last = [0], [0]
        def body(it):
            s[0] = add(64, mul(64, s[0], 10), it)
            last[0] = it
        k = n
        while k != 0:                            # measure n decreases by one each call
            body(k)
            k = sub(32, k, 1)
        return add(64, s[0], last[0])

    def once(x, k):
        return add(64, add(64, x, k), mul(64, k, k))

    def pair_up(k):
        n = 0
        for _ in range(k):
            n = add(32, n, 1)
        return n                                 # applyTwice(x) { it } has no effect

    CASE["poly_template"] = [
        ("sumTo", sum_to, [[10], [0], [100000]]),
        ("scaled", lambda x, k: apply_twice(x, lambda it: mul(32, it, k)), [[3, 4], [0, 9], [65536, 65536], [2**16, 2**15]]),
        ("folds", folds, [[5, 7], [0, 0], [2**63, 2**63 - 1], [2**62, 2**62]]),
        ("weighted", weighted, [[1, 2, 3], [255, 255, 255], [0, 0, 0]]),
        ("countdown", countdown, [[4], [0], [9], [20]]),
        ("once", once, [[5, 3], [0, 0], [2**64 - 1, 1], [1, 2**32]]),
        ("generic", lambda x, k: add(32, pair_up(k), pair_up(add(32, k, 1))), [[1, 3], [7, 0], [0, 5]]),
    ]


def register_template_once(m):
    """poly_template_once: `Bytes.zeros(n)` has length n; moving it into a `once` lambda
    and reading it in a lambda that runs twice."""
    CASE = m.CASE
    add = m.add
    CASE["poly_template_once"] = [
        ("moved", lambda n: add(64, n, 1), [[5], [0]]),
        ("borrowed", lambda n: add(64, add(64, n, n), n), [[5], [0], [100]]),
        ("chosen", lambda n, which: n if which else add(64, n, 1), [[3, True], [3, False], [0, False]]),
    ]


def register_trait_more(m):
    """poly_trait_more: Cell weighs v, a U32 weighs 2v; widths 10 (Cell), 4 (U32), 100 (Box);
    ranks 1 (Cell), 2 (U32); a Box weighs its inner weight + 1. Checked arithmetic."""
    CASE = m.CASE
    add, mul, wadd = m.add, m.mul, m.wadd

    def best(wx, wy, rank, width):
        # heavier: weight(x) > weight(y); score = rank * WIDTH + weight
        w = wx if wx > wy else wy
        return add(64, mul(64, rank, width), w)

    def cells(a, b):
        return best(a, b, 1, 10)

    def ints(a, b):
        return best(mul(64, a, 2), mul(64, b, 2), 2, 4)

    def boxes(a):
        u = add(64, add(64, add(64, mul(64, a, 2), 1), 1), 100)
        c = add(64, add(64, add(64, a, 1), 1), 100)
        return add(64, u, c)

    def monoids(a, b, c):
        s32 = wadd(32, wadd(32, wadd(32, a, b), c), 0)
        s64 = wadd(64, wadd(64, wadd(64, a, b), (c << 32) & (2**64 - 1)), 0)
        return wadd(64, s32, s64)

    def grid(i, v):
        g = [1, 2, 3]
        g[0 if i == 0 else 1 if i == 1 else 2] = v
        g[2] = add(32, g[2], 5)
        return add(32, add(32, mul(32, g[0], 100), mul(32, g[1], 10)), g[2])

    CASE["poly_trait_more"] = [
        ("cells", cells, [[3, 5], [5, 3], [2**32 - 1, 0]]),
        ("ints", ints, [[3, 5], [9, 1], [2**32 - 1, 2**32 - 1]]),
        ("widths", lambda: 10018, [[]]),
        ("boxes", boxes, [[3], [0], [2**32 - 1]]),
        ("monoids", monoids, [[1, 2, 3], [2**32 - 1, 1, 2**32 - 1], [0, 0, 0]]),
        ("grid", grid, [[1, 7], [0, 9], [5, 2**32 - 6], [2, 2**32 - 5]]),
    ]


def register_derive(m):
    """derive_eq_ord: derived Eq/Ord are Python tuple comparison (fields in order; an enum
    as (variant index, fields)); `I16` arguments are signed values."""
    CASE = m.CASE
    add, mul = m.add, m.mul

    def cmp(a, b):
        return 0 if a < b else 1 if a == b else 2

    def points(ax, ay, bx, by):
        a, b = (ax, ay), (bx, by)
        r = 0
        for cond, k in ((a == b, 1), (a != b, 10), (a < b, 100), (a <= b, 1000),
                        (a > b, 10000), (a >= b, 100000)):
            if cond:
                r += k
        return r

    def shape(k, a, b):
        return (0,) if k == 0 else (1, a) if k == 1 else (2, a, b)

    def shapes(k1, a1, b1, k2, a2, b2):
        x, y = shape(k1, a1, b1), shape(k2, a2, b2)
        return add(32, mul(32, cmp(x, y), 10), 1 if x == y else 0)

    def boxes(a, b):
        return add(64, max(a, b), max(a, b))

    CASE["derive_eq_ord"] = [
        ("points", points, [[1, 2, 1, 2], [1, 2, 1, 3], [1, -5, 1, 3], [2, 0, 1, 9],
                            [0, -32768, 0, 32767], [4294967295, 0, 0, 0]]),
        ("shapes", shapes, [[0, 1, 2, 0, 3, 4], [0, 0, 0, 1, 0, 0], [1, 5, 0, 1, 5, 9],
                            [1, 6, 0, 1, 5, 0], [2, 1, 2, 2, 1, 3], [2, 1, 2, 1, 9, 9],
                            [2, 7, 7, 2, 7, 7]]),
        ("boxes", boxes, [[3, 9], [9, 3], [0, 0], [2**63, 2**63 - 1]]),
        ("loose", lambda a, b: (a & 255) == (b & 255), [[1, 257], [1, 2], [0, 4294967040]]),
        ("maxPoint", lambda ax, ay, bx, by: ("Point", *max((ax, ay), (bx, by))),
         [[1, -2, 1, 3], [5, 0, 4, 100], [0, -1, 0, -2]]),
    ]


def register_by(m):
    """poly_by: bump(n, k) = n + k * 3 (checked), STEP = 3, for `Raw` and for `Wrapped`, which
    delegates every method to its `Raw`."""
    CASE = m.CASE
    add, mul = m.add, m.mul

    def twice(a, k):
        n = add(64, a, mul(64, k, 3))
        n = add(64, n, mul(64, k, 3))
        return add(64, n, 3)

    CASE["poly_by"] = [
        ("direct", twice, [[1, 2], [0, 0], [2**64 - 10, 1], [2**64 - 10, 2]]),
        ("delegated", twice, [[1, 2], [0, 0], [2**64 - 10, 1], [2**64 - 10, 2]]),
        ("statics", lambda a, b: (100 if a == b else 0) + 3, [[4, 4], [4, 5]]),
    ]


def register_eq_values(m):
    """poly_eq_values: `==` on generic records is field by field; on arrays element by
    element; `<` and friends on arrays are lexicographic (Python's list order is exactly
    that for equal lengths)."""
    CASE = m.CASE
    M32 = 2**32 - 1

    def generic_pair(a, b):
        # samePair(x = (a, 1), y = (b, 1), z = (5, b)): z == (5, x.first) && x.second == y.second
        return (5, b) == (5, a) and 1 == 1

    def records_ne(a, b):
        x = [(a, [1, 2, 3]), (1, [0, 0, 0])]
        y = [(4, [1, 2, 3]), (1, [0, b, 0])]
        return x != y

    pairs = [[5, 5], [4, 5], [5, 4], [0, M32]]
    CASE["poly_eq_values"] = [
        ("pairEq", lambda a, b: (a, 7) == (b, 7), pairs),
        ("pairNe", lambda a, b: ((a, True), b) != ((1, True), 2), [[1, 2], [1, 3], [2, 2]]),
        ("genericPair", generic_pair, pairs),
        ("arrEq", lambda a, b: [1, a, 9] == [1, b, 9], pairs),
        ("arrLt", lambda a, b: [1, a, 9] < [1, b, 0], pairs + [[0, 0]]),
        ("arrLe", lambda a, b: [a, 3] <= [b, 3], pairs),
        ("arrGt", lambda a, b: [a, 0] > [b, 1], [[-1, -2], [-2, -1], [3, 3], [-2147483648, 2147483647]]),
        ("nestedGe", lambda a, b: [[a, 1], [2, 3]] >= [[b, 1], [2, 3]], pairs),
        ("recordsNe", records_ne, [[4, 0], [4, 5], [5, 0], [M32, 255]]),
        ("boolArrays", lambda a, b: [a, True] == [b, True], [[True, True], [True, False], [False, False]]),
    ]


def register_tuple_values(m):
    """tup_values: tuples with array, record, enum, Option and heap components (SPEC-v3
    §16.8), destructured, moved and dropped; components evaluated left to right."""
    CASE, Tup, Trap, add, mul, div = m.CASE, m.Tup, m.Trap, m.add, m.mul, m.div
    M8, M64 = 2**8 - 1, 2**64 - 1
    W = lambda v: v % 2**64

    def wide(x, y):
        lo = [W(x * y), W(y * 3)]
        hi = [W(x + y), W(y + 3)]
        return W(lo[0] + lo[1] + hi[0] + hi[1])

    def classify(x):
        if x == 0:
            return (0, (0, 0), 1, None)
        if x < 10:
            return (x, (x, mul(64, x, 2)), 2, x % 2**32)
        return (x // 10, (1, 2), 3, None)

    def use_classify(x):
        a, p, c, o = classify(x)
        ov = o if o is not None else 77
        t = add(64, mul(64, a, 1000), mul(64, p[0], 100))
        t = add(64, add(64, t, p[1]), mul(64, c, 10000))
        return add(64, t, mul(64, ov, 100000))

    def use_bufs(n):
        alen = add(64, n, 0) + 1
        k = add(64, n, 1)
        blen = mul(64, 2, add(64, n, 1))
        t = add(64, mul(64, alen, 10000), mul(64, blen, 100))
        return add(64, add(64, t, k), 7)

    def moves(n):
        k, mm = n + 1, n + 2
        return 9 * 1000 + 5 * 100 + k + mm

    def use_twice(x):
        return add(64, add(64, add(64, x, add(64, x, 1)), x), 1)

    def order(x):
        a = add(64, x, 1)
        return add(64, a, div(10, x))

    def use_eight(x):
        b, c, e, f, h = (x + 1) % 256, (x + 2) % 256, (x + 4) % 256, (x + 5) % 256, (x + 7) % 256
        return x + b + c + x + 4 + e + f + h + 1000

    def use_halves(a, b):
        return add(64, add(64, a, mul(64, b, 2)), mul(64, a, 3))

    CASE["tup_values"] = [
        ("wide", wide, [[3, 5], [M64, 2], [0, 0]]),
        ("useClassify", use_classify, [[0], [7], [55], [M64]]),
        ("useBufs", use_bufs, [[0], [3]]),
        ("moves", moves, [[0], [4]]),
        ("useTwice", use_twice, [[4], [M64 - 1], [M64]]),
        ("order", order, [[5], [0], [M64]]),
        ("useEight", use_eight, [[0], [250], [M8]]),
        ("useHalves", use_halves, [[3, 4], [M64, 0], [1, M64]]),
        ("pairOut", lambda x: Tup(([x, W(x + 1)], ("P", x, 7))), [[9], [M64]]),
        ("useNamed", lambda x: add(64, add(64, 2000 + mul(64, x, 100), mul(64, x, 2)), add(64, x, 1)),
         [[0], [5], [300]]),
    ]


def register_eq_more(m):
    """poly_eq_more: arrays through `T: Eq` / `T: Ord` (lexicographic, Python's list order),
    tuples compared component by component (Python's tuple order), unqualified static calls
    in impls and associated constants in constants (SPEC-v3 §16.9.4)."""
    CASE, Trap, div = m.CASE, m.Trap, m.div
    M8, M32, M64 = 2**8 - 1, 2**32 - 1, 2**64 - 1

    def dm(a, b):
        return (div(a, b), a % b)

    def arr_max(a, b):
        x, y = [a, 7], [b, 3]
        r = y if x < y else x
        return (r[0] + r[1]) % 256

    def tup_trap(a, b):
        x = dm(10, a)
        y = dm(10, b)
        return x == y

    pairs = [[13, 17], [17, 13], [17, 17], [3, 17], [21, 17], [M64, 0]]
    CASE["poly_eq_more"] = [
        ("arrSame", lambda a, b: [a, 1] == [b, 1], [[1, 1], [1, 2], [M64, M64]]),
        ("arrLess", lambda a, b: [1, a] < [1, b], [[1, 2], [2, 2], [3, 2]]),
        ("nestedLess", lambda a, b: [[a, 0], [1, 1]] < [[b, 0], [1, 2]], [[1, 1], [2, 1], [0, M32]]),
        ("recArrLess", lambda a, b: [(a, 1), (0, 0)] < [(b, 1), (0, 1)], [[3, 3], [4, 3], [3, 4]]),
        ("arrMax", arr_max, [[5, 5], [6, 5], [4, 5], [M8, 0]]),
        ("tupEq", lambda a, b: dm(a, 10) == dm(b, 10), pairs),
        ("tupNe", lambda a, b: dm(a, 10) != (b, 3), [[13, 1], [13, 2], [23, 1]]),
        ("tupLt", lambda a, b: dm(a, 10) < dm(b, 10), pairs),
        ("tupLe", lambda a, b: dm(a, 10) <= dm(b, 10), pairs),
        ("tupGt", lambda a, b: dm(a, 10) > dm(b, 10), pairs),
        ("tupGe", lambda a, b: dm(a, 10) >= dm(b, 10), pairs),
        ("tupTrap", tup_trap, [[0, 1], [1, 0], [3, 3], [3, 4]]),
        ("tupArr", lambda a, b: ([a, a], 1) < ([b, b], 1), [[2, 3], [3, 3], [4, 3]]),
        ("boxZero", lambda x: x == 0, [[0], [4]]),
        ("widths", lambda x: 80 + 4 + 7 + 9000, [[1]]),
    ]


def register_defaults(m):
    """poly_defaults: a parameter (field) left out takes its default, computed from the
    earlier parameters (fields)."""
    CASE = m.CASE
    add, mul = m.add, m.mul
    M8, M32, M64 = 2**8 - 1, 2**32 - 1, 2**64 - 1

    def pad(a, b=None, n=2):
        if b is None:
            b = a
        return add(64, add(64, a, mul(64, b, 3)), n)

    CASE["poly_defaults"] = [
        ("pickFirst", lambda a, b: a, [[1, 2], [M32, 0]]),
        ("pickSecond", lambda a, b: b, [[1, 2], [M32, 0]]),
        ("padDefault", lambda a: pad(a), [[0], [7], [2**62], [M64 // 4 + 1]]),
        ("padGiven", lambda a, b: pad(a, b, 10), [[1, 2], [0, 0], [M64 - 10, 0], [M64 - 9, 0]]),
        ("boxDefault", lambda a: add(32, mul(32, a, 10), 1), [[0], [42], [429496729], [429496730]]),
        ("boxNamed", lambda a: add(32, mul(32, a, 10), 4), [[0], [42], [429496729]]),
        ("slotDefault", lambda a: 3, [[0], [M8]]),
        ("slotGiven", lambda a, w: add(32, w, a), [[1, 2], [M8, M32 - M8], [M8, M32 - M8 + 1]]),
    ]


def register_show(m):
    """derive_show: SPEC-v3 §0.8 F7 rendering, written out here: records `R(a, b)`, enum
    variants `E.V` / `E.V(a)`, `Some(x)` / `None`, `Bytes` as `x"hex"`, `String` as a JSON
    string (Python's json.dumps with ensure_ascii=False), arrays `[a, b]`. A `String`
    result is itself printed as a JSON string."""
    import json
    CASE = m.CASE

    class S:
        def __init__(self, text):
            self.text = text

        def __str__(self):
            return json.dumps(self.text, ensure_ascii=False)

    def js(t):
        return json.dumps(t, ensure_ascii=False)

    def point(x, y):
        return f"Point({x}, {y})"

    def shape(a, r, k):
        if k == 0:
            return "Shape.Dot"
        if k == 1:
            return f"Shape.Circle({point(a, 1)}, {r})"
        return f"Shape.Tagged({'true' if r > 5 else 'false'})"

    def user(name, key, pts, best):
        b = "None" if best is None else f"Some({best})"
        return f"User({js(name)}, x\"{key.hex()}\", [{', '.join(map(str, pts))}], {b})"

    def users(n, best):
        u = user('q"\n' + str(n), bytes([1, 255]), [1, 2, 3], None)
        v = user("é\t", b"", [0, 65535, 0], best)
        return S(f"{u}; {v}")

    def generic(a, c):
        bx = f"Box(Box({'true' if a else 'false'}))"
        return S(f"{bx} <{c}C> <{c}> <Box({point(1, 2)})>")

    CASE["derive_show"] = [
        ("points", lambda a, b: S(point(a, b)), [[0, 0], [-5, 9], [-2147483648, 2**64 - 1]]),
        ("shapes", lambda a, r, k: S(shape(a, r, k)), [[2, 9, 0], [2, 9, 1], [-7, 0, 1], [0, 5, 2], [0, 6, 9]]),
        ("users", users, [[5, 9], [-12, 0], [0, 4294967295]]),
        ("generic", generic, [[True, -3], [False, 32767], [True, -32768]]),
    ]


def register_codec(m):
    """derive_codec: SCALE (parity-scale-codec 3) written out from its documentation, and a
    second format `Le` (here: `U32` big-endian), for the types of the case. Integers are
    fixed-width little-endian two's complement, `Bool` one byte 0/1, compact integers in
    the four modes (the shortest form only, everything else NonCanonical), `Option<bool>`
    one byte 0/1/2, other options and `Result` a 0/1 tag then the payload, enums a one-byte
    discriminant, records and arrays their parts in order. Decoding errors are numbered
    Eof=1, Invalid=2, NonCanonical=3, Overflow=4, as the case's `errCode`."""
    import json
    CASE = m.CASE

    class S:
        def __init__(self, text):
            self.text = text

        def __str__(self):
            return json.dumps(self.text, ensure_ascii=False)

    class B:
        def __init__(self, b):
            self.b = bytes(b)

        def __str__(self):
            return 'x"' + self.b.hex() + '"'

    class DecErr(Exception):
        pass

    EOF_, INVALID, NONCANON, OVERFLOW = 1, 2, 3, 4

    def compact_enc(v):
        if v < 1 << 6:
            return bytes([v << 2])
        if v < 1 << 14:
            return ((v << 2) | 1).to_bytes(2, "little")
        if v < 1 << 30:
            return ((v << 2) | 2).to_bytes(4, "little")
        n = (v.bit_length() + 7) // 8
        return bytes([((n - 4) << 2) | 3]) + v.to_bytes(n, "little")

    def compact_dec(b, o):
        if o >= len(b):
            raise DecErr(EOF_)
        mode = b[o] & 3
        if mode == 0:
            return b[o] >> 2, o + 1
        if mode == 1:
            if o + 2 > len(b):
                raise DecErr(EOF_)
            v = int.from_bytes(b[o:o + 2], "little") >> 2
            if v < 1 << 6:
                raise DecErr(NONCANON)
            return v, o + 2
        if mode == 2:
            if o + 4 > len(b):
                raise DecErr(EOF_)
            v = int.from_bytes(b[o:o + 4], "little") >> 2
            if v < 1 << 14:
                raise DecErr(NONCANON)
            return v, o + 4
        n = (b[o] >> 2) + 4
        if n > 16:
            raise DecErr(OVERFLOW)
        if o + 1 + n > len(b):
            raise DecErr(EOF_)
        if b[o + n] == 0:
            raise DecErr(NONCANON)
        v = int.from_bytes(b[o + 1:o + 1 + n], "little")
        if v < 1 << 30:
            raise DecErr(NONCANON)
        return v, o + 1 + n

    # type descriptors: ("u", w, endian) ("i", w) "bool" ("compact", w) ("arr", t, n)
    # ("opt", t) ("res", a, b) ("rec", [t..]) ("enum", {tag: [t..]})
    def enc(t, v):
        if t == "bool":
            return bytes([1 if v else 0])
        if t in ("bytes", "str"):
            return compact_enc(len(v)) + bytes(v)
        k = t[0]
        if k == "buf":
            return compact_enc(len(v)) + b"".join(enc(t[1], x) for x in v)
        if k == "u":
            return v.to_bytes(t[1] // 8, t[2])
        if k == "i":
            return (v % (1 << t[1])).to_bytes(t[1] // 8, "little")
        if k == "compact":
            return compact_enc(v)
        if k == "arr":
            return b"".join(enc(t[1], x) for x in v)
        if k == "opt":
            if t[1] == "bool":
                return bytes([0 if v is None else (1 if v else 2)])
            return b"\x00" if v is None else b"\x01" + enc(t[1], v)
        if k == "res":
            tag, x = v
            return bytes([0]) + enc(t[1], x) if tag == "ok" else bytes([1]) + enc(t[2], x)
        if k == "rec":
            return b"".join(enc(ft, x) for ft, x in zip(t[1], v))
        if k == "enum":
            tag, xs = v
            return bytes([tag]) + b"".join(enc(ft, x) for ft, x in zip(t[1][tag], xs))
        raise ValueError(t)

    def byte(b, o):
        if o >= len(b):
            raise DecErr(EOF_)
        return b[o]

    def dec(t, b, o):
        if t == "bool":
            x = byte(b, o)
            if x > 1:
                raise DecErr(INVALID)
            return x == 1, o + 1
        if t in ("bytes", "str"):
            n, o = compact_dec(b, o)
            if o > len(b) or n > len(b) - o:
                raise DecErr(EOF_)
            v = bytes(b[o:o + n])
            if t == "str":
                try:
                    v.decode("utf-8")
                except UnicodeDecodeError:
                    raise DecErr(INVALID)
            return v, o + n
        k = t[0]
        if k == "buf":
            n, o = compact_dec(b, o)
            if o > len(b) or n > len(b) - o:
                raise DecErr(EOF_)
            out = []
            for _ in range(n):
                x, o = dec(t[1], b, o)
                out.append(x)
            return out, o
        if k in ("u", "i"):
            n = t[1] // 8
            if o + n > len(b):
                raise DecErr(EOF_)
            x = int.from_bytes(b[o:o + n], "little" if k == "i" else t[2])
            if k == "i" and x >= 1 << (t[1] - 1):
                x -= 1 << t[1]
            return x, o + n
        if k == "compact":
            v, o2 = compact_dec(b, o)
            if v >= 1 << t[1]:
                raise DecErr(OVERFLOW)
            return v, o2
        if k == "arr":
            out = []
            for _ in range(t[2]):
                x, o = dec(t[1], b, o)
                out.append(x)
            return out, o
        if k == "opt":
            g = byte(b, o)
            if t[1] == "bool":
                if g > 2:
                    raise DecErr(INVALID)
                return [None, True, False][g], o + 1
            if g == 0:
                return None, o + 1
            if g == 1:
                return dec(t[1], b, o + 1)
            raise DecErr(INVALID)
        if k == "res":
            g = byte(b, o)
            if g > 1:
                raise DecErr(INVALID)
            x, o2 = dec(t[1 + g], b, o + 1)
            return ("ok" if g == 0 else "err", x), o2
        if k == "rec":
            out = []
            for ft in t[1]:
                x, o = dec(ft, b, o)
                out.append(x)
            return tuple(out), o
        if k == "enum":
            g = byte(b, o)
            if g not in t[1]:
                raise DecErr(INVALID)
            o += 1
            out = []
            for ft in t[1][g]:
                x, o = dec(ft, b, o)
                out.append(x)
            return (g, out), o
        raise ValueError(t)

    U8, U16, U32, U64, U128 = (("u", w, "little") for w in (8, 16, 32, 64, 128))
    I8, I16, I32, I64 = (("i", w) for w in (8, 16, 32, 64))
    TRANSFER = ("rec", [("arr", U8, 4), ("compact", 128), ("opt", U16), ("opt", "bool")])
    CALL = ("enum", {0: [], 1: [TRANSFER], 2: [("res", U32, I8)], 3: [("arr", ("arr", I16, 2), 2)]})
    KIND = ("enum", {2: [], 200: []})
    NONCE = ("rec", [("compact", 64)])

    def box(t):
        return ("rec", [t, I32])

    U32BE = ("u", 32, "big")
    PAIR = ("rec", [U32BE, ("opt", U32BE)])

    def transfer(a, amt, mm, k):
        return ([a, 2, 3, 4], amt, mm if k > 1 else None, None if k == 0 else k == 1)

    def scalars(a, b, c, d, e):
        return B(enc(U32, a) + enc(I16, b) + enc("bool", c) + enc(U128, d) + enc(I64, e)
                 + enc(KIND, (200, [])) + enc(KIND, (2, [])))

    def i8(x):
        x %= 256
        return x - 256 if x >= 128 else x

    def calls(a, amt, mm, k):
        t = transfer(a, amt, mm, k)
        neg = -i8(k)  # k <= 2 here, so no overflow
        mark = ("ok", mm) if k > 2 else ("err", neg)
        i16 = mm - 65536 if mm >= 32768 else mm
        return B(enc(TRANSFER, t) + enc(CALL, (1, [t])) + enc(CALL, (0, []))
                 + enc(CALL, (2, [mark])) + enc(CALL, (3, [[[1, -1], [i16, 0]]]))
                 + enc(box(box(NONCE)), (((amt % 2**64,), -1), 5)))

    def roundtrips(t, v, pre, post):
        e = enc(t, v)
        p = bytes((pre + i) % 256 for i in range(pre % 9))
        s = bytes((post - i) % 256 for i in range(post % 9))
        try:
            x, nxt = dec(t, p + e + s, len(p))
        except DecErr:
            return False
        return nxt == len(p) + len(e) and enc(t, x) == e

    def roundtrip(a, amt, mm, k, pre, post):
        t = transfer(a, amt, mm, k)
        return (roundtrips(TRANSFER, t, pre, post) and roundtrips(CALL, (1, [t]), pre, post)
                and roundtrips(CALL, (2, [("ok", mm)]), post, pre)
                and roundtrips(box(NONCE), ((amt % 2**64,), a), pre, post))

    def formats(a, b):
        return B(enc(U32, a) + enc(U32BE, a) + enc(PAIR, (a, None if b == 0 else b)))

    def decode_show(t):
        def f(b):
            b = bytes(b)
            try:
                x, nxt = dec(t, b, 0)
            except DecErr as e:
                return S(f"err {e.args[0]}")
            return S(f"ok {nxt} {enc(t, x).hex()}")
        return f

    M128 = 2**128 - 1
    bounds = [0, 1, 63, 64, 16383, 16384, 2**30 - 1, 2**30, 2**32 - 1, 2**32, 2**64 - 1, 2**64,
              2**120, M128]
    CASE["derive_codec"] = [
        ("scalars", scalars, [[5, -2, True, 300, -1], [0, 0, False, 0, 0],
                              [M32, -32768, True, M128, -2**63], [2**31, 32767, False, 2**64, 2**63 - 1]]),
        ("compact", lambda x: B(compact_enc(x)), [[x] for x in bounds]),
        ("compact64", lambda x: B(compact_enc(x)), [[0], [64], [2**30], [2**56 - 1], [2**56], [M64]]),
        ("decCompact", decode_show(("compact", 128)), [
            [[]], [[0x04]], [[0xfc, 9]], [[0x01, 0x01]], [[0x01, 0x00]], [[0xfd, 0xff]], [[0x01]],
            [[0x02, 0x00, 0x01, 0x00]], [[0xfe, 0xff, 0x00, 0x00]], [[0x02, 0x00, 0x01]],
            [[0xfe, 0xff, 0xff, 0xff]], [[0x03, 0, 0, 0, 0x40]], [[0x03, 0xff, 0xff, 0xff, 0x3f]],
            [[0x07, 0, 0, 0, 0, 1]], [[0x07, 1, 0, 0, 0, 0]], [[0x03, 0, 0, 0]],
            [[0x33] + [0xff] * 16], [[0x33] + [0xff] * 15], [[0x37] + [0xff] * 17],
            [[0xff] * 70]]),
        ("decCompact32", decode_show(("compact", 32)), [
            [[0x03, 0xff, 0xff, 0xff, 0xff]], [[0x07, 0, 0, 0, 0, 1]], [[0xfe, 0xff, 0xff, 0xff]]]),
        ("decCompact8", decode_show(("compact", 8)), [
            [[0x15, 0x04]], [[0xfd, 0x03]], [[0x01, 0x01]], [[0xfc]]]),
        ("decBool", decode_show("bool"), [[[0]], [[1]], [[2]], [[]], [[1, 5]]]),
        ("decI16", decode_show(I16), [[[0xff]], [[0xff, 0xff]], [[0x00, 0x80, 7]]]),
        ("decKind", decode_show(KIND), [[[2]], [[200]], [[3]], [[0]], [[]]]),
        ("decCall", decode_show(CALL), [
            [[0]], [[4]], [[]], [[1, 1, 2, 3, 4, 0, 0, 0]], [[1, 1, 2, 3, 4, 0, 1, 7, 0, 2]],
            [[1, 1, 2, 3, 4, 0, 1, 7, 0, 3]], [[1, 1, 2, 3, 4, 0, 2, 7, 0, 0]],
            [[1, 1, 2, 3, 4, 0x01, 0x00, 0, 0]], [[1, 1, 2, 3, 4, 0, 1, 7]],
            [[2, 0, 1, 2, 3, 4]], [[2, 1, 0x80]], [[2, 2, 0]], [[2, 0, 1, 2]],
            [[3, 1, 0, 2, 0, 3, 0, 4, 0]], [[3, 1, 0, 2, 0, 3, 0, 4]]]),
        ("decBox", decode_show(box(box(NONCE))), [
            [[0x04, 1, 0, 0, 0, 2, 0, 0, 0]], [[0x13] + [0xff] * 8 + [0xff] * 8],
            [[0x17] + [0xff] * 9 + [0] * 8], [[0x04, 1, 0, 0, 0, 2, 0, 0]], [[0x05, 0, 1, 0, 0, 0, 2, 0, 0, 0]]]),
        ("calls", calls, [[9, 70000, 513, 3], [9, 5, 513, 0], [9, 5, 513, 1], [0, 0, 0, 2],
                          [255, M128, 65535, 255], [1, 2**30, 32768, 128], [7, 2**64 + 5, 1, 1]]),
        ("roundtrip", roundtrip, [[1, 10**12, 7, 2, 3, 4], [0, 0, 0, 0, 0, 0],
                                  [255, M128, 65535, 255, 255, 255], [9, 63, 64, 1, 8, 17],
                                  [3, 16384, 300, 3, 100, 200]]),
        ("formats", formats, [[1, 0], [1, 2], [M32, 0x01020304], [0x0a0b0c0d, M32]]),
    ]
    register_codec_heap(m, enc, dec, compact_enc, DecErr, B, S, U16, U32)
    register_codec_rec(m, enc, dec, DecErr, B, S, U16, U32)


def register_codec_heap(m, enc, dec, compact_enc, DecErr, B, S, U16, U32):
    """derive_codec_heap: the SCALE model of `register_codec` with `Bytes`/`String` (a compact
    length, then the bytes; invalid UTF-8 is Invalid=2) and `Buf<T>` (a compact count, then
    each element); a length beyond the input is Eof=1 before any element is read."""
    CASE = m.CASE
    STR, BYTES = "str", "bytes"
    PACKET = ("rec", [U32, BYTES, STR, ("opt", BYTES), ("buf", U16), ("res", STR, ("u", 8, "little"))])
    FRAME = ("enum", {0: [], 1: [PACKET], 2: [STR]})
    BATCH = ("rec", [("u", 8, "little"), ("buf", PACKET), BYTES])

    def bytes_of(n, k):
        return bytes((i + k) % 256 for i in range(n))

    def packet(n, k):
        xs = [(i * 1000 + k) % 65536 for i in range(n % 5)]
        return ((k * 65537) % 2**32, bytes_of(n, k), ("p%dé" % n).encode(),
                None if k % 2 == 0 else bytes_of(k % 4, 9), xs,
                ("ok", b"ok%d" % k) if k > 3 else ("err", k))

    def roundtrips(t, v, pre, post):
        e = enc(t, v)
        p = bytes((pre + i) % 256 for i in range(pre % 9))
        s = bytes((post - i) % 256 for i in range(post % 9))
        try:
            x, nxt = dec(t, p + e + s, len(p))
        except DecErr:
            return False
        return nxt == len(p) + len(e) and enc(t, x) == e

    def roundtrip(n, k, pre, post):
        return (roundtrips(PACKET, packet(n, k), pre, post)
                and roundtrips(FRAME, (1, [packet(n, k)]), post, pre)
                and roundtrips(FRAME, (2, [b"x%d" % n]), pre, post))

    def decode_show(t):
        def f(b):
            b = bytes(b)
            try:
                x, nxt = dec(t, b, 0)
            except DecErr as e:
                return S(f"err {e.args[0]}")
            return S(f"ok {nxt} {enc(t, x).hex()}")
        return f

    def frames(n, k):
        return B(enc(FRAME, (0, [])) + enc(FRAME, (2, [b"t%d" % k])) + enc(FRAME, (1, [packet(n, k)])))

    def batch(n, k):
        return (k, [packet(i * 7, (k + i) % 256) for i in range(n)], bytes_of(n * 3, k))

    long_ = [0x01, 0x01] + [7] * 64
    batch_enc = list(enc(BATCH, batch(3, 5)))
    CASE["derive_codec_heap"] = [
        ("encBytes", lambda n, k: B(enc(BYTES, bytes_of(n, k))), [[0, 0], [3, 250], [63, 1], [64, 2], [300, 7]]),
        ("encString", lambda n: B(enc(STR, ("s€%d" % n).encode())), [[0], [12345], [2**64 - 1]]),
        ("encPacket", lambda n, k: B(enc(PACKET, packet(n, k))), [[0, 0], [3, 5], [9, 4], [70, 3], [4, 255]]),
        ("encFrames", frames, [[0, 0], [2, 7], [66, 2]]),
        ("roundtrip", roundtrip, [[0, 0, 0, 0], [3, 5, 4, 9], [9, 4, 8, 1], [70, 3, 255, 255], [4, 255, 17, 3]]),
        ("decBytes", decode_show(BYTES), [[[]], [[0]], [[4, 9]], [[8, 9]], [[8, 9, 10, 11]],
                                          [long_], [[0x01, 0x01] + [7] * 63], [[0xfd, 0xff]], [[0xff] * 20]]),
        ("decString", decode_show(("rec", [STR])), [[[]], [[0]], [[8, 0x68, 0x69]], [[8, 0xc3, 0xa9]], [[4, 0xc3]],
                                           [[4, 0xff]], [[12, 0xed, 0xa0, 0x80]], [[16, 0xf0, 0x9f, 0x98, 0x80, 1]]]),
        ("decBuf", decode_show(("buf", U16)), [[[]], [[0]], [[4, 1, 2]], [[8, 1, 2, 3]], [[8, 1, 2, 3, 4]],
                                                [[0xfe, 0xff, 0xff, 0xff]]]),
        ("decPacket", decode_show(PACKET), [
            [list(enc(PACKET, packet(3, 5)))], [list(enc(PACKET, packet(3, 5)))[:-1]],
            [list(enc(PACKET, packet(0, 0)))], [[1, 0, 0, 0, 0, 0, 0, 2, 0, 0]],
            [[1, 0, 0, 0, 0, 4, 0xc3, 0, 0, 0, 0]], [[1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0]]]),
        ("decFrame", decode_show(FRAME), [[[0]], [[3]], [[2, 12, 116, 0x35]], [[2, 8, 116, 0x35]],
                                           [list(frames(2, 7).b[1:])], [[1] + list(enc(PACKET, packet(9, 4)))]]),
        ("encBatch", lambda n, k: B(enc(BATCH, batch(n, k))), [[0, 0], [1, 3], [4, 250], [30, 9]]),
        ("roundtripBatch", lambda n, k, pre, post: roundtrips(BATCH, batch(n, k), pre, post),
         [[0, 0, 0, 0], [2, 4, 5, 6], [7, 200, 255, 3]]),
        ("decBatch", decode_show(BATCH), [[batch_enc], [batch_enc[:-1]], [batch_enc[:5]], [[1, 0xfe, 0xff, 0xff, 0xff]],
                                           [batch_enc[:1] + [8] + batch_enc[2:]], [[7, 0, 0]]]),
    ]


def register_codec_rec(m, enc, dec, DecErr, B, S, U16, U32):
    """derive_codec_rec: recursive enums (SPEC-v3 §1.7 D4) are enum descriptors that contain
    themselves; the generated decoder's fuel (the bytes left plus one) never runs out before
    the input does, so the model is the plain recursive decoder."""
    CASE = m.CASE
    U64 = ("u", 64, "little")
    EXPR = ("enum", {})
    EXPR[1].update({0: [U32], 1: [EXPR], 2: [EXPR, EXPR]})
    TX = ("enum", {})
    TX[1].update({0: [], 1: ["bytes", U64], 2: ["str"], 3: [TX, TX]})
    LIST = ("enum", {})
    LIST[1].update({0: [], 1: [U16, LIST]})

    def expr(n):
        e = (0, [n % 2**32])
        for i in range(n):
            e = (1, [e]) if i % 2 == 0 else (2, [(0, [(i * 1000) % 2**32]), e])
        return e

    def pattern(n):
        return bytes((i * 7 + 1) % 256 for i in range(n))

    def tx(k):
        return [(1, [pattern(k % 5), k]), (2, [b"r%d" % k]), (0, [])][k % 3]

    def batch(n):
        t = (0, [])
        for i in range(n):
            t = (3, [t, tx(i)])
        return t

    def lst(n):
        v = (0, [])
        for i in range(n):
            v = (1, [(i * 1000) % 65536, v])
        return v

    def roundtrip(n, pre):
        out = bytes(i % 256 for i in range(pre))
        out += enc(EXPR, expr(n)) + enc(TX, batch(n)) + enc(LIST, lst(n))
        o = pre
        for t, v in [(EXPR, expr(n)), (TX, batch(n)), (LIST, lst(n))]:
            x, o = dec(t, out, o)
            assert x == v
        return 1000000 + o

    def decode_show(t):
        def f(b):
            b = bytes(b)
            try:
                x, nxt = dec(t, b, 0)
            except DecErr as e:
                return S(f"err {e.args[0]}")
            return S(f"ok {nxt} {enc(t, x).hex()}")
        return f

    deep = list(enc(EXPR, expr(150)))
    CASE["derive_codec_rec"] = [
        ("encExpr", lambda n: B(enc(EXPR, expr(n))), [[0], [1], [2], [3], [10]]),
        ("encTx", lambda n: B(enc(TX, batch(n))), [[0], [1], [4], [9]]),
        ("encList", lambda n: B(enc(LIST, lst(n))), [[0], [1], [3], [20]]),
        ("roundtrip", roundtrip, [[0, 0], [1, 1], [5, 3], [40, 7], [150, 0]]),
        ("decExpr", decode_show(EXPR), [[[]], [[5]], [[0, 1, 2, 3]], [[0, 1, 2, 3, 4]], [[2, 0]],
                                         [[1, 1, 0, 0, 0, 0, 0]], [[1, 1, 1, 1, 1]], [[1] * 40],
                                         [[2, 0, 1, 0, 0, 0, 1, 0, 2, 0, 0, 0]], [deep], [deep[:-1]]]),
        ("decTx", decode_show(TX), [[[0]], [[4]], [[3, 0, 0]], [[3, 3, 0, 0, 0]], [[3, 0]],
                                     [[2, 8, 0xc3, 0xa9]], [[2, 4, 0xc3]], [[1, 8, 1, 2, 7, 0, 0, 0, 0, 0, 0, 0]],
                                     [[1, 0xff, 1]], [list(enc(TX, batch(9)))], [list(enc(TX, batch(9)))[:-1]]]),
        ("decList", decode_show(LIST), [[[0]], [[1, 5, 0, 0]], [[1, 5, 0, 1, 7, 0, 0]], [[1, 5, 0, 1, 7]],
                                         [[1, 5, 0, 2]], [list(enc(LIST, lst(20)))]]),
    ]


def register_stored(m):
    """poly_stored: stored functions (SPEC-v3 §3.5 P6) are Python closures over copies of
    the captured values; checked arithmetic as in Clever, in its evaluation order."""
    CASE, Trap, OOB = m.CASE, m.Trap, m.OOB
    add, mul = m.add, m.mul
    M64 = 2**64 - 1

    def idx(a, i):
        if i >= len(a):
            raise Trap(OOB)
        return a[i]

    def sq(x):
        return mul(64, x, x)

    def adder(k):
        return lambda x: add(64, x, k)

    def twice(f, x):
        return f(f(x))

    def basic(a, k):
        f = lambda x: add(64, mul(64, x, 3), k)
        g, h = sq, adder(k)
        return add(64, add(64, f(a), g(a)), h(a))

    def table(i, x):
        t = [0, 10, 20]
        ops = [lambda v: add(64, v, t[1]), sq, adder(7)]
        f = idx(ops, i)
        y = f(x)
        s = 0
        for g in ops:
            s = add(64, s, g(x))
        return add(64, mul(64, y, 1000), s)

    def field(x):
        return add(64, adder(x)(5), 1)

    def tmpl(x):
        return twice(adder(100), x)

    def copies(a):
        k, arr, py = a, [1, 2, 3], mul(64, 2, a)
        kk, a2 = k, arr[2]
        f = lambda x: add(64, add(64, add(64, x, kk), a2), py)
        return add(64, f(1), 1000)

    def filled(n, x):
        b = [sq] * 4
        for i in range(n):
            if i % 2 == 0:
                idx(b, i)
                b[i] = adder(i)
        s = 0
        for i in range(4):
            s = add(64, s, b[i](x))
        return s

    def choose(c, x):
        return (sq if c else adder(3))(x)

    def compose(x, lim):
        return adder(1)(x) < lim

    def borrowed(w):
        xs = [1, 2, 3, 4]
        f = add(64, add(64, add(64, mul(64, xs[0], w), xs[1]), xs[2]), xs[3])
        return add(64, f, mul(64, xs[3], w))

    def heap_result(n):
        return add(64, n, 1)

    CASE["poly_stored"] = [
        ("basic", basic, [[2, 5], [0, 0], [M64, 1], [2**32, 0]]),
        ("table", table, [[0, 4], [1, 4], [2, 4], [3, 4], [1, M64]]),
        ("field", field, [[3], [M64 - 4], [M64]]),
        ("tmpl", tmpl, [[1], [M64 - 200], [M64 - 199]]),
        ("copies", copies, [[4], [0]]),
        ("filled", filled, [[0, 3], [4, 3], [5, 3], [3, 2**32]]),
        ("choose", choose, [[True, 6], [False, 6], [False, M64]]),
        ("compose", compose, [[3, 5], [4, 5], [M64, 0]]),
        ("borrowed", borrowed, [[2], [0], [2**62]]),
        ("heapResult", heap_result, [[3], [0]]),
        ("traps", sq, [[4], [2**32 - 1], [2**32]]),
        ("thunk", lambda a: add(64, mul(64, a, 2), mul(64, a, 2)), [[3], [2**62], [2**63]]),
    ]


def register_receiver_lambda(m):
    """poly_receiver_lambda: independent operation-by-operation reference model for
    receiver lambdas, unqualified `this` resolution, built-in receiver methods,
    Kotlin-style forwarding compatibility, and pure-value DSL laws."""
    CASE = m.CASE
    add, mul, wadd = m.add, m.mul, m.wadd
    M32 = 2**32 - 1

    def ui_summary(ui):
        s, items, rows = ui
        return add(64, add(64, mul(64, s, 100), mul(64, items, 10)), rows)

    def ui_record(ui, delta, n):
        s, items, rows = ui
        return (add(64, s, delta), add(32, items, n), add(32, rows, 1))

    def dsl_nested(base):
        ui = (0, 0, 0)
        for it in range(3):
            r_tag = add(32, ui[2], 1)
            r_acc, r_count = 0, 0
            # item(base, it)
            v1 = add(64, mul(64, base, 10), it)
            r_acc = add(64, r_acc, v1)
            r_count = add(32, r_count, 1)
            # item(base + 1, it)
            w = add(32, base, 1)
            v2 = add(64, mul(64, w, 10), it)
            r_acc = add(64, r_acc, v2)
            r_count = add(32, r_count, 1)
            wt = add(64, add(64, r_acc, mul(64, r_tag, 1000)), r_count)
            ui = ui_record(ui, wt, r_count)
        return ui_summary(ui)

    def param_forms(a, b):
        ui = (a, 1, 0)
        ui = ui_record(ui, b, 2)
        p0 = ui_summary(ui)
        p1 = ui_summary(ui)
        p2 = add(64, ui_summary(ui), b)
        p3 = add(64, ui_summary(ui), mul(64, b, 2))
        ui = ui_record(ui, add(64, a, b), 1)
        p4 = ui_summary(ui)
        return add(64, add(64, add(64, add(64, p0, p1), p2), p3), p4)

    def unparen_receivers(x, has_opt):
        r1 = add(64, x, 5)
        r2 = add(64, x, x)
        r3 = add(32, mul(32, x, 10), x)
        flag = 100 if has_opt else 0
        r4 = add(32, flag, x if has_opt else 7)
        return add(64, add(64, add(64, r1, r2), r3), r4)

    def once_forms(n, base):
        b1_len = n
        b2_len = add(64, n, 2)
        ui = (1, 0, 0)
        ui = ui_record(ui, b1_len, 1)
        a = ui_summary(ui)
        c = add(64, base, b2_len)
        return add(64, a, c)

    def scopes_and_precedence(n, k):
        bump_top = add(32, k, 100)
        bump_mem = add(32, n, mul(32, k, 2))
        step = add(32, n, k)
        step_twice = add(32, step, step)
        ext_call = add(32, add(32, bump_top, bump_mem), step_twice)
        with_acc = add(32, bump_top, bump_mem)
        s1 = add(32, ext_call, with_acc)
        # Item.doubledMeasure(k)
        bw = mul(32, n, 2)
        meas = add(32, add(32, mul(32, bw, k), add(32, n, 3)), add(32, n, 1))
        s2 = add(32, meas, meas)
        # Foo.empty(&this) vs Foo.empty()
        s3 = add(32, n, 42)
        s4 = 0
        return add(32, add(32, add(32, s1, s2), s3), s4)

    def builtin_unqualified(a, b, c):
        buf = [a, b, c]
        sub_len = len(buf[0:2])
        sub_len2 = len(buf[0:2])
        last = buf.pop()
        after_pop = len(buf)
        buf.clear()
        after_clear = len(buf)
        r1 = add(64, add(64, add(64, mul(64, add(64, sub_len, sub_len2), 1000),
                                 mul(64, last, 10)), after_pop), after_clear)
        bs = [0, 0]
        bs_copy = list(bs)
        bs.append(1)
        return add(64, add(64, add(64, add(64, r1, a), b), len(bs)), len(bs_copy))

    def forwarding_compat(a, b):
        ui = (0, 0, 0)
        ui = ui_record(ui, a, 1)
        ui = ui_record(ui, mul(64, b, 2), 2)
        v1 = add(32, add(32, ui[1], ui[2]), a)
        v2 = add(32, mul(32, ui[1], 10), b)
        return add(64, add(64, ui_summary(ui), v1), v2)

    def trait_default_lambda(a, b):
        is_lt = 1000 if a < b else 0
        h_val = add(32, a, 10)
        return add(32, is_lt, h_val)

    CASE["poly_receiver_lambda"] = [
        ("dslNested", dsl_nested, [[0], [5], [100], [M32]]),
        ("paramForms", param_forms, [[0, 0], [3, 5], [100, 250]]),
        ("unparenReceivers", unparen_receivers,
         [[0, False], [0, True], [7, True], [7, False], [1000, True], [M32, True]]),
        ("onceForms", once_forms, [[0, 0], [4, 10], [17, 3]]),
        ("scopesAndPrecedence", scopes_and_precedence, [[0, 0], [3, 4], [10, 5], [100, 7]]),
        ("builtinUnqualified", builtin_unqualified, [[1, 2, 3], [0, 0, 0], [10, 20, 30], [M32, 7, 9]]),
        ("forwardingCompat", forwarding_compat, [[0, 0], [5, 7], [12, 34]]),
        ("pureDsl", lambda x, y: wadd(32, x, y), [[0, 0], [3, 4], [M32, 1], [M32, M32]]),
        ("traitDefaultLambda", trait_default_lambda, [[1, 2], [5, 5], [10, 3], [0, 1]]),
    ]


def register_std_receiver_lambda(m):
    """std_receiver_lambda: independent Python reference model for cross-package `std`
    extension calls inside receiver lambdas (`std.strings`, `std.collections`, `std.math`)."""
    import json
    CASE = m.CASE
    add, mul = m.add, m.mul
    DIG = "0123456789abcdefghijklmnopqrstuvwxyz"

    class StrV:
        def __init__(self, text):
            self.text = text

        def __str__(self):
            return json.dumps(self.text, ensure_ascii=False)

    def js(text):
        return json.dumps(text).replace(" ", "\\u0020")

    def str_ops(s_arg, p_arg):
        s = json.loads(s_arg)
        prefix = json.loads(p_arg)
        t = s.strip()
        has_pre = t.startswith(prefix)
        n = len(s.encode("utf-8"))
        tn = len(t.encode("utf-8"))
        tag = "yes" if has_pre else "no"
        return StrV(f"{tag}:{t}:{n}:{tn}")

    def buf_ops(a, b, c, d):
        xs = sorted(set([a, b, c, d]))[::-1]
        n = len(xs)
        h = 1
        for v in xs:
            h = add(64, mul(64, h, 100), v)
        return add(64, mul(64, h, 10), n)

    def radix_ops(x, base):
        if x == 0:
            return StrV("0")
        out = ""
        v = x
        while v:
            out = DIG[v % base] + out
            v //= base
        return StrV(out)

    def bytes_ops(b, prefix_len):
        n = len(b)
        first = b[0] if n > 0 else 0
        sub_n = prefix_len if prefix_len <= n else 0
        try:
            bytes(b).decode("utf-8")
            ok = 1
        except UnicodeDecodeError:
            ok = 0
        return add(64, add(64, add(64, mul(64, first, 10000), mul(64, sub_n, 1000)), mul(64, n, 10)), ok)

    def math_coexist(v, x):
        fv = add(64, mul(64, v, 3), 1)
        return add(64, add(64, fv, fv), x)

    def codepoints_ops(s_arg):
        s = json.loads(s_arg)
        total = 0
        count = 0
        for ch in s:
            total = add(64, total, ord(ch))
            count = add(64, count, 1)
        return add(64, mul(64, total, 100), count)

    CASE["std_receiver_lambda"] = [
        ("strOps", str_ops, [
            [js("  hello world  "), js("hello")],
            [js("\tclever\n"), js("rust")],
            [js("   "), js("")],
            [js(" café "), js("caf")],
        ]),
        ("bufOps", buf_ops, [
            [5, 2, 5, 1],
            [9, 9, 9, 9],
            [1, 2, 3, 4],
            [40, 10, 30, 20],
        ]),
        ("radixOps", radix_ops, [
            [0, 10],
            [255, 16],
            [35, 36],
            [42, 2],
        ]),
        ("bytesOps", bytes_ops, [
            [list(b"clever"), 3],
            [list(b"clever"), 99],
            [[0xFF, 0xFE, 0x01], 2],
            [[], 0],
        ]),
        ("mathCoexist", math_coexist, [
            [0, 0],
            [4, 7],
            [100, 42],
        ]),
        ("codepointsOps", codepoints_ops, [
            [js("")],
            [js("abc")],
            [js("café")],
            [js("λx")],
        ]),
    ]
