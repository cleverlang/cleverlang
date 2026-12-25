"""Expected outputs of the `effects` cases of SPEC-v3 §4 (tests/cases/eff_*.clvr). Loaded by
tools/gen_case_expects.py, which calls `register`.

Each model follows the Clever source operation by operation, in Clever's evaluation order,
and raises `Trap` where the program traps. Nothing here is derived from `clever run`.
"""

M64 = 2**64 - 1


class Return(Exception):
    def __init__(self, v):
        self.v = v


def register(m):
    Trap, Out, OOB = m.Trap, m.Out, m.OOB
    add, sub, mul, div, rem, wadd = m.add, m.sub, m.mul, m.div, m.rem, m.wadd
    CASE = m.CASE

    # ------------------------------------------------------------------ eff_partial

    def sq(x):
        return mul(64, x, x)

    def collatz(n):
        x, k = n, 0
        while x != 1:
            if rem(x, 2) == 0:
                x = div(x, 2)
            else:
                x = add(64, mul(64, 3, x), 1)
            k = add(64, k, 1)
        return k

    def isqrt_up(lim):
        i = 0
        while True:
            if sq(i) >= lim:
                break
            i = add(64, i, 1)
        return i

    def drain(a, budget):
        a = list(a)
        left, i = budget, 0
        while True:
            if i == 4:
                return Out(left, ("a", a))
            if a[i] > left:
                a[i] = sub(64, a[i], left)
                return Out(0, ("a", a))
            left = sub(64, left, a[i])
            a[i] = 0
            i = add(64, i, 1)

    CASE["eff_partial"] = [
        ("steps", collatz, [[1], [2], [27], [97], [871], [2**32 + 1]]),
        # 0 never reaches 1: it diverges, so it is not called
        ("root", isqrt_up, [[0], [1], [2], [27], [1000000], [1000001]]),
        ("drain", drain, [[[5, 6, 7, 8], 12], [[5, 6, 7, 8], 26], [[5, 6, 7, 8], 100],
                          [[0, 0, 0, 0], 0], [[1, 2, 3, 4], 3]]),
        ("plain", lambda x: wadd(64, sq(x), 1), [[3], [2**32 - 1], [2**32]]),
    ]

    # ------------------------------------------------------------------ eff_infer

    def spin(n):
        x = n
        while x != 0:
            x >>= 1
        return x

    CASE["eff_infer"] = [
        ("e1", lambda x: wadd(64, add(64, x, 1), 1), [[0], [M64 - 1], [M64]]),
        ("e2", spin, [[0], [12345], [M64]]),
        ("e3", lambda n: n % 2 == 1, [[0], [1], [10], [77]]),
    ]

    # ------------------------------------------------------------------ eff_stf
    # The capability is its model in model mode: a `Ledger` record of four balances.

    def l_get(bal, k):
        return bal[k] if k < 4 else 0

    def l_set(bal, k, v):
        if k < 4:
            bal = list(bal)
            bal[k] = v
        return bal

    def transfer_m(bal, f, t, amount):
        """(ok, balances after)"""
        if f >= 4 or t >= 4 or f == t:
            return False, bal
        fb, tb = l_get(bal, f), l_get(bal, t)
        nt = wadd(64, tb, amount)
        if fb < amount or nt < tb:
            return False, bal
        bal = l_set(bal, f, sub(64, fb, amount))
        bal = l_set(bal, t, nt)
        return True, bal

    def transfer(s, f, t, amount):
        ok, bal = transfer_m(list(s[1]), f, t, amount)
        return Out(ok, ("s", ("Ledger", bal)))

    def two_transfers(s, a, b, x, y):
        bal, n = list(s[1]), 0
        ok, bal = transfer_m(bal, a, b, x)
        if ok:
            n = add(64, n, 1)
        ok, bal = transfer_m(bal, b, a, y)
        if ok:
            n = add(64, n, 1)
        return Out(n, ("s", ("Ledger", bal)))

    L = lambda *b: ("Ledger", list(b))  # noqa: E731
    CASE["eff_stf"] = [
        ("transfer", transfer, [
            [L(10, 20, 30, 40), 0, 2, 5],
            [L(10, 20, 30, 40), 0, 2, 10],      # the whole balance
            [L(10, 20, 30, 40), 0, 2, 11],      # insufficient: unchanged
            [L(10, 20, 30, 40), 1, 1, 1],       # to itself: refused
            [L(10, 20, 30, 40), 4, 1, 1],       # no such account
            [L(10, 20, 30, 40), 3, M64, 1],
            [L(M64, 5, 0, 0), 0, 1, M64 - 5],   # the receiver reaches 2^64 - 1
            [L(M64, 6, 0, 0), 0, 1, M64 - 5],   # the receiver would wrap: refused
            [L(0, 0, 0, 0), 2, 3, 0],
        ]),
        ("twoTransfers", two_transfers, [
            [L(10, 20, 30, 40), 0, 3, 7, 2],
            [L(10, 20, 30, 40), 0, 3, 11, 50],
            [L(1, 2, 3, 4), 2, 2, 1, 1],
        ]),
    ]

    # ------------------------------------------------------------------ eff_caps

    def events(out, clock, n):
        last, count, total = out[1], out[2], out[3]
        rs, nxt = list(clock[1]), clock[2]

        def now():
            nonlocal nxt
            if nxt >= 4:
                return rs[3]
            r = rs[nxt]
            nxt = add(64, nxt, 1)
            return r

        def append(v):
            nonlocal last, count, total
            last, count, total = v, add(64, count, 1), wadd(64, total, v)

        start = now()
        for i in range(n):
            t = now()
            append(add(64, mul(64, t, 16), rem(i, 16)))
        stop = now()
        return Out(sub(64, stop, start), ("out", ("Log", last, count, total)),
                   ("clock", ("Readings", rs, nxt)))

    LOG0 = ("Log", 0, 0, 0)
    CASE["eff_caps"] = [
        ("events", events, [
            [LOG0, ("Readings", [100, 105, 107, 120], 0), 2],
            [LOG0, ("Readings", [100, 105, 107, 120], 0), 0],
            [LOG0, ("Readings", [100, 105, 107, 120], 0), 5],   # the clock stands still
            [("Log", 9, 3, 50), ("Readings", [1, 2, 3, 4], 2), 1],
            [LOG0, ("Readings", [1, 2, 3, 0], 0), 2],           # time runs back: overflow
            [LOG0, ("Readings", [0, M64, 0, 0], 0), 1],         # t * 16 overflows
        ]),
        ("seen", lambda out: out[2], [[LOG0], [("Log", 1, 7, 2)]]),
    ]

    # ------------------------------------------------------------------ eff_partial_heap

    CASE["eff_partial_heap"] = [
        ("countUp", lambda n: 3 * n, [[0], [1], [5], [300]]),
    ]

    # ------------------------------------------------------------------ unsafe_raw
    # SPEC-v3 §11.4: the bytes i * 3 (mod 256), the first eight replaced by the
    # little-endian word 7; a list of i * i; a signed round trip.

    def raw_bytes(n):
        b = [(i * 3) % 256 for i in range(n)]
        if n >= 8:
            b[0:8] = [7, 0, 0, 0, 0, 0, 0, 0]
        return sum(b)

    def raw_list(n):
        return sum(i * i for i in range(n))

    def raw_signed(x):
        return 2 * x

    CASE["unsafe_raw"] = [
        ("bytes", raw_bytes, [[0], [1], [8], [16], [300]]),
        ("list", raw_list, [[0], [1], [5], [100]]),
        ("roundTrip", raw_signed, [[0], [-5], [2**31 - 1], [-2**31]]),
    ]

    # ------------------------------------------------------------------ unsafe_buf
    # SPEC-v3 §2.4's capacities: a push to a unique block with room stays; otherwise a new
    # block of capacity `cap` (a copy for uniqueness) or max(need, 2 cap, 32) (growth).

    def buf_agree(n, at, seed):
        length, cap, rc = 0, 0, 1
        for i in range(n):
            if i == at:
                rc = 2
            need = length + 1
            if not (rc == 1 and need <= cap):
                cap = cap if need <= cap else max(need, 2 * cap, 32)
                rc = 1
            length = need
        return length * 1000000 + cap

    CASE["unsafe_buf"] = [
        ("agree", buf_agree, [[0, 0, 1], [1, 5, 1], [10, 3, 5], [33, 32, 0], [40, 0, 9],
                              [100, 37, 200], [70, 64, 255]]),
    ]

    # ------------------------------------------------------------------ sec_fn_types
    # SPEC-v1 §9 in function types: labels change nothing at run time (v1 §9.3).

    def ct_eq(a, b):
        d = 0
        for x, y in zip(a, b):
            d |= x ^ y
        return d == 0

    def keyed_sum(a, k):
        acc = 0
        for x in a:
            acc = (acc + x * k % 2**64) % 2**64
        return acc

    CASE["sec_fn_types"] = [
        ("ctEq", ct_eq, [[[1, 2, 3, 4], [1, 2, 3, 4]], [[1, 2, 3, 4], [1, 2, 3, 5]],
                         [[0, 0, 0, 0], [0, 0, 0, 0]], [[M64, 0, 0, 1], [M64, 0, 0, 1]],
                         [[M64, 0, 0, 1], [0, 0, 0, 1]]]),
        ("keyedSum", keyed_sum, [[[1, 2, 3, 4], 3], [[M64, M64, 1, 0], 2], [[0, 0, 0, 0], 7]]),
    ]

    # ------------------------------------------------------------------ eff_moves
    # Budget's model is Quota(used, limit); `take` refuses what exceeds the room left.

    def take(q, n):
        if n > sub(64, q[1], q[0]):
            return q, False
        return [add(64, q[0], n), q[1]], True

    def run_budget(b, n, cap):
        used, limit = b[1], b[2]
        room = sub(64, limit, used)
        q = [used, add(64, used, cap if cap < room else room)]
        q, _ = take(q, n)
        q, _ = take(q, n)
        return q[0]

    def halves(b, x, y):
        used, limit = b[1], b[2]
        half = div(sub(64, limit, used), 2)
        l = [used, add(64, used, half)]
        r = [0, sub(64, sub(64, limit, used), half)]
        l, ok1 = take(l, x)
        a = 1 if ok1 else 0
        r, ok2 = take(r, y)
        c = 2 if ok2 else 0
        return add(64, add(64, add(64, a, c), mul(64, l[0], 16)), mul(64, r[0], 256))

    CASE["eff_moves"] = [
        ("run", run_budget, [
            [("Quota", 0, 100), 10, 15],
            [("Quota", 0, 100), 10, 50],
            [("Quota", 90, 100), 4, 50],
            [("Quota", 0, 100), 200, 300],
            [("Quota", 101, 100), 1, 1],      # used beyond the limit: the room underflows
        ]),
        ("halves", halves, [
            [("Quota", 0, 100), 50, 40],
            [("Quota", 10, 100), 40, 45],
            [("Quota", 0, 7), 4, 4],
            [("Quota", 0, 2**64 - 1), 2**63, 2**63],
        ]),
    ]

    # ------------------------------------------------------------------ eff_storage
    # The storage capability is its model in model mode: a `Table` of at most 16 entries,
    # (keys, vals, n), a new key refused when it is full, a removal moving the last entry
    # into the freed slot.

    class Tab:
        def __init__(self, t):
            self.k, self.v, self.n = list(t[1]), list(t[2]), t[3]

        def slot(self, k):
            r = 16
            for i in range(16):
                if r == 16 and i < self.n and self.k[i] == k:
                    r = i
            return r

        def get(self, k):
            i = self.slot(k)
            return self.v[i] if i < 16 else 0

        def set(self, k, v):
            i = self.slot(k)
            if i < 16:
                self.v[i] = v
                return True
            if self.n >= 16:
                return False
            self.k[self.n], self.v[self.n] = k, v
            self.n = add(64, self.n, 1)
            return True

        def remove(self, k):
            i = self.slot(k)
            if i >= 16:
                return False
            last = sub(64, self.n, 1)
            self.k[i], self.v[i] = self.k[last], self.v[last]
            self.k[last], self.v[last] = 0, 0
            self.n = last
            return True

        def out(self):
            return ("s", ("Table", self.k, self.v, self.n))

    def st_apply(s, op, k, v):
        t = Tab(s)
        if op == 0:
            r = t.get(k)
        elif op == 1:
            r = int(t.set(k, v))
        elif op == 2:
            r = int(t.remove(k))
        else:
            r = int(t.set(k, wadd(64, t.get(k), v)))
        return Out(r, t.out())

    def st_move(s, a, b, x):
        t = Tab(s)
        if a == b:
            return Out(False, t.out())
        va, vb = t.get(a), t.get(b)
        if va < x or wadd(64, vb, x) < vb:
            return Out(False, t.out())
        if not t.set(b, add(64, vb, x)):
            return Out(False, t.out())
        return Out(t.set(a, sub(64, va, x)), t.out())

    def T(pairs):
        ks = [k for k, _ in pairs] + [0] * (16 - len(pairs))
        vs = [v for _, v in pairs] + [0] * (16 - len(pairs))
        return ("Table", ks, vs, len(pairs))

    FULL = T([(100 + i, i) for i in range(16)])
    CASE["eff_storage"] = [
        ("apply", st_apply, [
            [T([]), 0, 5, 9],                   # get of an absent key
            [T([]), 1, 5, 9],                   # set a new key
            [T([(5, 9)]), 1, 5, 11],            # overwrite
            [T([(5, 9), (6, 1)]), 0, 6, 0],
            [T([(5, 9), (6, 1), (7, 2)]), 2, 5, 0],   # remove: the last entry moves
            [T([(5, 9)]), 2, 6, 0],             # remove an absent key
            [T([(5, M64)]), 3, 5, 2],           # add wraps
            [T([]), 3, 8, 4],                   # add to an absent key
            [FULL, 1, 7, 7],                    # full: a new key is refused
            [FULL, 1, 103, 7],                  # full, but the key exists
            [FULL, 2, 115, 0],                  # remove the last slot
        ]),
        ("move", st_move, [
            [T([(1, 10), (2, 5)]), 1, 2, 4],
            [T([(1, 10), (2, 5)]), 1, 2, 11],   # not enough
            [T([(1, 10)]), 1, 2, 10],           # to a new key
            [T([(1, 10), (2, M64 - 3)]), 1, 2, 4],    # would overflow
            [T([(1, 10), (2, M64 - 3)]), 1, 2, 3],
            [T([(1, 10)]), 1, 1, 1],            # to itself
            [FULL, 100, 7, 0],                  # full: the receiver cannot be added
        ]),
    ]

    # ------------------------------------------------------------------ eff_extern_models

    def popcount(x):
        return bin(x).count("1")

    CASE["eff_extern_models"] = [
        ("weight", lambda x, y: add(64, popcount(x), popcount(y)),
         [[0, 0], [1, 3], [M64, M64], [0x8000000000000001, 0xF0]]),
        ("total", lambda a: wadd(64, wadd(64, wadd(64, a[0], a[1]), a[2]), a[3]) ^ popcount(a[0]),
         [[[1, 2, 3, 4]], [[M64, 1, 0, 0]], [[0xFF, 0, 0, 0]]]),
    ]

    # ------------------------------------------------------------------ eff_extern_variadic
    # `@variadic(N)` changes only the host build's C prototype: in model mode each call runs
    # the model (`mixRef`, `oneRef`, `TallyM.add`).

    def mix(n, a, b):
        r = wadd(64, wadd(64, (n * 3) & M64, (a * 5) & M64), b)
        return r ^ (n ^ 1)

    def tally(t, tag):
        n = t[1]
        n = wadd(64, n, 1)
        x = wadd(64, tag, n)
        n = wadd(64, n, 1)
        y = wadd(64, tag, n)
        return Out(wadd(64, x, y), ("t", ("TallyM", n)))

    CASE["eff_extern_variadic"] = [
        ("mix", mix, [[1, 2, 3], [0, 0, 0], [M64, M64, M64], [2**63, 7, 2**62]]),
        ("tally", tally, [[("TallyM", 0), 5], [("TallyM", M64), 2**32 - 1]]),
    ]

    # ------------------------------------------------------------------ sandbox_read
    # `@sandbox(read = [..])` is the executable's kernel sandbox only: the program is as written.

    CASE["sandbox_read"] = [
        ("twice", lambda x: (x * 2) & M64, [[0], [21], [M64]]),
    ]
