#!/usr/bin/env python3
"""Differential fuzz test of the scalar optimizer and instruction selection.

gen_fuzz.py OUTDIR [SEED] [NFN] writes OUTDIR/scalarfuzz.natir and .expect: NFN random functions
(fixed seed: the test is reproducible) over i8 / i16 / i32 / i64, each run on 6 inputs. The
expected output is computed here, by a Python model of NatIR's semantics, so a wrong answer at
-O0 as well as at -O2 is caught.

What the functions contain:
  * integer arithmetic, bitwise operations, shifts and rotates by masked or constant amounts,
    unsigned and signed division / remainder by non-zero divisors (never INT_MIN / -1),
    umin / umax, clz / ctz / popcnt / bswap, umulh / smulh, compares, selects, zext / sext /
    trunc;
  * constants that trigger the algebraic rewrites (0, 1, -1, powers of two, masks, width - 1);
  * byte-bitmap operations on a 264-byte buffer: test `(load8(p + (i >> 3)) >> (i & 7)) & 1`,
    set / clear through `1 << (i & 7)` (the shape Track B's fd table miscompiled), plus loads and
    stores of every width at computed offsets;
  * diamonds (cbr + phi) whose arms compute different expressions.
Each function returns a hash of every value it computed; main also prints a checksum of the
buffer after each call. Shift amounts are always < the width: NatIR leaves larger ones
unspecified (docs/NATIR_FORMAT.md)."""
import os, sys, random

TYS = {'i8': 8, 'i16': 16, 'i32': 32, 'i64': 64}
BUF = 264


def mask(w): return (1 << w) - 1


def sx(x, w): return x - (1 << w) if x >> (w - 1) else x


def bswap(x, w):
    return int.from_bytes(x.to_bytes(w // 8, 'little'), 'big')


def clz(x, w):
    if x == 0: return w
    return w - x.bit_length()


def ctz(x, w):
    if x == 0: return w
    return (x & -x).bit_length() - 1


class Fn:
    def __init__(self, rnd, name):
        self.r, self.name = rnd, name
        self.lines, self.v, self.blk = [], 10, 0
        self.vals = []       # (id, ty) available in the current block (dominating)
        self.ops = []        # model: list of closures over env

    def nv(self):
        self.v += 1
        return self.v - 1

    def emit(self, s): self.lines.append('    ' + s)

    def pick(self, ty=None):
        c = [x for x in self.vals if ty is None or x[1] == ty]
        return self.r.choice(c) if c else None

    def const(self, ty):
        w = TYS[ty]
        k = self.r.choice([0, 1, 2, 3, 7, 8, w - 1, w, mask(w), mask(w) >> 1, 1 << (w - 1), 0x55, 255,
                           1 << self.r.randrange(w), self.r.getrandbits(w)]) & mask(w)
        d = self.nv()
        self.emit('%%%d = const %s #%d' % (d, ty, k))
        self.env_set(d, lambda e, k=k: k)
        return d

    def env_set(self, d, f):
        self.ops.append((d, f))

    def operand(self, ty):
        if self.r.random() < 0.25: return self.const(ty)
        x = self.pick(ty)
        if x is None: return self.const(ty)
        return x[0]

    def cast_to(self, ty):
        """a value of type ty, converted from any available value"""
        x = self.r.choice([v for v in self.vals if v[1] != 'i1'] or [None])
        if x is None or x[1] == ty: return self.operand(ty)
        s, st = x
        w, sw = TYS[ty], TYS[st]
        d = self.nv()
        if sw > w:
            self.emit('%%%d = trunc %s %%%d' % (d, ty, s))
            self.env_set(d, lambda e, s=s, w=w: e[s] & mask(w))
        elif self.r.random() < 0.5:
            self.emit('%%%d = zext %s %%%d' % (d, ty, s))
            self.env_set(d, lambda e, s=s: e[s])
        else:
            self.emit('%%%d = sext %s %%%d' % (d, ty, s))
            self.env_set(d, lambda e, s=s, w=w, sw=sw: sx(e[s], sw) & mask(w))
        self.vals.append((d, ty))
        return d

    def masked_amount(self, ty):
        w = TYS[ty]
        if self.r.random() < 0.4:
            k = self.r.randrange(w)
            d = self.nv()
            self.emit('%%%d = const %s #%d' % (d, ty, k))
            self.env_set(d, lambda e, k=k: k)
            return d
        b = self.cast_to(ty)
        m = self.nv()
        self.emit('%%%d = const %s #%d' % (m, ty, w - 1))
        self.env_set(m, lambda e, w=w: w - 1)
        d = self.nv()
        self.emit('%%%d = and %s %%%d, %%%d' % (d, ty, b, m))
        self.env_set(d, lambda e, b=b, w=w: e[b] & (w - 1))
        return d

    def arith(self):
        ty = self.r.choice(list(TYS))
        w, mk = TYS[ty], mask(TYS[ty])
        op = self.r.choice(['add', 'sub', 'mul', 'and', 'or', 'xor', 'shl', 'lshr', 'ashr', 'rotl', 'rotr',
                            'udiv', 'urem', 'sdiv', 'srem', 'umin', 'umax', 'clz', 'ctz', 'popcnt', 'bswap',
                            'umulh', 'smulh', 'icmp', 'select', 'cast', 'cast', 'addc'])
        if op in ('bswap',) and ty == 'i8': ty, w, mk = 'i16', 16, mask(16)
        if op in ('umulh', 'smulh'): ty, w, mk = 'i64', 64, mask(64)
        if op == 'cast':
            self.cast_to(ty)
            return
        if op in ('clz', 'ctz', 'popcnt', 'bswap'):
            a = self.cast_to(ty)
            d = self.nv()
            self.emit('%%%d = %s %s %%%d' % (d, op, ty, a))
            f = {'clz': lambda e, a=a: clz(e[a], w), 'ctz': lambda e, a=a: ctz(e[a], w),
                 'popcnt': lambda e, a=a: bin(e[a]).count('1'), 'bswap': lambda e, a=a: bswap(e[a], w)}[op]
            self.env_set(d, f)
            self.vals.append((d, ty))
            return
        if op == 'icmp':
            cc = self.r.choice(['eq', 'ne', 'ult', 'ule', 'ugt', 'uge', 'slt', 'sle', 'sgt', 'sge'])
            a, b = self.cast_to(ty), self.operand(ty)
            d = self.nv()
            self.emit('%%%d = icmp i1 %s %%%d, %%%d' % (d, cc, a, b))
            def f(e, a=a, b=b, cc=cc):
                x, y = e[a], e[b]
                sxx, syy = sx(x, w), sx(y, w)
                return int({'eq': x == y, 'ne': x != y, 'ult': x < y, 'ule': x <= y, 'ugt': x > y, 'uge': x >= y,
                            'slt': sxx < syy, 'sle': sxx <= syy, 'sgt': sxx > syy, 'sge': sxx >= syy}[cc])
            self.env_set(d, f)
            self.vals.append((d, 'i1'))
            z = self.nv()
            self.emit('%%%d = zext %s %%%d' % (z, ty, d))
            self.env_set(z, lambda e, d=d: e[d])
            self.vals.append((z, ty))
            return
        if op == 'select':
            c = self.pick('i1')
            if c is None: return
            a, b = self.cast_to(ty), self.operand(ty)
            d = self.nv()
            self.emit('%%%d = select %s %%%d, %%%d, %%%d' % (d, ty, c[0], a, b))
            self.env_set(d, lambda e, c=c[0], a=a, b=b: e[a] if e[c] else e[b])
            self.vals.append((d, ty))
            return
        if op == 'addc':
            # x + (x >> k) style chains and (x >> k) & 1 tests
            a = self.cast_to(ty)
            k = self.r.randrange(w)
            kc, one, sh, d = self.nv(), self.nv(), self.nv(), self.nv()
            self.emit('%%%d = const %s #%d' % (kc, ty, k)); self.env_set(kc, lambda e, k=k: k)
            self.emit('%%%d = const %s #1' % (one, ty)); self.env_set(one, lambda e: 1)
            self.emit('%%%d = lshr %s %%%d, %%%d' % (sh, ty, a, kc)); self.env_set(sh, lambda e, a=a, k=k: e[a] >> k)
            self.emit('%%%d = and %s %%%d, %%%d' % (d, ty, sh, one)); self.env_set(d, lambda e, sh=sh: e[sh] & 1)
            self.vals.append((d, ty))
            return
        a = self.cast_to(ty)
        if op in ('shl', 'lshr', 'ashr', 'rotl', 'rotr'):
            b = self.masked_amount(ty)
        elif op in ('udiv', 'urem'):
            b0 = self.operand(ty)
            o = self.nv(); one = self.nv()
            self.emit('%%%d = const %s #1' % (one, ty)); self.env_set(one, lambda e: 1)
            self.emit('%%%d = or %s %%%d, %%%d' % (o, ty, b0, one)); self.env_set(o, lambda e, b0=b0: e[b0] | 1)
            b = o
        elif op in ('sdiv', 'srem'):
            # an even non-zero divisor: never -1, so never INT_MIN / -1
            b0 = self.operand(ty)
            m1, m2, t1, b = self.nv(), self.nv(), self.nv(), self.nv()
            self.emit('%%%d = const %s #%d' % (m1, ty, mk - 1)); self.env_set(m1, lambda e: mk - 1)
            self.emit('%%%d = const %s #2' % (m2, ty)); self.env_set(m2, lambda e: 2)
            self.emit('%%%d = and %s %%%d, %%%d' % (t1, ty, b0, m1)); self.env_set(t1, lambda e, b0=b0: e[b0] & (mk - 1))
            self.emit('%%%d = or %s %%%d, %%%d' % (b, ty, t1, m2)); self.env_set(b, lambda e, t1=t1: e[t1] | 2)
        else:
            b = self.operand(ty)
        d = self.nv()
        self.emit('%%%d = %s %s %%%d, %%%d' % (d, op, ty, a, b))

        def f(e, a=a, b=b, op=op):
            x, y = e[a], e[b]
            if op == 'add': return (x + y) & mk
            if op == 'sub': return (x - y) & mk
            if op == 'mul': return (x * y) & mk
            if op == 'and': return x & y
            if op == 'or': return x | y
            if op == 'xor': return x ^ y
            if op == 'shl': return (x << y) & mk
            if op == 'lshr': return x >> y
            if op == 'ashr': return (sx(x, w) >> y) & mk
            if op == 'rotl': return ((x << y) | (x >> (w - y))) & mk if y else x
            if op == 'rotr': return ((x >> y) | (x << (w - y))) & mk if y else x
            if op == 'udiv': return x // y
            if op == 'urem': return x % y
            if op in ('sdiv', 'srem'):
                p, q = sx(x, w), sx(y, w)
                qq = abs(p) // abs(q)
                if (p < 0) != (q < 0): qq = -qq
                return (qq if op == 'sdiv' else p - qq * q) & mk
            if op == 'umin': return min(x, y)
            if op == 'umax': return max(x, y)
            if op == 'umulh': return (x * y) >> 64
            if op == 'smulh': return ((sx(x, 64) * sx(y, 64)) >> 64) & mk
        self.env_set(d, f)
        self.vals.append((d, ty))

    def memop(self):
        """bitmap set / clear / test, or a load / store of any width at a computed offset"""
        kind = self.r.choice(['set', 'clr', 'test', 'test', 'ld', 'st'])
        i = self.cast_to('i64')
        if kind in ('set', 'clr', 'test'):
            # byte index (i >> 3) & 31 (+ 0..7 via the load offset), bit i & 7
            c3, c31, c7, one = self.nv(), self.nv(), self.nv(), self.nv()
            self.emit('%%%d = const i64 #3' % c3); self.env_set(c3, lambda e: 3)
            self.emit('%%%d = const i64 #255' % c31); self.env_set(c31, lambda e: 255)
            self.emit('%%%d = const i64 #7' % c7); self.env_set(c7, lambda e: 7)
            self.emit('%%%d = const i64 #1' % one); self.env_set(one, lambda e: 1)
            # i' = i & 2047, then p + (i' >> 3) or p + i' / 8: the exact Track B shape
            c2k, im = self.nv(), self.nv()
            self.emit('%%%d = const i64 #2047' % c2k); self.env_set(c2k, lambda e: 2047)
            self.emit('%%%d = and i64 %%%d, %%%d' % (im, i, c2k)); self.env_set(im, lambda e, i=i: e[i] & 2047)
            if self.r.random() < 0.5:
                q2 = self.nv()
                self.emit('%%%d = lshr i64 %%%d, %%%d' % (q2, im, c3)); self.env_set(q2, lambda e, im=im: e[im] >> 3)
            else:
                c8 = self.nv(); q2 = self.nv()
                self.emit('%%%d = const i64 #8' % c8); self.env_set(c8, lambda e: 8)
                self.emit('%%%d = udiv i64 %%%d, %%%d' % (q2, im, c8)); self.env_set(q2, lambda e, im=im: e[im] // 8)
            ad = self.nv()
            self.emit('%%%d = add i64 %%3, %%%d' % (ad, q2)); self.env_set(ad, lambda e, q2=q2: ('A', e[q2]))
            if self.r.random() < 0.5:
                # the address used twice: an overflow check as the frontend emits
                ck = self.nv()
                self.emit('%%%d = icmp i1 ult %%%d, %%3' % (ck, ad)); self.env_set(ck, lambda e: 0)
                self.emit('trapif #1 %%%d' % ck)
            off = self.r.randrange(8)
            by, bz = self.nv(), self.nv()
            self.emit('%%%d = load i8 #%d %%%d' % (by, off, ad)); self.env_set(by, lambda e, ad=ad, off=off: e['mem'][e[ad][1] + off])
            self.emit('%%%d = zext i64 %%%d' % (bz, by)); self.env_set(bz, lambda e, by=by: e[by])
            bi = self.nv()
            if self.r.random() < 0.5:
                self.emit('%%%d = and i64 %%%d, %%%d' % (bi, i, c7)); self.env_set(bi, lambda e, i=i: e[i] & 7)
            else:
                c8 = self.nv()
                self.emit('%%%d = const i64 #8' % c8); self.env_set(c8, lambda e: 8)
                self.emit('%%%d = urem i64 %%%d, %%%d' % (bi, i, c8)); self.env_set(bi, lambda e, i=i: e[i] % 8)
            if kind == 'test':
                s, t = self.nv(), self.nv()
                self.emit('%%%d = lshr i64 %%%d, %%%d' % (s, bz, bi)); self.env_set(s, lambda e, bz=bz, bi=bi: e[bz] >> e[bi])
                self.emit('%%%d = and i64 %%%d, %%%d' % (t, s, one)); self.env_set(t, lambda e, s=s: e[s] & 1)
                self.vals.append((t, 'i64'))
                return
            bit, nw, tr = self.nv(), self.nv(), self.nv()
            self.emit('%%%d = shl i64 %%%d, %%%d' % (bit, one, bi)); self.env_set(bit, lambda e, bi=bi: 1 << e[bi])
            if kind == 'set':
                self.emit('%%%d = or i64 %%%d, %%%d' % (nw, bz, bit)); self.env_set(nw, lambda e, bz=bz, bit=bit: e[bz] | e[bit])
            else:
                ff, nb = self.nv(), self.nv()
                self.emit('%%%d = const i64 #255' % ff); self.env_set(ff, lambda e: 255)
                self.emit('%%%d = sub i64 %%%d, %%%d' % (nb, ff, bit)); self.env_set(nb, lambda e, bit=bit: 255 - e[bit])
                self.emit('%%%d = and i64 %%%d, %%%d' % (nw, bz, nb)); self.env_set(nw, lambda e, bz=bz, nb=nb: e[bz] & e[nb])
            self.emit('%%%d = trunc i8 %%%d' % (tr, nw)); self.env_set(tr, lambda e, nw=nw: e[nw] & 255)
            self.emit('store #%d %%%d, %%%d' % (off, tr, ad))
            def st(e, ad=ad, off=off, tr=tr):
                e['mem'][e[ad][1] + off] = e[tr]
                return 0
            self.env_set(None, st)
            self.vals.append((nw, 'i64'))
            return
        ty = self.r.choice(list(TYS))
        nb = TYS[ty] // 8
        c = self.nv(); o = self.nv(); ad = self.nv()
        self.emit('%%%d = const i64 #255' % c); self.env_set(c, lambda e: 255)
        self.emit('%%%d = and i64 %%%d, %%%d' % (o, i, c)); self.env_set(o, lambda e, i=i: e[i] & 255)
        self.emit('%%%d = add i64 %%3, %%%d' % (ad, o)); self.env_set(ad, lambda e, o=o: ('A', e[o]))
        if kind == 'ld':
            d = self.nv()
            self.emit('%%%d = load %s #0 %%%d' % (d, ty, ad))
            self.env_set(d, lambda e, ad=ad, nb=nb: int.from_bytes(bytes(e['mem'][e[ad][1]:e[ad][1] + nb]), 'little'))
            self.vals.append((d, ty))
        else:
            v = self.cast_to(ty)
            self.emit('store #0 %%%d, %%%d' % (v, ad))
            def st(e, ad=ad, v=v, nb=nb):
                e['mem'][e[ad][1]:e[ad][1] + nb] = list(e[v].to_bytes(nb, 'little'))
                return 0
            self.env_set(None, st)

    def straight(self, n):
        for _ in range(n):
            if self.r.random() < 0.25: self.memop()
            else: self.arith()

    def build(self):
        self.lines = ['fun @%s(i64, i64, i64, i64): i64 noinline {' % self.name, '  b0:']
        for k in range(4):
            self.emit('%%%d = param i64 #%d' % (k, k))
        for k in range(3):
            self.vals.append((k, 'i64'))
            self.env_set(k, lambda e, k=k: e['in'][k])
        for k in range(3):
            self.cast_to(self.r.choice(list(TYS)))
        self.straight(self.r.randrange(8, 20))
        nd = self.r.randrange(0, 3)
        for _ in range(nd):
            # diamond: cbr c, bT, bF; each arm computes a value of type ty; join with a phi
            ty = self.r.choice(list(TYS))
            c = self.pick('i1')
            if c is None:
                a = self.cast_to(ty); b = self.operand(ty)
                cd = self.nv()
                self.emit('%%%d = icmp i1 ult %%%d, %%%d' % (cd, a, b))
                self.env_set(cd, lambda e, a=a, b=b: int(e[a] < e[b]))
                c = (cd, 'i1')
            bt, bf, bj = self.blk + 1, self.blk + 2, self.blk + 3
            self.blk += 3
            self.emit('cbr %%%d, b%d, b%d' % (c[0], bt, bf))
            saved = list(self.vals)
            arms = []
            for bb in (bt, bf):
                self.lines.append('  b%d:' % bb)
                self.vals = list(saved)
                mark = len(self.ops)
                self.straight(self.r.randrange(1, 6))
                r = self.cast_to(ty)
                self.emit('br b%d' % bj)
                arms.append((bb, r, self.ops[mark:]))
                del self.ops[mark:]
            self.vals = list(saved)
            self.lines.append('  b%d:' % bj)
            d = self.nv()
            self.emit('%%%d = phi %s [b%d: %%%d], [b%d: %%%d]' % (d, ty, bt, arms[0][1], bf, arms[1][1]))
            def dia(e, c=c[0], arms=arms):
                arm = arms[0] if e[c] else arms[1]
                for (dd, ff) in arm[2]:
                    r = ff(e)
                    if dd is not None: e[dd] = r
                return e[arm[1]]
            self.env_set(d, dia)
            self.vals.append((d, ty))
            self.straight(self.r.randrange(2, 8))
        # hash of every value of the final block (all dominate it)
        h = None
        for (x, ty) in self.vals:
            if ty == 'i1' or x < 4: continue
            z = x
            if ty != 'i64':
                z = self.nv()
                self.emit('%%%d = zext i64 %%%d' % (z, x))
                self.env_set(z, lambda e, x=x: e[x])
            if h is None:
                h = z
                continue
            k, p, s = self.nv(), self.nv(), self.nv()
            self.emit('%%%d = const i64 #1000003' % k); self.env_set(k, lambda e: 1000003)
            self.emit('%%%d = mul i64 %%%d, %%%d' % (p, h, k)); self.env_set(p, lambda e, h=h: (e[h] * 1000003) & mask(64))
            self.emit('%%%d = xor i64 %%%d, %%%d' % (s, p, z)); self.env_set(s, lambda e, p=p, z=z: e[p] ^ e[z])
            h = s
        if h is None: h = self.const('i64')
        self.emit('ret %%%d' % h)
        self.lines.append('}')
        return h

    def run(self, ins, mem):
        e = {'in': ins, 'mem': mem}
        for (d, f) in self.ops:
            r = f(e)
            if d is not None: e[d] = r
        return e[self.ret]


def gen(outdir, seed=20261128, nfn=150):
    rnd = random.Random(seed)
    fns, text = [], ['; generated by scripts/gen_fuzz.py (seed %d): %d random functions' % (seed, nfn)]
    for k in range(nfn):
        f = Fn(rnd, 'z%d' % k)
        f.ret = f.build()
        fns.append(f)
        text += f.lines
    inputs = [(0, 0, 0), (1, 2, 3), (mask(64), 0x8000000000000000, 7), (0x7F, 0x80, 0xFF),
              (rnd.getrandbits(64), rnd.getrandbits(64), rnd.getrandbits(64)),
              (rnd.getrandbits(16), rnd.getrandbits(8), rnd.getrandbits(32))]
    # main: for every function and input, zero the buffer, call, print the result and the buffer sum
    m = ['fun @bufsum(i64): i64 noinline {', '  b0:', '    %0 = param i64 #0', '    %1 = const i64 #0']
    acc = 1
    for k in range(BUF // 8):
        m.append('    %%%d = load i64 #%d %%0' % (10 + 2 * k, 8 * k))
        m.append('    %%%d = add i64 %%%d, %%%d' % (11 + 2 * k, acc, 10 + 2 * k))
        acc = 11 + 2 * k
    m += ['    ret %%%d' % acc, '}']
    m += ['fun @main(): i64 {', '  b0:', '    %1 = const i64 #1', '    %%2 = const i64 #%d' % BUF,
          '    %3 = call i64 @__rt_alloc %2', '    %0 = const i64 #0']
    v = 10
    exp = []
    for f in fns:
        for ins in inputs:
            cs = []
            for x in ins:
                m.append('    %%%d = const i64 #%d' % (v, x)); cs.append(v); v += 1
            m.append('    call @__rt_zero %3, %2')
            m.append('    %%%d = call i64 @%s %%%d, %%%d, %%%d, %%3' % (v, f.name, cs[0], cs[1], cs[2]))
            m.append('    call @__rt_print_u64 %%1, %%%d' % v); v += 1
            m.append('    %%%d = call i64 @bufsum %%3' % v)
            m.append('    call @__rt_print_u64 %%1, %%%d' % v); v += 1
            mem = [0] * BUF
            exp.append(f.run(list(ins), mem))
            exp.append(sum(int.from_bytes(bytes(mem[8 * k:8 * k + 8]), 'little') for k in range(BUF // 8)) & mask(64))
    m += ['    ret %0', '}']
    text += m
    open(os.path.join(outdir, 'scalarfuzz.natir'), 'w').write('\n'.join(text) + '\n')
    open(os.path.join(outdir, 'scalarfuzz.expect'), 'w').write(''.join('%d\n' % x for x in exp))


if __name__ == '__main__':
    gen(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 20261128, int(sys.argv[3]) if len(sys.argv) > 3 else 150)
