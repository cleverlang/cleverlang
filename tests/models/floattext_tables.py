#!/usr/bin/env python3
"""The power-of-ten tables of lib/std/floattext.clvr (SPEC-v3 §17.2), from exact integers.

  python3 tests/models/floattext_tables.py table   print the tables as Clever constants
  python3 tests/models/floattext_tables.py check   exit 1 unless floattext.clvr holds them

FT_G (Schubfach, Giulietti, "The Schubfach way to render doubles", 2021, §9.8.3, as in the
JDK's DoubleToDecimal): for k = -324 .. 292, g = floor(10^-k * 2^(125 - floor(-k log2 10))) + 1,
in [2^125, 2^126), stored as two words g1 = g >> 63 and g0 = g mod 2^63 at FT_G[2 (k + 324)]
and FT_G[2 (k + 324) + 1].

FT_P5 (Eisel-Lemire, Lemire 2021, and fast_float's table): for q = -342 .. 308, 5^q as 128
bits with the top bit set, truncated for q >= 0 and rounded up from 2^b / 5^-q for q < 0, the
high word at FT_P5[2 (q + 342)], the low one after it (the table of bench/json/pow5.py).

FT_EXACT10 (Clinger's fast path): 10^k for k = 0 .. 22 as IEEE binary64 bit patterns, each
exact (10^k < 2^53 * 2^k and 5^k < 2^53), built here from the integer, not from a float.

`check` also checks the exponent arithmetic of ftFormat64Fast (the one-product F64 digits)
for every exponent field be = 1 .. 2045, against exact integers: the table index kb
(FT_KB), the shift sh (FT_FB and the `& 7`), the scale of the product and the range of the
half ulp, and that 4 g exceeds the exact scaled power of ten by at most 4.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SRC = os.path.join(ROOT, "lib", "std", "src", "math", "floattext.clvr")

K_MIN, K_MAX = -324, 292


def flog2pow10(e):
    """floor(e log2 10), exactly."""
    if e >= 0:
        return (10 ** e).bit_length() - 1
    # the largest f with 2^f <= 10^e, i.e. 2^-f >= 10^-e
    d = 10 ** -e
    f = -(d.bit_length() - 1)
    while (1 << -f) < d:
        f -= 1
    return f


def g_table():
    words = []
    for k in range(K_MIN, K_MAX + 1):
        e = -k
        f = flog2pow10(e)
        # the formula the code uses must agree
        assert (e * 913124641741) >> 38 == f, e
        s = 125 - f
        num, den = (10 ** e, 1) if e >= 0 else (1, 10 ** -e)
        if s >= 0:
            num <<= s
        else:
            den <<= -s
        g = num // den + 1
        assert (1 << 125) <= g < (1 << 126), k
        words += [g >> 63, g & ((1 << 63) - 1)]
    return words


def p5_table():
    vals = []
    for q in range(-342, 0):
        p5 = 5 ** -q
        z = 0
        while (1 << z) < p5:
            z += 1
        if q >= -27:
            c = 2 ** (z + 127) // p5 + 1
        else:
            c = 2 ** (2 * z + 128) // p5 + 1
            while c >= (1 << 128):
                c //= 2
        vals.append(c)
    for q in range(0, 309):
        p5 = 5 ** q
        while p5 < (1 << 127):
            p5 *= 2
        while p5 >= (1 << 128):
            p5 //= 2
        vals.append(p5)
    assert all((1 << 127) <= v < (1 << 128) for v in vals)
    words = []
    for v in vals:
        words += [v >> 64, v & ((1 << 64) - 1)]
    return words


def exact10_table():
    words = []
    for k in range(23):
        v = 10 ** k
        e = v.bit_length() - 1                 # 2^e <= v < 2^(e+1)
        assert v % (1 << max(0, e - 52)) == 0  # exact in 53 bits
        frac = (v << (52 - e)) if e <= 52 else (v >> (e - 52))
        words.append(((e + 1023) << 52) | (frac & ((1 << 52) - 1)))
    return words


def floor_log10_pow2(q):
    """floor(log10 2^q), exactly: the largest k with 10^k <= 2^q."""
    k = (q * 30103) // 100000 - 2
    while True:
        # 10^(k+1) <= 2^q ?
        lhs_num, lhs_den = (10 ** (k + 1), 1) if k + 1 >= 0 else (1, 10 ** -(k + 1))
        rhs_num, rhs_den = (2 ** q, 1) if q >= 0 else (1, 2 ** -q)
        if lhs_num * rhs_den <= rhs_num * lhs_den:
            k += 1
        else:
            return k


def check_f64_exponents(src):
    """The exponent arithmetic of ftFormat64Fast for every be; the problems found."""
    from fractions import Fraction
    m1 = re.search(r"const FT_KB: U64 = (\d+)u64", src)
    m2 = re.search(r"const FT_FB: U64 = (\d+)u64", src)
    if not m1 or not m2:
        return ["FT_KB or FT_FB not found"]
    kbc, fbc = int(m1.group(1)), int(m2.group(1))
    g = g_table()
    bad = []
    for be in range(1, 2046):
        q = be - 1075
        k = floor_log10_pow2(q)
        kb = (be * 661971961083 + kbc) >> 41
        if kb != k + 325 or not 1 <= kb <= 616:
            bad.append("be %d: kb %d, k %d" % (be, kb, k))
            continue
        e = -(k + 1)
        fb = ((616 - kb) * 913124641741 + fbc) >> 38
        if fb != flog2pow10(e) + 971:
            bad.append("be %d: fb %d" % (be, fb))
            continue
        sh = (be + fb + 1) & 7
        # 4 g = 10^e 2^(127 - floor(e log2 10)) + theta, 0 < theta <= 4, and the product
        # (c << sh) 4g / 2^134 is c 2^q 10^e: 134 - sh = 127 - floor(e log2 10) - q
        gg = (g[2 * kb] << 63) | g[2 * kb + 1]
        ex = Fraction(10) ** e * Fraction(2) ** (127 - flog2pow10(e))
        if not 3 <= sh <= 6 or 134 - sh != 127 - flog2pow10(e) - q or not 0 < 4 * gg - ex <= 4:
            bad.append("be %d: sh %d" % (be, sh))
            continue
        hu = Fraction(2) ** (q - 1) * Fraction(10) ** e
        if not Fraction(1, 20) <= hu < Fraction(1, 2):
            bad.append("be %d: half ulp %s" % (be, float(hu)))
    return bad


def render(name, words):
    lines = []
    for i in range(0, len(words), 4):
        lines.append("  " + ", ".join("0x%016xu64" % w for w in words[i:i + 4]))
    return "internal const %s: Array<U64, %d> = [\n%s\n]" % (name, len(words), ",\n".join(lines))


def main(argv):
    tables = [("FT_G", g_table()), ("FT_P5", p5_table()), ("FT_EXACT10", exact10_table())]
    if argv[:1] == ["table"]:
        for n, w in tables:
            print(render(n, w))
        return 0
    if argv[:1] == ["check"]:
        src = open(SRC).read()
        ok = True
        for n, w in tables:
            m = re.search(r"const %s: Array<U64, (\d+)> = \[(.*?)\]" % n, src, re.S)
            got = [int(x.replace("u64", ""), 16) for x in re.findall(r"0x[0-9a-f]+u64", m.group(2))] if m else []
            if got != w:
                print("floattext_tables: %s differs from the exact table" % n)
                ok = False
        bad = check_f64_exponents(src)
        for line in bad[:5]:
            print("floattext_tables: ftFormat64Fast: " + line)
        ok = ok and not bad
        if ok:
            print("floattext_tables: FT_G, FT_P5 and FT_EXACT10 match; the F64 exponent arithmetic "
                  "holds for be = 1 .. 2045")
        return 0 if ok else 1
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
