#!/usr/bin/env python3
"""Reference values for lib/std/math.clvr (SPEC-v3 §17.3), independent of the Clever code:
exact or high-precision (Python's decimal module at 60+ digits, pi from Machin's formula)
results rounded once to the float format by tests/models/floatmodel.py.

  python3 tests/models/mathref.py table     the 2/pi words of math.clvr (checked by `check`)
  python3 tests/models/mathref.py check     exit 1 unless math.clvr's table matches
  python3 tests/models/mathref.py acc N     max ulp error of every function on N inputs each
                                     (builds tests/std/mathacc.clvr with clever c)
  python3 tests/models/mathref.py bound N   the same, exit 1 if a function exceeds its documented
                                     bound (BOUND; the tests/std section runs it)
"""
import decimal
import os
import random
import re
import subprocess
import sys
from decimal import Decimal as D
from fractions import Fraction

ROOT = next(p for p in __import__("pathlib").Path(__file__).resolve().parents
            if (p / "lakefile.toml").exists()).as_posix()
sys.path.insert(0, os.path.join(ROOT, "tests", "models"))
import floatmodel as fm  # noqa: E402


def pi_int(bits):
    """floor(pi * 2^bits), by Machin's formula on integers."""
    guard = bits + 64
    one = 1 << guard

    def arctan_inv(n):
        total, term, k, sign = 0, one // n, 1, 1
        n2 = n * n
        while term:
            total += sign * (term // k)
            term //= n2
            k += 2
            sign = -sign
        return total
    p = 4 * (4 * arctan_inv(5) - arctan_inv(239))
    return p >> 64


TWO_OVER_PI_BITS = 1280


def two_over_pi_words():
    """floor(2/pi * 2^1280) as 20 little-endian U64 words."""
    p = pi_int(TWO_OVER_PI_BITS + 64)  # pi * 2^(1344)
    v = (2 << (2 * TWO_OVER_PI_BITS + 64)) // p  # 2/pi * 2^1280
    return [(v >> (64 * i)) & ((1 << 64) - 1) for i in range(TWO_OVER_PI_BITS // 64)]


def table_text():
    ws = two_over_pi_words()
    lines = []
    for i in range(0, len(ws), 4):
        lines.append("  " + ", ".join(f"0x{w:016x}u64" for w in ws[i:i + 4]) + ("," if i + 4 < len(ws) else ""))
    return "\n".join(lines)


# ---- high-precision reference functions --------------------------------------------------

PREC = 80
decimal.getcontext().prec = PREC
_PI = None


def pi_dec(prec):
    global _PI
    if _PI is None or _PI[0] < prec:
        bits = int(prec * 3.33) + 64
        _PI = (prec, Fraction(pi_int(bits), 1 << bits))
    return _PI[1]


def frac_to_dec(q, prec):
    with decimal.localcontext() as c:
        c.prec = prec
        return D(q.numerator) / D(q.denominator)


def reduce_pio2(q):
    """(n mod 4, r) with q = n*pi/2 + r, |r| <= pi/4, r as a Fraction (exact enough)."""
    digits = max(0, len(str(abs(q.numerator) // q.denominator))) + PREC + 20
    pi = pi_dec(digits)
    half = pi / 2
    n = (q / half + Fraction(1, 2)).__floor__()
    return n % 4, q - n * half


def dsin(r):
    with decimal.localcontext() as c:
        c.prec = PREC + 10
        x = frac_to_dec(r, PREC + 10)
        s, term, k = x, x, 1
        while True:
            term = -term * x * x / ((2 * k) * (2 * k + 1))
            if term == 0 or abs(term) < D(10) ** (-(PREC + 8)) * (abs(s) or 1):
                break
            s += term
            k += 1
        return Fraction(s)


def dcos(r):
    with decimal.localcontext() as c:
        c.prec = PREC + 10
        x = frac_to_dec(r, PREC + 10)
        s, term, k = D(1), D(1), 1
        while True:
            term = -term * x * x / ((2 * k - 1) * (2 * k))
            if term == 0 or abs(term) < D(10) ** (-(PREC + 8)):
                break
            s += term
            k += 1
        return Fraction(s)


def ref_sin(q):
    n, r = reduce_pio2(q)
    return [dsin(r), dcos(r), -dsin(r), -dcos(r)][n]


def ref_cos(q):
    n, r = reduce_pio2(q)
    return [dcos(r), -dsin(r), -dcos(r), dsin(r)][n]


def ref_tan(q):
    n, r = reduce_pio2(q)
    s, c = dsin(r), dcos(r)
    return s / c if n % 2 == 0 else -c / s


def datan(q):
    """atan of a Fraction, by halving the argument and the series."""
    with decimal.localcontext() as c:
        c.prec = PREC + 20
        neg = q < 0
        x = frac_to_dec(abs(q), PREC + 20)
        inv = x > 1
        if inv:
            x = 1 / x
        # atan(x) = 2 atan(x / (1 + sqrt(1 + x^2))), three times
        for _ in range(3):
            x = x / (1 + (1 + x * x).sqrt())
        s, term, k = x, x, 1
        while True:
            term = -term * x * x
            t = term / (2 * k + 1)
            if t == 0 or abs(t) < D(10) ** (-(PREC + 15)):
                break
            s += t
            k += 1
        s = s * 8
        res = Fraction(s)
        if inv:
            res = pi_dec(PREC + 20) / 2 - res
        return -res if neg else res


def ref_atan2(y, x):
    """(y, x) Fractions, not both 0."""
    pi = pi_dec(PREC + 20)
    if x > 0:
        return datan(y / x)
    if x < 0:
        a = datan(y / x)
        return a + pi if y >= 0 else a - pi
    return pi / 2 if y > 0 else -pi / 2


def ref_exp(q):
    with decimal.localcontext() as c:
        c.prec = PREC
        c.Emin, c.Emax = -999999, 999999
        return Fraction(frac_to_dec(q, PREC + 400).exp())


def ref_log(q):
    with decimal.localcontext() as c:
        c.prec = PREC
        c.Emin, c.Emax = -999999, 999999
        return Fraction(frac_to_dec(q, PREC + 400).ln())


def ref_tanh(q):
    """tanh q = 1 - 2 / (e^(2q) + 1)."""
    return 1 - 2 / (ref_exp(2 * q) + 1)


def ref_pow(x, y):
    """x^y for finite x > 0 (sign handled by the caller)."""
    with decimal.localcontext() as c:
        c.prec = PREC + 20
        c.Emin, c.Emax = -999999, 999999
        lx = frac_to_dec(x, PREC + 400).ln()
        t = lx * frac_to_dec(y, PREC + 400)
        # beyond every format's range: a value that rounds to infinity or to zero
        if t > 2000:
            return Fraction(2) ** 3000
        if t < -2000:
            return Fraction(1, 2 ** 3000)
        return Fraction(t.exp())


def ulp_err(w, got_bits, exact):
    """|got - exact| in units of the last place of the correctly rounded result."""
    want = fm.round_frac(w, exact)
    d = fm.decode(w, want)
    if d[0] != "fin":
        return 0.0 if got_bits == want else float("inf")
    g = fm.decode(w, got_bits)
    if g[0] != "fin":
        return float("inf")
    gv = fm.value(w, got_bits)
    # the ulp at the exact value
    mag = abs(exact)
    eb, mb = fm.FMT[w]
    bias = (1 << (eb - 1)) - 1
    e = (mag.numerator.bit_length() - mag.denominator.bit_length()) if mag else -bias
    if mag and Fraction(2) ** e > mag:
        e -= 1
    e = max(e, 1 - bias)
    u = Fraction(2) ** (e - mb)
    return float(abs(gv - exact) / u)


def rand_f64(rng, lo_e, hi_e, neg=True):
    """A random F64 with a uniform exponent in [lo_e, hi_e] and random significand bits."""
    e = rng.randint(lo_e, hi_e)
    m = rng.getrandbits(52)
    sgn = (rng.getrandbits(1) << 63) if neg else 0
    return sgn | ((e + 1023) << 52) | m


def rand_f32(rng, lo_e, hi_e, neg=True):
    e = rng.randint(lo_e, hi_e)
    m = rng.getrandbits(23)
    sgn = (rng.getrandbits(1) << 31) if neg else 0
    return sgn | ((e + 127) << 23) | m


def inputs(rng, n):
    """(function, width, args, exact reference) for n inputs of each function."""
    out = []
    v64 = lambda b: fm.value(64, b)  # noqa: E731
    v32 = lambda b: fm.value(32, b)  # noqa: E731
    for _ in range(n):
        x = rand_f64(rng, -30, 9)
        if abs(v64(x)) < 709:
            out.append(("exp64", 64, [x], lambda x=x: ref_exp(v64(x))))
        x = rand_f64(rng, -1022, 1023, neg=False)
        out.append(("ln64", 64, [x], lambda x=x: ref_log(v64(x))))
        out.append(("log2_64", 64, [x], lambda x=x: ref_log(v64(x)) / ref_log(Fraction(2))))
        out.append(("log10_64", 64, [x], lambda x=x: ref_log(v64(x)) / ref_log(Fraction(10))))
        x = rand_f64(rng, -8, 8, neg=False)
        y = rand_f64(rng, -6, 7)
        lx = float(v64(x))
        import math
        if abs(float(v64(y)) * math.log(lx)) < 700:
            out.append(("pow64", 64, [x, y], lambda x=x, y=y: ref_pow(v64(x), v64(y))))
        x = rand_f64(rng, -30, 1023) if rng.random() < 0.3 else rand_f64(rng, -30, 22)
        out.append(("sin64", 64, [x], lambda x=x: ref_sin(v64(x))))
        out.append(("cos64", 64, [x], lambda x=x: ref_cos(v64(x))))
        out.append(("tan64", 64, [x], lambda x=x: ref_tan(v64(x))))
        x = rand_f64(rng, -30, 70)
        out.append(("atan64", 64, [x], lambda x=x: datan(v64(x))))
        y = rand_f64(rng, -20, 20)
        x2 = rand_f64(rng, -20, 20)
        out.append(("atan2_64", 64, [y, x2], lambda y=y, x2=x2: ref_atan2(v64(y), v64(x2))))
        x = rand_f32(rng, -20, 6)
        if abs(float(v32(x))) < 88:
            out.append(("exp32", 32, [x], lambda x=x: ref_exp(v32(x))))
        x = rand_f32(rng, -126, 127, neg=False)
        out.append(("ln32", 32, [x], lambda x=x: ref_log(v32(x))))
        x = rand_f32(rng, -14, 4)
        if abs(float(v32(x))) < 20:
            out.append(("tanh32", 32, [x], lambda x=x: ref_tanh(v32(x))))
        x = rand_f32(rng, -4, 4, neg=False)
        y = rand_f32(rng, -4, 4)
        if abs(float(v32(y)) * math.log(float(v32(x)))) < 80:
            out.append(("pow32", 32, [x, y], lambda x=x, y=y: ref_pow(v32(x), v32(y))))
        x = rand_f32(rng, -20, 127) if rng.random() < 0.3 else rand_f32(rng, -20, 20)
        out.append(("sin32", 32, [x], lambda x=x: ref_sin(v32(x))))
        out.append(("cos32", 32, [x], lambda x=x: ref_cos(v32(x))))
        out.append(("tan32", 32, [x], lambda x=x: ref_tan(v32(x))))
        y = rand_f32(rng, -20, 20)
        x2 = rand_f32(rng, -20, 20)
        out.append(("atan2_32", 32, [y, x2], lambda y=y, x2=x2: ref_atan2(v32(y), v32(x2))))
    return out


def accuracy(n, seed=1):
    """Build the driver, run every input, return {function: (max ulp error, inputs, worst args)}."""
    outdir = os.path.join(ROOT, "out", "mathacc")
    os.makedirs(outdir, exist_ok=True)
    clever = os.path.join(ROOT, ".lake", "build", "bin", "clever")
    csrc = os.path.join(outdir, "mathacc.c")
    exe = os.path.join(outdir, "mathacc")
    subprocess.run([clever, "c", os.path.join(ROOT, "tests", "std", "mathacc.clvr"), "-o", csrc], check=True)
    subprocess.run(["clang", "-std=c11", "-O2", "-w", csrc, os.path.join(ROOT, "tests", "std", "mathacc.c"),
                    "-o", exe, "-lm"], check=True)
    rng = random.Random(seed)
    cases = inputs(rng, n)
    text = "".join(f"{c[0]} " + " ".join(f"{a:x}" for a in c[2]) + "\n" for c in cases)
    res = subprocess.run([exe], input=text, capture_output=True, text=True, check=True).stdout.split()
    stats = {}
    for c, r in zip(cases, res):
        name, w, args, ref = c
        err = ulp_err(w, int(r, 16), ref())
        m = stats.get(name, (0.0, 0, None))
        stats[name] = (max(m[0], err), m[1] + 1, args if err > m[0] else m[2])
    return stats


# the documented bounds of SPEC-v3 §17.3, in ulps
BOUND = {"exp64": 1, "ln64": 1, "log2_64": 2, "log10_64": 2, "pow64": 1, "sin64": 1, "cos64": 1,
         "tan64": 1, "atan64": 1, "atan2_64": 2, "exp32": 1, "ln32": 1, "tanh32": 2, "pow32": 1, "sin32": 1,
         "cos32": 1, "tan32": 1, "atan2_32": 1}


def main(argv):
    if argv[:1] == ["bound"]:
        n = int(argv[1]) if len(argv) > 1 else 200
        bad = 0
        for name, (e, k, args) in sorted(accuracy(n, seed=7).items()):
            ok = e <= BOUND[name]
            bad += not ok
            print(f"{'ok  ' if ok else 'FAIL'} {name:10} max {e:.3f} ulp (bound {BOUND[name]}) over {k} inputs")
        return 1 if bad else 0
    if argv[:1] == ["acc"]:
        n = int(argv[1]) if len(argv) > 1 else 200
        for name, (e, k, args) in sorted(accuracy(n).items()):
            print(f"{name:10} max {e:.3f} ulp over {k} inputs (worst at {' '.join(hex(a) for a in args or [])})")
        return 0
    if argv[:1] == ["table"]:
        print(table_text())
        return 0
    if argv[:1] == ["check"]:
        src = open(os.path.join(ROOT, "lib", "std", "src", "math", "math.clvr")).read()
        ok = table_text() in src
        print("math.clvr 2/pi table " + ("matches" if ok else "DIFFERS from tests/models/mathref.py"))
        return 0 if ok else 1
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
