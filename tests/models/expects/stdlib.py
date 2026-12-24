"""Expected outputs of the standard library cases (SPEC-v3 \u00a717): tests/cases/std_*.
Loaded by tools/gen_case_expects.py, which calls `register`.

Every model is independent of the Clever code: Python integers and Fractions, its UTF-8
codec, and tests/models/floatmodel.py's exact rounding for floats.
"""
import json
import re
import os
import sys
from fractions import Fraction

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import floatmodel as fm  # noqa: E402

M64 = (1 << 64) - 1


class StrV:
    """A `String` result: rendered as a JSON string."""

    def __init__(self, s):
        self.s = s if isinstance(s, str) else s.decode("utf-8")

    def __str__(self):
        return json.dumps(self.s, ensure_ascii=False)


def js(text):
    """A `String` argument in `clever run` syntax (spaces escaped)."""
    return json.dumps(text).replace(" ", "\\u0020")


def bs(b):
    """A `Bytes` argument."""
    return "[" + ",".join(str(x) for x in b) + "]"


def f64(x):
    return f"f64:0x{x:016x}"


def f32(x):
    return f"f32:0x{x:08x}"


# ---- integers ---------------------------------------------------------------------------

DIG = "0123456789abcdefghijklmnopqrstuvwxyz"


def radix(x, b):
    if x == 0:
        return "0"
    s = ""
    while x:
        s = DIG[x % b] + s
        x //= b
    return s


def radix_signed(x, b):
    return ("-" if x < 0 else "") + radix(abs(x), b)


def digit_value(c):
    if 48 <= c <= 57:
        return c - 48
    if 97 <= c <= 122:
        return c - 87
    if 65 <= c <= 90:
        return c - 55
    return 99


def parse_mag(b, start, base, mx):
    if base < 2 or base > 36:
        return ("err", "ParseError.BadBase")
    if start >= len(b):
        return ("err", "ParseError.Empty")
    v = 0
    for i in range(start, len(b)):
        d = digit_value(b[i])
        if d >= base:
            return ("err", f"ParseError.InvalidDigit({i})")
        if v > (mx - d) // base:
            return ("err", "ParseError.Overflow")
        v = v * base + d
    return ("ok", v)


def show(r):
    return f"{r[0]} {r[1]}"


def parse_u(s, base):
    b = s.encode()
    start = 1 if b[:1] == b"+" else 0
    return show(parse_mag(b, start, base, M64))


def parse_i(s, base):
    b = s.encode()
    neg = b[:1] == b"-"
    start = 1 if b[:1] in (b"+", b"-") else 0
    r = parse_mag(b, start, base, 1 << 63 if neg else (1 << 63) - 1)
    if r[0] == "ok" and neg:
        r = ("ok", -r[1])
    return show(r)


# ---- floats ------------------------------------------------------------------------------

FMT = {64: (53, -1074), 32: (24, -149)}


def shortest(w, x):
    """(digits, k) with value = 0.digits * 10^k: the fewest digits that round back to `x`,
    the closest such, a tie to the even digit."""
    v = fm.value(w, x)
    assert v > 0
    # 10^(k-1) <= v < 10^k
    k = len(str(v.numerator // v.denominator)) if v >= 1 else 0
    while Fraction(10) ** k <= v:
        k += 1
    while Fraction(10) ** (k - 1) > v:
        k -= 1
    for p in range(1, 20):
        scale = Fraction(10) ** (p - k)
        lo = (v * scale).numerator // (v * scale).denominator
        best = None
        for n in (lo, lo + 1):
            if n == 0:
                continue
            c = Fraction(n) / scale
            if fm.round_frac(w, c) == x:
                d = abs(c - v)
                if best is None or d < best[0] or (d == best[0] and n % 2 == 0):
                    best = (d, n)
        if best is not None:
            n = best[1]
            digits = str(n)
            kk = k
            if len(digits) > p:  # n = 10^p: one more digit
                kk += 1
            return digits.rstrip("0") or "0", kk
    raise AssertionError("no shortest form")


def layout(neg, digits, k):
    nd = len(digits)
    s = "-" if neg else ""
    if nd <= k <= 21:
        return s + digits + "0" * (k - nd)
    if 0 < k <= 21:
        return s + digits[:k] + "." + digits[k:]
    if -6 < k <= 0:
        return s + "0." + "0" * (-k) + digits
    e = k - 1
    m = digits[0] + ("." + digits[1:] if nd > 1 else "")
    return s + m + "e" + ("-" if e < 0 else "+") + str(abs(e))


def fmt(w, x):
    d = fm.decode(w, x)
    if d[0] == "nan":
        return "NaN"
    if d[0] == "inf":
        return ("-" if d[1] else "") + "Infinity"
    if d[2] == 0:
        return "-0" if d[1] else "0"
    mag = x & ~fm.sign_bit(w)
    digits, k = shortest(w, mag)
    return layout(d[1], digits, k)


def fixed(w, x, n):
    d = fm.decode(w, x)
    if d[0] != "fin":
        return fmt(w, x)
    q = d[2] * 10 ** n
    m = q.numerator // q.denominator
    if q - m >= Fraction(1, 2):
        m += 1
    s = str(m)
    if n > 0:
        s = s.rjust(n + 1, "0")
        s = s[:-n] + "." + s[-n:]
    return ("-" if d[1] and m != 0 else "") + s


def parse_float(w, s):
    """`parseF64` / `parseF32`: the bits or the error text."""
    b = s.encode()
    if not b:
        return "err ParseError.Empty"
    i = 0
    neg = b[:1] == b"-"
    if b[:1] in (b"+", b"-"):
        i = 1
    low = b[i:].lower()
    sign = fm.sign_bit(w) if neg else 0
    if low in (b"inf", b"infinity"):
        return f"ok {fm.inf(w, neg)}"
    if low == b"nan":
        return f"ok {fm.qnan(w)}"
    mant, exp, seen, point = 0, 0, False, False
    while i < len(b):
        c = b[i]
        if 48 <= c <= 57:
            seen = True
            mant = mant * 10 + c - 48
            if point:
                exp -= 1
            i += 1
        elif c == 46 and not point:
            point = True
            i += 1
        else:
            break
    if not seen:
        return "err ParseError.Empty" if i >= len(b) else f"err ParseError.InvalidDigit({i})"
    if i < len(b):
        if b[i] not in (101, 69):
            return f"err ParseError.InvalidDigit({i})"
        i += 1
        eneg = False
        if i < len(b) and b[i] in (43, 45):
            eneg = b[i] == 45
            i += 1
        if i >= len(b):
            return "err ParseError.Empty"
        e = 0
        while i < len(b):
            c = b[i]
            if not 48 <= c <= 57:
                return f"err ParseError.InvalidDigit({i})"
            if e < 1000000:
                e = e * 10 + c - 48
            i += 1
        exp += -e if eneg else e
    if mant == 0:
        return f"ok {sign}"
    nd = len(str(mant))
    if exp + nd < -400:
        return f"ok {sign}"
    if exp + nd > 400:
        return f"ok {fm.inf(w, neg)}"
    q = Fraction(mant) * Fraction(10) ** exp
    return f"ok {sign | fm.round_frac(w, q)}"


# ---- text --------------------------------------------------------------------------------

WS = set(range(9, 14)) | {32, 0x85, 0xA0, 0x1680, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000} | \
    set(range(0x2000, 0x200B))


def trim_start(s):
    i = 0
    while i < len(s) and ord(s[i]) in WS:
        i += 1
    return s[i:]


def trim_end(s):
    i = len(s)
    while i > 0 and ord(s[i - 1]) in WS:
        i -= 1
    return s[:i]


def decode(b):
    out, i = [], 0
    b = bytes(b)
    while i < len(b):
        ok = None
        for n in (1, 2, 3, 4):
            try:
                ch = b[i:i + n].decode("utf-8")
                if len(ch) == 1:
                    ok = (ord(ch), n)
                break
            except UnicodeDecodeError:
                continue
        if ok is None:
            break
        out.append(f"{ok[0]}/{ok[1]} ")
        i += ok[1]
    try:
        b.decode("utf-8")
        tail = "valid"
    except UnicodeDecodeError as e:
        tail = f"error at {e.start}"
    return StrV("".join(out) + tail)


def encode(c):
    if c > 0x10FFFF or 0xD800 <= c <= 0xDFFF:
        return StrV("refused")
    return StrV(chr(c).encode("utf-8").hex())


def opt(x):
    return "-" if x is None or x < 0 else str(x)


def search(s, n):
    h, nb = s.encode(), n.encode()
    f = h.find(nb)
    r = h.rfind(nb)
    g = h.find(nb, 2)
    return StrV(f"{opt(f)} {opt(r)} {opt(g)} {str(nb in h).lower()} {str(h.startswith(nb)).lower()} "
                f"{str(h.endswith(nb)).lower()}")


def slice_(s, a, b):
    h = s.encode()
    if a > b or b > len(h):
        return StrV("null")

    def boundary(i):
        return i == len(h) or (i < len(h) and h[i] & 0xC0 != 0x80)
    if not boundary(a) or not boundary(b):
        return StrV("null")
    return StrV("[" + h[a:b].decode() + "]")


def split(s, sep):
    if sep == "":
        parts = list(s)
    else:
        parts = s.split(sep)
    return StrV(str(len(parts)) + "".join(f"[{p}]" for p in parts) + " " + "+".join(parts))


def lines(s):
    parts = s.split("\n")
    if parts and parts[-1] == "":
        parts.pop()
    parts = [p[:-1] if p.endswith("\r") else p for p in parts]
    return StrV(str(len(parts)) + "".join(f"<{p}>" for p in parts))


def fill_char(c):
    return chr(c) if c <= 0x10FFFF and not 0xD800 <= c <= 0xDFFF else "\ufffd"


def pad(s, w, c):
    k = max(0, w - len(s))
    f = fill_char(c) * k
    return StrV(f"[{f + s}][{s + f}]")


def upper_ascii(s):
    return "".join(ch.upper() if "a" <= ch <= "z" else ch for ch in s)


def lower_ascii(s):
    return "".join(ch.lower() if "A" <= ch <= "Z" else ch for ch in s)


def builder(n, x, fbits, c):
    t = f"n={n} x={x} f={fmt(64, fbits)} c={fill_char(c)} size="
    return StrV(t + str(len(t.encode())))


def long_decimals():
    """Decimals of 20 to 60 significant digits with a point (the big-integer path of
    parseF64 / parseF32; the quotient once overflowed 64 bits when the value was 2^64 or
    more, as in 100000000000000000000.0), checked against the exact model above."""
    import random
    r = random.Random(20261117)
    out = ["100000000000000000000.0", "18446744073709551616.0", "18446744073709551615.5",
           "123456789012345678901.5", "1000000000000000000000000.00",
           "340282366920938463463374607431768211456.0", "-99999999999999999999999.9",
           "179769313486231580793728971405303415079934132710037826936173778980444968292764750"
           "946649017977587207096330286416692887910946555547851940402630657488671505820681908"
           "902000708383676273854845817711531764475730270069855571366959622842914819860834936"
           "475292719074168444365510704342711559699508093042880177904174497792.0"]
    for _ in range(40):
        nd = r.randint(20, 60)
        d = str(r.randint(1, 9)) + "".join(r.choice("0123456789") for _ in range(nd - 1))
        pt = r.randint(1, nd - 1)
        t = d[:pt] + "." + d[pt:]
        if r.random() < 0.4:
            t += "e" + str(r.randint(-330, 300))
        out.append(t)
    return out


LONG_DECIMALS = long_decimals()


def shift_err(t, k):
    """An `InvalidDigit` offset moved by k (a number inside a buffer, after k bytes)."""
    m = re.match(r"^err ParseError\.InvalidDigit\((\d+)\)$", t)
    return f"err ParseError.InvalidDigit({int(m.group(1)) + k})" if m else t


def parse_ints_in(pre, s, post):
    k = len(pre.encode())
    return StrV(shift_err(parse_u(s, 10), k) + " " + shift_err(parse_i(s, 10), k))


def parse_floats_in(pre, s, post):
    k = len(pre.encode())
    return StrV(shift_err(parse_float(64, s), k) + " " + shift_err(parse_float(32, s), k))


def more_doubles():
    """Doubles for every layout and every path of the F64 formatter: plain decimals with the
    point after 1 to 16 digits, zeros after the digits, 0.000ddd, exponent forms of 1 to 17
    digits, 15-, 16- and 17-digit results, exact ties (x.25, x.75 at 2^50: Schubfach decides),
    powers of two, the largest exponent, subnormals, and 40 random bit patterns."""
    import random
    import struct
    vals = [1.5, 12345.67, 0.1, 123456.789, 1234567.125, 12345678.5, 123456789.25, 1234567890.75,
            12345678901.5, 123456789012.25, 1234567890123.5, 12345678901234.5, 123456789012345.5,
            1234567890123456.5, 0.000123, 0.00000123, 1.234e-7, 1.5e21, 1.5e20,
            123456789012345680000.0, 1e21, 1e22, 9.999999999999999e22, 1.7976931348623157e308,
            8.98846567431158e307, 2.2250738585072014e-308, 4.4501477170144023e-308,
            2.225073858507201e-308, 1.5e-323, 1125899906842624.25, 1125899906842624.75,
            4503599627370497.5, 9007199254740991.0, 9007199254740992.0, 9007199254740994.0, 0.5,
            0.25, 3.0, 1e15, 1e16, 1.2345678901234567, 1.234567890123456, 1.23456789012345,
            12345678901234567.0, 123456789012345.67, 0.30000000000000004, 1 / 3, 2 / 3, 1e-5,
            1.5e-5, 1e-6, 1.5e-6, 1e-7, 1.5e-7, 123e-20, 1e100, 1.5e100, 1e-100, 1.5e-300, -1.5,
            -12345.67, -1e-7, -1.7976931348623157e308, 299792458.0, 6.02214076e23, 6.62607015e-34,
            3.141592653589793, 2.718281828459045, 1.4142135623730951, 100.0, 1000000.0, 0.001, 5e-5,
            9.5, 99.99, 0.07, 1e-10, 1.1e-10, 12e9, 1.25e10, 4.35, 0.000001, 0.0000001, 123456.0,
            5e-324 * 7, 1e23, 1.0000000000000002, 0.9999999999999999, 72057594037927945.0,
            9.007199254740993e15, 5.0507837461e-27, 1e-323 * 2000]
    bits = [struct.unpack("<Q", struct.pack("<d", v))[0] for v in vals]
    r = random.Random(20261118)
    for _ in range(40):
        x = r.getrandbits(64)
        if (x >> 52) & 0x7FF == 0x7FF:
            x ^= 1 << 62
        bits.append(x)
    return bits


def eval_hex_bytes(arg):
    return bytes(json.loads(arg))


def find_byte_arg(data, c, start):
    index = data.find(bytes([c]), min(start, len(data)))
    return index if index >= 0 else len(data)


def decode_hex_arg(text):
    for i, char in enumerate(text):
        if char not in b"0123456789abcdefABCDEF":
            return f"invalid {i}"
    if len(text) % 2:
        return f"invalid {len(text) - 1}"
    return "ok " + bytes.fromhex(text.decode()).hex()


def register(m):
    register_base64(m)
    register_math(m)
    register_collections(m)
    register_json(m)
    register_json_enum(m)
    register_fixed(m)
    register_time(m)
    m.CASE["std_strings"] = [
        ("radix", lambda x, b: StrV(radix(x, b)),
         [[0, 10], [255, 16], [M64, 36], [M64, 2], [12345, 7], [35, 36],
          *[[x, base] for base in (2, 4, 8, 16, 32) for x in (1, 31, 32, 1 << 63, M64)]]),
        ("radixSigned", lambda x, b: StrV(radix_signed(x, b)),
         [[0, 10], [-(1 << 63), 2], [(1 << 63) - 1, 36], [-255, 16], [-1, 10]]),
        ("parseU", lambda s, b: StrV(parse_u(json.loads(s), b)),
         [[js("ff"), 16], [js("FF"), 16], [js("+12a"), 10], [js("18446744073709551615"), 10],
          [js("18446744073709551616"), 10], [js(""), 10], [js("+"), 10], [js("z"), 36],
          [js("10"), 1], [js("10"), 37], [js("1 2"), 10], [js("0000000000000000000000001"), 10]]),
        ("parseI", lambda s, b: StrV(parse_i(json.loads(s), b)),
         [[js("-9223372036854775808"), 10], [js("9223372036854775807"), 10],
          [js("9223372036854775808"), 10], [js("-9223372036854775809"), 10], [js("-"), 10],
          [js("-ff"), 16], [js("+7"), 8], [js("8"), 8], [js(""), 10]]),
        ("fmt64", lambda x: StrV(fmt(64, fm.bits(64, x))),
         [[f64(b)] for b in [0, 1 << 63, 0x3FF8000000000000, 0x3FB999999999999A, 0x4415AF1D78B58C40,
                             0x3E7AD7F29ABCAF48, 1, 0x7FEFFFFFFFFFFFFF, 0x3EFA36E2EB1C432D,
                             0x4059000000000000, 0x3FD3333333333333, 0x0010000000000000,
                             0x4340000000000000, 0x3C32C68B76FC5A0D, 0x7FF0000000000000,
                             0xFFF0000000000000, 0x7FF8000000000000, 0x000FFFFFFFFFFFFF,
                             0x4415AF1D78B58C3F, 0x444B1AE4D6E2EF50, 0xC0934A4584F4C6E7,
                             0x3F50624DD2F1A9FC, 0x3EB0C6F7A0B5ED8D, 0x4202A05F20000000,
                             0x3FE0000000000000, 0x3FEFFFFFFFFFFFFF, 0x7E37E43C8800759C,
                             0x0000000000000003, 0x44B52D02C7E14AF6] + more_doubles()]),
        ("fmt32", lambda x: StrV(fmt(32, fm.bits(32, x))),
         [[f32(b)] for b in [0, 0x80000000, 0x3DCCCCCD, 0x4B800000, 0x4B800001, 1, 0x7F7FFFFF,
                             0x00800000, 0x3F800000, 0x7F800000, 0x7FC00000, 0x3EAAAAAB,
                             0x501502F9, 0x2F9502F9, 0x007FFFFF, 0x3F7FFFFF]]),
        ("fixed64", lambda x, n: StrV(fixed(64, fm.bits(64, x), n)),
         [[f64(0x3FC0000000000000), 2], [f64(0xBFF0147AE147AE14), 2], [f64(0x44A0F0BDC21ABB48), 0],
          [f64(0x3F1A36E2EB1C432D), 3], [f64(0x4004000000000000), 0], [f64(0x8000000000000000), 1],
          [f64(0xBF1A36E2EB1C432D), 2], [f64(1), 3], [f64(0x7FF8000000000000), 2],
          [f64(0x3FB999999999999A), 20], [f64(0x7FEFFFFFFFFFFFFF), 0], [f64(0x400921FB54442D18), 10]]),
        ("fixed32", lambda x, n: StrV(fixed(32, fm.bits(32, x), n)),
         [[f32(0x3DCCCCCD), 10], [f32(0x3FC00000), 0], [f32(0x7F7FFFFF), 1]]),
        ("parse64", lambda s: StrV(parse_float(64, json.loads(s))),
         [[js(t)] for t in ["0.1", "1e-400", "2.4703282292062328e-324", "2.4703282292062327e-324",
                            "-Infinity", "inf", "NaN", "-nan", "1.5x", "", "-", ".", ".5", "5.", "1e",
                            "1e+", "1e5", "1E-5", "+1.25e2", "0.000000000000000000000000000001",
                            "1.7976931348623157e308", "1.7976931348623158e308", "1.7976931348623159e308",
                            "179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792",
                            "9007199254740993", "9007199254740993.000000000000000000001",
                            "0.30000000000000004", "123456789012345678901234567890e-30", "1e400",
                            "-0", "-0.0e7", "00012.5000", "1.2.3", "1e1000000000000",
                            # quotients past 64 bits: 21+ integer digits and a fraction
                            "100000000000000000000.0", "100000000000000000000.5",
                            "-877977941551796465142.22961", "58.0000000273428460399704484160e22",
                            "1234567890123456789012345678901234567890.123456789",
                            "9" * 330 + ".5", "4" * 40 + "." + "4" * 40 + "e-60",
                            # past the digits the parser keeps: a tie, and one broken by
                            # a last digit, before and after the point
                            "9007199254740993." + "0" * 900, "9007199254740993." + "0" * 900 + "1",
                            "9007199254740993" + "0" * 900 + "e-900",
                            "9007199254740993" + "0" * 899 + "1e-900",
                            "7" * 2000 + "e-2000"] + LONG_DECIMALS]),
        ("parse32", lambda s: StrV(parse_float(32, json.loads(s))),
         [[js(t)] for t in ["0.1", "3.4028235e38", "3.4028236e38", "3.40282357e38", "1e-45", "7e-46",
                            "7.006492321624085e-46", "16777217", "16777219", "1.00000006", "-inf",
                            "100000000000000000000.5", "16777217000000000000000.000001",
                            "340282356779733661637539395458142568447.9"]
                           + LONG_DECIMALS]),
        # numbers inside a buffer: `pre`, the text, `post` (the word reads of the parsers
        # see the bytes around the range; an error's offset is an offset into the buffer)
        ("parseIntsIn", lambda a, b, c: parse_ints_in(json.loads(a), json.loads(b), json.loads(c)),
         [[js(a), js(b), js(c)] for a, b, c in [
             ("", "7", ""), ("", "1234567", ""), ("", "12345678", ""), ("", "123456789", ""),
             ("99", "123", "99"), ("abc 555", "1234567", "8 xyz"), ("0000000000", "42", "0000000000"),
             ("x", "18446744073709551615", "9"), ("x", "18446744073709551616", "9"),
             ("12345678", "1234567890123456", "12345678"), ("9", "12345678901234567", "9"),
             ("", "00000000000000000001", "5"), ("55", "000000000000000000001", "5"),
             ("ab", "12a45678", "cd"), ("ab", "1234567x", "12345678"), ("ab", "x2345678", ""),
             ("", "+5", "5555555555"), ("77777777", "-9223372036854775808", "1"),
             ("77777777", "-9223372036854775809", "1"), ("77777777", "9223372036854775807", "1"),
             ("7", "9223372036854775808", ""), ("1", "", "2"), ("1", "+", "2"), ("12345678", "9", ""),
             ("", "99999999999999999999", "9"), ("3", "1844674407370955161x", "0"),
             ("\u00e9\u00e9", "123456789012", "\u00e9"), ("1", "1234567890123456789", "0"),
             ("1", "123456789012345678901234", "0"), ("12345678", "12345678", "12345678"),
             ("1 ", "1234567 ", "1"), ("0", "0", "0"), ("9", "-0", "9"), ("9", "+18446744073709551615", "9")]]),
        ("parseFloatsIn", lambda a, b, c: parse_floats_in(json.loads(a), json.loads(b), json.loads(c)),
         [[js(a), js(b), js(c)] for a, b, c in [
             ("", "1.5", ""), ("", "12345.67", "\n1.5"), ("9.75\n", "12345.67", "\n8.25"),
             ("11", "0.30000000000000004", "44"), ("x", "1.2345678901234567e-103", "9"),
             ("x", "-1.2345678901234567E+103", "e5"), ("5e", "2.5e-3", "5"),
             ("1.", "123456789.125", ".5"), ("..", ".5", ".."), ("ee", "5.", "ee"), ("12", "1e5", "12"),
             ("12", "1.7976931348623157e308", "12"), ("12", "1.7976931348623159e308", "9"),
             ("0", "4.9e-324", "0"), ("0", "2.4703282292062327e-324", "0"),
             ("7", "0.000000000000000000000000000001", "7"),
             ("7", "123456789012345678901234567890e-30", "7"), ("7", "1.5x", "7"), ("7", "1e", "7"),
             ("7", "1e+", "7"), ("7", "", "7"), ("7", "-", "7"), ("7", "1.2.3", "7"),
             ("7", "12345678901234567.5", "7"), ("7", "1234567890123456.25", "7"),
             ("7", "123456789012345.125e3", "7"), ("7", "9007199254740993", "7"),
             ("in", "inf", "inity"), ("x", "-Infinity", "y"), ("n", "nan", "n"),
             ("7", "1e1000000000000", "7"), ("7", "00012.5000", "0"),
             ("7", "1.000000000000000011102230246251565404236316680908203125", "5"),
             ("7", "8.5e0000022", "1"), ("7", "1e-5", "5"), ("7", "0.1e-999999", "9"),
             ("3", "123456.789e3", "4"), ("12345678", "1.2345678", "12345678"),
             ("1", "1.23456789012345678", "9"), ("1", "0.12345678901234567", "9"),
             ("e-1", "1234567.12345678e-12", "3"), ("1", "12345678.1234567812345678", "1"),
             ("", "1.234567812345678", ""), ("", "1.2345678123456781e7", ""), ("0.", "5e-324", "1"),
             ("9", "99999999.99999999", "9"), ("9", "1.5E3", "0"), ("9", "1.5e+0003", "0")]]),
        ("decode", lambda b: decode(json.loads(b)),
         [[bs(b)] for b in [[], [65, 195, 169, 226, 130, 172, 240, 159, 152, 128, 255],
                            [0xC0, 0x80], [0xED, 0xA0, 0x80], [0xF4, 0x90, 0x80, 0x80],
                            [0xE2, 0x82], [0xF0, 0x9F, 0x98], [0xEF, 0xBF, 0xBF], [0x7F, 0x80]]]),
        ("lossy", lambda b: StrV(bytes(json.loads(b)).decode("utf-8", "replace")),
         [[bs(b)] for b in [[65, 255, 66, 224, 128, 226, 130], [], [0xF0, 0x9F, 0x98, 0x41],
                            [0xED, 0xA0, 0x80], [0xC2], [0xF4, 0x90], [0xE0, 0xA0, 0x80],
                            list(("aé😁" * 30).encode()), [97] * 65 + [0xFF]]]),
        ("encode", encode, [[0], [127], [128], [0x7FF], [0x800], [0xD7FF], [0xD800], [0xDFFF],
                            [0xE000], [0xFFFF], [0x10000], [0x10FFFF], [0x110000], [M64 >> 32]]),
        ("search", lambda s, n: search(json.loads(s), json.loads(n)),
         [[js("abcabc"), js("bc")], [js("abcabc"), js("")], [js(""), js("")], [js("héllo"), js("l")],
          [js("abc"), js("abcd")], [js("aaa"), js("aa")], [js("x"), js("y")],
          # 64 starting offsets at a time (bytesFind): a match in the second block after
          # offsets whose first and last byte match and the rest does not, no match, a match
          # in the last bytes, one-byte and long needles, a match across two blocks
          [js("n123e " * 20 + "needle" + "xy" * 40), js("needle")],
          [js("n123e " * 40), js("needle")],
          [js("ab" * 100 + "needle"), js("needle")],
          [js("é" * 70 + "z" + "é" * 3), js("z")],
          [js("a" * 7 + "z" + "a" * 64), js("z")],
          [js("a" * 8 + "z" + "a" * 64), js("z")],
          # An immediate match, or a false first candidate before a match at the next byte.
          *[[js(n + "____"), js(n)] for n in ("abcde", "abcdef", "abcdefg", "abcdefgh")],
          *[[js("a" + n + "____"), js(n)] for n in ("abcde", "abcdef", "abcdefg", "abcdefgh")],
          [js("ab" * 50 + "q" * 70 + "r" + "ab" * 40), js("q" * 70 + "r")],
          [js("a" * 61 + "needle" + "a" * 70 + "needle"), js("needle")],
          # After 64 nearby starts, the wide skip checks exactly 256 more starts.
          [js("a" * 63 + "needle" + "a" * 400), js("needle")],
          [js("a" * 319 + "needle" + "a" * 128), js("needle")],
          [js("a" * 320 + "needle" + "a" * 128), js("needle")],
          [js("a" * 512 + "needle"), js("needle")],
          [js("l" + "a" * 600 + "needle"), js("needle")],
          [js("x" * 512 + "résumé"), js("résumé")],
          # Reverse vector and word boundaries, including a failed later candidate.
          *[[js("needle" + "a" * n), js("needle")] for n in (6, 7, 8, 62, 63, 64, 65, 127, 128)],
          [js("a" * 60 + "needle" + "n1234e" * 32), js("needle")],
          [js("a" * 511 + "needl"), js("needle")]]),
        ("slice", lambda s, a, b: slice_(json.loads(s), a, b),
         [[js("héllo"), 1, 3], [js("héllo"), 1, 2], [js("héllo"), 0, 6], [js("héllo"), 3, 7],
          [js("abc"), 2, 1], [js(""), 0, 0]]),
        ("trims", lambda s: StrV(f"[{trim_end(trim_start(json.loads(s)))}][{trim_start(json.loads(s))}]"
                                 f"[{trim_end(json.loads(s))}]"),
         [[js(t)] for t in [" \t\u3000x y\u00a0\n", "", "   ", "x", "\u200bx\u200b", "\u2003é\u3000"]]),
        ("replace", lambda s, a, b: StrV(json.loads(s).replace(json.loads(a), json.loads(b))
                                         if json.loads(a) else json.loads(s)),
         [[js("a-b-c"), js("-"), js("--")], [js("aaaa"), js("aa"), js("b")], [js("abc"), js(""), js("x")],
          [js("héllo"), js("é"), js("e")], [js(""), js("a"), js("b")]]),
        ("split", lambda s, p: split(json.loads(s), json.loads(p)),
         [[js("a,b,,c,"), js(",")], [js("héllo"), js("")], [js(""), js(",")], [js("a--b--"), js("--")],
          [js("abc"), js("abc")], [js(""), js("")]]),
        ("lines", lambda s: lines(json.loads(s)),
         [[js(t)] for t in ["a\r\nb\n\nc\n", "", "\n", "x", "x\r", "\r\n\r\n"]]),
        ("pad", lambda s, w, c: pad(json.loads(s), w, c),
         [[js("é"), 4, 46], [js("abc"), 2, 48], [js(""), 3, 0x1F600], [js("x"), 3, 0xD800]]),
        ("cases", lambda s, n: StrV(f"{upper_ascii(json.loads(s))} {lower_ascii(json.loads(s))} "
                                    f"{json.loads(s) * n} {len(json.loads(s))}"),
         [[js("Héllo"), 2], [js(""), 3], [js("ÀZaz09"), 0],
          *[[js(("AazZ[{" + "é") * n), 1] for n in (8, 9, 16, 17)]]),
        ("fixedBuilder", lambda x, d: StrV("[" + fixed(64, fm.bits(64, x), d) + "]"),
         [[f64(0x3FC0000000000000), 2], [f64(0x8000000000000000), 2],
          [f64(0x7FEFFFFFFFFFFFFF), 0]]),
        ("seededPieces", lambda seed: True, [[x] for x in (0, 1, 0x5555555555555555, M64)]),
        ("findByte", lambda b, c, start: find_byte_arg(eval_hex_bytes(b), c, start),
         [[bs([120] * pos + [10] + [120] * 68), 10, off]
          for pos in (7, 8, 63, 64, 65, 127) for off in (0, pos, pos + 1, M64)]),
        ("encodeHex", lambda b: StrV(eval_hex_bytes(b).hex()),
         [[bs(list(range(n)))] for n in (0, 1, 4, 15, 16, 17, 31, 32, 33, 72)]),
        ("decodeHex", lambda b: StrV(decode_hex_arg(eval_hex_bytes(b))),
         [[bs(list(b))] for b in (b"", b"AaBb00FF", b"1", b"Z", b"12 34",
           b"abcdef01" * 4, b"AaFf" * 12, b"aB" * 16 + b"pq", b"AB" * 33 + b"A", b"12" * 8 + b"0\xff" + b"12" * 8)]),
        ("builder", lambda n, x, f, c: builder(n, x, fm.bits(64, f), c),
         [[42, -7, f64(0x3FB999999999999A), 233], [0, -(1 << 63), f64(0x7FF0000000000000), 0x110000],
          [M64, 0, f64(1), 0x1F600]]),
        # every law holds of the model, so every input gives all nine bits
        ("laws", lambda x, b, bits, s, t, c: 511,
         [[12345, 7, 0x3FB999999999999A, js("a b "), js(" "), 128512],
          [M64, 255, 1, js(""), js(""), 0xD800],
          [0, 0, 0x7FEFFFFFFFFFFFFF, js("xx"), js("x"), 0],
          [1 << 63, 34, 0x8000000000000001, js(" é\u3000"), js("é"), 0x10FFFF],
          [7, 1, 0x7FF0000000000000, js("aaa"), js("aa"), 0x110000]]),
    ]


def b64_dec(t):
    """Strict Base64 (lib/std/base64.clvr): valid exactly when `t` is the encoding of what it
    decodes to."""
    import base64
    try:
        d = base64.b64decode(t, validate=True)
    except Exception:
        return StrV("null")
    return StrV("hex " + d.hex()) if base64.b64encode(d) == t else StrV("null")


def register_base64(m):
    import base64
    rfc = [b"", b"f", b"fo", b"foo", b"foob", b"fooba", b"foobar"]
    more = [bytes(range(256)), bytes([255, 254, 253]), bytes([0]), bytes([0, 0]), bytes([251, 255])]
    texts = [b"", b"Zg==", b"Zm8=", b"Zm9v", b"Zm9vYmFy", b"Zg=", b"Zh==", b"Zm9=", b"Zm9v=", b"Zm=v",
             b"====", b"Z===", b"Zm 9v", b"Zm9v\n", b"-_==", b"+/+/", b"AAAA", b"//8=", b"Zg==Zg==",
             b"Zm\x809v", b"=Zm9", b"Zm9vYg", b"Zm9vYg=="]
    # an invalid byte at every offset of a group before the last, in the 8-character loop
    # (3 and 4 groups) and the 4-character one (2 groups): its marker once lost its error
    # bit to the shifts by 12 and 18, and the byte decoded as 0
    for n in (8, 12, 16):
        for k in range(n - 4):
            for c in (b"!", b"\x80", b"\xff", b"="):
                texts.append(b"A" * k + c + b"A" * (n - 1 - k))
    # long inputs: the decoder takes 64 characters to 48 bytes at a time in vectors while
    # the 16 groups are before the last one (texts of 68 characters and more), the encoder
    # 48 bytes to 64 characters
    def rnd(n, seed):
        x, out = seed, []
        for _ in range(n):
            x = (x * 6364136223846793005 + 1442695040888963407) & M64
            out.append(x >> 56)
        return bytes(out)

    # 64, 128 and 200 characters; one and two blocks and the last group, with 0, 1 and 2 `=`
    long_b = [rnd(n, n) for n in (48, 96, 150, 51, 50, 49, 99, 98, 97, 148, 149, 300)]
    long_b += [bytes(150), bytes([255] * 150), bytes(range(256)) * 3]
    long_t = [base64.b64encode(b) for b in long_b]
    assert [len(t) for t in long_t[:3]] == [64, 128, 200]
    one, two = long_t[3], long_t[6]
    assert len(one) == 68 and len(two) == 132 and b"=" not in one + two

    def put(t, k, c):
        return t[:k] + bytes([c]) + t[k + 1:]

    # every byte value inside the first block (the byte c at offset c mod 64: every offset
    # four times; the 64 of the alphabet decode, the other 192 do not)
    long_dec = [put(one, c % 64, c) for c in range(256)]
    # `=` at each of the 64 offsets of a full block
    long_dec += [put(one, k, 61) for k in range(64)]
    # an invalid character at each offset of the second block
    bad = [33, 0x80, 0xff, 61, 64, 91, 96, 123, 0x7f, 45, 95, 0]
    long_dec += [put(two, 64 + k, bad[k % len(bad)]) for k in range(64)]
    # in the groups after the blocks, a wrong length, padding inside, unused bits set
    long_dec += [put(one, 64, 33), put(one, 67, 0x80), put(two, 131, 61), put(two, 130, 61),
                 put(two, 129, 61), one[:-1], one + b"A", two[:-2] + b"==", long_t[4],
                 long_t[5], put(long_t[5], 65, ord("R")), put(long_t[4], 66, ord("B")),
                 long_t[4][:-1] + b"A", one + one, two + long_t[5], long_t[5] + two]
    m.CASE["std_base64"] = [
        ("enc", lambda b: StrV(base64.b64encode(bytes(json.loads(b))).decode()),
         [[bs(b)] for b in rfc + more + long_b]),
        ("dec", lambda t: b64_dec(bytes(json.loads(t))), [[bs(t)] for t in texts + long_t + long_dec]),
        # every law holds of the model
        ("laws", lambda b, t: 7, [[bs(b), bs(t)] for b, t in zip(rfc + more, texts)] +
         [[bs(b), bs(t)] for b, t in zip(long_b, long_t)] +
         [[bs(b), bs(t)] for b, t in zip(long_b[::-1], long_dec[::29])]),
    ]


# ---- math (SPEC-v3 §17.3) ----------------------------------------------------------------
# Correctly rounded results of the true functions, with the special values of C99 Annex F;
# the runners compare within each function's documented bound (`ULP` below).

import math as _m  # noqa: E402
import mathref as mr  # noqa: E402


class FV:
    """A float result, rendered as `clever run` renders it."""

    def __init__(self, w, b):
        self.w, self.b = w, b

    def __str__(self):
        return fm.render(self.w, self.b)


def _dec(w, x):
    return fm.decode(w, x)


def _nan(w):
    return fm.qnan(w)


def _isint(q):
    return q.denominator == 1


def _odd(q):
    return _isint(q) and q.numerator % 2 == 1


def m_unary(w, x, fn, name):
    d = _dec(w, x)
    if d[0] == "nan":
        return _nan(w)
    neg = d[1]
    if name in ("exp",):
        if d[0] == "inf":
            return 0 if neg else fm.inf(w)
        return fm.round_frac(w, mr.ref_exp(fm.value(w, x)))
    if name in ("ln", "log2", "log10"):
        if d[0] == "inf":
            return _nan(w) if neg else fm.inf(w)
        if d[2] == 0:
            return fm.inf(w, True)
        if neg:
            return _nan(w)
        v = mr.ref_log(fm.value(w, x))
        if name == "log2":
            v = v / mr.ref_log(Fraction(2))
        if name == "log10":
            v = v / mr.ref_log(Fraction(10))
        return fm.round_frac(w, v)
    if name in ("sin", "cos", "tan"):
        if d[0] == "inf":
            return _nan(w)
        q = fm.value(w, x)
        if q == 0:
            return fm.round_frac(w, Fraction(1)) if name == "cos" else x
        return fm.round_frac(w, {"sin": mr.ref_sin, "cos": mr.ref_cos, "tan": mr.ref_tan}[name](q))
    if name == "tanh":
        if d[0] == "inf":
            return fm.round_frac(w, Fraction(-1 if neg else 1))
        q = fm.value(w, x)
        if q == 0:
            return x
        # beyond 20 the result rounds to +-1 in every format of the case (F32)
        if abs(q) > 20:
            return fm.round_frac(w, Fraction(-1 if neg else 1))
        return fm.round_frac(w, mr.ref_tanh(q))
    if name == "atan":
        if d[0] == "inf":
            return fm.round_frac(w, -mr.pi_dec(100) / 2 if neg else mr.pi_dec(100) / 2)
        q = fm.value(w, x)
        if q == 0:
            return x
        return fm.round_frac(w, mr.datan(q))
    raise ValueError(name)


def m_round(w, x, how):
    d = _dec(w, x)
    if d[0] != "fin":
        return _nan(w) if d[0] == "nan" else x
    q = fm.value(w, x)
    fl = q.numerator // q.denominator
    if how == "floor":
        r = fl
    elif how == "ceil":
        r = -((-q.numerator) // q.denominator)
    elif how == "trunc":
        r = fl if q >= 0 else -((-q.numerator) // q.denominator)
    elif how == "round":
        a = abs(q)
        r = (a.numerator * 2 + a.denominator) // (2 * a.denominator)
        r = -r if q < 0 else r
    else:  # roundEven
        a = abs(q)
        n = a.numerator // a.denominator
        rem = a - n
        if rem > Fraction(1, 2) or (rem == Fraction(1, 2) and n % 2 == 1):
            n += 1
        r = -n if q < 0 else n
    if r == 0:
        return fm.sign_bit(w) if d[1] else 0
    return fm.round_frac(w, Fraction(r))


def m_pow(w, x, y):
    dx, dy = _dec(w, x), _dec(w, y)
    if dy[0] == "fin" and dy[2] == 0:
        return fm.round_frac(w, Fraction(1))
    if dx[0] == "fin" and not dx[1] and dx[2] == 1:
        return fm.round_frac(w, Fraction(1))
    if dx[0] == "nan" or dy[0] == "nan":
        return _nan(w)
    if dy[0] == "inf":
        ax = None if dx[0] == "inf" else dx[2]
        if ax == 1:
            return fm.round_frac(w, Fraction(1))
        big = dx[0] == "inf" or ax > 1
        pos = not dy[1]
        return fm.inf(w) if big == pos else 0
    qy = fm.value(w, y)
    odd = _odd(qy)
    if dx[0] == "inf":
        if qy < 0:
            return fm.sign_bit(w) if dx[1] and odd else 0
        return fm.inf(w, dx[1] and odd)
    if dx[2] == 0:
        if qy < 0:
            return fm.inf(w, dx[1] and odd)
        return fm.sign_bit(w) if dx[1] and odd else 0
    if dx[1] and not _isint(qy):
        return _nan(w)
    v = mr.ref_pow(dx[2], qy)
    return fm.round_frac(w, -v if dx[1] and odd else v)


def m_atan2(w, y, x):
    dy, dx = _dec(w, y), _dec(w, x)
    if dy[0] == "nan" or dx[0] == "nan":
        return _nan(w)
    pi = mr.pi_dec(100)
    r = lambda q: fm.round_frac(w, q)  # noqa: E731
    ny, nx = dy[1], dx[1]
    yzero = dy[0] == "fin" and dy[2] == 0
    xzero = dx[0] == "fin" and dx[2] == 0
    if yzero:
        if not nx:
            return y
        return r(-pi if ny else pi)
    if xzero:
        return r(-pi / 2 if ny else pi / 2)
    if dx[0] == "inf":
        if dy[0] == "inf":
            q = pi / 4 if not nx else 3 * pi / 4
            return r(-q if ny else q)
        if not nx:
            return fm.sign_bit(w) if ny else 0
        return r(-pi if ny else pi)
    if dy[0] == "inf":
        return r(-pi / 2 if ny else pi / 2)
    return r(mr.ref_atan2(fm.value(w, y), fm.value(w, x)))


def m_scale(x, n):
    d = _dec(64, x)
    if d[0] != "fin" or d[2] == 0:
        return x
    q = fm.value(64, x) * Fraction(2) ** n
    return fm.round_frac(64, q)


def _f64s(xs):
    return [[f64(fm.bits(64, str(x)) if not isinstance(x, int) else x)] for x in xs]


def _bits64(t):
    return fm.bits(64, t)


def _bits32(t):
    return fm.bits(32, t)


E64 = ["0", "-0", "1", "-1", "0.5", "1e-300", "-1e-300", "709.78", "709.8", "-745.1", "-745.2", "-746",
       "0.34657359027997264", "1.0397207708399179", "100", "-20.5", "inf", "-inf", "nan"]
L64 = ["1", "2", "0.5", "1e-310", "4.9e-324", "1.7976931348623157e308", "0", "-0", "-1", "inf", "nan",
       "1.0000000001", "0.9999999999", "10", "1000", "2.718281828459045"]
T64 = ["0", "-0", "1", "-1", "0.7853981633974483", "0.7853981633974484", "1.5707963267948966", "3",
       "100", "-1000.5", "1e6", "1e15", "1e22", "1e300", "1.7976931348623157e308", "5e-324", "1e-10",
       "inf", "-inf", "nan", "6.123233995736766e-17", "0.6744", "2.356194490192345"]
A64 = ["0", "-0", "0.3", "0.4375", "0.6875", "1", "1.1875", "2.4375", "-3", "1e20", "1e300", "-1e-20", "inf",
       "-inf", "nan"]
P64 = [("0", "0"), ("nan", "0"), ("1", "nan"), ("-1", "inf"), ("-1", "-inf"), ("2", "1024"), ("2", "1023"),
       ("2", "-1074"), ("2", "-1075"), ("2", "-1076"), ("-8", "0.3333333333333333"), ("-2", "3"), ("-2", "4"),
       ("0", "-1"), ("-0", "-1"), ("-0", "-2"), ("-0", "3"), ("inf", "-1"), ("-inf", "3"), ("-inf", "-3"),
       ("-inf", "2"), ("0.5", "inf"), ("1.5", "inf"), ("0.5", "-inf"), ("2", "0.5"), ("10", "-320"),
       ("1.0000001", "1e10"), ("0.9999999", "1e10"), ("1.5", "-3.7"), ("7", "1e-5"), ("1e-300", "0.5"),
       ("3", "2"), ("-3", "1e300"), ("1.1", "1e18"), ("0.1", "300")]
AT2 = [("0", "1"), ("-0", "1"), ("0", "-1"), ("-0", "-1"), ("0", "0"), ("-0", "-0"), ("0", "-0"), ("1", "0"),
       ("-1", "-0"), ("inf", "inf"), ("-inf", "inf"), ("inf", "-inf"), ("-inf", "-inf"), ("1", "inf"),
       ("-1", "inf"), ("1", "-inf"), ("-1", "-inf"), ("inf", "1"), ("-inf", "-5"), ("1", "1"),
       ("1", "-1"), ("-1", "-1"), ("1e300", "1e-300"), ("1e-300", "-1e300"), ("3", "4"), ("nan", "1"),
       ("2", "nan")]
R64 = ["0", "-0", "0.5", "-0.5", "1.5", "2.5", "-2.5", "0.49999999999999994", "-0.4", "4503599627370495.5",
       "4503599627370497", "1e300", "-1e-300", "inf", "-inf", "nan", "-1.5", "3.7", "-3.7"]


def _r64(fn):
    return lambda x: FV(64, fn(_bits64(x)))


def _r32(fn):
    return lambda x: FV(32, fn(_bits32(x)))


def _a64(xs):
    return [[f64(_bits64(x))] for x in xs]


def _a32(xs):
    return [[f32(_bits32(x))] for x in xs]


def register_math(m):
    U = lambda name: lambda x: FV(64, m_unary(64, fm.bits(64, x), None, name))  # noqa: E731
    U32 = lambda name: lambda x: FV(32, m_unary(32, fm.bits(32, x), None, name))  # noqa: E731
    R = lambda how, w: lambda x: FV(w, m_round(w, fm.bits(w, x), how))  # noqa: E731
    m.CASE["std_math"] = [
        ("exp64", U("exp"), _a64(E64)),
        ("ln64", U("ln"), _a64(L64)),
        ("log2_64", U("log2"), _a64(L64 + ["1024", "0.125"])),
        ("log10_64", U("log10"), _a64(L64 + ["1e22", "1e-5"])),
        ("pow64", lambda x, y: FV(64, m_pow(64, fm.bits(64, x), fm.bits(64, y))),
         [[f64(_bits64(a)), f64(_bits64(b))] for a, b in P64]),
        ("sin64", U("sin"), _a64(T64)),
        ("cos64", U("cos"), _a64(T64)),
        ("tan64", U("tan"), _a64(T64)),
        ("tanSign64", lambda x: m_unary(64, fm.bits(64, x), None, "tan") >> 63,
         _a64(["0", "-0", "1e-300", "-1e-300", "-7e-9", "-1", "2"])),
        ("atan64", U("atan"), _a64(A64)),
        ("atan2_64", lambda y, x: FV(64, m_atan2(64, fm.bits(64, y), fm.bits(64, x))),
         [[f64(_bits64(a)), f64(_bits64(b))] for a, b in AT2]),
        ("floor64", R("floor", 64), _a64(R64)),
        ("ceil64", R("ceil", 64), _a64(R64)),
        ("round64", R("round", 64), _a64(R64)),
        ("roundEven64", R("roundEven", 64), _a64(R64)),
        ("trunc64", R("trunc", 64), _a64(R64)),
        ("scale64", lambda x, n: FV(64, m_scale(fm.bits(64, x), n)),
         [[f64(_bits64(a)), n] for a, n in [("1", 1023), ("1", 1024), ("1", -1074), ("1", -1075),
                                             ("1.5", -1074), ("3", -1075), ("4.9e-324", 2000),
                                             ("1e300", -2000), ("-0", 5), ("inf", -3), ("nan", 1),
                                             ("1.7976931348623157e308", -1), ("1e-310", 60)]]),
        ("exp32", U32("exp"), _a32(["0", "1", "-1", "88.7", "88.73", "-103.9", "-104", "0.1", "inf", "nan"])),
        ("ln32", U32("ln"), _a32(["1", "2", "0.1", "1e-45", "3.4028235e38", "0", "-1", "inf"])),
        ("tanh32", U32("tanh"), _a32(["0", "-0", "1e-5", "0.3", "-0.5", "0.9", "1", "-2.5", "8.4",
                                      "19", "25", "-inf", "nan"])),
        ("pow32", lambda x, y: FV(32, m_pow(32, fm.bits(32, x), fm.bits(32, y))),
         [[f32(_bits32(a)), f32(_bits32(b))] for a, b in [("2", "0.5"), ("2", "128"), ("2", "-149"),
                                                          ("-2", "3"), ("-8", "0.5"), ("10", "-38"),
                                                          ("1.5", "-3.7"), ("0", "-1"), ("1", "nan")]]),
        ("sin32", U32("sin"), _a32(["0", "1", "-1", "100", "1e10", "3.4028235e38", "inf", "1e-40"])),
        ("cos32", U32("cos"), _a32(["0", "1", "-1", "100", "1e10", "3.4028235e38", "nan"])),
        ("tan32", U32("tan"), _a32(["0", "1", "1.5707964", "100", "1e10"])),
        ("atan2_32", lambda y, x: FV(32, m_atan2(32, fm.bits(32, y), fm.bits(32, x))),
         [[f32(_bits32(a)), f32(_bits32(b))] for a, b in [("1", "1"), ("1", "-1"), ("-0", "-1"), ("3", "4"),
                                                          ("inf", "-inf"), ("1e-30", "1e30")]]),
        ("floor32", R("floor", 32), _a32(["-0.5", "2.5", "-0", "16777215.5", "inf"])),
        ("round32", R("round", 32), _a32(["-0.5", "2.5", "-2.5", "0.49999997", "nan"])),
        # every law holds of the model (and of the true functions): all four bits
        ("laws", lambda x, y: 15, [[f64(_bits64(a)), f64(_bits64(b))] for a, b in
                                   [("1.5", "-2"), ("-2.5", "0"), ("1e22", "-0"), ("inf", "nan"),
                                    ("-0.4999999999999999", "3"), ("4503599627370497", "-1e300")]]),
    ]
    for fn, n in (("exp64", 1), ("ln64", 1), ("log2_64", 2), ("log10_64", 2), ("pow64", 1), ("sin64", 1),
                  ("cos64", 1), ("tan64", 1), ("atan64", 1), ("atan2_64", 2), ("exp32", 1), ("ln32", 1), ("tanh32", 2),
                  ("pow32", 1), ("sin32", 1), ("cos32", 1), ("tan32", 1), ("atan2_32", 1)):
        m.ULP[("std_math", fn)] = n


# ---- collections (SPEC-v3 §17.4) ---------------------------------------------------------

def _lcg(x):
    return (x * 6364136223846793005 + 1442695040888963407) & M64


def c_gen(n, m, pat, seed):
    out, x = [], seed
    for i in range(n):
        x = _lcg(x)
        r = (x >> 33) % m
        if pat == 0:
            v = r
        elif pat == 1:
            v = i
        elif pat == 2:
            v = n - i
        elif pat == 3:
            v = 42
        elif pat == 4:
            v = i % m
        else:
            v = (x >> 33) % (n + 1) if i % 7 == 0 else i
        out.append(v)
    return out


def c_digest(b):
    h = len(b)
    for v in b:
        h = (h * 1000003 + v) & M64
    return h


def c_stability(n, m, seed):
    g = c_gen(n, m, 0, seed)
    b = sorted(((g[i] << 32) | i for i in range(n)), key=lambda v: v >> 32)
    return c_digest(b)


def c_sort_key(n, m, pat, seed, sh):
    g = c_gen(n, m, pat, seed)
    b = sorted(((g[i] << 32) | i for i in range(n)), key=lambda v: ((v >> 32) << sh) & M64)
    return c_digest(b)


def c_floats(n, seed):
    x, vals = seed, []
    for _ in range(n):
        x = _lcg(x)
        vals.append(fm.round_frac(64, (Fraction(x >> 11) - 4503599627370496) / 65536,
                                  neg_zero=False))
    # sort by value (the bits of a negative float order the other way)
    vals.sort(key=lambda b: fm.value(64, b))
    h = 0
    for b in vals:
        h = (h * 1000003 + b) & M64
    return h


def c_search(n, m, x):
    import bisect
    b = sorted(c_gen(n, m, 0, 5))
    lo = bisect.bisect_left(b, x)
    hi = bisect.bisect_right(b, x)
    f = lo if lo < len(b) and b[lo] == x else 999999
    return lo * 1000000000000 + hi * 1000000 + f


def c_dedup(n, m, pat):
    b = c_gen(n, m, pat, 9)
    out = []
    for v in b:
        if not out or out[-1] != v:
            out.append(v)
    return c_digest(out)


def c_deque(n, seed):
    from collections import deque
    d, x, h = deque(), seed, 0
    for i in range(n):
        x = _lcg(x)
        op = (x >> 40) % 4
        if op == 0:
            d.append(i)
        elif op == 1:
            d.appendleft(i)
        elif op == 2:
            h = (h * 31 + (d.popleft() if d else 77777)) & M64
        else:
            h = (h * 31 + (d.pop() if d else 88888)) & M64
    for v in d:
        h = (h * 37 + v) & M64
    return (h * 1000 + len(d)) & M64


def c_heap(n, m, k):
    import heapq
    g = c_gen(n, m, 0, 11)
    hp, h = [], 0
    for i in range(n):
        heapq.heappush(hp, g[i])
        if i % k == k - 1:
            h = (h * 31 + heapq.heappop(hp)) & M64
    h = (h * 7 + (hp[0] if hp else 5)) & M64
    while hp:
        h = (h * 31 + heapq.heappop(hp)) & M64
    return h


# ---- isPlain and the sorts' plain paths (SPEC-v3 §3.2, §17.4): tests/cases/plain_sort ------

def p_pts(n, mm, pat, seed):
    out, x = [], seed
    for i in range(n):
        x = _lcg(x)
        if pat == 0:
            k = (x >> 33) % mm
        elif pat == 1:
            k = i
        elif pat == 2:
            k = n - i
        elif pat == 3:
            k = 42
        else:
            k = i % mm
        out.append((k, i & 0xFFFFFFFF))
    return out


def p_digest(b):
    h = len(b)
    for k, i in b:
        h = (((h * 1000003 + k) & M64) * 1000003 + i) & M64
    return h


def p_move_plain(n):
    # a copy: a gets s's records, s keeps them
    h = 0
    for i in range(n):
        ak, ai, sk, si = 100 + i, 2, 100 + i, 2
        h = (h * 31 + ak * 3 + ai + sk * 7 + si * 11) & M64
    return h


def p_move_heap(n):
    # a swap: a gets s's records, s gets a's
    h = 0
    for i in range(n):
        ak, al, sk, sl = 100 + i, len("longer%d" % i), i, len("a%d" % i)
        h = (h * 31 + ak * 3 + al + sk * 7 + sl * 11) & M64
    return h


def p_words(n, mm, seed):
    a, x = [], seed
    for _ in range(n):
        x = _lcg(x)
        a.append((x >> 33) % mm)
    h = n
    for v in sorted(a):
        h = (h * 1000003 + v) & M64
    return h


def p_wide(n, mm, seed):
    b, x = [], seed
    for i in range(n):
        x = _lcg(x)
        b.append(((x >> 33) % mm, i, x, i % 251))
    b.sort(key=lambda r: r[0])
    h = n
    for a, bb, c, d in b:
        h = (((((h * 1000003 + a) & M64) * 1000003 + bb) & M64) * 31 + c + d) & M64
    return h


def p_bad(n, which, seed):
    return c_bag([(k << 32) | i for k, i in p_pts(n, 50, 0, seed)])


def p_wide_key(pat, i, x):
    if pat == 0:
        return x
    if pat == 1:
        return (x | (1 << 63)) if i % 97 == 96 else (x >> 44)
    if pat == 2:
        return ((x >> 60) << 56) | ((x >> 20) & 0xFFFFFF)
    return 5 if (x >> 40) % 3 == 0 else (1 << 62)


def p_wide_pts(n, pat, seed):
    out, x = [], seed
    for i in range(n):
        x = _lcg(x)
        out.append((p_wide_key(pat, i, x), i & 0xFFFFFFFF))
    return out


def p_tagged_key(n, pat, seed):
    h = n
    for k, i in sorted(p_wide_pts(n, pat, seed), key=lambda r: r[0]):
        h = (((((h * 1000003 + k) & M64) * 1000003 + i) & M64) * 31 + len("t%d" % i)) & M64
    return h


def p_words_key(n, pat, seed):
    b = [((k << 16) & M64) | (i & 65535) for k, i in p_wide_pts(n, pat, seed)]
    h = n
    for v in sorted(b, key=lambda v: v >> 16):
        h = (h * 1000003 + v) & M64
    return h


def p_words_narrow(n, seed):
    import struct
    a, b, c, x = [], [], [], seed
    for _ in range(n):
        x = _lcg(x)
        a.append((x >> 40) & 0xFF)
        v = (x >> 24) & 0xFFFFFFFF
        b.append(v - (1 << 32) if v >= (1 << 31) else v)
        c.append(float(x >> 40) - 8388608.0)
    a.sort()
    b.sort()
    c.sort()
    h = n
    for i in range(n):
        h = (((h * 1000003 + a[i]) & M64) * 1000003 + b[i] + 2147483648) & M64
        h = (h * 1000003 + struct.unpack("<Q", struct.pack("<d", c[i]))[0]) & M64
    return h


def p_wide_unstable(n, mm, seed):
    b, x = [], seed
    for i in range(n):
        x = _lcg(x)
        b.append(((x >> 33) % mm, i, x, i % 251))
    b.sort(key=lambda r: (r[0], r[1]))
    h = n
    for a, bb, c, d in b:
        h = (((((h * 1000003 + a) & M64) * 1000003 + bb) & M64) * 31 + c + d) & M64
    return h


def register_plain(m):
    lens = [0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 20, 21, 31, 32, 33, 34, 47, 63, 64, 65, 66, 100,
            129, 257, 700]
    shapes = [[n, 5 + n // 3, 0, 3 + n] for n in lens] + \
             [[n, 7, p, 11 + n] for n in (8, 16, 32, 33, 64, 300, 2500) for p in (1, 2, 3, 4)] + \
             [[3000, 1000000, 0, 5], [3000, 3, 0, 6], [5000, 40, 0, 7]]
    m.CASE["plain_sort"] = [
        ("kinds", lambda: 1023, [[]]),
        ("direct", lambda: 11, [[]]),
        ("movePlain", p_move_plain, [[0], [1], [5], [40]]),
        ("moveHeap", p_move_heap, [[0], [1], [5], [40]]),
        ("ptStable", lambda n, mm, p, s: p_digest(sorted(p_pts(n, mm, p, s), key=lambda r: r[0])), shapes),
        ("ptUnstable", lambda n, mm, p, s: p_digest(sorted(p_pts(n, mm, p, s))), shapes),
        ("ptKey", lambda n, mm, p, s, sh: p_digest(sorted(p_pts(n, mm, p, s), key=lambda r: (r[0] << sh) & M64)),
         [[n, mm, p, s, sh] for (n, mm, p, s) in ([0, 1, 0, 1], [1, 1, 0, 1], [64, 1000, 0, 2], [65, 1000, 0, 2],
                                                   [66, 3, 0, 3], [300, 7, 2, 4], [1000, 1000000, 0, 5],
                                                   [2000, 4, 0, 7], [1500, 33, 4, 8], [700, 1, 3, 10])
          for sh in (0, 8, 40, 56)]),
        ("ptKeyWide", lambda n, p, s: p_digest(sorted(p_wide_pts(n, p, s), key=lambda r: r[0])),
         [[n, p, 31 + n + p] for n in (65, 200, 1000, 5000) for p in range(4)] +
         [[17000, 0, 17031], [17000, 1, 17032]]),
        ("taggedKey", p_tagged_key, [[n, p, 41 + n + p] for n in (0, 1, 64, 65, 300, 2500) for p in range(4)] +
         [[16500, 2, 16543]]),
        ("wordsKey", p_words_key, [[n, p, 51 + n + p] for n in (65, 700, 3000) for p in range(4)] +
         [[16400, 0, 16451]]),
        ("words", lambda: 255, [[]]),
        ("wordsDirect", lambda: 11, [[]]),
        ("wordsNarrow", p_words_narrow, [[n, 61 + n] for n in (0, 1, 2, 5, 8, 9, 12, 13, 17, 18, 25, 26, 31, 32, 33,
                                                                 40, 100, 700, 3000)]),
        ("wideUnstable", p_wide_unstable, [[n, mm, 71 + n] for n in (0, 5, 33, 255, 256, 257, 600, 3000)
                                           for mm in (9, 1000000007)]),
        ("wordsBoth", p_words, [[n, mm, 17 + n] for n in lens + [1000, 4000] for mm in (3, 1000000007)]),
        ("wideStable", p_wide, [[n, 9, 23 + n] for n in (0, 1, 4, 8, 15, 16, 17, 32, 33, 64, 65, 200, 1500)]),
        ("ptBad", p_bad, [[n, w, s] for (n, s) in [(0, 1), (2, 2), (5, 9), (9, 8), (17, 7), (21, 3), (32, 6),
                                                    (33, 5), (300, 4), (3000, 5)] for w in range(6)]),
    ]


def register_collections(m):
    register_plain(m)
    pats = [(0, 1, 0, 1), (1, 1, 0, 1), (24, 1000, 0, 3), (25, 1000, 0, 3), (200, 10, 0, 4),
            (500, 1000000, 0, 5), (300, 3, 0, 6), (300, 7, 1, 7), (300, 7, 2, 8), (300, 7, 3, 9),
            (300, 7, 4, 10), (300, 50, 5, 11), (2000, 1000000, 0, 12), (2000, 4, 0, 13),
            (1500, 33, 4, 14), (1500, 1000, 2, 15)]
    m.CASE["std_collections"] = [
        ("sortStable", lambda n, mm, p, s: c_digest(sorted(c_gen(n, mm, p, s))), [list(t) for t in pats]),
        ("sortUnstable", lambda n, mm, p, s: c_digest(sorted(c_gen(n, mm, p, s))), [list(t) for t in pats]),
        ("stability", c_stability, [[0, 1, 1], [100, 5, 2], [1000, 30, 3], [77, 1, 4]]),
        ("sortKey", c_sort_key, [[0, 1, 0, 1, 0], [1, 1, 0, 1, 0], [64, 1000, 0, 2, 0], [65, 1000, 0, 2, 0],
                                 [300, 7, 0, 3, 0], [300, 7, 2, 4, 24], [1000, 1000000, 0, 5, 0],
                                 [1000, 1000000, 0, 6, 32], [2000, 4, 0, 7, 40], [1500, 33, 4, 8, 8],
                                 [1500, 1000, 5, 9, 16], [700, 1, 3, 10, 0]]),
        ("descending", lambda n, mm, s: (c_digest(sorted(c_gen(n, mm, 0, s), reverse=True)) * 4) & M64,
         [[0, 1, 1], [50, 10, 2], [600, 1000, 3]]),
        ("floats", c_floats, [[0, 1], [10, 2], [500, 3]]),
        ("search", c_search, [[0, 10, 3], [100, 10, 3], [100, 10, 0], [100, 10, 9], [100, 10, 10],
                              [1000, 1000, 500], [5, 1, 0]]),
        ("dedup", c_dedup, [[0, 1, 0], [1, 1, 0], [100, 3, 0], [100, 7, 4], [50, 1, 3], [60, 1, 1]]),
        ("reverse", lambda n: c_digest(list(reversed(c_gen(n, 1000, 0, 3)))), [[0], [1], [2], [7], [100]]),
        ("deque", c_deque, [[0, 1], [10, 2], [100, 3], [1000, 4], [5000, 5]]),
        ("heap", c_heap, [[0, 10, 1], [1, 10, 1], [100, 1000, 7], [1000, 50, 3], [2000, 1000000, 1000]]),
        ("laws", lambda n, mm, p, s: 15, [list(t) for t in pats[:12]]),
        ("vecOps", lambda n, k: c_vec_ops(n, k), [[0, 0], [1, 5], [10, 3], [100, 77], [500, 1234]]),
        ("bytesSort", c_bytes_sort, [[js("hello world")], [js("")], [js("zyx")]]),
        ("badOrders", lambda n, w, s: c_bag(c_gen(n, 50, 0, s)),
         [[n, w, s] for (n, s) in [(0, 1), (2, 2), (21, 3), (300, 4), (3000, 5)] for w in range(6)]),
        ("swapAt", lambda n, i, j: c_swap_at(m, n, i, j), [[10, 0, 9], [10, 3, 3], [100, 99, 0], [1, 0, 0], [10, 10, 0],
                               [10, 0, 10], [0, 0, 0]]),
        ("badStrings", c_bad_strings, [[0, 0], [1, 1], [30, 0], [30, 1], [700, 0], [700, 1]]),
    ]


def c_bag(b):
    s = x = q = 0
    for v in b:
        s = (s + v) & M64
        x ^= v
        q = (q + v * v) & M64
    return ((((len(b) * 1000003 + s) & M64) * 1000003 + x) * 1000003 + q) & M64


def c_swap_at(m, n, i, j):
    b = c_gen(n, 1000, 0, 3)
    c = list(b)
    if i >= n or j >= n:
        raise m.Trap(m.OOB)
    b[i], b[j] = b[j], b[i]
    return (c_digest(b) * 3 + c_digest(c)) & M64


def c_bad_strings(n, which):
    g = c_gen(n, 1000, 0, 7)
    strs = ["s%d" % v for v in g]
    h = c_bag([len(t) for t in strs])
    for t in sorted(strs):
        h = (h * 31 + len(t)) & M64
    return h


def c_vec_ops(n, k):
    b = c_gen(n, 100, 0, 21)
    h = 1 if not b else 2
    b.insert(k % (len(b) + 1), 1000)
    b.insert(len(b), 1001)
    i = k % len(b)
    h = (h * 31 + b.pop(i)) & M64
    h = (h * 31 + 6) & M64
    x = b[0]
    b[0] = b[-1]
    b.pop()
    h = (h * 31 + x) & M64
    if len(b) > 1:
        b[0], b[-1] = b[-1], b[0]
    b.extend(c_gen(k % 10, 100, 0, 22))
    b = [v for v in b if v % 3 != 0]
    h = (h * 31 + (1 if 50 in b else 0)) & M64
    h = (h * 31 + (b.index(1001) if 1001 in b else 8)) & M64
    h = (h * 31 + (b[0] if b else 9) + (b[-1] if b else 10) * 3) & M64
    return (h * 1000003 + c_digest(b)) & M64


def c_bytes_sort(s):
    b = sorted(set(json.loads(s).encode()))
    i = b.index(108) if 108 in b else 99
    return StrV(f"{bytes(b).hex()} {i}")


# ---- JSON (SPEC-v3 §17.5) ------------------------------------------------------------------

def _jq(s):
    out = ['"']
    for ch in s:
        c = ord(ch)
        if ch in '"\\':
            out.append("\\" + ch)
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\r":
            out.append("\\r")
        elif ch == "\t":
            out.append("\\t")
        elif ch == "\b":
            out.append("\\b")
        elif ch == "\f":
            out.append("\\f")
        elif c < 32:
            out.append("\\u%04x" % c)
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


class JNum:
    """A JSON number by its text (parsed as the Clever code does: correctly rounded)."""

    def __init__(self, t):
        self.t = t


def _jnum(x):
    if isinstance(x, JNum):
        bits = fm.bits(64, x.t)
    else:
        bits = fm.round_frac(64, Fraction(x))
    d = fm.decode(64, bits)
    if d[0] != "fin":
        return "null"
    return fmt(64, bits)


def _jdump(v):
    if v is None:
        return "null"
    if v is True:
        return "true"
    if v is False:
        return "false"
    if isinstance(v, (JNum, int, Fraction)):
        return _jnum(v)
    if isinstance(v, str):
        return _jq(v)
    if isinstance(v, JObj):
        return "{" + ",".join(_jq(k) + ":" + _jdump(x) for k, x in v.pairs) + "}"
    return "[" + ",".join(_jdump(x) for x in v) + "]"


class JObj:
    def __init__(self, pairs):
        self.pairs = pairs


def _jload(s):
    def bad(_):
        raise ValueError("constant")
    v = json.loads(s, object_pairs_hook=JObj, parse_constant=bad, parse_int=JNum, parse_float=JNum)

    def check(w):
        # lone surrogates from `\u` escapes are errors (Python accepts them)
        if isinstance(w, str) and any(0xD800 <= ord(c) <= 0xDFFF for c in w):
            raise ValueError("surrogate")
        if isinstance(w, JObj):
            for k, x in w.pairs:
                check(k)
                check(x)
        if isinstance(w, list):
            for x in w:
                check(x)
    check(v)
    return v


def j_compact(s):
    try:
        return StrV(_jdump(_jload(json.loads(s))))
    except ValueError:
        return StrV("error")


def j_query(s, key, i):
    try:
        v = _jload(json.loads(s))
    except ValueError:
        return StrV("error")
    key = json.loads(key)
    if not isinstance(v, JObj):
        return StrV("no key")
    hit = [x for k, x in v.pairs if k == key]
    if not hit:
        return StrV("no key")
    w = hit[0]
    if isinstance(w, JObj):
        items, size = [x for _, x in w.pairs], len(w.pairs)
    elif isinstance(w, list):
        items, size = w, len(w)
    else:
        items, size = [], 0
    if i >= len(items):
        return StrV("no element")
    e = items[i]
    num = _jnum(e) if isinstance(e, JNum) else "-"
    st = e if isinstance(e, str) else "-"
    return StrV(f"{size} {_jdump(e)} {num} {st}")


def j_build(n):
    nums = ",".join(fmt(64, fm.round_frac(64, Fraction(i, 4))) for i in range(n))
    return StrV('{"name":' + _jq('a"b\n\x01') + ',"list":[' + nums + '],"ok":' +
                ("true" if n % 2 == 0 else "false") + ',"none":null}')


def j_typed(name, age, n, d):
    name = json.loads(name)
    tags = ",".join(str((i * 300) & 0xFFFF) for i in range(n))
    home = '{"x":-3,"y":%d}' % (n & 0xFFFFFFFF if n < 2**31 else (n & 0xFFFFFFFF) - 2**32) if n % 2 == 0 else "null"
    text = ('{"name":' + _jq(name) + ',"age":%d,"admin":%s,"tags":[%s],"home":%s,"key":"0aff","pair":[%d,%d],"delta":%d}'
            % (age, "true" if n % 3 == 0 else "false", tags, home, n, M64, d))
    return StrV(text + " true")


def j_decode_point(s):
    """The canonical decoder of `{"x":I32,"y":I32}`."""
    b = json.loads(s).encode()
    o = 0

    def expect(raw):
        nonlocal o
        for c in raw:
            if o >= len(b):
                raise KeyError("Eof")
            if b[o] != c:
                raise KeyError("Invalid")
            o += 1

    def num():
        nonlocal o
        if o >= len(b):
            raise KeyError("Eof")
        neg = b[o] == 45
        if neg:
            o += 1
        mx = 2**31 if neg else 2**31 - 1
        if o >= len(b):
            raise KeyError("Eof")
        if not 48 <= b[o] <= 57:
            raise KeyError("Invalid")
        first, start, v = b[o], o, 0
        while o < len(b) and 48 <= b[o] <= 57:
            if o > start and first == 48:
                raise KeyError("NonCanonical")
            dgt = b[o] - 48
            if v > (mx - dgt) // 10:
                raise KeyError("Overflow")
            v = v * 10 + dgt
            o += 1
        if neg and v == 0:
            raise KeyError("NonCanonical")
        return -v if neg else v
    try:
        expect(b'{"x":')
        x = num()
        expect(b',"y":')
        y = num()
        expect(b"}")
    except KeyError as e:
        return StrV(f"err {e.args[0]}")
    return StrV(f"{x},{y} next {o}")


def _num_bits():
    """Doubles for the printer: every layout of Number::toString, integers around 2^53 and
    2^63, powers of two and ten and their neighbours, subnormals, the extremes, and doubles
    from a fixed generator (random bits and short decimals)."""
    import random
    import struct
    rnd = random.Random(17)
    xs = [1.0, -1.0, 0.1, 0.5, 1.5, 123.456, 1e21, 1e-7, 1e-6, 9.999999999999999e20, 1e22, 1e23,
          5e-324, 1e-323, 1.5e-323, 2.2250738585072014e-308, 2.225073858507201e-308,
          1.7976931348623157e308, 2.0 ** 53, 2.0 ** 53 + 2, 2.0 ** 53 - 1, 2.0 ** 63, 2.0 ** 64,
          9007199254740993.0, 505874924095815681.0, 4.35, 0.3, 2.0 / 3, -65.613616999999977,
          123e-20, 1e300, 0.000001234, 1234567890123456789.0, 100.0, 1e15, 1e16, 1e17]
    for e in range(-1074, 1024, 37):
        xs += [2.0 ** e]
    for e in range(-323, 309, 13):
        xs += [float(f"1e{e}"), float(f"7.25e{e}")]
    for _ in range(80):
        xs.append(struct.unpack("<d", struct.pack("<Q", rnd.getrandbits(64)))[0])
        xs.append(float(f"{rnd.randint(1, 10 ** rnd.randint(1, 17))}e{rnd.randint(-330, 310)}"))
    out = []
    for x in xs:
        if x != x or x in (float("inf"), float("-inf")):
            continue
        out.append(struct.unpack("<Q", struct.pack("<d", x))[0])
    return out


def _num_texts():
    """Number texts for the parser: up to 19 significant digits (Eisel-Lemire), more (parseF64),
    leading fraction zeros, exponents at and beyond the edges, halfway cases."""
    import random
    rnd = random.Random(23)
    ts = ["0", "-0", "0.0", "1", "-1", "1.5", "0.1", "1e400", "-1e400", "1e-400", "4.9e-324",
          "2.4703282292062327e-324", "2.4703282292062328e-324", "1.7976931348623157e308",
          "1.7976931348623158e308", "1.7976931348623159e308", "9007199254740993",
          "9007199254740993.0000000000000001", "0.000000000000000000000000000000001234",
          "123456789012345678", "1234567890123456789", "12345678901234567890",
          "1.2345678901234567890123e10", "0.1e1", "1E+2", "1e-0", "-65.613616999999977",
          "2.2250738585072011e-308", "2.2250738585072012e-308", "0." + "0" * 300 + "1",
          "1" + "0" * 30, "7e22", "7e23", "8.988465674311580536566680e307"]
    for _ in range(80):
        ts.append(f"{rnd.randint(0, 10 ** rnd.randint(1, 19))}e{rnd.randint(-340, 320)}")
        ts.append(f"-{rnd.randint(0, 999999)}.{rnd.randint(0, 10 ** 12):012d}")
    # the 8-digits-at-a-time runs: integer and fraction runs of 7 to 20 digits after 0 to 12
    # earlier significant digits (around the 19 that fit), after leading fraction zeros, and
    # ending the text or followed by an exponent
    digs = "31415926535897932384626433"
    for k in range(1, 25):
        ts.append(digs[:k])
        ts.append("-" + digs[:k] + "e-5")
    for a in range(0, 13):
        for k in (7, 8, 9, 16, 17, 20):
            ts.append((digs[:a] or "0") + "." + digs[a:a + k])
            ts.append("0." + "0" * a + digs[:k] + "E3")
    # exponents at the saturation cap (10^6) and the bias (10^7) with fraction digits, and
    # 20 to 40 integer digits with a fraction (parseF64's long quotients)
    for e in ("999999", "1000000", "1000001", "9999999", "10000000", "99999999999"):
        for f in ("0.1", "0.12", "0.123456", "1." + "0" * 30 + "1"):
            ts.append(f + "e-" + e)
            ts.append("-" + f + "e+" + e)
    ts += ["0." + "0" * 1000 + "5e-9999999", "0." + "0" * 1000 + "5e1000000"]
    for _ in range(60):
        ip = str(rnd.randint(1, 9)) + "".join(str(rnd.randint(0, 9)) for _ in range(rnd.randint(19, 39)))
        fp = "".join(str(rnd.randint(0, 9)) for _ in range(rnd.randint(1, 12)))
        ts.append(ip + "." + fp + rnd.choice(["", "e-5", "e+7", "E-40", "e300", "e-330"]))
    return ts


def _parse_bytes_cases():
    """`parseJsonBytes`: valid UTF-8 texts print as `stringify` does; bad UTF-8 in a string is
    BadString at its opening quote, any other non-ASCII byte outside strings Unexpected."""
    return [(b'{"a":[1,"\xc3\xa9"]}', '{"a":[1,"\u00e9"]}'),
            (b'["ok","\xff"]', "JsonError(6, JsonErrorKind.BadString)"),
            (b'["\xed\xa0\x80"]', "JsonError(1, JsonErrorKind.BadString)"),
            (b'[1,\xc3\xa9]', "JsonError(3, JsonErrorKind.Unexpected)"),
            (b'\xef\xbb\xbf[1]', "JsonError(0, JsonErrorKind.Unexpected)"),
            (b' "' + b"\xf0\x9f\x98\x80" * 3 + b'" ', '"' + "\U0001F600" * 3 + '"')]


def _jref_error(b):
    """The parser's verdict on the bytes `b`, from SPEC-v3 §17.5's rules by a recursive descent
    of its own: "ok", or the first error as `JsonError(at, JsonErrorKind.K)`."""
    n = len(b)

    class Refused(Exception):
        pass

    def err(at, k):
        raise Refused(f"JsonError({at}, JsonErrorKind.{k})")

    def ws(i):
        while i < n and b[i] in b" \t\n\r":
            i += 1
        return i

    def digit(i):
        return i < n and 48 <= b[i] <= 57

    def hex4(i):
        if i + 4 > n or any(chr(c) not in "0123456789abcdefABCDEF" for c in b[i:i + 4]):
            return None
        return int(b[i:i + 4], 16)

    def string(i):
        j = i + 1
        while True:
            if j >= n:
                err(n, "Eof")
            c = b[j]
            if c == 0x22:
                break
            if c < 0x20:
                err(j, "BadString")
            if c != 0x5C:
                j += 1
                continue
            if j + 1 >= n:
                err(j, "Eof")
            e = b[j + 1]
            if e in b'"\\/bfnrt':
                j += 2
            elif e == 0x75:
                u = hex4(j + 2)
                if u is None:
                    err(j, "BadEscape")
                j += 6
                if 0xD800 <= u <= 0xDBFF:
                    if j + 6 > n or b[j] != 0x5C or b[j + 1] != 0x75:
                        err(j - 6, "BadEscape")
                    lo = hex4(j + 2)
                    if lo is None or not 0xDC00 <= lo <= 0xDFFF:
                        err(j, "BadEscape")
                    j += 6
                elif 0xDC00 <= u <= 0xDFFF:
                    err(j - 6, "BadEscape")
            else:
                err(j, "BadEscape")
        # the bytes between the escapes are UTF-8 exactly when the whole content is (an
        # escape is ASCII text and stands for whole characters)
        try:
            b[i + 1:j].decode("utf-8")
        except UnicodeDecodeError:
            err(i, "BadString")
        return j + 1

    def number(i):
        j = i + 1 if b[i] == 0x2D else i
        if j >= n:
            err(j, "Eof")
        if b[j] == 0x30:
            j += 1
        elif digit(j):
            while digit(j):
                j += 1
        else:
            err(j, "BadNumber")
        if j < n and b[j] == 0x2E:
            j += 1
            if not digit(j):
                err(j, "BadNumber")
            while digit(j):
                j += 1
        if j < n and b[j] in b"eE":
            j += 1
            if j < n and b[j] in b"+-":
                j += 1
            if not digit(j):
                err(j, "BadNumber")
            while digit(j):
                j += 1
        return j

    def value(i, depth):
        i = ws(i)
        if i >= n:
            err(i, "Eof")
        c = b[i]
        if c in b"[{":
            if depth >= 128:
                err(i, "TooDeep")
            close = 0x5D if c == 0x5B else 0x7D
            j = ws(i + 1)
            if j < n and b[j] == close:
                return j + 1
            while True:
                if c == 0x7B:
                    j = ws(j)
                    if j >= n:
                        err(j, "Eof")
                    if b[j] != 0x22:
                        err(j, "Unexpected")
                    j = ws(string(j))
                    if j >= n:
                        err(j, "Eof")
                    if b[j] != 0x3A:
                        err(j, "Unexpected")
                    j += 1
                j = ws(value(j, depth + 1))
                if j >= n:
                    err(j, "Eof")
                if b[j] == close:
                    return j + 1
                if b[j] != 0x2C:
                    err(j, "Unexpected")
                j += 1
        for word in (b"null", b"true", b"false"):
            if c == word[0]:
                if b[i:i + len(word)] != word:
                    err(i, "Unexpected")
                return i + len(word)
        if c == 0x22:
            return string(i)
        if c == 0x2D or 48 <= c <= 57:
            return number(i)
        err(i, "Unexpected")

    import sys
    limit = sys.getrecursionlimit()
    sys.setrecursionlimit(max(limit, 5000))
    try:
        e = ws(value(0, 0))
        if e != n:
            err(e, "Trailing")
        return "ok"
    except Refused as r:
        return str(r)
    finally:
        sys.setrecursionlimit(limit)


def _jparse_model(b):
    """`parseJsonBytes` then `writeTo`: the error, or the compact text."""
    v = _jref_error(b)
    return v if v != "ok" else _jdump(_jload(b.decode("utf-8")))


def _jweight(v):
    if isinstance(v, JObj):
        return 1 + sum(1 + _jweight(x) for _, x in v.pairs)
    if isinstance(v, list):
        return 1 + sum(_jweight(x) for x in v)
    return 1


def _jshape(v):
    """tests/cases/std_json's `shape`: the value as the node walk sees it."""
    if v is None:
        return "z"
    if v is True:
        return "t"
    if v is False:
        return "f"
    if isinstance(v, (JNum, int, Fraction, float)):
        return "n"
    if isinstance(v, str):
        return "<" + v + ">"
    if isinstance(v, JObj):
        return ("{%d:%d:" % (len(v.pairs), _jweight(v)) +
                ",".join(k + "=" + _jshape(x) for k, x in v.pairs) + "}")
    return "[%d:%d:" % (len(v), _jweight(v)) + ",".join(_jshape(x) for x in v) + "]"


def j_shape(s):
    try:
        return StrV(_jshape(_jload(json.loads(s))))
    except ValueError:
        return StrV("error")


def _jkind(v):
    if v is None:
        return "null"
    if v is True or v is False:
        return "bool"
    if isinstance(v, str):
        return "str"
    if isinstance(v, JObj):
        return "obj"
    if isinstance(v, list):
        return "arr"
    return "num"


def j_probe(s, key, i):
    try:
        v = _jload(json.loads(s))
    except ValueError:
        return StrV("error")
    key = json.loads(key)
    if not isinstance(v, JObj):
        return StrV("no key")
    hit = [x for k, x in v.pairs if k == key]
    if not hit:
        return StrV("no key")
    c = hit[0]
    if isinstance(c, JObj):
        items, keys = [x for _, x in c.pairs], [k for k, _ in c.pairs]
    elif isinstance(c, list):
        items, keys = c, None
    else:
        items, keys = [], None
    if i >= len(items):
        return StrV("no element")
    e = items[i]
    b = "true" if e is True else "false" if e is False else "-"
    k = keys[i] if keys is not None else "-"
    size = len(e.pairs) if isinstance(e, JObj) else len(e) if isinstance(e, list) else 0
    return StrV(f"{_jkind(e)} {'true' if e is None else 'false'} {b} {k} {k} {size} {_jweight(e)} {_jdump(e)}")


def j_grow(s, t, k):
    try:
        a, b = _jload(json.loads(s)), _jload(json.loads(t))
    except ValueError:
        return StrV("error")
    k = json.loads(k)
    arr = [a, k]
    if isinstance(b, JObj):
        hit = [x for kk, x in b.pairs if kk == k]
        if hit:
            arr.append(hit[0])
    if isinstance(a, JObj) and a.pairs:
        arr.append(a.pairs[0][1])
    elif isinstance(a, list) and a:
        arr.append(a[0])
    o = JObj([(k, arr), ("b", b), ("n", Fraction(3, 2))])
    return StrV(f"{_jdump(o)} 3 {_jweight(o)}")


# a backslash, and the start of a `\u` escape (spelled so that this source has no escapes of its own)
_B = chr(92)
_U = chr(92) + "u"


def _json_arena_texts():
    """Texts for the node-buffer parser and printer: empty containers, nesting to the limit,
    strings whose plain runs end at and around the scanners' block ends (16 bytes, then 64 at
    a time; 32 at a time after the first escape or byte that is not ASCII), whitespace runs
    around the 16-byte blocks of the whitespace skip, and strings that print with escapes
    their text did not have."""
    e_acute = chr(0xE9)
    ts = ["[ ]", "{ }", "[[]]", "[{}]", '{"a":[]}', '{"a":{}}', "[[],[]]", "[ [ ] , { } ]", "[[[[]]]]",
          '{"":{"":{"":[]}}}', ' [ { } , [ ] , { "a" : [ ] } ] ',
          "[" * 128 + "]" * 128, '[{"a":' * 64 + "1" + "}]" * 64, '{"a":[' * 64 + '"x"' + "]}" * 64,
          "[" + ",".join('"' + x + '"' for x in (
              _U + "0022", _U + "005c", _U + "000a", _U + "001f", _U + "0020", _U + "007f", _B + "/",
              _U + "0041" + _U + "00e9", "a" + _U + "0000b", _U + "d83d" + _U + "de00")) + "]",
          '{"' + _U + '0022k":1,"k' + _B + 'n":2,"' + _B + '/":3,"' + _U + '00e9":4,"' + e_acute + '":5}']
    tails = ["", _B + '"', _B + "n", e_acute, _U + "00e9", _U + "d83d" + _U + "de00", _B + "/", _B + _B]
    for n in (0, 1, 7, 8, 9, 14, 15, 16, 17, 31, 32, 33, 63, 64, 65, 78, 79, 80, 81, 82, 143, 144, 145):
        ts.append("[" + ",".join('"' + "a" * n + x + 'zz"' for x in tails) + "]")
        ts.append("[" + ",".join('"' + _B + "t" + "b" * n + x + '"' for x in tails) + "]")
        ts.append("{" + ",".join('"' + "k" * n + x + '":' + str(i) for i, x in enumerate(tails)) + "}")
    for w in (0, 1, 2, 7, 8, 9, 15, 16, 17, 18, 31, 32, 33, 34, 47, 48, 49, 64, 65, 100):
        ts.append("[" + " " * w + "1," + chr(10) * w + '"s"' + chr(9) * w + "," + (chr(13) + chr(10)) * w +
                  "{" + " " * w + '"k"' + " " * w + ":" + " " * w + "null" + " " * w + "}" + " " * w + "]" +
                  " " * w)
    return ts


def _json_scan_texts():
    """Texts for the parser's word scans (2026-11-18: one or two whitespace bytes as bytes,
    then spaces 8 at a time with any other whitespace byte stepped over; a string's plain
    run by a word, three more words, then 64 bytes at a time): whitespace runs of a line
    feed, CR LF or nothing and 0 to 34 spaces at every place whitespace may stand, runs
    with one other whitespace byte at every offset of 18, runs of pairs, and strings and
    keys whose plain run is 0 to 41 and 94 to 98 bytes before each kind of byte that ends
    it (0x7F does not)."""
    e_acute = chr(0xE9)
    ts = []
    for k in range(0, 35):
        for lead in (chr(10), chr(13) + chr(10), ""):
            w = lead + " " * k
            ts.append("[" + w + "1," + w + '"s"' + w + "," + w + "{" + w + '"k"' + w + ":" + w + "null" + w +
                      "}" + w + "]" + w)
    for k in range(0, 18):
        for mid in (chr(9), chr(10), chr(13)):
            w = " " * k + mid + " " * (17 - k)
            ts.append("[" + w + "true" + w + "," + w + '{"a"' + w + ":" + w + "[" + w + "]" + w + "}" + w + "]")
        ts.append("[" + (chr(10) + chr(9)) * k + "0" + (" " + chr(13)) * k + "]")
    tails = ["", _B + "n", _B + '"', e_acute, _U + "0041", chr(0x7F) + "q"]
    for n in list(range(0, 42)) + [94, 95, 96, 97, 98]:
        ts.append("[" + ",".join('"' + "p" * n + x + '"' for x in tails) + "]")
        ts.append("{" + ",".join('"' + "k" * n + x + '":' + str(i) for i, x in enumerate(tails)) + "}")
    return ts


def _json_scan_errors():
    """Texts the word scans must stop in: a byte that is no whitespace (a control character,
    a byte that is not ASCII, a letter) after 0 to 17 spaces, alone and behind a line feed,
    and a control character or the end of the text after a plain run of 0 to 41 and 95 to
    97 bytes."""
    ts = []
    for k in range(0, 18):
        for bad in (chr(1), chr(0x0C), chr(0xA0), "x"):
            ts.append("[" + " " * k + bad + " " * 3 + "1]")
            ts.append("[1" + chr(10) + " " * k + bad + "]")
    for n in list(range(0, 42)) + [95, 96, 97]:
        ts.append('["' + "p" * n + chr(0x1F) + '"]')
        ts.append('"' + "p" * n)
        ts.append('{"' + "k" * n + chr(9) + '":1}')
    return ts


def _json_scan_bytes():
    """Byte strings for `parseBytes`: a byte that differs from the whitespace byte being
    skipped in its top bit only (0xA0 after spaces, 0x89 after tabs, 0x8A after line
    feeds), after runs of 2 to 19 of it."""
    out = []
    for k in (2, 3, 7, 8, 9, 10, 15, 16, 17, 18, 19):
        out.append(b"[" + b" " * k + bytes([0xA0]) + b"1]")
        out.append(b"[1," + b"\n" + b"\t" * k + bytes([0x89]) + b"]")
        out.append(b"[" + b"\n" * k + bytes([0x8A]) + b" 2]")
    return out


def _num_layout_bits():
    """Doubles for every layout of the printer's in-place writer (2026-11-18): 1, 2, 8, 9,
    16 and 17 significant digits with the point at every place from 7 zeros after `0.` to
    22 digits before it (so every plain layout and both exponent forms), both signs."""
    import struct
    out = []
    for n in (1, 2, 8, 9, 16, 17):
        digits = "12345678901234567"[:n - 1] + "3"
        for k in range(-7, 23):
            x = float(digits + "e" + str(k - n))
            for v in (x, -x):
                out.append(struct.unpack("<Q", struct.pack("<d", v))[0])
    return out


def _json_arena_errors():
    """Texts the parser refuses, for `errorOf` (the reference above gives each one's error)."""
    e_acute = chr(0xE9)
    ts = ["[" * 129 + "]" * 129, '[{"a":' * 64 + "[1]" + "}]" * 64, "{" * 3, "[" + " " * 20, '{"a":1,}',
          '{"a":1,,}', "{,}", "[,]", '{"a":}', '{"a" :', '{"a":1 "b":2}', "[1}", '{"a":1]', "tru", "truex",
          "falsy", "nulll", "-x", "1.e3", "1e", "1e+", "0x10", "1.2.3", "--1", "+1", '"abc', '"' + _B,
          '"' + _U + '12"', '"' + _U + '12G4"', '"' + _U + "d800" + _U + '0041"',
          '"' + _U + "d800" + _U + 'd800"', '"' + _U + 'dc00"', '"' + _U + 'd83d"', '"' + _U + "d83d" + _U + '"',
          '"' + _U + 'd83dx"', '"' + _U + "d83d" + _U + 'de0"', "[1,2,3", '{"a":[1,{"b":', "]", "}", ":", ",",
          '{"a":1}}', "[1]]", "1 2", "null null", '"a" "b"', "[true false]", '{"a":true "b":1}', "{1:2}",
          "[1,2,]", '["a",]', '{"a":"b",}', chr(0), "[" + chr(1) + "]", "1" + chr(0), "tRue", "NaN", "Infinity",
          "-Infinity", "'a'", "[1,/**/2]", chr(0xFEFF) + "[1]", e_acute, "[" + e_acute + "]"]
    for n in (0, 7, 14, 15, 16, 17, 62, 63, 64, 65, 78, 79, 80, 81, 143, 144, 145):
        ts.append('"' + "a" * n)
        ts.append('"' + "a" * n + _B)
        ts.append('["' + "a" * n + chr(1) + '"]')
        ts.append('"' + "a" * n + _B + "q" + '"')
        ts.append('"' + _B + "n" + "b" * n + chr(0x1F) + '"')
        ts.append('{"' + "k" * n + '" 1}')
    return ts


def _json_arena_bytes():
    """Byte strings for `parseBytes`: three texts cut at every length and with single bytes
    replaced, and strings that are not UTF-8 at and around the block ends."""
    import random
    rnd = random.Random(29)
    b, u = _B.encode(), _U.encode()
    acute, grin, hira, surr = bytes([0xC3, 0xA9]), bytes([0xF0, 0x9F, 0x98, 0x80]), bytes([0xE3, 0x81, 0x82]), \
        bytes([0xED, 0xA0, 0x80])
    bases = [b'{"a":[1,2.5e-3,true,null,"x' + u + b'00e9y"],"b":{"c":"' + acute + b'","d":[]}}',
             b' [ -0.5 , "' + u + b"d83d" + u + b"de00" + b + b'n" , { } , [ ] , false ] ',
             b'{"k":"' + b"a" * 20 + b + b'"' + b"b" * 20 + b'","n":-12.75E+2}']
    out = []
    for base in bases:
        for k in range(len(base)):
            out.append(base[:k])
        for k in range(len(base)):
            for c in rnd.sample([0x22, 0x5C, 0x2C, 0x00, 0x80, 0x7D, 0x5B, 0x30, 0x20, 0x3A, 0x65, 0xC3], 1):
                out.append(base[:k] + bytes([c]) + base[k + 1:])
    for n in (0, 7, 14, 15, 16, 17, 31, 32, 33, 63, 64, 65, 79, 80, 81):
        out.append(b'["' + b"a" * n + bytes([0xFF]) + b'"]')
        out.append(b'["' + b"a" * n + bytes([0xC3]) + b'"]')
        out.append(b'["' + b"a" * n + acute + b'"]')
        out.append(b'["' + b + b"n" + b"a" * n + hira[:2] + b'"]')
        out.append(b'["' + hira * 3 + b"a" * n + b + b"n" + surr + b'"]')
        out.append(b'{"' + acute + b"k" * n + b'":"' + grin + b"v" * n + b + b't"}')
    seen, uniq = set(), []
    for x in out:
        if x not in seen:
            seen.add(x)
            uniq.append(x)
    return uniq


def _num_parse_bits(t):
    import struct
    return struct.unpack("<Q", struct.pack("<d", float(json.loads(t))))[0]


def register_json(m):
    # the hand-written parseBytes results are what the reference parser and printer give
    for t, want in _parse_bytes_cases():
        assert _jparse_model(t) == want, (t, want, _jparse_model(t))
    texts = [' {"a": [1, 2.5e3, true, null, "x\\u00e9\\ud83d\\ude00"], "b":{}} ', "[]", "{}", "0", "-0", "1e400",
             '"\\/\\b\\f\\n\\r\\t"', '{"a":1,"a":2}', "[1,[2,[3,[4]]]]", "123456789012345678901234567890",
             "[1,2", "01", '{"a":1}x', "[1,]", '{"a"}', "nul", '"\\x"', "", " ", "1.", "-", ".5", "[1 2]",
             '"\\ud800"', '"\\udc00x"', '"tab\there"', "1E+2", "0.1e-1", "[[[[[[[[[[[[[[[[[[[[1]]]]]]]]]]]]]]]]]]]",
             # strings past 8 bytes (the word-at-a-time scan) with escapes at every offset of a word
             *['"' + "abcdefghijklmnop"[:k] + '\\"' + "q" * (17 - k) + '\\\\' + "é" * 3 + '\\n' + "z" * k + '"'
               for k in range(0, 17)],
             '["' + "x" * 40 + '","' + "\\u00e9" * 5 + "y" * 9 + '"]',
             # long lists (the parser and the printer loop over elements, no recursion per element)
             "[" + ",".join(str(i * 7 % 1000) for i in range(3000)) + "]",
             "{" + ",".join('"k%d":[%d,{"x":null}]' % (i, i) for i in range(1500)) + "}"]
    errs = [("[1,2", "JsonError(4, JsonErrorKind.Eof)"), ("01", "JsonError(1, JsonErrorKind.Trailing)"),
            ('{"a":1}x', "JsonError(7, JsonErrorKind.Trailing)"), ("[1,]", "JsonError(3, JsonErrorKind.Unexpected)"),
            ('{"a"}', "JsonError(4, JsonErrorKind.Unexpected)"), ("nul", "JsonError(0, JsonErrorKind.Unexpected)"),
            ('"\\x"', "JsonError(1, JsonErrorKind.BadEscape)"), ("", "JsonError(0, JsonErrorKind.Eof)"),
            ("1.", "JsonError(2, JsonErrorKind.BadNumber)"), ("-", "JsonError(1, JsonErrorKind.Eof)"),
            ('"\\ud800"', "JsonError(1, JsonErrorKind.BadEscape)"), ('"tab\there"', "JsonError(4, JsonErrorKind.BadString)"),
            ("[" * 300, "JsonError(128, JsonErrorKind.TooDeep)"), ("[" * 128 + "]" * 128, "ok"), ("[1 2]", "JsonError(3, JsonErrorKind.Unexpected)"),
            ("{}", "ok"), ('"abcdefghijk\tl"', "JsonError(12, JsonErrorKind.BadString)"),
            ('"abcdefgh\x01"', "JsonError(9, JsonErrorKind.BadString)"),
            ('"abcdefghijklmnopqrstu', "JsonError(22, JsonErrorKind.Eof)")]
    # every hand-written error above is also what the reference parser says
    for t, e in errs:
        assert _jref_error(t.encode("utf-8")) == e, (t, e, _jref_error(t.encode("utf-8")))
    errs = errs + [(t, _jref_error(t.encode("utf-8"))) for t in _json_arena_errors() + _json_scan_errors()]
    assert all(_jref_error(t.encode("utf-8")) != "ok" for t in _json_arena_errors() + _json_scan_errors()), \
        "an accepted text among the errors"
    texts = texts + _json_arena_texts()
    # (not walked by `shape`: the scans are the parser's, and `compact` runs it)
    scans = _json_scan_texts()
    probes = ['{"k":[10,"s",[1],{"a":null},true,false,null],"o":{"x":1,"y":[2,3],"z":{"w":"v"}},"e":[],"n":5}',
              '{"k":{"a":[],"b":{},"' + chr(0xE9) + '":"' + _U + '00e9","' + _B + 'n":[[1],[2,[3]]]},"k":0}']
    m.CASE["std_json"] = [
        ("compact", lambda s: j_compact(s), [[js(t)] for t in texts + scans]),
        ("errorOf", lambda s: StrV(dict(errs)[json.loads(s)]), [[js(t)] for t, _ in errs]),
        ("shape", lambda s: j_shape(s), [[js(t)] for t in texts if len(t) < 400] + [[js("[1,")]]),
        ("probe", lambda s, k, i: j_probe(s, k, i),
         [[js(probes[0]), js(k), i] for k in ("k", "o", "e", "n", "zz") for i in range(0, 8)] +
         [[js(probes[1]), js("k"), i] for i in range(0, 5)] + [[js("[1]"), js("k"), 0], [js("{"), js("k"), 0]]),
        ("grow", lambda s, t, k: j_grow(s, t, k),
         [[js('[1,"a' + _B + 'nb",{"x":[]}]'), js('{"k":{"q":["' + chr(0xE9) + '",null]},"z":2}'), js("k")],
          [js('{"first":[true,"' + _U + '00e9"],"b":2}'), js('{"a":1}'), js("zz")],
          [js("7"), js('{"' + chr(0xE9) + _B + '"":"long ' + "x" * 70 + '"}'), js(chr(0xE9) + '"')],
          [js("[]"), js("[]"), js("")], [js("[1"), js("[]"), js("k")]]),
        ("query", lambda s, k, i: j_query(s, k, i),
         [[js('{"k":[10,"s",[1]]}'), js("k"), 1], [js('{"k":[10,"s",[1]]}'), js("k"), 0],
          [js('{"k":{"a":2.5,"b":"t"}}'), js("k"), 1], [js('{"k":[1]}'), js("k"), 5],
          [js('{"k":[1]}'), js("z"), 0], [js("[1]"), js("k"), 0], [js("{"), js("k"), 0],
          [js('{"k":7,"k":[8]}'), js("k"), 0]]),
        ("build", j_build, [[0], [1], [5]]),
        ("typed", lambda nm, a, n, d: j_typed(nm, a, n, d),
         [[js("ann"), 42, 4, -7], [js('q"\né'), 0, 3, -(1 << 63)], [js(""), 255, 0, (1 << 63) - 1]]),
        ("decodePoint", lambda s: j_decode_point(s),
         [[js(t)] for t in ['{"x":1,"y":-2}', '{"y":1,"x":2}', '{"x":01,"y":2}', '{"x":2147483648,"y":2}',
                            '{"x":-2147483648,"y":2147483647}', '{"x":-0,"y":0}', '{"x": 1,"y":2}', '{"x":1,"y":2',
                            '{"x":1,"y":2}tail', '{"x":"1","y":2}', "", '{"x":-,"y":1}']]),
        ("laws", lambda s: 3, [[js(t)] for t in ['[1,{"a":"\\n"}]', "x", "", " 1e5 ", '"\\u0000"', '{"a":[]}']]),
        ("typedNum", lambda a, b, t: StrV('{"a":%d,"b":%d,"s":%s} true' % (a, b, _jq(json.loads(t)))),
         [[10 ** k - 1, -(10 ** min(k, 18)), js("ab" * k + '"\\\n\x01' + "c" * (19 - k))] for k in range(1, 20)] +
         [[10 ** k, 10 ** min(k, 18) + 7, js("x" * (3 * k))] for k in range(0, 20)] +
         [[M64, -(1 << 63), js("")], [0, (1 << 63) - 1, js("é\t" * 9)]]),
        ("parseBytes", lambda b: StrV(_jparse_model(bytes(b))),
         [[list(t)] for t, _ in _parse_bytes_cases()] + [[list(t)] for t in _json_arena_bytes() + _json_scan_bytes()]),
        ("numText", lambda b: StrV(fmt(64, b)), [[b] for b in _num_bits() + _num_layout_bits()]),
        ("numBits", lambda t: _num_parse_bits(t), [[js(t)] for t in _num_texts()]),
        ("numAgrees", lambda seed, n: True, [[1, 300], [2, 300], [3, 1500]]),
    ]


# ---- `@derive(Codec<Json>)` on enums and `Result` fields (SPEC-v3 §17.5; tests/cases/derive_json_enum) --
#
# serde's external tagging: a variant without fields is `"Name"`, one with fields
# `{"Name":{fields}}`; a `Result` is `{"Ok":v}` / `{"Err":e}`. The decoder below is written from
# that description and the prelude's rules (exact text only: no spaces, keys in order, no
# leading zeros, no `-0`), not from the generated code.

_JE_PT = ("rec", [("x", ("int", True, 32)), ("y", ("int", True, 32))])
_JE_SHAPE = ("enum", "Shape", [
    ("Dot", []),
    ("Circle", [("r", ("int", False, 32))]),
    ("Rect", [("w", ("int", False, 16)), ("h", ("int", False, 16)), ("label", ("str",))]),
    ("Tagged", [("tag", ("opt", ("str",))), ("at", _JE_PT)])])
_JE_KIND = ("enum", "Kind", [("Low", []), ("High", [])])
_JE_EXPR = ("enum", "Expr", [("Lit", [("v", ("int", True, 64))]), ("Neg", [("e", ("self",))]),
                             ("Add", [("a", ("self",)), ("b", ("self",))])])
_JE_MAYBE = ("enum", "Maybe", [("Nope", []), ("Just", [("v", _JE_PT)])])
_JE_REPLY = ("rec", [("id", ("int", False, 32)), ("res", ("res", ("str",), ("int", True, 16))),
                     ("shapes", ("buf", _JE_SHAPE)), ("at", ("res", _JE_PT, _JE_KIND)),
                     ("m", _JE_MAYBE), ("flag", ("opt", ("res", ("int", False, 8), ("bool",))))])


class _JEErr(Exception):
    pass


def _je_decode(t, b):
    """The offset after the value of type `t` at the start of `b`, or `_JEErr(kind)`."""
    def get(o):
        return b[o] if o < len(b) else None

    def expect_raw(o, raw):
        for c in raw:
            x = get(o)
            if x is None:
                raise _JEErr("Eof")
            if x != c:
                raise _JEErr("Invalid")
            o += 1
        return o

    def match_raw(o, raw):
        for c in raw:
            x = get(o)
            if x is None:
                return 1
            if x != c:
                return 2
            o += 1
        return 0

    def get_u(o, mx):
        first = get(o)
        if first is None:
            raise _JEErr("Eof")
        if not 48 <= first <= 57:
            raise _JEErr("Invalid")
        v, p = 0, o
        while p < len(b) and 48 <= b[p] <= 57:
            if p > o and first == 48:
                raise _JEErr("NonCanonical")
            d = b[p] - 48
            if v > (mx - d) // 10:
                raise _JEErr("Overflow")
            v, p = v * 10 + d, p + 1
        return v, p

    def get_str(o):
        p = expect_raw(o, b'"')
        out = bytearray()
        while True:
            c = get(p)
            if c is None:
                raise _JEErr("Eof")
            if c == 34:
                break
            if c < 32:
                raise _JEErr("Invalid")
            if c == 92:
                e = get(p + 1)
                if e is None:
                    raise _JEErr("Eof")
                short = {34: 34, 92: 92, 110: 10, 114: 13, 116: 9, 98: 8, 102: 12}
                if e in short:
                    out.append(short[e])
                elif e == 117:
                    hs = [get(p + 2 + i) for i in range(4)]
                    if None in hs:
                        raise _JEErr("Eof")
                    if hs[0] != 48 or hs[1] != 48:
                        raise _JEErr("NonCanonical")
                    hv = lambda h: h - 48 if 48 <= h <= 57 else (h - 87 if 97 <= h <= 102 else 255)
                    hi, lo = hv(hs[2]), hv(hs[3])
                    if hi > 1 or lo > 15:
                        raise _JEErr("NonCanonical")
                    v = hi * 16 + lo
                    if v in (8, 9, 10, 12, 13):
                        raise _JEErr("NonCanonical")
                    out.append(v)
                    p += 4
                else:
                    raise _JEErr("Invalid")
                p += 2
            else:
                out.append(c)
                p += 1
        try:
            bytes(out).decode("utf-8")
        except UnicodeDecodeError:
            raise _JEErr("Invalid")
        return p + 1

    def key(n, first):
        return (b"" if first else b",") + b'"' + n.encode() + b'":'

    def dec(t, o, top, fuel):
        k = t[0]
        if k == "self":
            return dec(top, o, top, fuel - 1)
        if k == "int":
            _, signed, w = t
            if not signed:
                return get_u(o, (1 << w) - 1)[1]
            if get(o) is None:
                raise _JEErr("Eof")
            if b[o] == 45:
                m, p = get_u(o + 1, 1 << (w - 1))
                if m == 0:
                    raise _JEErr("NonCanonical")
                return p
            return get_u(o, (1 << (w - 1)) - 1)[1]
        if k == "bool":
            if get(o) is None:
                raise _JEErr("Eof")
            return expect_raw(o, b"true" if b[o] == 116 else b"false")
        if k == "str":
            return get_str(o)
        if k == "opt":
            if b[o:o + 4] == b"null":
                return o + 4
            return dec(t[1], o, top, fuel)
        if k == "res":
            if match_raw(o, b'{"Ok":') == 0:
                o = dec(t[1], expect_raw(o, b'{"Ok":'), top, fuel)
            else:
                o = dec(t[2], expect_raw(o, b'{"Err":'), top, fuel)
            return expect_raw(o, b"}")
        if k == "buf":
            o = expect_raw(o, b"[")
            more = get(o) != 93
            while more:
                o = dec(t[1], o, top, fuel)
                more = get(o) == 44
                if more:
                    o += 1
            return expect_raw(o, b"]")
        if k == "rec":
            o = expect_raw(o, b"{")
            for j, (f, ft) in enumerate(t[1]):
                o = dec(ft, expect_raw(o, key(f, j == 0)), top, fuel)
            return expect_raw(o, b"}")
        if k == "enum":
            if fuel == 0:
                raise _JEErr("Eof")
            top = t
            eof = False
            for vn, fs in t[2]:
                raw = b'"' + vn.encode() + b'"' if not fs else b'{"' + vn.encode() + b'":{'
                r = match_raw(o, raw)
                if r == 0:
                    o += len(raw)
                    for j, (f, ft) in enumerate(fs):
                        o = dec(ft, expect_raw(o, key(f, j == 0)), top, fuel)
                    return expect_raw(expect_raw(o, b"}"), b"}") if fs else o
                if r == 1:
                    eof = True
            raise _JEErr("Eof" if eof else "Invalid")
        raise ValueError(t)

    return dec(t, 0, t, len(b) + 1)


def _je_dec_show(t):
    def f(s):
        b = json.loads(s).encode("utf-8")
        try:
            n = _je_decode(t, b)
        except _JEErr as e:
            return StrV("err " + e.args[0])
        # what the decoder accepts is exactly an encoding, so it re-encodes to what it read
        return StrV("ok %d %s" % (n, b[:n].decode("utf-8")))
    return f


def _je_i32(n):
    n &= 0xFFFFFFFF
    return n - (1 << 32) if n >= 1 << 31 else n


def _je_pt(x, y):
    return '{"x":%d,"y":%d}' % (x, y)


def _je_shape_of(k, n, s):
    j = k % 5
    if j == 0:
        return '"Dot"'
    if j == 1:
        return '{"Circle":{"r":%d}}' % n
    if j == 2:
        return '{"Rect":{"w":%d,"h":%d,"label":%s}}' % (n & 0xFFFF, k, _jq(s))
    if j == 3:
        return '{"Tagged":{"tag":%s,"at":%s}}' % (_jq(s), _je_pt(-7, _je_i32(n)))
    return '{"Tagged":{"tag":null,"at":%s}}' % _je_pt(_je_i32(n), 0)


def _je_reply(k, n, s):
    shapes = ",".join(_je_shape_of((k + i) & 0xFF, i * 1000, s) for i in range(k % 4))
    res = '{"Ok":%s}' % _jq(s) if n % 2 == 0 else '{"Err":%d}' % n
    at = ['{"Ok":%s}' % _je_pt(n, -1), '{"Err":"Low"}', '{"Err":"High"}'][k % 3]
    mb = '"Nope"' if k % 2 == 0 else '{"Just":{"v":%s}}' % _je_pt(1, n)
    flag = ["null", '{"Ok":%d}' % k, '{"Err":%s}' % ("true" if n > 0 else "false")][k % 3]
    return ('{"id":%d,"res":%s,"shapes":[%s],"at":%s,"m":%s,"flag":%s}'
            % (k * 1000003, res, shapes, at, mb, flag))


def _je_expr(d, v):
    e = '{"Lit":{"v":%d}}' % v
    for i in range(d):
        e = '{"Add":{"a":%s,"b":{"Lit":{"v":%d}}}}' % (e, i) if i % 2 == 0 else '{"Neg":{"e":%s}}' % e
    return e


def register_json_enum(m):
    strs = ["", "a\"b", "é\n\x01", "x" * 20, "😀\\"]
    shape_texts = [
        '"Dot"', '"Dot"x', '"Do', '"Dott"', '"dot"', '"', '', '{', '{"Circle":{"r":5}}', '{"Circle":{"r":05}}',
        '{"Circle":{"r":4294967296}}', '{"Circle":{"r":-1}}', '{"Circle":{"r":5}', '{"Circle":{"r":5},', '{"Circle":{"r":5}}}',
        '{"Circle":{"r":}}', '{"Circle":{"x":5}}', '{"Circle": {"r":5}}', '{"Circle"', '{"Circ', '{"Square":{"a":1}}',
        '{"Rect":{"w":1,"h":2,"label":"hi"}}', '{"Rect":{"h":2,"w":1,"label":"hi"}}', '{"Rect":{"w":1,"h":2,"label":"h\\u0041"}}',
        '{"Rect":{"w":1,"h":2,"label":"\\u0001"}}', '{"Rect":{"w":65536,"h":2,"label":""}}', '{"Rect":{"w":1,"h":2,"label":"a',
        '{"Tagged":{"tag":null,"at":{"x":-2147483648,"y":2147483647}}}', '{"Tagged":{"tag":"t","at":{"x":-0,"y":0}}}',
        '{"Tagged":{"tag":nul', '{"Tagged":{"tag":"t","at":{"x":1,"y":2}}}', '"Circle"', '{"Dot":{}}', '{"Dot":{"x":1}}']
    reply_ok = [_je_reply(k, n, s) for k, n, s in [(0, 0, ""), (5, -3, "é"), (7, 2, "z"), (2, 9, "")]]
    reply_texts = reply_ok + [
        reply_ok[1][:-1], reply_ok[1] + "x", reply_ok[0].replace('{"Ok":""}', '{"Ok" :""}'),
        reply_ok[0].replace('{"Ok":""}', '{"Ok":1}'), reply_ok[0].replace('{"Ok":""}', '{"Er":1}'),
        reply_ok[0].replace('{"Ok":""}', '{"Err":1'), reply_ok[0].replace('{"Ok":""}', '{"Err":40000}'),
        reply_ok[0].replace('{"Ok":""}', '{"Err":-32768}'), reply_ok[1].replace('"High"', '"Middle"'),
        reply_ok[1].replace('{"Err":false}', '{"Err":fals}'), reply_ok[1].replace('{"Err":false}', '{"Ok":256}'),
        reply_ok[1].replace('{"Err":false}', 'nul'), reply_ok[2].replace('"Dot"', '"Dot",'),
        reply_ok[0].replace('"shapes":[]', '"shapes":["Dot",]'), reply_ok[0].replace('"shapes":[]', '"shapes":[{"Circle":{"r":1}},"Dot"]'),
        '{"id":1,"res":{"Ok":"', '{"id":1,"res":{', '{"id":1,"res":']
    expr_texts = [_je_expr(3, -5), _je_expr(6, 9223372036854775807), '{"Lit":{"v":-9223372036854775808}}',
                  '{"Lit":{"v":9223372036854775808}}', '{"Neg":{"e":{"Neg":', '{"Neg":{"e":{"Lit":{"v":1}}}}}',
                  '{"Add":{"a":{"Lit":{"v":1}},"b":"Lit"}}', '{"Neg":{"e":' * 40 + '{"Lit":{"v":0}}' + '}}' * 40,
                  '{"Neg":{"e":' * 40]
    m.CASE["derive_json_enum"] = [
        ("shape", lambda k, n, s: StrV(_je_shape_of(k, n, json.loads(s)) + " true"),
         [[k, n, js(s)] for k in range(10) for n, s in [(0, strs[k % 5]), (4294967295, strs[(k + 1) % 5])]]),
        ("reply", lambda k, n, s: StrV(_je_reply(k, n, json.loads(s)) + " true"),
         [[k, n, js(s)] for k, n, s in [(0, 0, ""), (1, -1, "a"), (2, 7, "é\t"), (3, -32768, "q\"r"), (4, 32767, ""),
                                         (5, -3, "é"), (6, 4, "x" * 9), (7, 2, "😀"), (11, -2, "\\"), (255, 1, "z")]]),
        ("expr", lambda d, v: StrV(_je_expr(d, v) + " true"),
         [[0, 0], [1, -1], [2, 9223372036854775807], [5, -9223372036854775808], [12, 42]]),
        ("decShape", _je_dec_show(_JE_SHAPE), [[js(t)] for t in shape_texts]),
        ("decReply", _je_dec_show(_JE_REPLY), [[js(t)] for t in reply_texts]),
        ("decExpr", _je_dec_show(_JE_EXPR), [[js(t)] for t in expr_texts]),
        ("decKind", _je_dec_show(_JE_KIND), [[js(t)] for t in ['"Low"', '"High"', '"Hig"', '"Hi', '2', '"low"', '"High"}']]),
        ("decMaybe", _je_dec_show(_JE_MAYBE),
         [[js(t)] for t in ['"Nope"', '{"Just":{"v":{"x":1,"y":2}}}', '{"Just":{"v":{"x":1,"y":2}}', '{"Just":{"v":"Nope"}}',
                            '"Just"', '{"Nope":{}}']]),
    ]


# ---- F64.toFixed's fast path (SPEC-v3 §17.2.1; tests/cases/std_fixed) -------------------------

def _fixed_cases():
    """(bits, digits) for tests/cases/std_fixed: every branch of `ftFixed64` from both sides.
    Exponent fields 946 .. 950 (the U128's shift is 129 .. 125; 127 is its last, and from
    128 on the result is 0) and 1073 .. 1088 (1075 is the first double without a fraction
    bit, 1087 is 2^64) with the least, a middle and the largest significand; 0, 1, 2, 8, 9,
    16, 17, 19, 20, 21, 22, 23 and 25 digits (the point moves by one, two or three words;
    10^19 and 10^22 are the U128 product's limits; 23 is the big integers'); results at
    and around 10^19 and 2^64 (the split by 10^19); exact ties, which round away from
    zero; negative values that round to zero (no sign); subnormals, zeros, NaN and the
    infinities; and doubles from a fixed generator."""
    import random
    import struct
    rnd = random.Random(41)

    def bits(x):
        return struct.unpack("<Q", struct.pack("<d", x))[0]

    cs = []
    ones = (1 << 52) - 1
    for be in (946, 947, 948, 949, 950):
        for frac in (0, 1 << 51, ones):
            for d in (0, 21, 22, 23):
                cs.append(((be << 52) | frac, d))
    for be in (1073, 1074, 1075, 1076, 1085, 1086, 1087, 1088):
        for frac in (0, 0x3243F6A8885A3, ones):
            for d in (0, 1, 22, 23):
                cs.append(((be << 52) | frac, d))
    for x in (1.0, 1.5, 123.456, 0.1, 2.0 / 3, 1e15 + 0.5, 987654321.123456789):
        for d in (0, 1, 2, 8, 9, 16, 17, 19, 20, 21, 22, 23, 25):
            cs.append((bits(x), d))
            cs.append((bits(-x), d))
    # results around 10^19 and 2^64: 0.999.. and 1.0 .. 1.9 with 19 digits, 18.4467.. with 18
    for x, d in ((1.0, 19), (0.9999999999999999, 19), (1.5, 19), (1.8446744073709552, 19),
                 (1.8446744073709553, 19), (1.9, 19), (18.446744073709553, 18), (9.999999999999998, 18),
                 (10.0, 18), (184.46744073709553, 17), (123456789012.5, 8), (1e19, 3), (1.8e19, 2)):
        cs.append((bits(x), d))
        cs.append((bits(-x), d))
    # exact ties (the value is a / 2^j with a odd: j - 1 digits leave one half), both signs
    for x, d in ((0.5, 0), (1.5, 0), (2.5, 0), (0.125, 2), (0.375, 2), (0.0625, 3), (1.03125, 4),
                 (4503599627370496.5, 0), (0.000030517578125, 14), (1.0000000000000002, 15),
                 (2.0 ** -22, 21), (2.0 ** -23 * 3, 22), (2.0 ** -24, 23)):
        cs.append((bits(x), d))
        cs.append((bits(-x), d))
    # negative values that round to zero, zeros, subnormals, the largest, NaN, the infinities
    for x, d in ((-0.001, 2), (-0.004999, 2), (-0.005, 2), (-0.49, 0), (-0.5, 0), (-1e-30, 22), (-1e-300, 5),
                 (0.0, 0), (0.0, 3), (-0.0, 0), (-0.0, 22), (5e-324, 0), (5e-324, 22), (5e-324, 25),
                 (2.2250738585072014e-308, 22), (-2.225073858507201e-308, 1), (1.7976931348623157e308, 0),
                 (-1.7976931348623157e308, 2), (float("nan"), 2), (float("inf"), 0), (float("-inf"), 22)):
        cs.append((bits(x), d))
    for _ in range(120):
        kind = rnd.randint(0, 3)
        if kind == 0:
            b = rnd.getrandbits(64)
        elif kind == 1:
            b = bits(rnd.randint(-10 ** 9, 10 ** 9) / 10 ** rnd.randint(0, 6))
        elif kind == 2:
            b = bits(rnd.uniform(-1.0, 1.0) * 10.0 ** rnd.randint(-25, 19))
        else:
            b = bits(rnd.randint(1, 1 << 30) / 2.0 ** rnd.randint(1, 30))
        cs.append((b, rnd.choice((0, 1, 2, 3, 6, 9, 15, 17, 20, 22, 23))))
    return cs


def register_fixed(m):
    m.CASE["std_fixed"] = [
        ("fixed", lambda b, n: StrV(fixed(64, b, n)), [[b, n] for b, n in _fixed_cases()]),
        ("fixedLaw", lambda seed, n: 0, [[1, 400], [2, 400]]),
    ]


# ---- time (SPEC-v3 §17.6) ------------------------------------------------------------------

def _civil(secs):
    """(y, m, d, h, mi, s) of a Unix time, by Python's proleptic Gregorian ordinals."""
    import datetime as _dt
    days, sod = divmod(secs, 86400)
    # 1970-01-01 is ordinal 719163; extend to any year by whole 400-year cycles (146097 days)
    o = 719163 + days
    shift = 0
    if o < 1:
        k = (1 - o + 146096) // 146097
        o += k * 146097
        shift -= 400 * k
    if o > 3652059:
        k = (o - 3652059 + 146096) // 146097
        o -= k * 146097
        shift += 400 * k
    d = _dt.date.fromordinal(o)
    return d.year + shift, d.month, d.day, sod // 3600, sod // 60 % 60, sod % 60, (o - 1) % 7


def _frac(n):
    if n == 0:
        return ""
    t = "%09d" % n
    return "." + t.rstrip("0")


def t_iso(secs, nanos):
    y, mo, d, h, mi, s, _ = _civil(secs)
    return StrV("%04d-%02d-%02dT%02d:%02d:%02d%sZ" % (y, mo, d, h, mi, s, _frac(nanos)))


def t_unix(y, m, d, h, mi, s):
    a = (14 - m) // 12
    yy = y + 4800 - a
    mm = m + 12 * a - 3
    jdn = d + (153 * mm + 2) // 5 + 365 * yy + yy // 4 - yy // 100 + yy // 400 - 32045
    return (jdn - 2440588) * 86400 + h * 3600 + mi * 60 + s


def _dim(y, m):
    leap = y % 4 == 0 and (y % 100 != 0 or y % 400 == 0)
    return 29 if m == 2 and leap else 28 if m == 2 else 30 if m in (4, 6, 9, 11) else 31


def t_parse(s):
    b = json.loads(s).encode()

    def err(i):
        return StrV(f"err ParseError.InvalidDigit({i})")

    def num(i, n):
        t = b[i:i + n]
        return int(t) if len(t) == n and all(48 <= c <= 57 for c in t) else None
    if not b:
        return StrV("err ParseError.Empty")
    y = num(0, 4)
    if y is None:
        return err(0)
    if b[4:5] != b"-":
        return err(4)
    mo = num(5, 2)
    if mo is None or not 1 <= mo <= 12:
        return err(5)
    if b[7:8] != b"-":
        return err(7)
    d = num(8, 2)
    if d is None or not 1 <= d <= _dim(y, mo):
        return err(8)
    if b[10:11] not in (b"T", b"t", b" "):
        return err(10)
    h = num(11, 2)
    if h is None or h > 23:
        return err(11)
    if b[13:14] != b":":
        return err(13)
    mi = num(14, 2)
    if mi is None or mi > 59:
        return err(14)
    if b[16:17] != b":":
        return err(16)
    se = num(17, 2)
    if se is None or se > 59:
        return err(17)
    i, nanos = 19, 0
    if b[i:i + 1] == b".":
        i += 1
        start, scale = i, 100000000
        while i < len(b) and 48 <= b[i] <= 57:
            nanos += (b[i] - 48) * scale
            scale //= 10
            i += 1
        if i == start:
            return err(i)
    z = b[i:i + 1]
    off = 0
    if z in (b"Z", b"z"):
        i += 1
    elif z in (b"+", b"-"):
        oh = num(i + 1, 2)
        if oh is None:
            return err(i + 1)
        if b[i + 3:i + 4] != b":":
            return err(i + 3)
        om = num(i + 4, 2)
        if om is None:
            return err(i + 4)
        if oh > 23 or om > 59:
            return err(i + 1)
        off = oh * 3600 + om * 60
        if z == b"-":
            off = -off
        i += 6
    else:
        return err(i)
    if i != len(b):
        return err(i)
    t = t_unix(y, mo, d, h, mi, se) - off
    return StrV(f"ok {t} {nanos} {json.loads(str(t_iso(t, nanos)))}")


def t_dur_iso(n):
    total, frac = divmod(n, 10**9)
    days, h, m, s = total // 86400, total // 3600 % 24, total // 60 % 60, total % 60
    out = "P"
    if days:
        out += f"{days}D"
    if h or m or s or frac or not days:
        out += "T"
        if h:
            out += f"{h}H"
        if m:
            out += f"{m}M"
        if s or frac or (not h and not m):
            out += f"{s}{_frac(frac)}S"
    return out


def register_time(m):
    secs = [0, -1, 1763018465, -62135596800, -62167219200, 253402300799, 951825600, 951868800,
            4107542400, -2208988800, 68169600, 1709208000, 2147483647, -2147483648]
    m.CASE["std_time"] = [
        ("iso", lambda s, n: t_iso(s, n), [[s, n] for s in secs[2:12] for n in (0,)] +
         [[1763018465, 5000000], [0, 1], [0, 999999999], [951825600, 120000000]]),
        ("civil", lambda s: StrV("%d %d %d %d %d %d %d" % _civil(s)),
         [[s] for s in secs + [-100000000000, 100000000000, -62167219201, -(1 << 63), (1 << 63) - 1]]),
        # SPEC-v3 §17.6: any I64 second count, the ends of the range included
        ("back", lambda s: t_unix(*_civil(s)[:6]),
         [[s] for s in [-(1 << 63), -(1 << 63) + 1, -(1 << 63) + 86399, -(1 << 63) + 86400,
                        -9223372036854700000, -86401, -86400, -1, 0, 86399, (1 << 63) - 86400,
                        (1 << 63) - 1]]),
        ("unix", t_unix, [[2000, 2, 29, 12, 0, 0], [1970, 1, 1, 0, 0, 0], [1, 1, 1, 0, 0, 0], [0, 3, 1, 0, 0, 0],
                          [-1, 12, 31, 23, 59, 59], [9999, 12, 31, 23, 59, 59], [2100, 3, 1, 0, 0, 0],
                          [-4713, 11, 24, 12, 0, 0]]),
        ("parse", lambda s: t_parse(s),
         [[js(t)] for t in ["2026-11-13T07:21:05.123+05:30", "2023-02-29T00:00:00Z", "2024-02-29T23:59:59Z",
                            "1970-01-01T00:00:00Z", "1970-01-01 00:00:00-00:01", "0000-01-01T00:00:00+00:00",
                            "9999-12-31T23:59:59.999999999Z", "2026-13-01T00:00:00Z", "2026-11-31T00:00:00Z",
                            "2026-11-13T24:00:00Z", "2026-11-13T07:60:00Z", "2026-11-13T07:00:60Z",
                            "2026-11-13T07:21:05", "2026-11-13T07:21:05.Z", "2026-11-13T07:21:05Zx",
                            "2026-11-13t07:21:05z", "", "2026", "2026-11-13T07:21:05+5:30",
                            "2026-11-13T07:21:05.1234567891Z"]]),
        ("dur", lambda n: StrV(f"{t_dur_iso(n)} {n // 10**9} {n // 10**6} {n % 10**9}"),
         [[0], [1], [1500000000], [60 * 10**9], [3600 * 10**9], [86400 * 10**9], [93784500000000],
          [M64], [90061001000000]]),
        ("between", lambda a, b, c: StrV(f"{max(0, b - a)} {max(0, max(0, b - a) + c * 10**6 - 10**9)} {c * 1000}"),
         [[5, 3, 7], [3, 5, 2000], [0, 10**12, 0], [10, 10, 1000]]),
        ("laws", lambda t, n: 3, [[0, 0], [-77777777777, 123456789], [(1 << 63) - 1, 4294967295],
                                  [-(1 << 63), 1], [253402300799, 999999999]]),
    ]
