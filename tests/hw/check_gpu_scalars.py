#!/usr/bin/env python3
"""Check native half conversion and packed arithmetic against their reference bodies."""
import ctypes as c
import os
from pathlib import Path
import platform
from random import Random
from struct import pack, unpack
import subprocess
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[2]
CLEVER = os.environ.get("CLEVER_BIN", ROOT / ".lake/build/bin/clever")
CC = os.environ.get("CC", "cc")
U16, U32, U64 = c.c_uint16, c.c_uint32, c.c_uint64
MASK = 0xffffffff


def build(directory, source, reference_flags=()):
    generated = directory / f"{source.stem}.c"
    subprocess.run([CLEVER, "c", source, "-o", generated], check=True)
    native = ["-march=native"] if platform.machine() in ("x86_64", "AMD64") else []
    libraries = []
    for label, extra in [("native", []), ("reference", ["-DCLEVER_NO_HW", *reference_flags])]:
        path = directory / f"{source.stem}-{label}.so"
        subprocess.run([CC, "-O2", "-fPIC", "-shared", *native, *extra, "-DCLEVER_HW_REPORT",
                        generated, "-o", path], check=True)
        libraries.append(c.CDLL(str(path)))
    return libraries


def call(library, name, length, *inputs):
    fn = getattr(library, name)
    fn.argtypes = [t for _ in range(1 + len(inputs)) for t in (c.c_void_p, U64)]
    fn.restype = None
    result = (U32 * length)()
    fn(result, length, *(v for inp in inputs for v in (inp, len(inp))))
    return result[:]


def signed_bytes(word):
    return [((word >> shift) & 127) - ((word >> shift) & 128) for shift in (0, 8, 16, 24)]


def unsigned_bytes(word):
    return [(word >> shift) & 255 for shift in (0, 8, 16, 24)]


def f32_bits(x):
    return unpack("<I", pack("<f", x))[0]


def bits_f32(x):
    return unpack("<f", pack("<I", x))[0]


def check_scaled_i32(path, rng):
    inf = float("inf")
    cases = [
        ([-8388610.0] * 8, [8388609] * 8, bits_f32(0x3f800001), -0.0),
        ([-0.0] * 8, [0, 1, -1, 2147483647, -2147483648, 16777215, 16777216, 16777217],
         -0.0, bits_f32(1)),
        ([inf, -inf, bits_f32(0xffd40000), 0.0, 0.0, -0.0, 13.0, -25.0],
         [-1, 1, 0, 1, 1, 0, 2, -2], inf, bits_f32(0x7fe12345)),
    ]
    for _ in range(4096):
        sums = [rng.uniform(-2**32, 2**32) for _ in range(8)]
        terms = [rng.randint(-2**31, 2**31 - 1) for _ in range(8)]
        cases.append((sums, terms, rng.uniform(-8, 8), rng.uniform(-8, 8)))

    sums, terms, scales, expected = [], [], [], []
    for accs, ints, low, high in cases:
        scales.extend((f32_bits(low), f32_bits(high)))
        for acc, term, scale in zip(accs, ints, [low] * 4 + [high] * 4):
            sums.append(f32_bits(acc))
            terms.append(term & MASK)
            product = bits_f32(f32_bits(bits_f32(f32_bits(scale)) * bits_f32(f32_bits(term))))
            added = bits_f32(f32_bits(acc)) + product
            expected.append(0x7fc00000 if added != added else f32_bits(added))

    inputs = [(U32 * len(values))(*values) for values in (sums, terms, scales)]
    for library in build(path, ROOT / "tests/hw/scaled_i32.clv", reference_flags=("-ffp-contract=off",)):
        assert call(library, "addScaledI32Rows", len(expected), *inputs) == expected
    print(f"addScaledI32x8 matched separate F32 rounding on {len(expected):,} lanes")


def check_biased_i32(path, rng):
    def round_f32(value):
        return bits_f32(f32_bits(value))

    above_one = bits_f32(0x3f800001)
    inf = float("inf")
    cases = [
        ([(0.0, 8388609, above_one, 8388610.0)] * 16, 1.0),
        ([(-8388610.0, 8388609, 1.0, 0.0)] * 16, above_one),
        ([(-0.0, -1, 0.0, 0.0), (-0.0, 1, bits_f32(1), 0.0),
          (0.0, 0, inf, 0.0), (0.0, 1, 1.0, bits_f32(0xffd40000))] * 4, 0.125),
    ]
    for _ in range(2048):
        lanes = [(rng.uniform(-2**32, 2**32), rng.randint(-2**31, 2**31 - 1),
                  rng.uniform(-8, 8), rng.uniform(-256, 256)) for _ in range(16)]
        cases.append((lanes, rng.uniform(-8, 8)))

    sums, terms, scales, biases, weights, expected = [], [], [], [], [], []
    for lanes, weight in cases:
        weights.append(f32_bits(weight))
        for acc, term, scale, bias in lanes:
            sums.append(f32_bits(acc))
            terms.append(term & MASK)
            scales.append(f32_bits(scale))
            biases.append(f32_bits(bias))
            product = round_f32(round_f32(term) * round_f32(scale))
            adjusted = round_f32(product - round_f32(bias))
            added = round_f32(acc) + round_f32(round_f32(weight) * adjusted)
            expected.append(0x7fc00000 if added != added else f32_bits(added))

    inputs = [(U32 * len(v))(*v) for v in (sums, terms, scales, biases, weights)]
    for library in build(path, ROOT / "tests/hw/biased_i32.clv", reference_flags=("-ffp-contract=off",)):
        assert call(library, "accumulateBiasedI32Rows", len(expected), *inputs) == expected
    print(f"accumulateBiasedI32x16 matched separate F32 rounding on {len(expected):,} lanes")


def check_scaled_f16(path, rng):
    def half_value(bits):
        return unpack("<e", pack("<H", bits))[0]

    def round_f32(value):
        return bits_f32(f32_bits(value))

    weight = bits_f32(0x3f800001)
    half = unpack("<H", pack("<e", 129.0))[0]
    cases = [(list(range(base, base + 16)), [0.0] * 16, 1.0) for base in range(0, 65536, 16)]
    cases.extend((
        ([half] * 16, [-round_f32(129.0 * weight)] * 16, weight),
        ([0x0000, 0x8000, 0x0001, 0x8001] * 4, [-0.0] * 16, -0.0),
        ([0x0000, 0x7c00, 0xfc00, 0x7d00] * 4, [0.0] * 16, float("inf")),
    ))
    for _ in range(2048):
        encoded = [rng.getrandbits(16) for _ in range(16)]
        sums = [rng.uniform(-65536.0, 65536.0) for _ in range(16)]
        cases.append((encoded, sums, rng.uniform(-8, 8)))

    sums, packed, scales, expected, coefficients, products = [], [], [], [], [], []
    for encoded, before, scale in cases:
        scales.append(f32_bits(scale))
        packed.extend(lo | (hi << 16) for lo, hi in zip(encoded[::2], encoded[1::2]))
        for bits, acc, coeff in zip(encoded, before, [scale, -scale, 0.5 * scale, 0.0] * 4):
            sums.append(f32_bits(acc))
            product = round_f32(half_value(bits) * round_f32(scale))
            added = round_f32(acc) + product
            expected.append(0x7fc00000 if added != added else f32_bits(added))
            coefficients.append(f32_bits(coeff))
            product = round_f32(half_value(bits) * round_f32(coeff))
            added = round_f32(acc) + product
            products.append(0x7fc00000 if added != added else f32_bits(added))

    before, values, broadcast, lane_scales = [(U32 * len(v))(*v) for v in (sums, packed, scales, coefficients)]
    for library in build(path, ROOT / "tests/hw/scaled_f16.clv", reference_flags=("-ffp-contract=off",)):
        assert call(library, "accumulateF16Rows", len(expected), before, values, broadcast) == expected
        assert call(library, "accumulateF16ProductRows", len(products), before, values, lane_scales) == products
    print(f"accumulateScaledF16x16 matched separate F32 rounding on {len(expected):,} lanes")
    print(f"accumulateF16F32x16 matched separate F32 rounding on {len(products):,} lanes")


with TemporaryDirectory() as work:
    path = Path(work)
    halves = (U16 * 65536)(*range(65536))
    hw, reference = build(path, ROOT / "tests/cases/gpu_half.clv")
    assert call(hw, "fromHalf", len(halves), halves) == call(reference, "fromHalf", len(halves), halves)
    print("f16ToF32 matched all 65,536 encodings, including signed zeros and NaN payloads")

    rng = Random(323)
    edge = [0, 1, 127, 128, 255]
    packed = [sum(byte << shift for shift in (0, 8, 16, 24)) for byte in edge]
    records = [(a, b, acc) for a in packed for b in packed for acc in (0, 0x7fffffff, 0x80000000, MASK)]
    records.extend(tuple(rng.getrandbits(32) for _ in range(3)) for _ in range(100000))
    inputs = [(U32 * len(records))(*values) for values in zip(*records)]
    expected = [(acc + sum(x * y for x, y in zip(signed_bytes(a), signed_bytes(b)))) & MASK
                for a, b, acc in records]
    hw, reference = build(path, ROOT / "tests/cases/gpu_dp4a.clv")
    for library in (hw, reference):
        assert call(library, "dp4aK", len(records), *inputs) == expected
    print(f"dp4a matched the signed wrapping dot product on {len(records):,} inputs")

    records.extend(records[:(-len(records)) % 16])
    inputs = [(U32 * len(records))(*values) for values in zip(*records)]
    expected = [(acc + sum(x * y for x, y in zip(unsigned_bytes(a), signed_bytes(b)))) & MASK
                for a, b, acc in records]
    hw, reference = build(path, ROOT / "tests/hw/dot_u8_i8.clv")
    for library in (hw, reference):
        assert call(library, "dotU8I8Rows", len(records), *inputs) == expected
    print(f"dotU8I8x16 matched the unsigned-by-signed wrapping dot product on {len(records):,} lanes")

    check_scaled_i32(path, rng)
    check_biased_i32(path, rng)
    check_scaled_f16(path, rng)
