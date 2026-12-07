#!/usr/bin/env python3
"""Expected values for lib/crypto/ed25519.clvr (SPEC-v1 §1.2 rule 5: never from Clever).

Sources:
  * RFC 8032 §7.1: the five Ed25519 vectors (tests/vectors/crypto/rfc8032_ed25519.json,
    extracted from the RFC text);
  * Project Wycheproof ed25519_test.json (tests/vectors/crypto): valid signatures and
    forgeries (s >= L, wrong R, non-canonical encodings, modified bytes, ...);
  * FIPS 180-4 SHA-512 examples "abc" and the 896-bit message, and Python's hashlib for
    every other message length;
  * cases of our own, answered by the model below.
The model is the reference code of RFC 8032 §6 on Python integers, with one change of form:
it compares the encoding of [s]B - [k]A with the first half of the signature instead of
decoding R. Both accept exactly the same signatures (an encoding is accepted by the RFC
decoder iff it is the canonical encoding of a point). The script refuses to print anything
unless the model agrees with every published vector.

  python3 tests/models/crypto/ed25519_ref.py expect   # tests/crypto/ed25519.expect (all targets)
  python3 tests/models/crypto/ed25519_ref.py native   # tests/crypto/ed25519.native.expect (C, wasm)
  python3 tests/models/crypto/ed25519_ref.py consts   # the CONSTANTS block of lib/crypto/ed25519.clvr
"""
import hashlib
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = next(p for p in __import__("pathlib").Path(__file__).resolve().parents
            if (p / "lakefile.toml").exists()).as_posix()
CRYPTO = os.path.join(ROOT, "tests", "crypto")
VECTORS = os.path.join(ROOT, "tests", "vectors", "crypto")
p = 2**255 - 19
L = 2**252 + 27742317777372353535851937790883648493


def inv(x):
    return pow(x, p - 2, p)


d = -121665 * inv(121666) % p
SQRT_M1 = pow(2, (p - 1) // 4, p)


def point_add(P, Q):
    A, B = (P[1] - P[0]) * (Q[1] - Q[0]) % p, (P[1] + P[0]) * (Q[1] + Q[0]) % p
    C, D = 2 * P[3] * Q[3] * d % p, 2 * P[2] * Q[2] % p
    E, F, G, H = B - A, D - C, D + C, B + A
    return (E * F % p, G * H % p, F * G % p, E * H % p)


def point_mul(s, P):
    Q = (0, 1, 1, 0)
    while s > 0:
        if s & 1:
            Q = point_add(Q, P)
        P = point_add(P, P)
        s >>= 1
    return Q


def recover_x(y, sign):
    if y >= p:
        return None
    x2 = (y * y - 1) * inv(d * y * y + 1) % p
    if x2 == 0:
        return None if sign else 0
    x = pow(x2, (p + 3) // 8, p)
    if (x * x - x2) % p != 0:
        x = x * SQRT_M1 % p
    if (x * x - x2) % p != 0:
        return None
    if (x & 1) != sign:
        x = p - x
    return x


G_Y = 4 * inv(5) % p
G_X = recover_x(G_Y, 0)
G = (G_X, G_Y, 1, G_X * G_Y % p)


def point_compress(P):
    zinv = inv(P[2])
    x, y = P[0] * zinv % p, P[1] * zinv % p
    return (y | ((x & 1) << 255)).to_bytes(32, "little")


def point_decompress(s):
    y = int.from_bytes(s, "little")
    sign = y >> 255
    y &= (1 << 255) - 1
    x = recover_x(y, sign)
    return None if x is None else (x, y, 1, x * y % p)


def verify(public: bytes, sig: bytes, msg: bytes) -> bool:
    assert len(public) == 32 and len(sig) == 64
    A = point_decompress(public)
    if A is None:
        return False
    s = int.from_bytes(sig[32:], "little")
    if s >= L:
        return False
    k = int.from_bytes(hashlib.sha512(sig[:32] + public + msg).digest(), "little") % L
    negA = (p - A[0], A[1], 1, (p - A[3]) % p)
    return point_compress(point_add(point_mul(s, G), point_mul(k, negA))) == sig[:32]


def rfc_verify(public, sig, msg):
    """RFC 8032 §6 exactly (decodes R); used to check the model's change of form."""
    A = point_decompress(public)
    R = point_decompress(sig[:32])
    s = int.from_bytes(sig[32:], "little")
    if A is None or R is None or s >= L:
        return False
    k = int.from_bytes(hashlib.sha512(sig[:32] + public + msg).digest(), "little") % L
    P, Q = point_mul(s, G), point_add(R, point_mul(k, A))
    return (P[0] * Q[2] - Q[0] * P[2]) % p == 0 and (P[1] * Q[2] - Q[1] * P[2]) % p == 0


def sign(secret: bytes, msg: bytes) -> bytes:
    h = hashlib.sha512(secret).digest()
    a = int.from_bytes(h[:32], "little")
    a &= (1 << 254) - 8
    a |= 1 << 254
    A = point_compress(point_mul(a, G))
    r = int.from_bytes(hashlib.sha512(h[32:] + msg).digest(), "little") % L
    Rs = point_compress(point_mul(r, G))
    k = int.from_bytes(hashlib.sha512(Rs + A + msg).digest(), "little") % L
    return A, Rs + ((r + k * a) % L).to_bytes(32, "little")


# ---------------------------------------------------------------- published vectors

H = bytes.fromhex


def rfc_vectors():
    doc = json.load(open(os.path.join(VECTORS, "rfc8032_ed25519.json")))
    return [(t["name"], H(t["secret"]), H(t["public"]), H(t["msg"]), H(t["sig"])) for t in doc["tests"]]


def wycheproof():
    """([(tcId, public, sig, msg, valid)], number of cases left out because the signature
    is not 64 bytes long: the export takes a fixed 64-byte array, so those cannot be
    passed at all).

    Cases marked `acceptable` (29: public keys of small or mixed order) are valid under
    RFC 8032 §5.1.7, which checks the equation without the cofactor and does not reject
    such keys; lib/crypto/ed25519.clvr implements exactly that, so they count as valid."""
    doc = json.load(open(os.path.join(VECTORS, "ed25519_test.json")))
    out, skipped = [], 0
    for g in doc["testGroups"]:
        pk = H(g["publicKey"]["pk"])
        for t in g["tests"]:
            sig = H(t["sig"])
            if len(sig) != 64:
                assert t["result"] == "invalid"
                skipped += 1
                continue
            if t["result"] == "acceptable":
                assert set(t["flags"]) <= {"SmallOrderPublicKey", "MixedOrderPublicKey"}
            out.append((t["tcId"], pk, sig, H(t["msg"]), t["result"] in ("valid", "acceptable")))
    return out, skipped


# FIPS 180-4 / NIST CSRC "SHA512.pdf" example values
FIPS_ABC = H("ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a"
             "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f")
FIPS_896_MSG = (b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmn"
                b"hijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu")
FIPS_896 = H("8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018"
             "501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909")


def check_model():
    assert hashlib.sha512(b"abc").digest() == FIPS_ABC
    assert hashlib.sha512(FIPS_896_MSG).digest() == FIPS_896
    for name, sk, pk, msg, sig in rfc_vectors():
        assert sign(sk, msg) == (pk, sig), f"RFC 8032 TEST {name}: signing"
        assert verify(pk, sig, msg) and rfc_verify(pk, sig, msg), f"RFC 8032 TEST {name}"
    cases, _ = wycheproof()
    for tc, pk, sig, msg, valid in cases:
        assert verify(pk, sig, msg) == valid, f"Wycheproof tcId {tc}"
        assert rfc_verify(pk, sig, msg) == valid, f"Wycheproof tcId {tc} (RFC form)"
    for pk, sig, msg in own_cases():
        assert verify(pk, sig, msg) == rfc_verify(pk, sig, msg)


# ---------------------------------------------------------------- our own cases

def own_cases():
    """[(public, sig, msg)]: valid signatures at message lengths around the SHA-512 block
    boundaries (the hash input is 64 + len bytes), and forgeries of each kind."""
    rng = random.Random(8032)
    out = []
    sk = bytes(rng.randrange(256) for _ in range(32))
    for n in [0, 1, 47, 48, 49, 63, 64, 65, 111, 112, 113, 127, 128, 129, 175, 176, 177, 191,
              192, 193, 255, 256, 257, 320, 500]:
        msg = bytes(rng.randrange(256) for _ in range(n))
        pk, sig = sign(sk, msg)
        out.append((pk, sig, msg))
    msg = b"clever"
    pk, sig = sign(sk, msg)
    s = int.from_bytes(sig[32:], "little")
    flip = lambda b, i: b[:i // 8] + bytes([b[i // 8] ^ (1 << (i % 8))]) + b[i // 8 + 1:]  # noqa: E731
    out += [(pk, flip(sig, i), msg) for i in (0, 7, 100, 255, 256, 300, 508, 511)]
    out += [(flip(pk, i), sig, msg) for i in (0, 1, 130, 254, 255)]
    out += [(pk, sig, b"Clever"), (pk, sig, b""), (pk, sig, msg + b"\0")]
    # s + L and s + 2 L encode the same scalar mod L: rejected (RFC 8032 §5.1.7)
    out += [(pk, sig[:32] + (s + k * L).to_bytes(32, "little"), msg) for k in (1, 2) if s + k * L < 2**256]
    out.append((pk, sig[:32] + L.to_bytes(32, "little"), msg))
    out.append((pk, sig[:32] + (L - 1).to_bytes(32, "little"), msg))
    out.append((pk, sig[:32] + bytes(32), msg))
    out.append((pk, bytes(64), msg))
    out.append((pk, bytes([255] * 64), msg))
    # public keys: not on the curve, non-canonical y (y >= p), x = 0 with the sign bit set,
    # the identity and the other points of small order with matching forged signatures
    small = [1, p - 1, 0, p, p + 1, 2**255 - 1,
             2707385501144840649318225287225658788936804267575313519463743609750303402022,
             55188659117513257062467267217118295137698188065244968500265048394206261417927]
    for y in small:
        for signbit in (0, 1):
            enc = ((y % 2**255) | (signbit << 255)).to_bytes(32, "little")
            out.append((enc, sig, msg))
            # R = A = a small-order point, s = 0: [0]B = R + [k]A holds whenever k A = -R
            out.append((enc, enc + bytes(32), msg))
            out.append((enc, (1).to_bytes(32, "little") + bytes(32), msg))
    for y in (2, 3, 4, 5, 7, 2**254, p - 2, p - 3):
        out.append(((y).to_bytes(32, "little"), sig, msg))
    return out


def sc_cases():
    """64-byte inputs for sc_reduce: edges of every folding step and random values."""
    rng = random.Random(252)
    xs = [0, 1, L - 1, L, L + 1, 2 * L, 2**252 - 1, 2**252, 2**253, 2**256 - 1, 2**256, 2**384,
          2**385 - 1, 2**504, 2**512 - 1, 2**512 - L, (2**512 // L) * L, (2**512 // L) * L - 1,
          2**252 * (2**260 - 1), 2**512 - 2**252]
    xs += [rng.randrange(2**512) for _ in range(40)]
    xs += [rng.randrange(2**k) for k in (60, 64, 125, 131, 252, 253, 258, 385, 448) for _ in range(2)]
    xs += [L * rng.randrange(2**259) for _ in range(6)]
    return xs


# ---------------------------------------------------------------- output

def arr(b: bytes) -> str:
    return "[" + ",".join(str(x) for x in b) + "]"


def show(b: bytes) -> str:
    return "[" + ", ".join(str(x) for x in b) + "]"


def vcall(pk, sig, msg, ok):
    return f">>> ed25519_verify {arr(pk)} {arr(sig)} {arr(msg)}\n{'true' if ok else 'false'}"


def hcall(msg):
    return f">>> ed25519Sha512 {arr(bytes(64))} {arr(msg)}\n()\nout = {show(hashlib.sha512(msg).digest())}"


def rcall(x):
    return (f">>> sc_reduce {arr(bytes(32))} {arr(x.to_bytes(64, 'little'))}\n()\n"
            f"out = {show((x % L).to_bytes(32, 'little'))}")


def sha_msgs():
    rng = random.Random(512)
    lens = [0, 1, 3, 55, 56, 64, 111, 112, 113, 127, 128, 129, 239, 240, 241, 255, 256, 257, 300, 1000]
    return [b"abc", FIPS_896_MSG] + [bytes(rng.randrange(256) for _ in range(n)) for n in lens]


def expect():
    """The calls every target runs (kept small for the interpreter and the Lean model)."""
    lines = [hcall(m) for m in sha_msgs()[:8]]
    lines += [rcall(x) for x in sc_cases()[:24]]
    for name, sk, pk, msg, sig in rfc_vectors():
        if len(msg) < 100:
            lines.append(vcall(pk, sig, msg, True))
    cases, _ = wycheproof()
    lines += [vcall(pk, sig, msg, valid) for tc, pk, sig, msg, valid in cases if tc % 12 == 1]
    lines += [vcall(pk, sig, msg, verify(pk, sig, msg)) for pk, sig, msg in own_cases()[::6]]
    return "\n".join(lines) + "\n"


def native():
    """The calls only compiled targets run: everything."""
    lines = [hcall(m) for m in sha_msgs()]
    lines += [rcall(x) for x in sc_cases()]
    lines += [vcall(pk, sig, msg, True) for _, _, pk, msg, sig in rfc_vectors()]
    cases, _ = wycheproof()
    lines += [vcall(pk, sig, msg, valid) for _, pk, sig, msg, valid in cases]
    lines += [vcall(pk, sig, msg, verify(pk, sig, msg)) for pk, sig, msg in own_cases()]
    return "\n".join(lines) + "\n"


def limbs(x):
    return [(x >> (51 * i)) & (2**51 - 1) for i in range(5)]


def consts():
    """The CONSTANTS block of lib/crypto/ed25519.clvr: curve constants as 51-bit limbs and
    the odd multiples B, 3B, ..., 127B of the base point as (y + x, y - x, 2 d x y)."""
    fe = lambda x: "[" + ", ".join(hex(v) for v in limbs(x % p)) + "]"  # noqa: E731
    def primes(n):
        ps, k = [], 2
        while len(ps) < n:
            if all(k % q for q in ps):
                ps.append(k)
            k += 1
        return ps

    def iroot(x, r):  # floor of the r-th root
        lo, hi = 0, 1 << (x.bit_length() // r + 1)
        while lo < hi:
            mid = (lo + hi + 1) // 2
            lo, hi = (mid, hi) if mid ** r <= x else (lo, mid - 1)
        return lo

    def words(vals, per):
        rows = [", ".join(f"0x{v:016x}" for v in vals[i:i + per]) for i in range(0, len(vals), per)]
        return "[" + ",\n    ".join(rows) + "]"

    # FIPS 180-4 §5.3.5 and §4.2.3: the first 64 fractional bits of the square roots of the
    # first 8 primes and of the cube roots of the first 80 primes
    iv = [iroot(q << 128, 2) & (2**64 - 1) for q in primes(8)]
    ks = [iroot(q << 192, 3) & (2**64 - 1) for q in primes(80)]
    out = ["// BEGIN CONSTANTS (generated by tests/models/crypto/ed25519_ref.py consts; do not edit)",
           "// SHA-512 initial hash value and round constants (FIPS 180-4 §5.3.5, §4.2.3)",
           f"const SHA512_IV: Array<U64, 8> =\n  {words(iv, 4)}",
           f"const SHA512_K: Array<U64, 80> =\n  {words(ks, 4)}",
           "// L = 2^252 + 27742317777372353535851937790883648493, the order of the base point,",
           "// and 2 L, as 64-bit limbs; L - 2^252 is the low two limbs of L",
           f"const SC_L: Array<U64, 4> =\n  {words([(L >> (64 * i)) & (2**64 - 1) for i in range(4)], 4)}",
           f"const SC_2L: Array<U64, 4> =\n  {words([(2 * L >> (64 * i)) & (2**64 - 1) for i in range(4)], 4)}",
           "// d = -121665 / 121666, 2 d, and sqrt(-1) = 2^((p - 1) / 4), as 51-bit limbs",
           f"const ED_D: Array<U64, 5> =\n  {fe(d)}",
           f"const ED_2D: Array<U64, 5> =\n  {fe(2 * d)}",
           f"const SQRT_M1: Array<U64, 5> =\n  {fe(SQRT_M1)}",
           "// i B for odd i = 1, 3, ..., 127 as 15 limbs each: y + x, y - x, 2 d x y (affine)",
           "const B_ODD: Array<U64, 960> = ["]
    B2 = point_add(G, G)
    P = G
    rows = []
    for i in range(64):
        zi = inv(P[2])
        x, y = P[0] * zi % p, P[1] * zi % p
        vals = limbs((y + x) % p) + limbs((y - x) % p) + limbs(2 * d * x * y % p)
        for j in range(0, 15, 5):
            rows.append("  " + ", ".join(hex(v) for v in vals[j:j + 5]))
        P = point_add(P, B2)
    out.append(",\n".join(rows) + "]")
    out.append("// END CONSTANTS")
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else ""
    if mode not in ("expect", "native", "consts"):
        sys.exit(__doc__)
    if mode == "consts":
        sys.stdout.write(consts())
    else:
        check_model()
        sys.stdout.write(expect() if mode == "expect" else native())
