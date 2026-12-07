#!/usr/bin/env python3
"""Expected outputs for lib/crypto/blake2b.clvr (BLAKE2b, RFC 7693).

  python3 tests/models/crypto/blake2b_ref.py expect     # tests/crypto/blake2b.expect (every target)
  python3 tests/models/crypto/blake2b_ref.py native     # tests/crypto/blake2b.native.expect (C, wasm)
  python3 tests/models/crypto/blake2b_ref.py write      # write both files
  python3 tests/models/crypto/blake2b_ref.py consts     # the IV and SIGMA tables are RFC 7693's

The model is RFC 7693's pseudocode (§3), written out below; it must reproduce the RFC's
published values (Appendix A, "abc"; Appendix E, the self-test's hash of 48 digests) and
agree with Python's hashlib on every call before anything is printed. Nothing here comes
from Clever.
"""
import hashlib
import os
import random
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = next(p for p in __import__("pathlib").Path(__file__).resolve().parents
            if (p / "lakefile.toml").exists()).as_posix()
CRYPTO = os.path.join(ROOT, "tests", "crypto")
VECTORS = os.path.join(ROOT, "tests", "vectors", "crypto")
M64 = (1 << 64) - 1

# RFC 7693 §2.6 and §2.7
IV = [0x6A09E667F3BCC908, 0xBB67AE8584CAA73B, 0x3C6EF372FE94F82B, 0xA54FF53A5F1D36F1,
      0x510E527FADE682D1, 0x9B05688C2B3E6C1F, 0x1F83D9ABFB41BD6B, 0x5BE0CD19137E2179]
SIGMA = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
]

ABC_512 = ("ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d1"
           "7d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923")
SELFTEST = "c23a7800d98123bd10f506c61e29da5603d763b8bbad2e737f5e765a7bccd475"
PRE = "precondition failed"


def rotr(x, n):
    return ((x >> n) | (x << (64 - n))) & M64


def g(v, a, b, c, d, x, y):
    v[a] = (v[a] + v[b] + x) & M64
    v[d] = rotr(v[d] ^ v[a], 32)
    v[c] = (v[c] + v[d]) & M64
    v[b] = rotr(v[b] ^ v[c], 24)
    v[a] = (v[a] + v[b] + y) & M64
    v[d] = rotr(v[d] ^ v[a], 16)
    v[c] = (v[c] + v[d]) & M64
    v[b] = rotr(v[b] ^ v[c], 63)


def f(h, m, t, last):
    v = h[:] + IV[:]
    v[12] ^= t & M64
    v[13] ^= t >> 64
    if last:
        v[14] ^= M64
    for i in range(12):
        s = SIGMA[i % 10]
        g(v, 0, 4, 8, 12, m[s[0]], m[s[1]])
        g(v, 1, 5, 9, 13, m[s[2]], m[s[3]])
        g(v, 2, 6, 10, 14, m[s[4]], m[s[5]])
        g(v, 3, 7, 11, 15, m[s[6]], m[s[7]])
        g(v, 0, 5, 10, 15, m[s[8]], m[s[9]])
        g(v, 1, 6, 11, 12, m[s[10]], m[s[11]])
        g(v, 2, 7, 8, 13, m[s[12]], m[s[13]])
        g(v, 3, 4, 9, 14, m[s[14]], m[s[15]])
    return [h[i] ^ v[i] ^ v[i + 8] for i in range(8)]


def blake2b(msg, nn, key=b""):
    """RFC 7693 §3.3, BLAKE2b(d[0..dd-1], ll, kk, nn)."""
    kk, ll = len(key), len(msg)
    h = IV[:]
    h[0] ^= 0x01010000 ^ (kk << 8) ^ nn
    blocks = []
    if kk > 0:
        blocks.append(key + bytes(128 - kk))
    blocks += [msg[i:i + 128] for i in range(0, ll, 128)]
    if not blocks:
        blocks = [b""]
    blocks = [b + bytes(128 - len(b)) for b in blocks]
    dd = len(blocks)
    for i in range(dd - 1):
        h = f(h, [int.from_bytes(blocks[i][8 * j:8 * j + 8], "little") for j in range(16)],
              (i + 1) * 128, False)
    t = ll + 128 if kk > 0 else ll
    h = f(h, [int.from_bytes(blocks[-1][8 * j:8 * j + 8], "little") for j in range(16)], t, True)
    return b"".join(x.to_bytes(8, "little") for x in h)[:nn]


def checked(msg, nn, key=b""):
    """The model, cross-checked with hashlib."""
    d = blake2b(msg, nn, key)
    assert d == hashlib.blake2b(msg, digest_size=nn, key=key).digest(), (len(msg), nn, len(key))
    return d


def seq(n, seed):
    """RFC 7693 Appendix E, selftest_seq."""
    a, b, out = (0xDEAD4BAD * seed) & 0xFFFFFFFF, 1, bytearray()
    for _ in range(n):
        t = (a + b) & 0xFFFFFFFF
        a, b = b, t
        out.append((t >> 24) & 0xFF)
    return bytes(out)


def selftest():
    acc = b""
    for outlen in (20, 32, 48, 64):
        for inlen in (0, 3, 128, 129, 255, 1024):
            m = seq(inlen, inlen)
            acc += checked(m, outlen)
            acc += checked(m, outlen, seq(outlen, outlen))
    return checked(acc, 32)


def check_published():
    assert blake2b(b"abc", 64).hex() == ABC_512, "RFC 7693 Appendix A"
    assert selftest().hex() == SELFTEST, "RFC 7693 Appendix E"


def lst(b):
    return "[" + ",".join(map(str, b)) + "]"


def hx(b):
    return 'x"' + b.hex() + '"'


def arr(b):
    return "[" + ", ".join(map(str, b)) + "]"


def expect_lines():
    check_published()
    rnd = random.Random(7693)
    out = []

    def call(head, text):
        out.append(">>> " + head)
        out.append(text)

    abc = b"abc"
    call(f"blake2b {lst(abc)} 64", hx(checked(abc, 64)))
    for n in (0, 1, 3, 111, 127, 128, 129, 255, 256, 257):
        msg = bytes(rnd.randrange(256) for _ in range(n))
        for nn in (64, 32, 20, 1):
            call(f"blake2b {lst(msg)} {nn}", hx(checked(msg, nn)))
    for kk in (1, 32, 64):
        key = bytes(rnd.randrange(256) for _ in range(kk))
        for n in (0, 3, 128, 200):
            msg = bytes(rnd.randrange(256) for _ in range(n))
            call(f"blake2bKeyed {lst(key)} {lst(msg)} 64", hx(checked(msg, 64, key)))
    for n in (0, 3, 130):
        msg = bytes(rnd.randrange(256) for _ in range(n))
        call(f"blake2bOwned {lst(msg)} 48", hx(checked(msg, 48)))
        call(f"blake2b512 {arr(bytes(64)).replace(' ', '')} {lst(msg)}",
             "()\nout = " + arr(checked(msg, 64)))
    call("selftest", hx(selftest()))
    call("blake2bSeq 1000 64", hx(checked(seq(1000, 1000), 64)))
    # the contract: a digest of 1..64 bytes, a key of at most 64 bytes
    call(f"blake2b {lst(abc)} 0", "trap: " + PRE)
    call(f"blake2b {lst(abc)} 65", "trap: " + PRE)
    call(f"blake2bKeyed {lst(bytes(65))} {lst(abc)} 32", "trap: " + PRE)
    return out


def native_lines():
    check_published()
    rnd = random.Random(77)
    out = []
    for n in (4096, 100000, 1000000):
        out += [f">>> blake2bSeq {n} 64", hx(checked(seq(n, n & 0xFFFFFFFF), 64))]
    for _ in range(40):
        n = rnd.randrange(0, 3000)
        nn = rnd.randrange(1, 65)
        msg = bytes(rnd.randrange(256) for _ in range(n))
        if rnd.randrange(2):
            key = bytes(rnd.randrange(256) for _ in range(rnd.randrange(1, 65)))
            out += [f">>> blake2bKeyed {lst(key)} {lst(msg)} {nn}", hx(checked(msg, nn, key))]
        else:
            out += [f">>> blake2b {lst(msg)} {nn}", hx(checked(msg, nn))]
    return out


def check_consts():
    """The IV and SIGMA tables of lib/crypto/blake2b.clvr are the ones above."""
    src = open(os.path.join(ROOT, "lib", "crypto", "src", "hash", "blake2b.clvr")).read()

    def table(name):
        m = re.search(name + r":\s*Array<[^>]*>\s*=\s*\[(.*?)\]", src, re.S)
        return [int(x, 0) for x in re.findall(r"0x[0-9a-fA-F]+|\d+", m.group(1))]
    ok = table("IV") == IV and table("SIGMA") == [x for r in SIGMA + SIGMA[:2] for x in r]
    if not ok:
        print("lib/crypto/blake2b.clvr: IV or SIGMA differs from RFC 7693", file=sys.stderr)
    return ok


def main(argv):
    mode = argv[0] if argv else ""
    if mode == "expect":
        print("\n".join(expect_lines()))
    elif mode == "native":
        print("\n".join(native_lines()))
    elif mode == "write":
        for suffix, lines in ((".expect", expect_lines()), (".native.expect", native_lines())):
            path = os.path.join(CRYPTO, "blake2b" + suffix)
            open(path, "w").write("\n".join(lines) + "\n")
            print(f"wrote {os.path.relpath(path, ROOT)} "
                  f"({len([l for l in lines if l.startswith('>>>')])} calls)")
    elif mode == "consts":
        return 0 if check_consts() else 1
    else:
        print(f"usage: {sys.argv[0]} expect|native|write|consts", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
