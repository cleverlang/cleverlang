"""Expected values of tests/cases/std_hash*.clvr and std_hashmap*.clvr (SPEC-v3 §17.11):
an independent model of lib/std/hash.clvr and lib/std/hashmap.clvr. SipHash is checked against
the published vectors below (copied from the SipHash reference implementation's vectors.h,
`vectors_sip64`, and from Rust's `library/coretests/tests/hash/sip.rs`, `test_siphash_1_3`;
key 00..0f, message i = bytes 00..i-1, each vector the output's little-endian bytes); the
maps are checked against Python's dict and set.

Loaded by tools/gen_case_expects.py, which calls `register`.
"""

M64 = (1 << 64) - 1

SIP24_VECTORS = [
    "310e0edd47db6f72", "fd67dc93c539f874", "5a4fa9d909806c0d", "2d7efbd796666785",
    "b7877127e09427cf", "8da699cd64557618", "cee3fe586e46c9cb", "37d1018bf50002ab",
    "6224939a79f5f593", "b0e4a90bdf82009e", "f3b9dd94c5bb5d7a", "a7ad6b22462fb3f4",
    "fbe50e86bc8f1e75", "903d84c02756ea14", "eef27a8e90ca23f7", "e545be4961ca29a1",
    "db9bc2577fcc2a3f", "9447be2cf5e99a69", "9cd38d96f0b3c14b", "bd6179a71dc96dbb",
    "98eea21af25cd6be", "c7673b2eb0cbf2d0", "883ea3e395675393", "c8ce5ccd8c030ca8",
    "94af49f6c650adb8", "eab8858ade92e1bc", "f315bb5bb835d817", "adcf6b0763612e2f",
    "a5c91da7acaa4dde", "716595876650a2a6", "28ef495c53a387ad", "42c341d8fa92d832",
    "ce7cf2722f512771", "e37859f94623f3a7", "381205bb1ab0e012", "ae97a10fd434e015",
    "b4a31508beff4d31", "81396229f0907902", "4d0cf49ee5d4dcca", "5c73336a76d8bf9a",
    "d0a704536ba93e0e", "925958fcd6420cad", "a915c29bc8067318", "952b79f3bc0aa6d4",
    "f21df2e41d4535f9", "87577519048f53a9", "10a56cf5dfcd9adb", "eb75095ccd986cd0",
    "51a9cb9ecba312e6", "96afadfc2ce666c7", "72fe52975a4364ee", "5a1645b276d592a1",
    "b274cb8ebf87870a", "6f9bb4203de7b381", "eaecb2a30b22a87f", "9924a43cc1315724",
    "bd838d3aafbf8db7", "0b1a2a3265d51aea", "135079a3231ce660", "932b2846e4d70666",
    "e1915f5cb1eca46c", "f325965ca16d629f", "575ff28e60381be5", "724506eb4c328a95",
]

SIP13_VECTORS = [
    "dcc40f055801acab", "93ca577df39bf4c9", "4dd4c74d029bcb82", "fbf7dde7b80af88b",
    "2883d388605775cf", "673b53492fd5f9de", "a7229fc5502b0dc5", "4011b19b987d92d3",
    "8e9a298d11959036", "e43d066cb38ea425", "7f09ff92ee85de79", "52c34df9c118c170",
    "a2d9b457b184a378", "a7ff29120c766f30", "345df9c011a15a60", "5699512a6dd820d3",
    "668b907d1add4fcc", "0cd8db639068f29c", "3ee673b49c38fc8f", "1c7d298de59d1ff2",
    "40e0cca6462fdcc0", "44f8452bfeab92b9", "2e8720a39b7bfe7f", "23c1e6da7f0e5a52",
    "8c9c3467b2ae64f4", "79095b702859cd45", "a51399cae3353e3a", "353bde4a4ec71da9",
    "0dd06cef02ed0bfb", "f4e1b14ab43cd988", "63e6c543d6110f54", "bcd1218c1fdd7023",
    "0db6a7166c7b1581", "bff98f7ae5b9544d", "3e752a1f78129f75", "916b18bfbea3a1ce",
    "0662a2add308f52c", "5730c3a32d1c10b6", "a1363aae9674f4b3", "9283107b54576b62",
    "3115e4993236d2c1", "44d91a3f92c17c66", "258813c8fe4f7065", "a64989c2d180f224",
    "6b87f8faed1ccac2", "9621049ffc4b16c2", "23d6b168939c6ea1", "fd14518b9c16fb49",
    "464c07dff843319f", "b386cc1224affdc6", "8f09520ad149af7e", "9a2f299d5513f31c",
    "121ff4a2dd304ac4", "d01ea74389e9fa36", "e6bcf0734cb38f31", "80e9a77036bf7aa2",
    "756d3c24dbc0bcb4", "1315b7fd52d8f823", "088a7da64d5f038f", "48f1e8b7e5d09cd8",
    "ee44a6f7bce6f4f6", "f237180fd89ac5ae", "e094664b15f6b2c3", "a8b3bbb76290199d",
]

K0 = 0x0706050403020100
K1 = 0x0F0E0D0C0B0A0908


def vec(h):
    return int.from_bytes(bytes.fromhex(h), "little")


# ---- SipHash -------------------------------------------------------------------------------

def rotl(x, b):
    return ((x << b) | (x >> (64 - b))) & M64


def siphash(k0, k1, m, c, d):
    v = [k0 ^ 0x736F6D6570736575, k1 ^ 0x646F72616E646F6D, k0 ^ 0x6C7967656E657261,
         k1 ^ 0x7465646279746573]

    def rnd():
        v[0] = (v[0] + v[1]) & M64; v[1] = rotl(v[1], 13); v[1] ^= v[0]; v[0] = rotl(v[0], 32)
        v[2] = (v[2] + v[3]) & M64; v[3] = rotl(v[3], 16); v[3] ^= v[2]
        v[0] = (v[0] + v[3]) & M64; v[3] = rotl(v[3], 21); v[3] ^= v[0]
        v[2] = (v[2] + v[1]) & M64; v[1] = rotl(v[1], 17); v[1] ^= v[2]; v[2] = rotl(v[2], 32)

    n = len(m)
    words = [int.from_bytes(m[i:i + 8], "little") for i in range(0, n - n % 8, 8)]
    words.append(int.from_bytes(m[n - n % 8:], "little") | ((n & 0xFF) << 56))
    for w in words:
        v[3] ^= w
        for _ in range(c):
            rnd()
        v[0] ^= w
    v[2] ^= 0xFF
    for _ in range(d):
        rnd()
    return v[0] ^ v[1] ^ v[2] ^ v[3]


# the model agrees with every published vector
for _i in range(64):
    assert siphash(K0, K1, bytes(range(_i)), 2, 4) == vec(SIP24_VECTORS[_i])
    assert siphash(K0, K1, bytes(range(_i)), 1, 3) == vec(SIP13_VECTORS[_i])


def sip13(stream):
    return siphash(K0, K1, stream, 1, 3)


# ---- the byte stream of each Hash impl -----------------------------------------------------

def le(x, n):
    return (x & ((1 << (8 * n)) - 1)).to_bytes(n, "little")


def text(n):
    return bytes(97 + i % 26 for i in range(n))


def msg(n):
    return bytes(i & 0xFF for i in range(n))


def bytes_stream(b):
    return le(len(b), 8) + b


# ---- the fold hash --------------------------------------------------------------------------

FOLD_K = 0xD6E8FEB86659FD93
FIN_M = 0x9E3779B97F4A7C15
DEFAULT_SEED = 0x243F6A8885A308D3


def fold_mul(a, b):
    p = a * b
    return (p & M64) ^ (p >> 64)


def fold_step(acc, x):
    return fold_mul(acc ^ x, FOLD_K)


def fin(x):
    y = ((x ^ (x >> 32)) * FIN_M) & M64
    return y ^ (y >> 29)


def unfin(z):
    y = z ^ (z >> 29) ^ (z >> 58)
    x = (y * pow(FIN_M, -1, 1 << 64)) & M64
    return x ^ (x >> 32)


# the keys of the byte path and the sponge (`HASH_LANE_K0..5`): foldhash 0.2's fixed shared
# seeds; K[0] the multiplier key, K[1..5] the lane keys
FOLD_LANE_K = [0xc0ac29b7c97c50dd, 0x3f84d5b5b5470917, 0x9216d5d98979fb1b, 0xd1310ba698dfb5ac,
               0x2ffd72dbd01adfb7, 0xb8e1afed6a267e96]


def rotr(x, r):
    r %= 64
    return ((x >> r) | (x << (64 - r))) & M64


def fold_bytes_core(a, b, K=FOLD_LANE_K):
    """foldhash's byte layout (foldhash 0.2 `write` = rotate, then hash_bytes_short or
    hash_bytes_long), with the keys K: written from foldhash's description; with foldhash's own
    keys it reproduces foldhash's outputs (checked by bench/hash/check_model.py)."""
    n = len(b)
    a = rotr(a, n)

    def ld(i):
        return int.from_bytes(b[i:i + 8], "little")

    if n <= 16:
        lo = hi = 0
        if n >= 8:
            lo, hi = ld(0), ld(n - 8)
        elif n >= 4:
            lo, hi = int.from_bytes(b[0:4], "little"), int.from_bytes(b[n - 4:n], "little")
        elif n > 0:
            lo, hi = b[0], (b[n - 1] << 8) | b[n // 2]
        return fold_mul(a ^ lo, hi ^ K[1])
    s = [a, (a + K[1]) & M64]
    o = 0
    if n > 128:
        s += [(a + K[2]) & M64, (a + K[3]) & M64]
        if n > 256:
            s += [(a + K[4]) & M64, (a + K[5]) & M64]
            while n - o > 256:
                for j in range(6):
                    s[j] = fold_mul(ld(o + 8 * j) ^ s[j], ld(o + 48 + 8 * j) ^ K[0])
                o += 96
            s[0] ^= s[4]
            s[1] ^= s[5]
        while n - o > 128:
            for j in range(4):
                s[j] = fold_mul(ld(o + 8 * j) ^ s[j], ld(o + 32 + 8 * j) ^ K[0])
            o += 64
        s[0] ^= s[2]
        s[1] ^= s[3]
    r = n - o
    for k, need in enumerate([0, 32, 64, 96]):
        if r < need:
            break
        s[0] = fold_mul(ld(o + 16 * k) ^ s[0], ld(n - 16 - 16 * k) ^ K[0])
        s[1] = fold_mul(ld(o + 8 + 16 * k) ^ s[1], ld(n - 8 - 16 * k) ^ K[0])
    return s[0] ^ s[1]


class Fold:
    """FoldHasher, as foldhash 0.2's fast hasher: integer words packed into a 128-bit sponge
    (folded into the accumulator by one multiply when the next word would not fit, and by
    `finish`); a byte string by `fold_bytes_core`; no finalizer beyond the sponge."""

    def __init__(self, seed, keys=FOLD_LANE_K):
        self.acc, self.sponge, self.bits, self.keys = seed, 0, 0, keys

    def fold_sponge(self):
        return fold_mul((self.sponge & M64) ^ self.acc, (self.sponge >> 64) ^ self.keys[0])

    def word(self, x, n=8):
        w = 8 * min(n, 8)
        v = x & ((1 << w) - 1)
        if self.bits + w > 128:
            self.acc, self.sponge, self.bits = self.fold_sponge(), v, w
        else:
            self.sponge |= v << self.bits
            self.bits += w

    def bytes(self, b):
        self.acc = fold_bytes_core(self.acc, b, self.keys)

    def finish(self):
        return self.fold_sponge() if self.bits else self.acc


# every path of `fold_bytes_core`: 0..16 bytes (the three short forms), 17..128 (2, 4, 6 and
# 8 words), 129..256 (four lanes, 1 or 2 rounds), past 256 (six lanes) and the borders
FOLD_LENS = [1, 2, 3, 4, 7, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 95, 96, 97, 127, 128, 129,
             192, 193, 255, 256, 257, 352, 353, 449, 1000]


def fold_keys(seed):
    """`foldHasherOf(seed)`'s keys: foldhash's masked by `foldKeyOf(seed)` = fin(seed)."""
    return [k ^ fin(seed) for k in FOLD_LANE_K]


DEFAULT_KEY = 0x44864e3db0f4548b
assert DEFAULT_KEY == fin(DEFAULT_SEED)


def fold_u64(x, seed):
    h = Fold(seed, fold_keys(seed))
    h.word(x)
    return h.finish()


def fold_bytes(b, seed, keys=None):
    h = Fold(seed, fold_keys(seed) if keys is None else keys)
    h.word(len(b))
    h.bytes(b)
    return h.finish()


def fold_point(x, y, n, on, seed):
    h = Fold(seed, fold_keys(seed))
    h.word(x, 4)
    h.word(y, 8)
    h.word(n, 8)
    h.bytes(text(n))
    h.word(int(on), 1)
    return h.finish()


def fold_u128(x, seed, keys=None):
    h = Fold(seed, fold_keys(seed) if keys is None else keys)
    h.word(x & M64)
    h.word(x >> 64)
    return h.finish()


def sip_stream(n, w, rounds):
    # the hasher is fed in pieces; the result is the hash of the whole message
    c, d = (1, 3) if rounds == 13 else (2, 4)
    return siphash(K0, K1, msg(n), c, d)


def register_hash(m):
    vals = {
        "hashU8": ([[0], [255], [7]], lambda x: sip13(le(x, 1))),
        "hashU16": ([[0], [513], [65535]], lambda x: sip13(le(x, 2))),
        "hashU32": ([[1], [0xDEADBEEF]], lambda x: sip13(le(x, 4))),
        "hashU64": ([[0], [1], [M64], [0x0123456789ABCDEF]], lambda x: sip13(le(x, 8))),
        "hashU128": ([[0], [(1 << 128) - 1], [(5 << 64) | 9]], lambda x: sip13(le(x, 16))),
        "hashI8": ([[-1], [127], [-128]], lambda x: sip13(le(x, 1))),
        "hashI16": ([[-2], [300]], lambda x: sip13(le(x, 2))),
        "hashI32": ([[-1], [123456]], lambda x: sip13(le(x, 4))),
        "hashI64": ([[-(1 << 63)], [-5], [42]], lambda x: sip13(le(x, 8))),
        "hashI128": ([[-1], [-(1 << 127)], [12345678901234567890123]], lambda x: sip13(le(x, 16))),
        "hashBool": ([[True], [False]], lambda x: sip13(le(1 if x else 0, 1))),
    }
    calls = [("sip24", lambda n: vec(SIP24_VECTORS[n]), [[n] for n in range(64)]),
             ("sip13", lambda n: vec(SIP13_VECTORS[n]), [[n] for n in range(64)]),
             ("sipStream", sip_stream,
              [[0, 4, 13], [1, 8, 13], [9, 8, 13], [20, 4, 13], [33, 2, 24], [63, 8, 24], [7, 1, 24]] +
              [[n, w, r] for n in (4, 6, 12, 15, 40, 101) for w in (1, 2, 4) for r in (13, 24)])]
    for fn, (args, f) in vals.items():
        calls.append((fn, f, args))
    calls += [
        ("hashBytes", lambda n: sip13(bytes_stream(msg(n))), [[0], [1], [8], [17], [40]]),
        ("hashString", lambda n: sip13(bytes_stream(text(n))), [[0], [3], [26], [31]]),
        ("hashPoint", lambda x, y, n, on: sip13(le(x, 4) + le(y, 8) + bytes_stream(text(n)) + le(int(on), 1)),
         [[1, -2, 3, True], [0, 0, 0, False], [4000000000, -(1 << 63), 12, True]]),
        ("hashShape", lambda k, a, b: sip13(le(k, 8) + (b"" if k == 0 else le(a * 300, 2) if k == 1 else le(a, 1) + le(b, 1))),
         [[0, 0, 0], [1, 2, 3], [1, 200, 0], [2, 7, 9], [2, 9, 7]]),
        ("foldPoint", fold_point, [[1, -2, 3, True, 5], [0, 0, 0, False, DEFAULT_SEED],
                                   [4000000000, -(1 << 63), 12, True, 7], [7, 9, 40, False, 7]]),
        ("foldU64", fold_u64, [[0, 0], [5, 1], [M64, DEFAULT_SEED], [12345, 99]]),
        ("foldBytes", lambda n, s: fold_bytes(msg(n), s), [[0, 1], [5, 1], [8, 7], [23, DEFAULT_SEED]] +
         [[n, 3] for n in FOLD_LENS]),
        ("foldU128", fold_u128, [[0, 3], [(1 << 128) - 1, 3]]),
        ("foldString", lambda n, s: fold_bytes(text(n), s), [[0, 2], [11, 2]]),
        # an explicit key mask; mask 0 is foldhash's FixedState (check_model.py checks the model
        # with those keys against foldhash itself)
        ("foldU128Keyed", lambda x, s, k: fold_u128(x, s, [c ^ k for c in FOLD_LANE_K]),
         [[(5 << 64) | 9, 3, 0], [(5 << 64) | 9, 3, 77], [FOLD_LANE_K[0] << 64 | 1, 3, 0]]),
        ("foldBytesKeyed", lambda n, s, k: fold_bytes(msg(n), s, [c ^ k for c in FOLD_LANE_K]),
         [[n, 3, k] for n in (5, 16, 100, 300) for k in (0, 1 << 63)]),
        ("defaultKey", lambda: True, [[]]),
        # the key families that make a key-side factor 0 under public keys: a U128 whose high
        # word is HASH_LANE_K0, a U128 whose low word is hashMapOf's seed (zero under that seed,
        # here under others), a 16-byte string ending in HASH_LANE_K1; `n` of each under `seed`
        # give n distinct hashes
        # (as d1 * 10^6 + d2 * 10^3 + d3)
        ("zeroFamilies", lambda seed, n: sum(10 ** (6 - 3 * j) * len(set(f(i) for i in range(1, n + 1)))
                                             for j, f in enumerate([
            lambda i: fold_u128(i | (FOLD_LANE_K[0] << 64), seed),
            lambda i: fold_u128(DEFAULT_SEED | (i << 64), seed),
            lambda i: fold_bytes(le(i, 8) + le(FOLD_LANE_K[1], 8), seed)])),
         [[777, 300], [99999999, 300], [DEFAULT_SEED ^ 1, 300]]),
        ("fin", fin, [[0], [1], [M64], [0x8000000000000000], [0x0123456789ABCDEF]]),
        ("unfin", unfin, [[0], [1], [M64], [fin(0x0123456789ABCDEF)]]),
        ("finRoundTrip", lambda x: unfin(fin(x)) == x and fin(unfin(x)) == x, [[0], [77], [M64], [1 << 40]]),
    ]
    m.CASE["std_hash"] = calls


# ---- HashMap and HashSet against dict and set --------------------------------------------------

NONE = 999999999
GOLD = 0x9E3779B97F4A7C15


def lcg(x):
    return (x * 6364136223846793005 + 1442695040888963407) & M64


def mix(k, v):
    return fold_mul(k ^ GOLD, v | 1)


def churn(ops, keys, seed, mode):
    m, x, d = {}, seed, 0
    for i in range(ops):
        x = lcg(x)
        op, k = (x >> 60) % 4, (x >> 20) % keys
        if op < 2:
            r = m.get(k, NONE)
            m[k] = i
        elif op == 2:
            r = m.pop(k, NONE)
        else:
            r = m.get(k, NONE)
        d = (d * 1000003 + r) & M64
    s = sum(mix(k, v) for k, v in m.items()) & M64
    return d ^ s ^ ((len(m) << 48) & M64)


def collide(n):
    m = {}
    for i in range(n):
        m[(i * 31) & M64] = i
    for i in range(n // 2):
        m.pop((2 * i * 31) & M64, None)
    for i in range(n // 4):
        m[(i * 31) & M64] = 1000 + i
    d = len(m)
    for i in range(n + 3):
        d = (d * 1000003 + m.get((i * 31) & M64, NONE)) & M64
    return d


def groups_for(n):
    # groups of 16 slots, 14 items each before growth (7/8)
    g = 1
    while 14 * g < n:
        g *= 2
    return g


def growth(n):
    g = groups_for(n) if n > 0 else 0
    return ((((n * 1000000 + 14 * g) * 1000000) + 16 * g) * 10 + 1) & M64


def shrink(n, keep):
    # insertions only: the table has groups_for(n) groups (none for n == 0); each removal
    # that leaves fewer items than groups (and more than one group) rebuilds it at
    # groups_for(2 * items) groups; tombstones only ever rebuild a table at its own size
    g = groups_for(n) if n > 0 else 0
    items = n
    for _ in range(keep, n):
        items -= 1
        if g > 1 and items < g:
            g = groups_for(2 * items)
    # the alternation: never more than 7/16 + 1 item full after a shrink, never below 1/16
    # (a shrink leaves more than 7/32), so no resize
    return ((items * 1000000 + 16 * g) * 1000000 + 0) * 10 + 1


def key_text(i):
    b, x = [107], i
    for _ in range(1 + i % 7):
        b.append(97 + x % 26)
        x //= 26
    return bytes(b)


def strings(n):
    m = {}
    for i in range(n):
        m[key_text(i)] = key_text(3 * i)
    for i in range(n // 3):
        m.pop(key_text(3 * i), None)
    d = len(m)
    for i in range(n + 5):
        v = m.get(key_text(i))
        r = NONE if v is None else len(v) + (1000 if v == key_text(3 * i) else 0)
        d = (d * 1000003 + r) & M64
    return d


def bytes_keys(n):
    m = {}
    for i in range(n):
        k = key_text(i % 50)
        m[k] = m.get(k, 0) + 1
    d = len(m)
    for i in range(60):
        d = (d * 1000003 + m.get(key_text(i), NONE)) & M64
    return d


def records(n):
    m = {}
    for i in range(n):
        p = (i % 13 - 6, i % 7)
        m.setdefault(p, []).append(i)
    d = len(m)
    for a in range(13):
        for c in range(7):
            b = m.get((a - 6, c), [])
            s = len(b)
            for x in b:
                s = (s * 31 + x) & M64
            d = (d * 1000003 + s) & M64
    return d


def set_churn(ops, keys, seed):
    st, x, d = set(), seed, 0
    for _ in range(ops):
        x = lcg(x)
        op, k = (x >> 61) % 3, (x >> 20) % keys
        if op == 0:
            r = k not in st
            st.add(k)
        elif op == 1:
            r = k in st
            st.discard(k)
        else:
            r = k in st
        d = (d * 3 + int(r)) & M64
    t = sum(mix(k, 1) for k in st) & M64
    return d ^ t ^ ((len(st) << 50) & M64)


def surface(n):
    m = {i: i for i in range(n)}
    hits = 0
    for i in range(n + 10):
        if i in m:
            m[i] = (m[i] * 2 + 1) & M64
            hits += 1
    g = 0
    for i in range(n + 10):
        g = (g + m.setdefault(i, 7)) & M64
    m = {k: v for k, v in m.items() if k % 3 != 0}
    after_retain = len(m)
    s = sum(mix(k, v) for k, v in m.items()) & M64
    x = ((((hits * 1000 + g) * 1000 + after_retain) * 1000 + 0) & M64) ^ s
    return (x + 50 + (1 << 60)) & M64


def lists(n):
    s = sum(mix((i * 7) & M64, i) for i in range(n)) & M64
    return (s + 1 + 4 + (n << 40)) & M64


def register_map(m):
    m.CASE["std_hashmap"] = [
        ("churn", churn, [[200, 30, 1, 0], [2000, 100, 2, 0], [2000, 100, 3, 1], [1500, 50, 4, 2],
                          [5000, 2000, 5, 0], [3000, 3000, 6, 2]]),
        ("collide", collide, [[0], [1], [40], [200]]),
        ("growth", growth, [[0], [1], [14], [15], [112], [113], [1000], [5000]]),
        ("shrink", shrink, [[1, 0], [15, 1], [100, 3], [1000, 10], [5000, 100], [5000, 4000],
                            [20000, 0], [20000, 1500]]),
        ("strings", strings, [[0], [30], [300]]),
        ("bytesKeys", bytes_keys, [[0], [120], [500]]),
        ("records", records, [[0], [50], [300]]),
        ("setChurn", set_churn, [[200, 20, 3], [3000, 500, 4]]),
        ("surface", surface, [[0], [30], [200]]),
        ("lists", lists, [[0], [20], [100]]),
        ("laws", lambda n, s, k: True, [[0, 1, 3], [50, 3, 7], [200, 5, 60]]),
    ]


def slots_digest(d):
    a = 0
    for k, v in d.items():
        a = (a + (((k * 1000003) & M64) ^ v)) & M64
    return (a + (len(d) << 48)) & M64


def peek_slots(n):
    return slots_digest({7: 5})


def peek_fresh(k):
    return slots_digest({k: 9})


def peek_grown(n):
    d = {(i * 7) & M64: i for i in range(n)}
    for i in range(n // 2):
        d.pop((i * 7) & M64, None)
    return slots_digest(d)


def peek_cleared(n):
    return slots_digest({(i + 100) & M64: (i * 3) & M64 for i in range(n)})


def register_slots(m):
    m.CASE["hashmap_slots_hidden"] = [
        ("peekSlots", peek_slots, [[0], [6], [40]]),
        ("peekFresh", peek_fresh, [[0], [3], [12345]]),
        ("peekGrown", peek_grown, [[30], [200], [3000]]),
        ("peekCleared", peek_cleared, [[0], [9], [700]]),
    ]


def register(m):
    register_hash(m)
    register_map(m)
    register_slots(m)
