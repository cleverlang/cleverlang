#!/usr/bin/env python3
"""Hardware intrinsics: the instruction against its reference (SPEC-v1 §8.4).

tests/hw/intrinsics.clv exports every intrinsic of the prelude behind a byte buffer. Its C
is built twice:

  hw     clang -O2 for a CPU with the extensions (on arm64: -march=armv8.2-a+sha2+sha3+aes),
         so each intrinsic is its instruction
  no-hw  the same with -DCLEVER_NO_HW, so each intrinsic is its reference body

Both builds run on N seeded random records per intrinsic (edge records first: all-zero,
all-one, single top bits) and must agree with each other byte for byte and with the
independent Python model below (FIPS 180-4 rounds and schedule, written from the
standard). The interpreter (`clever run`, the reference semantics) must agree on the first
INTERP records. With -DCLEVER_HW_REPORT each build prints one `#pragma message` per
intrinsic naming the arm it took; the hw build must take the instructions on arm64 and the
no-hw build must take the reference body everywhere.

  python3 tests/hw/check.py [-n 10000] [--interp 200] [--seed 0x5eed]

Exit 1 on any mismatch.
"""
import argparse
import os
import platform
import random
import re
import subprocess
import sys
import zlib

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
OUT = os.path.join(ROOT, "out", "hw")
CLEVER = os.path.join(ROOT, ".lake", "build", "bin", "clever")
ARM64 = platform.machine() in ("arm64", "aarch64")
HW_ARCH = ["-march=armv8.2-a+sha2+sha3+aes+crc+dotprod"] if ARM64 else []

# ---- FIPS 180-4 model ------------------------------------------------------------------

M32, M64 = (1 << 32) - 1, (1 << 64) - 1


def rotr(x, n, w):
    return ((x >> n) | (x << (w - n))) & ((1 << w) - 1)


def big0_256(x): return rotr(x, 2, 32) ^ rotr(x, 13, 32) ^ rotr(x, 22, 32)      # (4.4)
def big1_256(x): return rotr(x, 6, 32) ^ rotr(x, 11, 32) ^ rotr(x, 25, 32)      # (4.5)
def sml0_256(x): return rotr(x, 7, 32) ^ rotr(x, 18, 32) ^ (x >> 3)             # (4.6)
def sml1_256(x): return rotr(x, 17, 32) ^ rotr(x, 19, 32) ^ (x >> 10)           # (4.7)
def big0_512(x): return rotr(x, 28, 64) ^ rotr(x, 34, 64) ^ rotr(x, 39, 64)     # (4.10)
def big1_512(x): return rotr(x, 14, 64) ^ rotr(x, 18, 64) ^ rotr(x, 41, 64)     # (4.11)
def sml0_512(x): return rotr(x, 1, 64) ^ rotr(x, 8, 64) ^ (x >> 7)              # (4.12)
def sml1_512(x): return rotr(x, 19, 64) ^ rotr(x, 61, 64) ^ (x >> 6)            # (4.13)


def rounds(state, wks, big0, big1, mask):
    """§6.2.2 / §6.4.2 step 3 for each K[t] + W[t] in `wks`; `state` is [a, .., h]."""
    a, b, c, d, e, f, g, h = state
    for kw in wks:
        t1 = (h + big1(e) + ((e & f) ^ (~e & g)) + kw) & mask
        t2 = (big0(a) + ((a & b) ^ (a & c) ^ (b & c))) & mask
        h, g, f, e, d, c, b, a = g, f, e, (d + t1) & mask, c, b, a, (t1 + t2) & mask
    return [a, b, c, d, e, f, g, h]


def schedule(w, count, sml0, sml1, mask):
    """W[16 .. 16+count-1] from W[0 .. 15] (§6.2.2 / §6.4.2 step 1)."""
    w = list(w)
    for t in range(16, 16 + count):
        w.append((sml1(w[t - 2]) + w[t - 7] + sml0(w[t - 15]) + w[t - 16]) & mask)
    return w[16:]


def words(b, size):
    return [int.from_bytes(b[i:i + size], "little") for i in range(0, len(b), size)]


def pack(ws, size):
    return b"".join(x.to_bytes(size, "little") for x in ws)


def m_sha256Rounds4(r):
    abcd, efgh, wk = words(r[0:16], 4), words(r[16:32], 4), words(r[32:48], 4)
    return pack(rounds(abcd + efgh, wk, big0_256, big1_256, M32), 4)


def m_sha256Sched4(r):
    # w_i = W[4i .. 4i+3]; W[16..19] needs W[0..15], all of them given
    return pack(schedule(words(r, 4), 4, sml0_256, sml1_256, M32), 4)


def m_sha512Rounds2(r):
    v = words(r, 8)
    return pack(rounds(v[0:8], v[8:10], big0_512, big1_512, M64), 8)


def m_sha512Sched2(r):
    # w0, w1, w4, w5, w7 = W[0..1], W[2..3], W[8..9], W[10..11], W[14..15]; W[16] and
    # W[17] read W[0..2], W[9..10] and W[14..15] only, so the words not given (W[4..7],
    # W[12..13]) are filled with values the result must not depend on
    v = words(r, 8)
    w = v[0:4] + [0xDEAD] * 4 + v[4:8] + [0xBEEF] * 2 + v[8:10]
    return pack(schedule(w, 2, sml0_512, sml1_512, M64), 8)


def m_clmulLo(r):
    # the polynomial product over GF(2) of lane 0 of each operand, schoolbook
    a, b = words(r[0:8], 8)[0], words(r[16:24], 8)[0]
    p = 0
    for i in range(64):
        if (b >> i) & 1:
            p ^= a << i
    return p.to_bytes(16, "little")


def m_clmulHi(r):
    # the polynomial product over GF(2) of lane 1 of each operand, schoolbook
    a, b = words(r[8:16], 8)[0], words(r[24:32], 8)[0]
    p = 0
    for i in range(64):
        if (b >> i) & 1:
            p ^= a << i
    return p.to_bytes(16, "little")


def crc32_raw(crc, data):
    # Independent IEEE 802.3 CRC-32 oracle via zlib (zlib pre- and post-inverts the state).
    return (~zlib.crc32(data, (~crc) & M32)) & M32


def m_crc32u8(r):
    crc = int.from_bytes(r[0:4], "little")
    return crc32_raw(crc, r[4:5]).to_bytes(4, "little")


def m_crc32u32(r):
    crc = int.from_bytes(r[0:4], "little")
    return crc32_raw(crc, r[4:8]).to_bytes(4, "little")


def m_crc32u64(r):
    crc = int.from_bytes(r[0:4], "little")
    return crc32_raw(crc, r[4:12]).to_bytes(4, "little")


def m_udotU8(r):
    acc = words(r[0:16], 4)
    a, b = r[16:32], r[32:48]
    out = []
    for k in range(4):
        s = acc[k]
        for j in range(4):
            s = (s + a[4 * k + j] * b[4 * k + j]) & M32
        out.append(s)
    return pack(out, 4)


# (name, input bytes per record, output bytes per record, model, lane bytes)
INTRINSICS = [
    ("sha256Rounds4", 48, 32, m_sha256Rounds4, 4),
    ("sha256Sched4", 64, 16, m_sha256Sched4, 4),
    ("sha512Rounds2", 80, 64, m_sha512Rounds2, 8),
    ("sha512Sched2", 80, 16, m_sha512Sched2, 8),
    ("clmulLo", 32, 16, m_clmulLo, 8),
    ("clmulHi", 32, 16, m_clmulHi, 8),
    ("crc32u8", 5, 4, m_crc32u8, 1),
    ("crc32u32", 8, 4, m_crc32u32, 4),
    ("crc32u64", 12, 4, m_crc32u64, 4),
    ("udotU8", 48, 16, m_udotU8, 1),
]


def records(rng, n, size, lane):
    """Edge records (every lane 0, 1, all ones, top bit; alternating), then random ones."""
    bits = 8 * lane
    edge = [0, 1, (1 << bits) - 1, 1 << (bits - 1)]
    out = [pack([x] * (size // lane), lane) for x in edge]
    out.append(pack([edge[i % 4] for i in range(size // lane)], lane))
    out.append(pack([edge[(i * 3 + 1) % 4] for i in range(size // lane)], lane))
    while len(out) < n:
        out.append(bytes(rng.getrandbits(8) for _ in range(size)))
    return out[:n]


# ---- builds -----------------------------------------------------------------------------

def sh(cmd, **kw):
    p = subprocess.run(cmd, capture_output=True, text=True, **kw)
    return p.returncode, p.stdout, p.stderr


def build(cfile, label, flags, arm):
    """Compile the driver with `flags`; check the build log names `arm` for every
    intrinsic (None: no requirement). Returns (exe, error)."""
    exe = os.path.join(OUT, "driver_" + label)
    cc = os.environ.get("CC", "clang")
    code, _, err = sh([cc, "-std=c11", "-O2", *flags, "-DCLEVER_HW_REPORT", "-Wno-everything",
                       "-W#pragma-messages", os.path.join(HERE, "driver.c"), cfile, "-o", exe])
    if code != 0:
        return None, f"{label}: clang failed:\n{err}"
    took = dict(re.findall(r"clever hw: (\w+): ([a-z ]+)", err))
    names = [i[0] for i in INTRINSICS]
    if sorted(took) != sorted(names):
        return None, f"{label}: the build log names {sorted(took)}, expected {names}"
    print(f"  build {label:<6} {' '.join(flags) or '(default flags)'}: " +
          ", ".join(f"{k} {v.strip()}" for k, v in sorted(took.items())))
    if arm is not None and any(v.strip() != arm for v in took.values()):
        return None, f"{label}: expected every intrinsic to take the {arm} arm"
    return exe, None


def run_interp(name, recs, insize, outsize):
    inp = b"".join(recs)
    zero = "[" + ",".join("0" for _ in range(len(recs) * outsize)) + "]"
    code, so, se = sh([CLEVER, "run", os.path.join(HERE, "intrinsics.clv"), "hw_" + name, zero,
                       "[" + ",".join(str(b) for b in inp) + "]"])
    m = re.search(r"out = \[([^\]]*)\]", so)
    if code != 0 or not m:
        return None
    return bytes(int(x) for x in m.group(1).split(","))


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("-n", type=int, default=10000)
    ap.add_argument("--interp", type=int, default=200)
    ap.add_argument("--seed", type=lambda s: int(s, 0), default=0x5EED)
    o = ap.parse_args(argv)
    os.makedirs(OUT, exist_ok=True)
    cfile = os.path.join(OUT, "intrinsics.c")
    code, _, err = sh([CLEVER, "c", os.path.join(HERE, "intrinsics.clv"), "-o", cfile])
    if code != 0:
        print(f"clever c failed: {err}")
        return 1
    hw, e1 = build(cfile, "hw", HW_ARCH, "instructions" if ARM64 else None)
    nohw, e2 = build(cfile, "no-hw", [*HW_ARCH, "-DCLEVER_NO_HW"], "reference body")
    if e1 or e2:
        print("\n".join(e for e in (e1, e2) if e))
        return 1
    if not ARM64:
        print(f"  note: {platform.machine()} has no hardware arm; both builds use the reference body")
    rng = random.Random(o.seed)
    bad = 0
    for name, insize, outsize, model, lane in INTRINSICS:
        recs = records(rng, o.n, insize, lane)
        inpath = os.path.join(OUT, name + ".in")
        open(inpath, "wb").write(b"".join(recs))
        outs = {}
        for label, exe in (("hw", hw), ("no-hw", nohw)):
            outpath = os.path.join(OUT, f"{name}.{label}.out")
            code, _, se = sh([exe, name, inpath, outpath])
            outs[label] = open(outpath, "rb").read() if code == 0 else None
            if code != 0:
                print(f"  {name}: {label} driver failed: {se}")
        want = b"".join(model(r) for r in recs)
        interp = run_interp(name, recs[:o.interp], insize, outsize)
        problems = []
        for label in ("hw", "no-hw"):
            got = outs[label]
            if got != want:
                k = next((i for i in range(o.n) if got is None or
                          got[i * outsize:(i + 1) * outsize] != want[i * outsize:(i + 1) * outsize]), None)
                problems.append(f"{label} differs from the model at record {k}: input {recs[k].hex() if k is not None else '?'}")
        if outs["hw"] != outs["no-hw"]:
            problems.append("the two builds differ")
        if interp is None or interp != (outs["hw"] or b"")[:o.interp * outsize]:
            problems.append("the interpreter differs from the C builds")
        bad |= bool(problems)
        print(f"  {name:<14} {'ok' if not problems else 'FAIL'}  {o.n} records, hw = no-hw = model; "
              f"interpreter on {o.interp}" + "".join("\n      " + p for p in problems))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
