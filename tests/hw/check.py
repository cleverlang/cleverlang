#!/usr/bin/env python3
"""Hardware intrinsics: the instruction against its reference (SPEC-v1 §8.4).

tests/hw/intrinsics.clvr exports every intrinsic of the prelude behind a byte buffer. Its C
is built twice:

  hw     clang -O2 for a CPU with the extensions (on arm64: -march=armv8.2-a+sha2+sha3+aes),
         so each intrinsic is its instruction
  no-hw  the same with -DCLEVER_NO_HW, so each intrinsic is its reference body

and, naming no CPU (as a --platform release build), twice more (SPEC-v1 §8.6):

  rt      no AES in the target (on arm64: -march=armv8-a): the AES and carry-less intrinsics
          are chosen at run time, by the CPU probe; the binary has their instructions
  rt-ref  the same with -DCLEVER_HW_DETECT=0: the reference copy; the binary has none

and on a Mac whose CPU is arm64, through Rosetta 2:

  x86         clang -O2 -target x86_64-apple-macos -maes -mpclmul: the x86 arm of the AES and
              carry-less intrinsics (the others have none)
  x86-rt      no -maes: chosen at run time by cpuid
  x86-rt-ref  the same with -DCLEVER_HW_DETECT=0
  x86-aes     -maes alone (not both of what aesHardware needs): chosen at run time

A query (aesHardware) is not compared with its reference body: it must answer 1 in the hw
and x86 builds, what the probe finds in the run-time builds (1 on a Mac: Apple's arm64
CPUs and Rosetta 2 have both), and 0 in the no-hw build, the forced ones and the
interpreter.

All builds run on N seeded random records per intrinsic (edge records first: all-zero,
all-one, single top bits; for the AES ones also every byte value, in every lane) and must
agree with each other byte for byte and with the independent Python model below (FIPS 180-4
rounds and schedule, written from the standard) or in tests/models/crypto/aes_model.py
(FIPS 197, checked against its published vectors). The interpreter (`clever run`, the reference semantics) must agree on the first
INTERP records (all the edge records of an AES intrinsic). With -DCLEVER_HW_REPORT each build prints one `#pragma message` per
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
X86_ARCH = ["-maes", "-mpclmul", "-msse4.2"]
X86_64 = platform.machine() in ("x86_64", "AMD64")
sys.path.insert(0, os.path.join(ROOT, "tests", "models", "crypto"))
import aes_model  # noqa: E402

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


def crc32c_raw(crc, data):
    # Independent Castagnoli CRC-32C oracle (RFC 3720 B.4), bit by bit; checked below against
    # the RFC's "123456789" vector 0xE3069283 (with pre- and post-inversion).
    for b in data:
        crc ^= b
        for _ in range(8):
            crc = (crc >> 1) ^ (0x82F63B78 if crc & 1 else 0)
    return crc & M32


assert crc32c_raw(M32, b"123456789") ^ M32 == 0xE3069283


def m_crc32cu8(r):
    crc = int.from_bytes(r[0:4], "little")
    return crc32c_raw(crc, r[4:5]).to_bytes(4, "little")


def m_crc32cu32(r):
    crc = int.from_bytes(r[0:4], "little")
    return crc32c_raw(crc, r[4:8]).to_bytes(4, "little")


def m_crc32cu64(r):
    crc = int.from_bytes(r[0:4], "little")
    return crc32c_raw(crc, r[4:12]).to_bytes(4, "little")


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


def m_aes2(f):
    return lambda r: bytes(f(list(r[0:16]), list(r[16:32])))


def m_aes4(f):
    return lambda r: b"".join(bytes(f(list(r[16 * j:16 * j + 16]), list(r[64:80]))) for j in range(4))


def m_aesInvMixColumns(r):
    return bytes(aes_model.inv_mix_columns(list(r)))


def m_aesSubWord(r):
    return bytes(aes_model.SBOX[x] for x in r)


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
    ("crc32cu8", 5, 4, m_crc32cu8, 1),
    ("crc32cu32", 8, 4, m_crc32cu32, 4),
    ("crc32cu64", 12, 4, m_crc32cu64, 4),
    ("udotU8", 48, 16, m_udotU8, 1),
    ("aesEncRound", 32, 16, m_aes2(aes_model.enc_round), 1),
    ("aesEncLastRound", 32, 16, m_aes2(aes_model.enc_last), 1),
    ("aesDecRound", 32, 16, m_aes2(aes_model.dec_round), 1),
    ("aesDecLastRound", 32, 16, m_aes2(aes_model.dec_last), 1),
    ("aesInvMixColumns", 16, 16, m_aesInvMixColumns, 1),
    ("aesSubWord", 4, 4, m_aesSubWord, 1),
    ("aesEncRound4", 80, 64, m_aes4(aes_model.enc_round), 1),
    ("aesEncLastRound4", 80, 64, m_aes4(aes_model.enc_last), 1),
]
# Queries (SPEC-v1 §8.2): the arms answer a question about the build and differ from the
# reference body by design, so they are not compared with it. Each record is one byte in and
# the answer out; the expected answer per build is below (`main`).
QUERIES = ["aesHardware"]
NAMES = [i[0] for i in INTRINSICS] + QUERIES
X86 = {n for n in NAMES if n.startswith(("aes", "clmul", "crc32c"))}
# chosen at run time where the build names no CPU with them (SPEC-v1 §8.6)
RT = {n for n in NAMES if n.startswith(("aes", "clmul"))}
RT_ARM = "chosen at run time"


def records(rng, n, size, lane, aes):
    """Edge records (every lane 0, 1, all ones, top bit; alternating), then random ones. For
    an AES intrinsic also 512 records with the byte value v in every lane, and v + lane."""
    bits = 8 * lane
    edge = [0, 1, (1 << bits) - 1, 1 << (bits - 1)]
    out = [pack([x] * (size // lane), lane) for x in edge]
    out.append(pack([edge[i % 4] for i in range(size // lane)], lane))
    out.append(pack([edge[(i * 3 + 1) % 4] for i in range(size // lane)], lane))
    if aes:
        out += [bytes([v] * size) for v in range(256)]
        out += [bytes((v + i) & 255 for i in range(size)) for v in range(256)]
    while len(out) < n:
        out.append(bytes(rng.getrandbits(8) for _ in range(size)))
    return out[:n]


# ---- builds -----------------------------------------------------------------------------

def sh(cmd, **kw):
    p = subprocess.run(cmd, capture_output=True, text=True, **kw)
    return p.returncode, p.stdout, p.stderr


def build(cfile, label, flags, arm, only=None, want=None):
    """Compile the driver with `flags`; check the build log names `arm` for every intrinsic
    (None: no requirement) or, with `only`, for exactly those. Returns (exe, error)."""
    exe = os.path.join(OUT, "driver_" + label)
    cc = os.environ.get("CC", "clang")
    code, _, err = sh([cc, "-std=c11", "-O2", *flags, "-DCLEVER_HW_REPORT", "-Wno-everything",
                       "-W#pragma-messages", os.path.join(HERE, "driver.c"), cfile, "-o", exe])
    if code != 0:
        return None, f"{label}: clang failed:\n{err}"
    took = dict(re.findall(r"clever hw: (\w+): ([a-z ]+)", err))
    names = NAMES
    if sorted(took) != sorted(names):
        return None, f"{label}: the build log names {sorted(took)}, expected {names}"
    print(f"  build {label:<6} {' '.join(flags) or '(default flags)'}: " +
          ", ".join(f"{k} {v.strip()}" for k, v in sorted(took.items())))
    if arm is not None and {k for k, v in took.items() if v.strip() == arm} != set(only or names):
        return None, f"{label}: expected {sorted(only) if only else 'every intrinsic'} to take the {arm} arm"
    if want is not None:
        # the run-time builds: the AES and carry-less code is in the binary as instructions
        # (the $hw copies) or, forced to the reference, not at all
        _, dis, _ = sh(["objdump", "-d", exe])
        n = len(re.findall(r"\b(aese|aesd|pmull2?|aesenc|aesdec|aesenclast|aesdeclast|aesimc|pclmulqdq|pclmullqlqdq|pclmulhqhqdq)\b", dis))
        if (n > 0) != want:
            return None, f"{label}: {n} AES / carry-less instructions in the binary, expected {'some' if want else 'none'}"
    return exe, None


def run_interp(name, recs, insize, outsize):
    inp = b"".join(recs)
    zero = "[" + ",".join("0" for _ in range(len(recs) * outsize)) + "]"
    code, so, se = sh([CLEVER, "run", os.path.join(HERE, "intrinsics.clvr"), "hw_" + name, zero,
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
    code, _, err = sh([CLEVER, "c", os.path.join(HERE, "intrinsics.clvr"), "-o", cfile])
    if code != 0:
        print(f"clever c failed: {err}")
        return 1
    if ARM64:
        hw, e1 = build(cfile, "hw", HW_ARCH, "instructions")
    else:
        hw, e1 = build(cfile, "hw", X86_ARCH if X86_64 else [], "instructions" if X86_64 else None,
                       X86 if X86_64 else None)
    nohw, e2 = build(cfile, "no-hw", [*HW_ARCH, "-DCLEVER_NO_HW"], "reference body")
    # the run-time choice (§8.6): no CPU named, so the AES and carry-less intrinsics (and
    # aesHardware) are chosen by the probe (`rt`) or by -DCLEVER_HW_DETECT=0 (`rt-ref`)
    base = ["-march=armv8-a"] if ARM64 else []
    extra, x86aes, e3 = [], None, None
    if ARM64 or X86_64:
        extra.append(build(cfile, "rt", base, RT_ARM, RT, want=True) + ("rt",))
        extra.append(build(cfile, "rt-ref", [*base, "-DCLEVER_HW_DETECT=0"], RT_ARM, RT, want=False) + ("rt-ref",))
    x86 = False
    if ARM64 and platform.system() == "Darwin":
        if sh(["arch", "-x86_64", "/usr/bin/true"])[0] == 0:
            x86 = True
            extra.append(build(cfile, "x86", ["-target", "x86_64-apple-macos", *X86_ARCH], "instructions", X86) + ("x86",))
            extra.append(build(cfile, "x86-rt", ["-target", "x86_64-apple-macos"], RT_ARM, RT, want=True) + ("x86-rt",))
            extra.append(build(cfile, "x86-rt-ref", ["-target", "x86_64-apple-macos", "-DCLEVER_HW_DETECT=0"],
                               RT_ARM, RT, want=False) + ("x86-rt-ref",))
            # AES-NI without PCLMULQDQ: not both at compile time, so the group is chosen at run
            # time (and Rosetta 2 has both)
            x86aes, e3 = build(cfile, "x86-aes", ["-target", "x86_64-apple-macos", "-maes"], RT_ARM, RT)
        else:
            print("  note: Rosetta 2 is not installed; the x86 arms are not run")
    errs = [e for e in (e1, e2, e3, *(e for _, e, _ in extra)) if e]
    if errs:
        print("\n".join(errs))
        return 1
    builds = [("hw", hw), ("no-hw", nohw)] + [(label, exe) for exe, _, label in extra]
    rng = random.Random(o.seed)
    bad = 0
    for name, insize, outsize, model, lane in INTRINSICS:
        aes = name.startswith("aes")
        recs = records(rng, o.n, insize, lane, aes)
        ninterp = 512 + 6 if aes else o.interp
        inpath = os.path.join(OUT, name + ".in")
        open(inpath, "wb").write(b"".join(recs))
        outs = {}
        for label, exe in builds:
            outpath = os.path.join(OUT, f"{name}.{label}.out")
            code, _, se = sh([exe, name, inpath, outpath])
            outs[label] = open(outpath, "rb").read() if code == 0 else None
            if code != 0:
                print(f"  {name}: {label} driver failed: {se}")
        want = b"".join(model(r) for r in recs)
        interp = run_interp(name, recs[:ninterp], insize, outsize)
        problems = []
        for label, _ in builds:
            got = outs[label]
            if got != want:
                k = next((i for i in range(o.n) if got is None or
                          got[i * outsize:(i + 1) * outsize] != want[i * outsize:(i + 1) * outsize]), None)
                problems.append(f"{label} differs from the model at record {k}: input {recs[k].hex() if k is not None else '?'}")
        if outs["hw"] != outs["no-hw"]:
            problems.append("the two builds differ")
        if interp is None or interp != (outs["hw"] or b"")[:ninterp * outsize]:
            problems.append("the interpreter differs from the C builds")
        bad |= bool(problems)
        print(f"  {name:<16} {'ok' if not problems else 'FAIL'}  {o.n} records, {' = '.join(l for l, _ in builds)} = model; "
              f"interpreter on {len(recs[:ninterp])}" + "".join("\n      " + p for p in problems))
    # the queries: (build, expected answer); the interpreter answers like the reference body
    # the run-time builds answer what the probe found (an Apple arm64 CPU and Rosetta 2 have
    # AES and the carry-less multiply; a Linux CPU may not: None) or the forced 0
    probed = 1 if platform.system() == "Darwin" else None
    expect = [("hw", 1 if ARM64 or X86_64 else None), ("no-hw", 0)] + \
        ([("rt", probed), ("rt-ref", 0)] if ARM64 or X86_64 else []) + \
        ([("x86", 1), ("x86-rt", 1), ("x86-rt-ref", 0), ("x86-aes", 1)] if x86 else [])
    exes = dict(builds + ([("x86-aes", x86aes)] if x86aes else []))
    for name in QUERIES:
        recs = [bytes([i & 255]) for i in range(16)]
        inpath = os.path.join(OUT, name + ".in")
        open(inpath, "wb").write(b"".join(recs))
        problems, seen = [], []
        for label, want in expect:
            outpath = os.path.join(OUT, f"{name}.{label}.out")
            code, _, se = sh([exes[label], name, inpath, outpath])
            got = open(outpath, "rb").read() if code == 0 else None
            if got is None or len(set(got)) != 1 or len(got) != len(recs):
                problems.append(f"{label}: driver failed or answers vary: {se or got}")
                continue
            seen.append(f"{label} {got[0]}")
            if want is not None and got[0] != want:
                problems.append(f"{label} answers {got[0]}, expected {want}")
        interp = run_interp(name, recs, 1, 1)
        seen.append(f"interpreter {interp[0] if interp else '?'}")
        if interp != bytes(len(recs)):
            problems.append("the interpreter does not answer 0 (the reference body)")
        bad |= bool(problems)
        print(f"  {name:<16} {'ok' if not problems else 'FAIL'}  query: " + ", ".join(seen) +
              "".join("\n      " + p for p in problems))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
