#!/usr/bin/env python3
"""Check std's fused inflate + IEEE CRC-32 (lib/std/src/inflate_fast.clvr) against Python zlib.

Builds gunzip.clvr and bench.clvr natively (`--exe --platform darwin-arm64 --cleverlibc --llvm
--release`, or linux-* with --platform) and checks:

  * byte-for-byte output on real payloads (empty, one byte, random, prose from this repo's docs,
    runs, short-period patterns, binary) under stored, fixed, dynamic (levels 1/6/9), Huffman-only,
    RLE, multi-block (full flushes), a stream mixing dynamic + stored + fixed blocks, multi-member
    gzip, and every gzip header flag (FTEXT, FHCRC, FEXTRA, FNAME, FCOMMENT);
  * the trailer check is live: a flipped CRC, a wrong ISIZE, a truncated stream and a corrupted
    block type are refused;
  * the CRC-32 the kernel computes (slicing-by-8 and the crc32u64 path) equals zlib.crc32. The
    crc32u64 path is the prelude's @hw intrinsic: CRC32X under the C backend, but the --llvm
    backend lowers only clmul/AES (Clever/Backend/LLVM/Crypto.lean), so there it runs bitwise;
  * the interpreter (the reference semantics) agrees with the native build on the small cases;
  * throughput: best-of-7 in-process MB/s of gunzip (inflate + CRC) and of each CRC alone,
    next to CPython's zlib.decompress on the same input.
Needs $CLEVER_BIN; CLEVER_STD is set to this checkout's lib/std.
"""
import argparse
import gzip
import os
import random
import struct
import subprocess
import sys
import tempfile
import time
import zlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def raw(data, level=6, strategy=zlib.Z_DEFAULT_STRATEGY, flush_every=0):
    c = zlib.compressobj(level, zlib.DEFLATED, -15, 9, strategy)
    if not flush_every:
        return c.compress(data) + c.flush()
    out = b""
    for i in range(0, len(data), flush_every):
        out += c.compress(data[i:i + flush_every]) + c.flush(zlib.Z_FULL_FLUSH)
    return out + c.flush()


def mixed(data):
    """dynamic, then stored, then fixed blocks in one stream (sync flushes keep it byte aligned)"""
    a, b = len(data) // 3, 2 * len(data) // 3
    s = b""
    for part, level, strat, last in ((data[:a], 9, zlib.Z_DEFAULT_STRATEGY, False),
                                     (data[a:b], 0, zlib.Z_DEFAULT_STRATEGY, False),
                                     (data[b:], 9, zlib.Z_FIXED, True)):
        c = zlib.compressobj(level, zlib.DEFLATED, -15, 9, strat)
        s += c.compress(part) + (c.flush() if last else c.flush(zlib.Z_SYNC_FLUSH))
    return s


def member(data, body, flags=0):
    hdr = bytes([0x1F, 0x8B, 8, flags]) + struct.pack("<I", 0x5F000000) + bytes([0, 3])
    if flags & 4:
        hdr += struct.pack("<H", 6) + b"AB\x02\x00xy"
    if flags & 8:
        hdr += b"payload.bin\x00"
    if flags & 16:
        hdr += b"a comment\x00"
    if flags & 2:
        hdr += struct.pack("<H", zlib.crc32(hdr) & 0xFFFF)
    return hdr + body + struct.pack("<II", zlib.crc32(data), len(data) & 0xFFFFFFFF)


def payloads(big):
    rng = random.Random(1952)
    prose = b"".join(p.read_bytes() for p in sorted((ROOT / "docs").rglob("*.md")))
    words = prose.split()
    out = {
        "empty": b"",
        "one": b"x",
        "random-64K": rng.randbytes(65536),
        "prose-200K": prose[:200_000],
        "runs-100K": b"a" * 50_000 + b"b" * 30_000 + bytes(20_000),
        "period2..7": b"".join(bytes(rng.randrange(256) for _ in range(d)) * (4000 // d) for d in range(2, 8)),
        "binary-300K": (ROOT / "lake-manifest.json").read_bytes() * 3 + rng.randbytes(1000) + prose[-250_000:],
        "small-prose": b" ".join(words[:300]),
    }
    if big:
        reps = (big << 20) // max(len(prose), 1) + 1
        out[f"prose-{big}M"] = (prose * reps)[:big << 20]
        out[f"random-{big}M"] = rng.randbytes(big << 20)
        out[f"runs-{big}M"] = b"".join(bytes([rng.randrange(4)]) * rng.randrange(1, 300) for _ in range((big << 20) // 150))
    return out


def streams(name, data):
    yield "stored", member(data, raw(data, 0))
    yield "fixed", member(data, raw(data, 9, zlib.Z_FIXED))
    yield "dynamic-6", member(data, raw(data, 6))
    if len(data) <= 400_000:
        yield "dynamic-1", member(data, raw(data, 1))
        yield "dynamic-9", member(data, raw(data, 9))
        yield "huffman-only", member(data, raw(data, 6, zlib.Z_HUFFMAN_ONLY))
        yield "rle", member(data, raw(data, 6, zlib.Z_RLE))
        yield "multi-block", member(data, raw(data, 6, flush_every=7000))
        yield "mixed-blocks", member(data, mixed(data))
        h = len(data) // 2
        yield "two-members", member(data[:h], raw(data[:h], 9)) + member(data[h:], raw(data[h:], 0))
        yield "all-flags", member(data, raw(data, 6), flags=1 | 2 | 4 | 8 | 16)


def build(clever, src, exe, platform):
    subprocess.run([clever, "c", str(src), "--exe", "--platform", platform, "--cleverlibc", "--llvm", "--release",
                    "-o", str(exe)], check=True, capture_output=True)


def run(exe, blob):
    r = subprocess.run([str(exe)], input=blob, capture_output=True)
    return r.returncode, r.stdout


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--platform", default="darwin-arm64")
    ap.add_argument("--big", type=int, default=32, help="MiB of the throughput payloads (0: none)")
    o = ap.parse_args()
    clever = os.environ.get("CLEVER_BIN", str(ROOT / ".lake/build/bin/clever"))
    os.environ["CLEVER_STD"] = str(ROOT / "lib/std")
    fails = 0
    with tempfile.TemporaryDirectory() as d:
        d = Path(d)
        gz, bench = d / "gunzip", d / "bench"
        build(clever, HERE / "gunzip.clvr", gz, o.platform)
        build(clever, HERE / "bench.clvr", bench, o.platform)
        n = 0
        for name, data in payloads(o.big).items():
            for kind, blob in streams(name, data):
                assert gzip.decompress(blob) == data, (name, kind)  # the stream is what we claim
                code, out = run(gz, blob)
                n += 1
                if code != 0 or out != data:
                    fails += 1
                    print(f"  FAIL {name}/{kind}: exit {code}, {len(out)} of {len(data)} bytes, "
                          f"first difference at {next((i for i, (a, b) in enumerate(zip(out, data)) if a != b), min(len(out), len(data)))}")
                if len(blob) < 70_000 and kind in ("fixed", "dynamic-6", "mixed-blocks"):
                    (d / "in.gz").write_bytes(blob)
                    with open(d / "in.gz", "rb") as f:
                        r = subprocess.run([clever, "run", str(HERE / "gunzip.clvr"), "main"], stdin=f, capture_output=True)
                    n += 1
                    if r.stdout != data:
                        fails += 1
                        print(f"  FAIL interpreter {name}/{kind}")
        print(f"inflate: {n} decodes byte-for-byte equal to zlib (native {o.platform} + interpreter)")
        # the checks are live: corrupted inputs are refused
        data = payloads(0)["prose-200K"]
        good = member(data, raw(data, 6))
        bad = {
            "crc flipped": good[:-8] + bytes([good[-8] ^ 1]) + good[-7:],
            "isize wrong": good[:-4] + struct.pack("<I", len(data) + 1),
            "truncated": good[:len(good) // 2],
            "no trailer": good[:-8],
            "block type 3": good[:10] + bytes([good[10] | 6]) + good[11:],
            "bad magic": b"\x1f\x8c" + good[2:],
        }
        for what, blob in bad.items():
            code, _ = run(gz, blob)
            if code != 1:
                fails += 1
                print(f"  FAIL {what}: accepted (exit {code})")
        print(f"inflate: {len(bad)} corrupted inputs refused")
        # CRC-32 = zlib.crc32 and throughput
        for name, data in payloads(o.big).items():
            if len(data) < (1 << 20):
                continue
            for kind, blob in list(streams(name, data))[:3]:
                code, out = run(bench, blob)
                if code != 0:
                    fails += 1
                    print(f"  FAIL bench {name}/{kind}: exit {code}")
                    continue
                size, ns, ns_s8, ns_hw, crc = map(int, out.split())
                if size != len(data) or crc != zlib.crc32(data):
                    fails += 1
                    print(f"  FAIL crc {name}/{kind}: {crc:08x} != zlib {zlib.crc32(data):08x}")
                best = min(timeit(lambda: zlib.decompress(blob, 31)) for _ in range(5))
                mb = len(data) / 1e6
                print(f"  {name:12} {kind:10} ratio {len(data) / len(blob):6.2f}  gunzip {mb / (ns / 1e9):8.1f} MB/s"
                      f"  (CPython zlib {mb / best:7.1f})  crc32 slice8 {mb / (ns_s8 / 1e9):7.1f} MB/s"
                      f"  crc32u64 path {mb / (ns_hw / 1e9):6.1f} MB/s  crc {crc:08x} = zlib")
    if fails:
        sys.exit(f"FAIL: {fails}")
    print("ok")


def timeit(f):
    t = time.perf_counter()
    f()
    return time.perf_counter() - t


if __name__ == "__main__":
    main()
