#!/usr/bin/env python3
"""The Keccak intrinsics with and without hardware lowering against the model (SPEC-v1 §8.4).

The permutation and short digest intrinsics in Clever/Prelude/hw.clvr are
exported by tests/hw/keccak_kernel.clvr and compiled for these feature sets:

  hw     -O3 with Arm SHA-3 or the native x86-64 features, as applicable
  no-hw  the same with -DCLEVER_NO_HW: the reference bodies (the scalar FIPS 202 round)
  avx2   an AVX2 build of the four-state permutation on AVX-512 hosts
  bmi    a separate BMI1/BMI2 build on x86-64 hosts that also have AVX-512F/VL

All builds run on N seeded pairs of random states (edge states first: all zero, all ones, one
top bit, alternating), through the single, paired and interleaved four-state permutations.
They must agree with each other and with the independent Python model of FIPS 202
§3.2 in tests/models/crypto/keccak_ref.py. The interpreter (the reference semantics) must agree
on the first INTERP pairs.

  python3 tests/hw/keccak.py [-n 10000] [--interp 10] [--seed 0x5eed]

Exit 1 on any mismatch.
"""
import argparse
import os
import platform
import random
import re
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
OUT = os.path.join(ROOT, "out", "hw")
CLEVER = os.path.join(ROOT, ".lake", "build", "bin", "clever")
ARM64 = platform.machine() in ("arm64", "aarch64")
X86_64 = platform.machine() in ("x86_64", "AMD64")
HW_ARCH = ["-march=armv8.2-a+sha2+sha3"] if ARM64 else ["-march=native"] if X86_64 else []
INTRINSICS = ("keccak256_32", "keccak256_64", "keccakP1600", "keccakP1600x2", "keccakP1600x4")
sys.path.insert(0, os.path.join(ROOT, "tests", "models", "crypto"))
from keccak_ref import _keccak_f as keccak_f  # noqa: E402  (the model, without memoization)

M64 = (1 << 64) - 1

DRIVER = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
void keccak_x1(uint8_t *s);
void keccak_x2(uint8_t *s0, uint8_t *s1);
void keccak_x4(uint8_t *s);
void keccak_32(const uint8_t *src, uint8_t *out);
void keccak_64(const uint8_t *src, uint8_t *out);
/* driver x1|x2|x4|h32|h64 IN OUT */
int main(int argc, char **argv) {
  if (argc != 4) return 2;
  const char *mode = argv[1];
  argv++;
  FILE *f = fopen(argv[1], "rb");
  if (!f) return 2;
  fseek(f, 0, SEEK_END);
  long n = ftell(f);
  fseek(f, 0, SEEK_SET);
  uint8_t *b = malloc((size_t)n + 1);
  if (fread(b, 1, (size_t)n, f) != (size_t)n) return 2;
  fclose(f);
  if (!strcmp(mode, "h32")) {
    long count = n / 32;
    uint8_t *out = malloc((size_t)count * 32 + 1);
    for (long i = 0; i < count; i++) keccak_32(b + i * 32, out + i * 32);
    f = fopen(argv[2], "wb");
    if (!f || fwrite(out, 1, (size_t)count * 32, f) != (size_t)count * 32) return 2;
    fclose(f);
    free(out);
    free(b);
    return 0;
  }
  if (!strcmp(mode, "h64")) {
    long count = n / 64;
    uint8_t *out = malloc((size_t)count * 32 + 1);
    for (long i = 0; i < count; i++) keccak_64(b + i * 64, out + i * 32);
    f = fopen(argv[2], "wb");
    if (!f || fwrite(out, 1, (size_t)count * 32, f) != (size_t)count * 32) return 2;
    fclose(f);
    free(out);
    free(b);
    return 0;
  }
  if (!strcmp(mode, "x4")) {
    for (long k = 0; k + 800 <= n; k += 800) keccak_x4(b + k);
  } else {
    int two = !strcmp(mode, "x2");
    for (long k = 0; k + 400 <= n; k += 400) {
      if (two) keccak_x2(b + k, b + k + 200);
      else { keccak_x1(b + k); keccak_x1(b + k + 200); }
    }
  }
  f = fopen(argv[2], "wb");
  if (!f || fwrite(b, 1, (size_t)n, f) != (size_t)n) return 2;
  fclose(f);
  free(b);
  return 0;
}
"""


def sh(cmd):
    p = subprocess.run(cmd, capture_output=True, text=True)
    return p.returncode, p.stdout, p.stderr


def pack(st):
    return b"".join(x.to_bytes(8, "little") for x in st)


def interleave(sts):
    return [word for lanes in zip(*sts) for word in lanes]


def check_x4_asm(exe):
    code, asm, err = sh(["objdump", "-d", "--no-show-raw-insn", exe])
    if code:
        raise RuntimeError(err)
    funcs = re.split(r"^[0-9a-f]+ <([^>]+)>:\s*\n", asm, flags=re.M)
    bodies = dict(zip(funcs[1::2], funcs[2::2]))
    kernel = next((body for name, body in bodies.items() if "_keccakP1600x4" in name),
                  bodies["keccak_x4"])
    assert len(set(re.findall(r"\bymm\d+\b", kernel))) >= 25, kernel
    assert "vpternlogq" in kernel and "vprolq" in kernel, kernel
    assert not re.search(r"%(?:rsp|rbp)\b|\b(?:push|pop|call)q?\b", kernel), kernel
    print("  AVX-512 x4 disassembly: 25 state registers, ternary logic and rotates, zero stack accesses")


def states(rng, n):
    edge = [[0] * 25, [M64] * 25, [1 << 63] * 25, [M64 if i % 2 else 0 for i in range(25)],
            [0x0123456789ABCDEF * (i + 1) & M64 for i in range(25)]]
    out = list(edge)
    while len(out) < n:
        out.append([rng.getrandbits(64) for _ in range(25)])
    return out[:n]


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("-n", type=int, default=10000, help="pairs of states")
    ap.add_argument("--interp", type=int, default=10, help="pairs the interpreter checks")
    ap.add_argument("--seed", type=lambda s: int(s, 0), default=0x5EED)
    ap.add_argument("--c-file", help="test previously generated C, for testing on another host")
    o = ap.parse_args(argv)
    os.makedirs(OUT, exist_ok=True)
    cfile = o.c_file or os.path.join(OUT, "keccak.c")
    if not o.c_file:
        code, _, err = sh([CLEVER, "c", os.path.join(HERE, "keccak_kernel.clvr"), "-o", cfile])
        if code != 0:
            print(f"clever c failed: {err}")
            return 1
    drv = os.path.join(OUT, "keccak_driver.c")
    open(drv, "w").write(DRIVER)
    cc = os.environ.get("CC", "clang")
    code, macros, err = sh([cc, *HW_ARCH, "-dM", "-E", "-x", "c", os.devnull])
    if code != 0:
        print(f"could not read C feature macros:\n{err}")
        return 1
    features = set(re.findall(r"^#define (\w+)\b", macros, re.M))
    bmi = X86_64 and {"__BMI__", "__BMI2__"} <= features
    avx2 = X86_64 and "__AVX2__" in features
    avx512 = X86_64 and {"__AVX512F__", "__AVX512VL__"} <= features
    single = set(INTRINSICS) - {"keccakP1600x2", "keccakP1600x4"}
    native = set(INTRINSICS) if ARM64 or avx512 else (single if bmi else set())
    if avx2:
        native.add("keccakP1600x4")
    builds = [("hw", HW_ARCH, native), ("no-hw", [*HW_ARCH, "-DCLEVER_NO_HW"], set())]
    if bmi and avx512:
        builds.append(("bmi", ["-march=x86-64", "-mbmi", "-mbmi2"], single))
    if avx2 and avx512:
        builds.append(("avx2", ["-march=x86-64-v3"], single | {"keccakP1600x4"}))
    warnings = ["-Wno-everything", "-W#pragma-messages"] if "__clang__" in features else []
    exes = {}
    for label, flags, hardware in builds:
        exe = os.path.join(OUT, "keccak_" + label)
        code, _, err = sh([cc, "-std=c11", "-O3", *flags, "-DCLEVER_HW_REPORT", *warnings,
                           drv, cfile, "-o", exe])
        if code != 0:
            print(f"{label}: {cc} failed:\n{err}")
            return 1
        took = {k: v.strip() for k, v in re.findall(r"clever hw: (\w+): ([a-z ]+)", err)}
        expected = {k: "instructions" if k in hardware else "reference body" for k in INTRINSICS}
        if took != expected:
            print(f"{label}: the build log names {took}, expected {expected}")
            return 1
        print(f"  build {label:<6} {' '.join(flags) or '(default flags)'}: " +
              ", ".join(f"{k} {v}" for k, v in sorted(took.items())))
        if label == "hw" and avx512 and shutil.which("objdump"):
            check_x4_asm(exe)
        exes[label] = exe
    rng = random.Random(o.seed)
    sts = states(rng, 4 * ((o.n + 1) // 2))
    outputs = [keccak_f(s) for s in sts]
    problems = []
    for fn in ("x2", "x1", "x4"):
        if fn == "x4":
            encode = lambda xs: b"".join(pack(interleave(xs[i:i + 4])) for i in range(0, len(xs), 4))
        else:
            encode = lambda xs: b"".join(map(pack, xs[:2 * o.n]))
        inp = os.path.join(OUT, f"keccak_{fn}.in")
        open(inp, "wb").write(encode(sts))
        want = encode(outputs)
        outs = {}
        for label, exe in exes.items():
            outp = os.path.join(OUT, f"keccak_{fn}.{label}.out")
            code, _, se = sh([exe, fn, inp, outp])
            outs[label] = open(outp, "rb").read() if code == 0 else None
        for label, got in outs.items():
            if got != want:
                size = 800 if fn == "x4" else 200
                k = next((i for i in range(0, len(want), size) if got is None or
                          got[i:i + size] != want[i:i + size]), None)
                problems.append(f"{fn} {label} differs from the model at byte offset {k}")
        if outs["hw"] != outs["no-hw"]:
            problems.append(f"{fn}: the two builds differ")
    # keccak256_32 and keccak256_64 against FIPS 202 model
    for mode, nwords in (("h32", 4), ("h64", 8)):
        msgs = [s[:nwords] for s in sts[:o.n]]
        minp = os.path.join(OUT, f"keccak_{mode}.in")
        open(minp, "wb").write(b"".join(pack(m) for m in msgs))
        mwant = b"".join(
            pack(keccak_f(m + [1] + [0] * (16 - nwords - 1) + [1 << 63] + [0] * 8)[:4])
            for m in msgs
        )
        mouts = {}
        for label, exe in exes.items():
            outp = os.path.join(OUT, f"keccak_{mode}.{label}.out")
            code, _, _ = sh([exe, mode, minp, outp])
            mouts[label] = open(outp, "rb").read() if code == 0 else None
        for label, got in mouts.items():
            if got != mwant:
                k = next((i for i in range(len(msgs)) if got is None or
                          got[32 * i:32 * i + 32] != mwant[32 * i:32 * i + 32]), None)
                problems.append(f"{mode} {label} differs from the model at message {k}")
        if mouts["hw"] != mouts["no-hw"]:
            problems.append(f"{mode}: the two builds differ")
    # the interpreter on the first pairs
    for k in range(min(o.interp, o.n)):
        s0, s1 = sts[2 * k], sts[2 * k + 1]
        code, so, _ = sh([CLEVER, "run", os.path.join(HERE, "keccak_kernel.clvr"), "keccak_x2",
                          "[" + ",".join(map(str, s0)) + "]", "[" + ",".join(map(str, s1)) + "]"])
        got = [[int(x) for x in m.split(",")] for m in re.findall(r"s[01] = \[([^\]]*)\]", so)]
        if code != 0 or got != [keccak_f(s0), keccak_f(s1)]:
            problems.append(f"the interpreter differs from the model on pair {k}")
            break
    for k in range(min(o.interp, len(sts) // 4)):
        lo, hi = 4 * k, 4 * k + 4
        data = "[" + ",".join(map(str, interleave(sts[lo:hi]))) + "]"
        code, so, _ = sh([CLEVER, "run", os.path.join(HERE, "keccak_kernel.clvr"), "keccak_x4", data])
        got = re.search(r"^s = \[([^\]]*)\]", so, re.M)
        if code != 0 or not got or list(map(int, got[1].split(","))) != interleave(outputs[lo:hi]):
            problems.append(f"the interpreter differs from the model on quad {k}")
            break
    print(f"  keccakP1600, keccakP1600x2, keccakP1600x4, keccak256_32, keccak256_64  {'ok' if not problems else 'FAIL'}  {o.n} pairs/msgs, {len(sts) // 4} quads, "
          f"hw = no-hw = model; interpreter on {o.interp}" + "".join("\n      " + p for p in problems))
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
