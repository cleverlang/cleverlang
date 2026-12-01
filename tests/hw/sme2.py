#!/usr/bin/env python3
"""Independent signed GEMM oracle on C hardware/reference, interpreter, both Wasms, JS.

python3 tests/hw/sme2.py [-n 32] [--sanitize]
All generated artifacts live in ignored out/sme2. Packed inputs deliberately include
unmatched and incomplete panels. Logical rectangular matrices are zero-padded into
16x16 tiles, and every padded lane is checked as well as every logical output.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import re
import struct
import subprocess

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "out/sme2"
CLEVER = ROOT / ".lake/build/bin/clever"
SOURCE = ROOT / "tests/hw/sme2.clvr"


def run(args):
    p = subprocess.run(list(map(str, args)), cwd=ROOT, capture_output=True, text=True)
    if p.returncode:
        raise RuntimeError(f"{' '.join(map(str, args))}\n{p.stdout}\n{p.stderr}")
    return p.stdout


def signed(x):
    return x if x < 128 else x - 256


def oracle(a, b):
    panels = len(a) // 64
    if panels != len(b) // 64:
        return [0] * 256
    return [sum(signed(a[q*64+r*4+t]) * signed(b[q*64+c*4+t])
                for q in range(panels) for t in range(4)) & 0xffffffff
            for r in range(16) for c in range(16)]


def corpus(n):
    rng = random.Random(0x5ae2)
    cases, matrices = [], []

    def add(a, b):
        cases.append((bytes(a), bytes(b)))

    add([], [])
    for x, y in ((128, 128), (128, 127), (127, 127), (255, 1), (0, 255)):
        add([x]*64, [y]*64)
    for la, lb in ((1, 63), (63, 63), (64, 0), (0, 128), (64, 128),
                   (65, 127), (127, 64), (129, 191), (191, 128)):
        add([rng.randrange(256) for _ in range(la)],
            [rng.randrange(256) for _ in range(lb)])
    # Asymmetric basis cases exercise every row, column and reduction position.
    for r in range(16):
        a, b = [0]*128, [0]*128
        a[64*(r % 2)+4*r+r % 4] = 128
        b[64*(r % 2)+4*((r*7+3) % 16)+r % 4] = 127
        add(a, b)
    # Non-square and non-multiple dimensions, plus K=0 and 1x1.
    dims = [(0, 0, 0), (1, 1, 0), (1, 1, 1), (3, 5, 7), (17, 19, 5),
            (31, 3, 9), (2, 33, 17), (16, 16, 16)]
    dims += [(rng.randrange(1, 34), rng.randrange(1, 34), rng.randrange(0, 37))
             for _ in range(n)]
    for m, nn, k in dims:
        a = [rng.randrange(256) for _ in range(m*k)]
        b = [rng.randrange(256) for _ in range(k*nn)]
        packed_a = [a[(rb+r)*k+4*q+t] if rb+r < m and 4*q+t < k else 0
                    for rb in range(0, m, 16) for q in range((k+3)//4)
                    for r in range(16) for t in range(4)]
        packed_b = [b[(4*q+t)*nn+cb+c] if cb+c < nn and 4*q+t < k else 0
                    for cb in range(0, nn, 16) for q in range((k+3)//4)
                    for c in range(16) for t in range(4)]
        expected = [sum(signed(a[r*k+t])*signed(b[t*nn+c]) for t in range(k)) & 0xffffffff
                    for r in range(m) for c in range(nn)] + [0xdeadbeef]*4
        matrices.append((m, nn, k, packed_a, packed_b, expected, True))
        for rb in range(0, m, 16):
            for cb in range(0, nn, 16):
                pa, pb = [], []
                for q in range((k+3)//4):
                    pa += [a[(rb+r)*k+4*q+t] if rb+r < m and 4*q+t < k else 0
                           for r in range(16) for t in range(4)]
                    pb += [b[(4*q+t)*nn+cb+c] if cb+c < nn and 4*q+t < k else 0
                           for c in range(16) for t in range(4)]
                # Cross-check the packed oracle against ordinary row-major GEMM.
                want = [sum(signed(a[(rb+r)*k+t])*signed(b[t*nn+cb+c]) for t in range(k)) & 0xffffffff
                        if rb+r < m and cb+c < nn else 0
                        for r in range(16) for c in range(16)]
                assert oracle(pa, pb) == want
                add(pa, pb)
    # Invalid shape/lengths reject before writing; trailing output guards stay intact.
    for m, nn, k, a, b, words in ((1048577, 1, 1, [], [], 4),
                                 (1, 1048577, 1, [], [], 4),
                                 (1, 1, 1048577, [], [], 4),
                                 (3, 5, 4, [1]*63, [2]*64, 15),
                                 (3, 5, 4, [1]*64, [2]*63, 15),
                                 (3, 5, 4, [1]*64, [2]*64, 14)):
        matrices.append((m, nn, k, a, b, [0xdeadbeef]*words, False))
    return cases, matrices


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("-n", type=int, default=32, help="additional random rectangular GEMMs")
    ap.add_argument("--sanitize", action="store_true")
    args = ap.parse_args()
    assert args.n >= 0
    OUT.mkdir(parents=True, exist_ok=True)
    cases, matrices = corpus(args.n)
    expected = [oracle(a, b) for a, b in cases] + [x[5] for x in matrices]
    want = b"".join(struct.pack(f"<{len(xs)}I", *xs) for xs in expected)
    records = [(0, 0, 0, 0, 256, a, b) for a, b in cases]
    records += [(1, m, n, k, len(xs), bytes(a), bytes(b)) for m, n, k, a, b, xs, ok in matrices]
    (OUT / "input.bin").write_bytes(b"".join(struct.pack("<7I", kind, m, n, k, words, len(a), len(b))+a+b
                                            for kind, m, n, k, words, a, b in records))
    # Exercise the safe rectangular adapter and the intrinsic through one identical source.
    source = OUT / "diff.clvr"
    source.write_text(SOURCE.read_text() + "\n" + (ROOT / "bench/sme2/gemm.clvr").read_text())
    driver = OUT / "diff-driver.c"
    driver.write_text('''#include <stdint.h>
#include <stdbool.h>
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
void tile(uint8_t*, const uint8_t*, uint64_t, const uint8_t*, uint64_t);
bool packedGemm(uint64_t, uint64_t, uint64_t, uint8_t*, uint64_t,
                const uint8_t*, uint64_t, const uint8_t*, uint64_t);
int main(int argc, char **argv) {
  if (argc != 3) return 2;
  FILE *f = fopen(argv[1], "rb"), *g = fopen(argv[2], "wb");
  if (!f || !g) return 2;
  uint32_t h[7];
  while (fread(h, 4, 7, f) == 7) {
    uint8_t *a = malloc(h[5]+1), *b = malloc(h[6]+1);
    uint8_t *raw = malloc((h[4]+1)*4+1);
    uint8_t *out = raw ? raw+1 : NULL; // Valid byte-buffer ABI, deliberately unaligned.
    if (!a || !b || !out || fread(a, 1, h[5], f) != h[5] || fread(b, 1, h[6], f) != h[6]) return 2;
    uint32_t sentinel = 0xdeadbeef;
    for (uint32_t i=0;i<h[4];i++) memcpy(out+4*i, &sentinel, 4);
    if (h[0]) {
      uint32_t ok = packedGemm(h[1], h[2], h[3], out, h[4], a, h[5], b, h[6]);
      if (fwrite(&ok, 4, 1, g) != 1) return 2;
    } else tile(out, a, h[5], b, h[6]);
    if (fwrite(out, 4, h[4], g) != h[4]) return 2;
    free(a); free(b); free(raw);
  }
  fclose(f); fclose(g); return 0;
}
''')
    run([CLEVER, "c", source, "--require-noabort", "-o", OUT / "tile.c"])
    c_want = b"".join(struct.pack("<256I", *xs) for xs in expected[:len(cases)])
    c_want += b"".join(struct.pack(f"<{len(xs)+1}I", int(ok), *xs) for _, _, _, _, _, xs, ok in matrices)
    arm = platform.machine() in ("arm64", "aarch64")
    hw = arm and platform.system() == "Darwin" and subprocess.run(
        ["sysctl", "-n", "hw.optional.arm.FEAT_SME"], capture_output=True, text=True).stdout.strip() == "1"
    cc = os.environ.get("CC", "clang")
    builds = [("native", ["-mcpu=native"] if arm else ["-march=native"]),
              ("no-hw", ["-DCLEVER_NO_HW"])]
    if hw:
        builds.append(("no-sme", ["-mcpu=native+nosme"]))
    if args.sanitize:
        builds += [("sanitize", ["-DCLEVER_NO_HW", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"])]
    for label, flags in builds:
        run([cc, "-std=c11", "-O3", *flags, "-Wall", "-Wextra", "-Werror", OUT / "tile.c", driver, "-o", OUT / label])
        run([OUT / label, OUT / "input.bin", OUT / f"{label}.bin"])
        assert (OUT / f"{label}.bin").read_bytes() == c_want, label
        if hw and label != "sanitize":
            asm = run(["xcrun", "llvm-objdump", "-d", "--triple=aarch64-unknown-linux-gnu", "--mattr=+sme2", OUT / label])
            (OUT / f"{label}.disasm").write_text(asm)
            for instruction in (r"\bsmstart\b", r"\bsmopa\s+za0\.s", r"\bsmstop\b"):
                assert bool(re.search(instruction, asm)) == (label == "native"), (label, instruction)
    calls = [["tile", [json.dumps([0xdeadbeef]*256, separators=(",", ":")),
                       json.dumps(list(a), separators=(",", ":")), json.dumps(list(b), separators=(",", ":"))]] for a, b in cases]
    calls += [["packedGemm", [str(m), str(n), str(k), json.dumps([0xdeadbeef]*len(xs), separators=(",", ":")),
                              json.dumps(a, separators=(",", ":")), json.dumps(b, separators=(",", ":"))]]
              for m, n, k, a, b, xs, ok in matrices]
    (OUT / "calls.txt").write_text("".join(f"{fn} {' '.join(xs)}\n" for fn, xs in calls))
    outputs = {"interp": run([CLEVER, "run", source, "--calls", OUT / "calls.txt"])}
    sig = {"params": [{"mode": "&mut", "ty": ["array", ["scalar", "U32"], 256]},
                      {"mode": "&", "ty": ["slice", ["scalar", "U8"]]},
                      {"mode": "&", "ty": ["slice", ["scalar", "U8"]]}],
           "names": ["out", "lhs", "rhs"], "ret": ["unit"]}
    matrix_sig = {"params": [{"mode": "val", "ty": ["scalar", "U64"]} for _ in range(3)] +
                            [{"mode": "&mut", "ty": ["slice", ["scalar", "U32"]]}] + sig["params"][1:],
                  "names": ["m", "n", "k", "out", "lhs", "rhs"], "ret": ["scalar", "Bool"]}
    for target, flags, suffix in (("wasm", [], "wasm"), ("wasm-direct", ["--direct"], "wasm"), ("js", [], "mjs")):
        path = OUT / f"tile-{target}.{suffix}"
        run([CLEVER, "js" if target == "js" else "wasm", source, *flags,
             *([] if target == "js" else ["--require-noabort"]), "-o", path])
        spec = {"js" if target == "js" else "wasm": str(path),
                "sigs": {"tile": sig, "packedGemm": matrix_sig}, "calls": calls}
        (OUT / "spec.json").write_text(json.dumps(spec))
        outputs[target] = run(["node", ROOT / "tools/wasm_run.mjs", OUT / "spec.json"])
    for target, output in outputs.items():
        (OUT / f"{target}-results.txt").write_text(output)
        matches = re.findall(r"out = \[([^\]]*)\]", output)
        assert len(matches) == len(calls), f"{target}: missing results: {output[:300]}"
        got = b"".join(struct.pack(f"<{len(match.split(','))}I", *map(int, match.split(","))) for match in matches)
        assert got == want, target
        flags = re.findall(r"^(?:R )?(true|false)(?:\s*;|$)", output, flags=re.M)
        assert flags == ["true" if ok else "false" for *_, ok in matrices], (target, flags)
    print(f"SME differential PASS: {len(cases)} tiles / {len(matrices)} rectangular/invalid matrices; "
          f"{' = '.join(label for label, _ in builds)} = interp = wasm = wasm-direct = js = scalar oracle")
    print(f"all {len(want)//4} output words, sha256 {hashlib.sha256(want).hexdigest()}")
    if hw:
        print("disassembly PASS: native smstart + smopa za0.s + smstop; neither fallback contains them")


if __name__ == "__main__":
    main()
