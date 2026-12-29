#!/usr/bin/env python3
"""I8MM/SDOT differential oracle on every backend, hardware and portable C.

Run from any directory: python3 tests/hw/i8mm.py [-n 10000]. Outputs live in out/i8mm.
On arm64 with I8MM, require real SMMLA in the native binary and none with I8MM disabled.
Apple Clang spells the latter -mcpu=native+noi8mm (it rejects -mno-i8mm).
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests/models/expects"))
from vector import i8mm_records, i8mm_result


def run(args, **kw):
    p = subprocess.run([str(x) for x in args], cwd=ROOT, capture_output=True, text=True, **kw)
    if p.returncode:
        raise RuntimeError(f"{' '.join(map(str, args))}\n{p.stdout}\n{p.stderr}")
    return p.stdout


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("-n", type=int, default=10000)
    args = ap.parse_args()
    out = ROOT / "out/i8mm"
    out.mkdir(parents=True, exist_ok=True)
    clever = ROOT / ".lake/build/bin/clever"
    source = ROOT / "tests/hw/i8mm.clvr"
    recs = i8mm_records(args.n)
    inp = bytes(x for r in recs for x in r)
    (out / "input.bin").write_bytes(inp)
    driver = out / "driver.c"
    driver.write_text('''#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
void tiles(uint8_t*, uint64_t, const uint8_t*, uint64_t);
void dots(uint8_t*, uint64_t, const uint8_t*, uint64_t);
int main(int argc, char **argv) {
  if (argc != 5) return 2;
  size_t n = strtoull(argv[2], 0, 10), size = n*48;
  uint8_t *in = malloc(size), *out = calloc(n*16, 1);
  FILE *f = fopen(argv[3], "rb");
  if (!f || !in || !out || fread(in, 1, size, f) != size) return 2;
  fclose(f);
  if (argv[1][0] == 't') tiles(out, n*16, in, size); else dots(out, n*16, in, size);
  f = fopen(argv[4], "wb");
  if (!f || fwrite(out, 1, n*16, f) != n*16) return 2;
  fclose(f); free(in); free(out); return 0;
}
''')
    run([clever, "c", source, "-o", out / "batch.c"])
    cc = os.environ.get("CC", "clang")
    arm = platform.machine() in ("arm64", "aarch64")
    hw = arm and platform.system() == "Darwin" and subprocess.run(
        ["sysctl", "-n", "hw.optional.arm.FEAT_I8MM"], capture_output=True, text=True).stdout.strip() == "1"
    builds = [("native", ["-mcpu=native"] if arm else ["-march=native"]),
              ("no-hw", ["-DCLEVER_NO_HW"])]
    if arm:
        builds.append(("no-i8mm", ["-mcpu=native+noi8mm"]))
    for label, flags in builds:
        run([cc, "-std=c11", "-O3", *flags, out / "batch.c", driver, "-o", out / label])
    if hw:
        for label, need in (("native", True), ("no-i8mm", False), ("no-hw", False)):
            # GNU operand syntax also avoids Apple's printer dropping SMMLA operands.
            asm = run(["xcrun", "llvm-objdump", "-d", "--triple=aarch64-unknown-linux-gnu", "--mattr=+i8mm,+dotprod", out / label])
            (out / f"{label}.disasm").write_text(asm)
            found = bool(re.search(r"\bsmmla(?:\.4s)?\b", asm))
            assert found == need, f"{label}: SMMLA presence {found}, expected {need}"
        print("disassembly: native SMMLA present; no-i8mm and no-hw SMMLA absent", flush=True)
    for target, flags, suffix in (("wasm", [], "wasm"), ("wasm-direct", ["--direct"], "wasm"), ("js", [], "mjs")):
        run([clever, "js" if target == "js" else "wasm", source, *flags, "-o", out / f"batch-{target}.{suffix}"])
    def array(xs):
        return "[" + ",".join(map(str, xs)) + "]"

    # Small independent calls avoid quadratic copies of a large &mut buffer in the
    # reference interpreter; every backend still evaluates exactly the same records.
    batches = [(array([0] * (len(recs[i:i+128]) * 16)),
                array(x for r in recs[i:i+128] for x in r)) for i in range(0, len(recs), 128)]
    sig = {"params": [{"mode": "&mut", "ty": ["slice", ["scalar", "U8"]]},
                       {"mode": "&", "ty": ["slice", ["scalar", "U8"]]}],
           "names": ["out", "inp"], "ret": ["unit"]}
    for fn, dot in (("tiles", False), ("dots", True)):
        want = bytes(x for r in recs for x in i8mm_result(r, dot))
        for label, _ in builds:
            dest = out / f"{fn}-{label}.bin"
            run([out / label, fn, args.n, out / "input.bin", dest])
            assert dest.read_bytes() == want, f"{fn}: {label} differs from oracle"
        calls = out / "calls.txt"
        calls.write_text("".join(f"{fn} {zero} {data}\n" for zero, data in batches))
        interp = run([clever, "run", source, "--calls", calls])
        outputs = {"interp": interp}
        for target, _, suffix in (("wasm", [], "wasm"), ("wasm-direct", [], "wasm"), ("js", [], "mjs")):
            spec = {"js" if target == "js" else "wasm": str(out / f"batch-{target}.{suffix}"),
                    "sigs": {fn: sig}, "calls": [[fn, [zero, data]] for zero, data in batches]}
            path = out / "spec.json"
            path.write_text(json.dumps(spec))
            outputs[target] = run(["node", ROOT / "tools/wasm_run.mjs", path])
        for target, result in outputs.items():
            matches = re.findall(r"out = \[([^\]]*)\]", result)
            assert len(matches) == len(batches), f"{fn}: {target}: missing output: {result[:300]}"
            got = bytes(int(x.strip()) for match in matches for x in match.split(","))
            assert got == want, f"{fn}: {target} differs from oracle"
        print(f"{fn}: {args.n} records, {' = '.join(label for label, _ in builds)} = interp = wasm = wasm-direct = js = oracle; sha256 {hashlib.sha256(want).hexdigest()}", flush=True)
    print("I8MM differential PASS")


if __name__ == "__main__":
    main()
