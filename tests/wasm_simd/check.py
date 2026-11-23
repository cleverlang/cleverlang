#!/usr/bin/env python3
"""The Wasm SIMD128 arms of the vector prelude (SPEC-v1 §7.1, `Prim/Vec.lean`).

`clever wasm` (the LLVM route) compiles a module with vectors for wasm32 with SIMD128, and
the prelude's `lookupN`, `maskBits` and `compressLanes` helpers take their
`__wasm_simd128__` arm there: `i8x16.swizzle` for the table lookups and `i8x16.bitmask` for
the byte movemask, not a loop over the lanes (64-81x slower on clever-regex's alternation
rows). This builds the differential cases that use them and requires the instructions in
each binary; that the results are right is tools/difftest.py's wasm target.

It also builds the `DIRECT` cases with `clever wasm --direct` (Clever's own emitter, which
keeps v128 for the reductions it selects) and validates each module with `wasm-validate`
when it is installed: `laneMask` is a U64, and the i32 of `iNxM.bitmask` used as an i64
made an invalid module that the build reported as fine.

    python3 tests/wasm_simd/check.py
"""
import os
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CLEVER = os.environ.get("CLEVER", os.path.join(ROOT, ".lake", "build", "bin", "clever"))
OUT = os.path.join(ROOT, "out", "wasm_simd")
SWIZZLE = bytes([0xFD, 0x0E])   # i8x16.swizzle
BITMASK = bytes([0xFD, 0x64])   # i8x16.bitmask
CASES = [("vec_lookup", [SWIZZLE]), ("vec_compress", [SWIZZLE]), ("vec_maskbits", [BITMASK])]
DIRECT = [("vec_lanemask_u64", [BITMASK])]


def main():
    os.makedirs(OUT, exist_ok=True)
    bad = 0
    for name, need in CASES:
        out = os.path.join(OUT, name + ".wasm")
        r = subprocess.run([CLEVER, "wasm", os.path.join(ROOT, "tests", "cases", name + ".clv"), "-o", out],
                           capture_output=True, text=True)
        if r.returncode != 0:
            print(f"clever wasm tests/cases/{name}.clv failed:\n{r.stderr}")
            bad = 1
            continue
        code = open(out, "rb").read()
        for op in need:
            if op not in code:
                print(f"tests/cases/{name}.clv: no {op.hex()} instruction in the wasm (the lane loop is back)")
                bad = 1
    validate = shutil.which("wasm-validate")
    for name, need in DIRECT:
        out = os.path.join(OUT, name + ".direct.wasm")
        r = subprocess.run([CLEVER, "wasm", "--direct", os.path.join(ROOT, "tests", "cases", name + ".clv"),
                            "-o", out], capture_output=True, text=True)
        if r.returncode != 0:
            print(f"clever wasm --direct tests/cases/{name}.clv failed:\n{r.stderr}")
            bad = 1
            continue
        code = open(out, "rb").read()
        for op in need:
            if op not in code:
                print(f"tests/cases/{name}.clv --direct: no {op.hex()} instruction in the wasm")
                bad = 1
        if validate:
            v = subprocess.run([validate, out], capture_output=True, text=True)
            if v.returncode != 0:
                print(f"clever wasm --direct tests/cases/{name}.clv: invalid module:\n{v.stderr.strip()}")
                bad = 1
    if not bad:
        how = "validated" if validate else "not validated: no wasm-validate"
        print(f"wasm SIMD128: {len(CASES)} modules use swizzle / bitmask; "
              f"{len(DIRECT)} --direct module(s) {how}")
    return bad


if __name__ == "__main__":
    sys.exit(main())
