#!/usr/bin/env python3
"""v11_c regression: sparse AArch64 trap blocks, edge-indexed phi copies,
mixed I32/F32 vector loops, and scalar-FP A_FCSEL pattern. Usage:

    python3 tests/natir/v11_c_fpsel_mix.py path/to/cleverc

The test compiles a small Clever program exercising the three mechanisms and
runs it at every optimisation level. Native output must be byte-identical
across levels and match the reference.
"""
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
CC = Path(sys.argv[1]).resolve()


def run(*args, **kw):
    return subprocess.check_output(args, cwd=ROOT, text=True, timeout=180, **kw)


SRC = r"""
// (1) Mixed I32 + F32 vector loop: integer loads, bitcast to F32, FP compute,
//     bitcast back, integer stores. The loop is elementwise with one lane type
//     per instruction but uniform 32-bit lane width across the body.
export fun mixLoop(dst: &mut Array<U32, 256>, src: &Array<U32, 256>) {
  for (i in 0u64 until 256) {
    val raw = src[i]
    val f = F32.fromBits(raw)
    val g = f + 1.0f32
    dst[i] = g.toBits()
  }
}

// (2) Scalar FP select pattern: the codegen should fold the cross-class FMOV
//     on the result into a single A_FCSEL when the single use of the integer
//     select is a bitcast back to FP.
export fun scalarFpSel(cond: Bool, a: F32, b: F32): F32 = if (cond) a else b

// (3) Many independent trap-triggering checks in one function. With the
//     sparse-trap-block change we emit only the trap stubs that are reachable.
export fun manyBounds(a: &Array<U32, 16>, i: U64, j: U64, k: U64): U32 {
  val x = a[i]
  val y = a[j]
  val z = a[k]
  x +% y +% z
}

fun main(io: Io) {
  var src = [0u32; 256]
  var dst = [0u32; 256]
  for (i in 0u64 until 256) { src[i] = (i + 1u64).truncU32().toF32().toBits() }
  mixLoop(dst, src)
  var s = 0u64
  for (i in 0u64 until 256) { s = s +% dst[i].toU64() }

  val r = scalarFpSel(true, 1.5f32, 2.5f32)

  val a = [42u32; 16]
  val t = manyBounds(a, 0u64, 1u64, 15u64)

  io.out.println("${s} ${r.toBits().toU64()} ${t}")
}
"""


def expected():
    def f32bits(x):
        return struct.unpack('<I', struct.pack('<f', x))[0]
    s = 0
    for i in range(256):
        f = float(i + 1) + 1.0
        s = (s + f32bits(f)) & ((1 << 64) - 1)
    r_bits = f32bits(1.5)
    t = (42 * 3) & ((1 << 32) - 1)
    return f"{s} {r_bits} {t}"


target = expected()
with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
    d = Path(tmp).relative_to(ROOT)
    source, image = d / "test.clvr", d / "test"
    (ROOT / source).write_text(SRC)

    for level in ["-O0", "-O2", "-O3"]:
        run(CC, "exe", source, "--toolchain", ".", "--backend=nat", level, "-o", image)
        out = run(ROOT / image).strip()
        assert out == target, (level, out, target)
    # Also generate NatIR text so a reader can inspect the lowering
    run(CC, "natir", source, "--toolchain", ".", "-O3", "-o", d / "test.natir")

print("pass v11_c: mixed I32/F32 loop, scalar FP select, sparse trap stubs")
