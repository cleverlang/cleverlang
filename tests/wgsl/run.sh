#!/usr/bin/env bash
# WebGPU WGSL backend test suite (SPEC-v3 §5.8).
# Compiles par(gpu) for kernels, standalone `kernel fun`s, 64-bit limb-legalized kernels,
# float/FastF32 compute kernels, and the refractive-glass procedural shader to WGSL;
# validates every emitted shader structurally (and with naga/tint if available);
# and differentially tests the Clever kernel sources on `interp`, `interp-w32`, and `c`.
set -euo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-.lake/build/bin/clever}
CC=${CC:-cc}
out=out/wgsl
mkdir -p "$out"

echo "=== 1. Compile & validate WGSL shaders ==="

# 1a. bench/gpu/nbody.clvr (par(gpu) for + F32 + FastF32)
"$C" wgsl bench/gpu/nbody.clvr -o "$out/nbody.wgsl"
grep -q "@compute @workgroup_size(64)" "$out/nbody.wgsl"
grep -q "array<f32>" "$out/nbody.wgsl"
grep -q "clv_f32_sqrt" "$out/nbody.wgsl"
grep -q "bitcast<f32>" "$out/nbody.wgsl"

# 1b. tests/wgsl/u64_limbs.clvr (U64/I64 32-bit limbs + U8/U16/Bool atomics + data seg + traps)
"$C" wgsl tests/wgsl/u64_limbs.clvr -o "$out/u64_limbs.wgsl"
grep -q "fn splitmix64(" "$out/u64_limbs.wgsl"
grep -q "clv_mulhi_u32" "$out/u64_limbs.wgsl"
grep -q "clv_rotl_u32" "$out/u64_limbs.wgsl"
grep -q "atomicStore(" "$out/u64_limbs.wgsl"
grep -q "array<atomic<u32>>" "$out/u64_limbs.wgsl"
grep -q "var<private> clv_d_" "$out/u64_limbs.wgsl"

# 1c. tests/wgsl/glass_field.clvr (refractive-glass procedural shader `kernel fun`s)
"$C" wgsl tests/wgsl/glass_field.clvr -o "$out/glass_field.wgsl"
grep -q "fn glassField(" "$out/glass_field.wgsl"
grep -q "fn glassCausticFast(" "$out/glass_field.wgsl"
grep -q "array<f32>" "$out/glass_field.wgsl"
grep -q "clv_f32_fma" "$out/glass_field.wgsl"
grep -q "clv_f32_sqrt" "$out/glass_field.wgsl"

# 1d. Existing GPU test cases: gpu_elements.clvr & gpu_flt_arith.clvr
"$C" wgsl tests/cases/gpu_elements.clvr -o "$out/gpu_elements.wgsl"
"$C" wgsl tests/cases/gpu_flt_arith.clvr -o "$out/gpu_flt_arith.wgsl"

# 1e. Verify stdout mode and --no-opt mode
"$C" wgsl tests/wgsl/glass_field.clvr --no-opt > "$out/glass_field_noopt.wgsl"

python3 tests/wgsl/validate_wgsl.py \
  "$out/nbody.wgsl" \
  "$out/u64_limbs.wgsl" \
  "$out/glass_field.wgsl" \
  "$out/glass_field_noopt.wgsl" \
  "$out/gpu_elements.wgsl" \
  "$out/gpu_flt_arith.wgsl"

echo "=== 2. Negative checks (non-GPU program & F64 rejection) ==="

if msg=$("$C" wgsl tests/js/api.clvr 2>&1); then
  echo "FAIL: clever wgsl unexpectedly succeeded on non-GPU file tests/js/api.clvr"
  exit 1
fi
grep -q "no GPU kernels" <<<"$msg" || { echo "FAIL: unexpected message: $msg"; exit 1; }
echo "ok   non-GPU file cleanly rejected"

cat > "$out/f64_bad.clvr" <<'EOF'
kernel fun badF64(out: &mut F64, x: F64) {
  out = x * 2.0f64
}
EOF
if msg=$("$C" wgsl "$out/f64_bad.clvr" 2>&1); then
  echo "FAIL: clever wgsl unexpectedly accepted F64 kernel"
  exit 1
fi
grep -q "F64" <<<"$msg" || { echo "FAIL: unexpected F64 error: $msg"; exit 1; }
echo "ok   F64 kernel cleanly rejected"

# the F64 rule is per backend (SPEC-v3 §5.7): Metal rejects F64 in a `kernel fun` and in a
# `par(gpu)` body with its message, WGSL with its own, and CUDA (which has `double`) builds both
cat > "$out/f64_par.clvr" <<'EOF'
fun h(a: F64): F64 = a * 2.0f64
export fun twice(out: &mut Slice<F32>) {
  par(gpu) for (i, o in out.elements()) { o = h(o.toF64()).toF32() }
}
EOF
for f in f64_bad f64_par; do
  msg=$("$C" metal "$out/$f.clvr" -o "$out/$f.c" 2>&1) && { echo "FAIL: clever metal accepted $f"; exit 1; }
  grep -q "F64 is not available in Metal kernels" <<<"$msg" || { echo "FAIL: clever metal $f: $msg"; exit 1; }
  msg=$("$C" wgsl "$out/$f.clvr" 2>&1) && { echo "FAIL: clever wgsl accepted $f"; exit 1; }
  grep -q "F64 is not available in WGSL kernels" <<<"$msg" || { echo "FAIL: clever wgsl $f: $msg"; exit 1; }
  "$C" cuda --cu "$out/$f.clvr" -o "$out/$f.cu" || { echo "FAIL: clever cuda --cu rejected $f"; exit 1; }
  grep -q "double" "$out/$f.cu" || { echo "FAIL: clever cuda --cu $f has no double"; exit 1; }
  "$C" cuda "$out/$f.clvr" -o "$out/$f.cuda.c" || { echo "FAIL: clever cuda rejected $f"; exit 1; }
done
echo "ok   F64: Metal and WGSL reject it with their own message, CUDA builds it"

echo "=== 3. Differential tests (interp vs interp-w32 vs compiled C) ==="

# Helper: run on interp and interp-w32 (the exact w32 IR WGSL prints) and check equality
diff_interp() {
  local file="$1" fn="$2"; shift 2
  local r_spec r_w32
  r_spec=$("$C" run "$file" "$fn" "$@")
  r_w32=$("$C" run "$file" "$fn" "$@" --target js)
  if [[ "$r_spec" != "$r_w32" ]]; then
    echo "FAIL diff interp vs interp-w32: $file $fn $*: '$r_spec' vs '$r_w32'"
    exit 1
  fi
  echo "$r_spec"
}

g0=$(diff_interp tests/wgsl/glass_field.clvr renderSample 8 8 0 0.5 1.52)
g1=$(diff_interp tests/wgsl/glass_field.clvr renderSample 8 8 3 1.25 1.45)
u0=$(diff_interp tests/wgsl/u64_limbs.clvr runSplitmix 0x123456789abcdef0 0xfedcba9876543210)
u1=$(diff_interp tests/wgsl/u64_limbs.clvr runSigned 1000 -500 5)
u2=$(diff_interp tests/wgsl/u64_limbs.clvr runNarrow 0x12345679 0xabcdef02)

# Also compile both Clever programs to native C and verify bit-identical results!
"$C" c tests/wgsl/glass_field.clvr -o "$out/glass_field.c"
"$C" c tests/wgsl/u64_limbs.clvr -o "$out/u64_limbs.c"

cat > "$out/driver_glass.c" <<'EOF'
#include <stdio.h>
#include <stdint.h>
#include "glass_field.c"
int main(void) {
  uint32_t a = renderSample(8u, 8u, 0u, clv_b32(0.5f), clv_b32(1.52f));
  uint32_t b = renderSample(8u, 8u, 3u, clv_b32(1.25f), clv_b32(1.45f));
  printf("%u %u\n", a, b);
  return 0;
}
EOF
"$CC" -std=c11 -O2 -w -I"$out" "$out/driver_glass.c" -lm -o "$out/driver_glass"
read -r cg0 cg1 < <("$out/driver_glass")
if [[ "$cg0" != "$g0" || "$cg1" != "$g1" ]]; then
  echo "FAIL glass_field C vs interp: C=($cg0, $cg1) interp=($g0, $g1)"
  exit 1
fi
echo "ok   glass_field.clvr diff (interp == interp-w32 == c: $g0, $g1)"

cat > "$out/driver_u64.c" <<'EOF'
#include <stdio.h>
#include <stdint.h>
#include <inttypes.h>
#include "u64_limbs.c"
int main(void) {
  uint64_t r0 = runSplitmix(0x123456789abcdef0ULL, 0xfedcba9876543210ULL);
  int64_t r1 = runSigned(1000LL, -500LL, 5LL);
  uint32_t r2 = runNarrow(0x12345679u, 0xabcdef02u);
  printf("%" PRIu64 " %" PRId64 " %u\n", r0, r1, r2);
  return 0;
}
EOF
"$CC" -std=c11 -O2 -w -I"$out" "$out/driver_u64.c" -lm -o "$out/driver_u64"
read -r cu0 cu1 cu2 < <("$out/driver_u64")
if [[ "$cu0" != "$u0" || "$cu1" != "$u1" || "$cu2" != "$u2" ]]; then
  echo "FAIL u64_limbs C vs interp: C=($cu0, $cu1, $cu2) interp=($u0, $u1, $u2)"
  exit 1
fi
echo "ok   u64_limbs.clvr diff (interp == interp-w32 == c: $u0, $u1, $u2)"

echo "ALL WGSL TESTS PASSED"
