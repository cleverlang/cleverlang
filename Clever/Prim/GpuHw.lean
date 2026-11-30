import Clever.Flow.IR

/-!
# Clever.Prim.GpuHw — the GPU intrinsics of the intrinsic prelude

Like the CPU intrinsics of `Clever.Prim.Hw`, each is an `@hw` function of
`Clever/Prelude/gpu.clv` whose body **is** its meaning: the interpreter, the Lean model,
wasm, JS, Metal and WGSL all run that body. `clever cuda` replaces them:

* a **scalar** intrinsic by the CUDA statements of `Scalar.cuda` (one PTX `cvt`, `__dp4a`),
  which compute the reference body on every input (NaN results agree up to the payload, which
  no Clever operation observes); `tests/cases/gpu_half` and `gpu_dp4a` compare the two on the
  device;
* a **warp** reduction, a template over a lane function, by its SIMT form
  (`Clever.Flow.GpuWarp`): lane `l` of a warp evaluates the lane function at `l` and
  `__shfl_down_sync` at offsets 1, 2, 4, 8, 16 combines, in lane 0, exactly the pairs of
  the reference's fixed tree (SPEC-v3 §5.4, grain 1), which `__shfl_sync` gives every lane;
* a **warp update** (`warpUpdateF32(c) { i, v -> e }`: `c[i] = e(i, c[i])` for every `i`),
  whose reference runs the worker of lane `l` (elements `l`, `l + 32`, ...) for each `l`, by
  one call of the worker at the thread's own lane and a warp barrier (`Clever.Flow.GpuWarp`).

The C printer can also select an equivalent native instruction sequence, guarded by
the C compiler's feature macro and `CLEVER_NO_HW`. Other builds use the reference body.
-/

namespace Clever.Prim.GpuHw

open Clever.Flow (W)

/-- How a warp reduction combines a pair `(left, right)`. -/
inductive Combine where
  /-- `left + right` (exact `F32` addition). -/
  | fadd
  /-- `right` if `left < right` (an `F32` comparison), else `left`. -/
  | fmax
  /-- `right` if `left < right` (unsigned), else `left`. -/
  | umax
  deriving Repr, BEq, Inhabited

structure Warp where
  name    : String
  /-- The width of the reduced value in Flow. -/
  width   : W
  combine : Combine
  deriving Repr, Inhabited

structure Scalar where
  name : String
  /-- The CUDA body of the function, given the C names of its parameters (after
  `Legalize.legalizeCuda`, so 16-bit values travel as `clv_u32`). -/
  cuda : List String → List String

def warps : List Warp :=
  [⟨"warpSumF32", .w32, .fadd⟩, ⟨"warpMaxF32", .w32, .fmax⟩, ⟨"warpMaxU64", .w64, .umax⟩]

def f16ToF32 : Scalar where
  name := "f16ToF32"
  cuda
    | [h] => [s!"  float clv_r; asm(\"cvt.f32.f16 %0, %1;\" : \"=f\"(clv_r) : \"h\"((unsigned short){h}));",
              "  return __float_as_uint(clv_r);"]
    | _ => ["#error \"f16ToF32: wrong arity\""]

def f32ToF16 : Scalar where
  name := "f32ToF16"
  cuda
    | [x] => [s!"  float clv_x = __uint_as_float((clv_u32){x});",
              "  if (clv_x != clv_x) return 0x7e00u;",
              "  unsigned short clv_r; asm(\"cvt.rn.f16.f32 %0, %1;\" : \"=h\"(clv_r) : \"f\"(clv_x));",
              "  return (clv_u32)clv_r;"]
    | _ => ["#error \"f32ToF16: wrong arity\""]

def dp4a : Scalar where
  name := "dp4a"
  cuda
    | [a, b, c] => [s!"  return (clv_u32)__dp4a((int){a}, (int){b}, (int){c});"]
    | _ => ["#error \"dp4a: wrong arity\""]

def scalars : List Scalar := [f16ToF32, f32ToF16, dp4a]

/-- Native C lowering for an intrinsic that accepts public arguments. Its reference is in `gpu.clv`. -/
structure CpuNative where
  name : String
  feature : String
  instruction : String
  body : List String → List String

def CpuNative.condition (s : CpuNative) : String :=
  s!"defined({s.feature}) && !defined(CLEVER_NO_HW)"

def CpuNative.trustLine (s : CpuNative) : String :=
  s!"assumed     intrinsic {s.name}: {s.instruction} (under {s.feature}) computes its reference body in Clever/Prelude/gpu.clv"

private def f16ToF32Cpu : CpuNative where
  name := "f16ToF32"
  feature := "__F16C__"
  instruction := "_cvtsh_ss"
  body
    | [h] =>
      -- F16C quiets signaling NaNs. Keep the reference's exact sign and payload for all specials.
      [s!"  if (({h} & 0x7c00u) == 0x7c00u) \{",
       s!"    return ((uint32_t)({h} & 0x8000u) << 16) | 0x7f800000u | ((uint32_t)({h} & 0x03ffu) << 13);",
       "  }",
       s!"  return clv_b32(_cvtsh_ss({h}));"]
    | _ => ["#error \"f16ToF32: wrong arity\""]

private def dp4aCpu : CpuNative where
  name := "dp4a"
  feature := "__AVXVNNI__"
  instruction := "_mm_dpbusd_avx_epi32"
  body
    | [a, b, c] =>
      -- VPDPBUSD's first input is unsigned. For each byte, signed(a) = a - 2 * (a & 0x80).
      [s!"  const __m128i clv_a = _mm_cvtsi32_si128((int32_t){a});",
       s!"  const __m128i clv_b = _mm_cvtsi32_si128((int32_t){b});",
       s!"  const __m128i clv_c = _mm_cvtsi32_si128((int32_t){c});",
       "  const __m128i clv_sum = _mm_dpbusd_avx_epi32(clv_c, clv_a, clv_b);",
       s!"  const uint32_t clv_sign = {a} & 0x80808080u;",
       "  if (clv_sign == 0) return (uint32_t)_mm_cvtsi128_si32(clv_sum);",
       "  const __m128i clv_mask = _mm_cvtsi32_si128((int32_t)clv_sign);",
       "  const __m128i clv_correction = _mm_dpbusd_avx_epi32(_mm_setzero_si128(), clv_mask, clv_b);",
       "  return (uint32_t)_mm_cvtsi128_si32(clv_sum) - 2u * (uint32_t)_mm_cvtsi128_si32(clv_correction);"]
    | _ => ["#error \"dp4a: wrong arity\""]

/-- Convert signed integer lanes, scale each half, and add to the F32 accumulators. -/
private def addScaledI32x8Cpu : CpuNative where
  name := "addScaledI32x8"
  feature := "__AVX__"
  instruction := "AVX packed signed conversion, float multiply and add"
  body
    | [sums, terms, lo, hi] =>
      [s!"  __m128 lowScale = _mm_set1_ps(clv_f32({lo}));",
       s!"  __m128 highScale = _mm_set1_ps(clv_f32({hi}));",
       "  __m256 scale = _mm256_insertf128_ps(_mm256_castps128_ps256(lowScale), highScale, 1);",
       s!"  __m256 product = _mm256_mul_ps(scale, _mm256_cvtepi32_ps((__m256i){terms}));",
       "  /* Keep the product rounded to F32 even when C allows contraction. */",
       "  __asm__(\"\" : \"+x\"(product));",
       s!"  __m256 result = _mm256_add_ps(_mm256_castsi256_ps((__m256i){sums}), product);",
       "  __m256 isNan = _mm256_cmp_ps(result, result, _CMP_UNORD_Q);",
       "  __m256 quietNan = _mm256_set1_ps(clv_f32(0x7fc00000u));",
       "  return (clv_v8u32)_mm256_castps_si256(_mm256_blendv_ps(result, quietNan, isNan));"]
    | _ => ["#error \"addScaledI32x8: wrong arity\""]

/-- Apply the per-lane quantization scales and offsets and add to the F32 accumulators. -/
private def accumulateBiasedI32x16Cpu : CpuNative where
  name := "accumulateBiasedI32x16"
  feature := "__AVX512F__"
  instruction := "AVX-512 packed signed conversion, float multiply, subtract and add"
  body
    | [sums, terms, scales, biases, weight] =>
      [s!"  __m512 scale = _mm512_castsi512_ps(_mm512_loadu_si512({scales}));",
       s!"  __m512 bias = _mm512_castsi512_ps(_mm512_loadu_si512({biases}));",
       s!"  __m512 acc = _mm512_castsi512_ps(_mm512_loadu_si512({sums}));",
       s!"  __m512 product = _mm512_mul_ps(_mm512_cvtepi32_ps((__m512i){terms}), scale);",
       "  /* Both products round to F32 before the following addition or subtraction. */",
       "  __asm__(\"\" : \"+v\"(product));",
       s!"  product = _mm512_mul_ps(_mm512_set1_ps(clv_f32({weight})), _mm512_sub_ps(product, bias));",
       "  __asm__(\"\" : \"+v\"(product));",
       s!"  _mm512_storeu_si512({sums}, _mm512_castps_si512(_mm512_add_ps(acc, product)));"]
    | _ => ["#error \"accumulateBiasedI32x16: wrong arity\""]

/-- Accumulate sixteen scaled binary16 values in F32. -/
private def accumulateScaledF16x16Cpu : CpuNative where
  name := "accumulateScaledF16x16"
  feature := "__AVX512F__"
  instruction := "AVX-512 packed binary16 conversion, float multiply and add"
  body
    | [sums, values, scale] =>
      [s!"  __m512 acc = _mm512_castsi512_ps(_mm512_loadu_si512({sums}));",
       s!"  __m512 product = _mm512_mul_ps(_mm512_cvtph_ps((__m256i){values}), _mm512_set1_ps(clv_f32({scale})));",
       "  /* Round the product to F32 before addition. */",
       "  __asm__(\"\" : \"+v\"(product));",
       s!"  _mm512_storeu_si512({sums}, _mm512_castps_si512(_mm512_add_ps(acc, product)));"]
    | _ => ["#error \"accumulateScaledF16x16: wrong arity\""]

/-- Accumulate sixteen binary16 values with independent F32 scales. -/
private def accumulateF16F32x16Cpu : CpuNative where
  name := "accumulateF16F32x16"
  feature := "__AVX512F__"
  instruction := "AVX-512 packed binary16 conversion, float multiply and add"
  body
    | [sums, values, scales] =>
      [s!"  __m512 acc = _mm512_castsi512_ps(_mm512_loadu_si512({sums}));",
       s!"  __m512 coeff = _mm512_castsi512_ps(_mm512_loadu_si512({scales}));",
       s!"  __m512 product = _mm512_mul_ps(_mm512_cvtph_ps((__m256i){values}), coeff);",
       "  /* Round the product to F32 before addition. */",
       "  __asm__(\"\" : \"+v\"(product));",
       s!"  _mm512_storeu_si512({sums}, _mm512_castps_si512(_mm512_add_ps(acc, product)));"]
    | _ => ["#error \"accumulateF16F32x16: wrong arity\""]

def cpuNative? (name : String) : Option CpuNative :=
  [f16ToF32Cpu, dp4aCpu, addScaledI32x8Cpu, accumulateBiasedI32x16Cpu,
   accumulateScaledF16x16Cpu, accumulateF16F32x16Cpu].find? (·.name == name)

def cpuPrelude (used : List CpuNative) : List String :=
  if used.isEmpty then [] else
  ["#if " ++ " || ".intercalate (used.map CpuNative.condition), "#include <immintrin.h>", "#endif"] ++
  ["#if defined(CLEVER_HW_REPORT)"] ++
  used.flatMap (fun s =>
    [s!"#if {s.condition}", s!"#pragma message(\"clever hw: {s.name}: instructions ({s.instruction})\")",
     "#else", s!"#pragma message(\"clever hw: {s.name}: reference body\")", "#endif"]) ++ ["#endif", ""]

/-- The warp updates: each lane of a warp updates its own elements of a chunk. -/
def updates : List String := ["warpUpdateF32", "warpUpdateU32"]

def findWarp? (name : String) : Option Warp := warps.find? (·.name == name)

def findScalar? (name : String) : Option Scalar := scalars.find? (·.name == name)

/-- Every GPU intrinsic's name. -/
def names : List String := warps.map (·.name) ++ updates ++ scalars.map (·.name)

end Clever.Prim.GpuHw
