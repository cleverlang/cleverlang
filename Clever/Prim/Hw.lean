/-!
# Clever.Prim.Hw — hardware intrinsics: the instruction side (SPEC-v1 §8)

An intrinsic **is** its reference implementation, an ordinary Clever function marked
`@hw("name")` in the embedded prelude `Clever/Prelude/hw.clv`. The interpreter, the Lean
model and both wasm routes compile that body. This file holds what only the C printer
needs: for each intrinsic name, its hardware arms: the feature macro that selects the instructions
and the C statements. The printer emits

```c
static inline R clv_fK_name(params) {   /* always_inline: it takes or returns a Vec */
#if defined(FEATURE) && !defined(CLEVER_NO_HW)
  <hardware arm>
#elif defined(FEATURE2) && !defined(CLEVER_NO_HW)     /* for each further arm */
  <hardware arm>
#else
  <the compiled reference body>
#endif
}
```

"The instruction computes the reference" is assumed; `tests/hw/run.sh` tests it (§8.4) and
`clever trust` lists it once per intrinsic used.

ACLE argument order (Arm C Language Extensions, Crypto intrinsics): `vsha256hq_u32(abcd,
efgh, wk)` returns the new `abcd` and `vsha256h2q_u32(efgh, abcd, wk)` the new `efgh`, both
from the *old* `abcd`. `vsha512hq_u64(d, n, m)` and `vsha512h2q_u64(d, n, m)` are SHA512H /
SHA512H2 `Qd, Qn, Vm.2D` with the accumulator `Qd` first. The SHA-512 two-round lowering is
derived in `docs/spec/SPEC-v1.md` §8.2.

Owner: Vector.
-/

namespace Clever.Prim.Hw

/-- The instructions of a further instruction set (x86 beside Arm). -/
structure Arm where
  /-- The C feature macro that must be defined. -/
  feature : String
  /-- The C functions the arm calls (for the build report). -/
  uses    : List String
  /-- The C statements, as `Intrinsic.body`. -/
  body    : List String → String → List String
  /-- Further feature macros that must also be defined (`aesHardware`'s x86 arm needs both
  `__AES__` and `__PCLMUL__`). -/
  also    : List String := []

/-- One intrinsic: its Arm hardware arm, and the arms of other instruction sets. -/
structure Intrinsic where
  name         : String
  /-- The C feature macro (ACLE) that must be defined for the hardware arm. -/
  feature      : String
  /-- The ACLE functions the arm calls (for the build report). -/
  uses         : List String
  /-- Whether the hardware arm requires `<arm_neon.h>`. -/
  usesNeon     : Bool := true
  /-- Whether the hardware arm requires `<arm_acle.h>` (CRC32 intrinsics). -/
  usesAcle     : Bool := false
  /-- Whether an x86 arm requires `<nmmintrin.h>` (the SSE4.2 CRC32 instruction). -/
  usesSse42    : Bool := false
  /-- Whether the C wrapper should be `static inline __attribute__((always_inline))`. -/
  alwaysInline : Bool := true
  /-- The C statements of the hardware arm, given the C names of the parameters (in order)
  and the C result type (`struct clv_ret_…` with fields `r0, r1, …` for a tuple). -/
  body         : List String → String → List String
  /-- The x86 arms, tried after the Arm one. Each requires `<wmmintrin.h>`. -/
  x86          : List Arm := []
  /-- A build-time query rather than a computation: the arms return what the target has, and
  differ from the reference body by design (§8.2, `aesHardware`). -/
  query        : Bool := false

/-- All arms, in the order they are tried. -/
def Intrinsic.arms (i : Intrinsic) : List Arm :=
  { feature := i.feature, uses := i.uses, body := i.body } :: i.x86

private def u8x16 (x : String) : String := s!"(uint8x16_t){x}"
private def u32x4 (x : String) : String := s!"(uint32x4_t){x}"
private def u64x2 (x : String) : String := s!"(uint64x2_t){x}"
private def m128 (x : String) : String := s!"(__m128i){x}"

/-- `#include <arm_acle.h>` under its feature test (CRC32). -/
def acleInclude : List String :=
  ["#if defined(__ARM_FEATURE_CRC32) && !defined(CLEVER_NO_HW)", "#include <arm_acle.h>", "#endif"]

/-- `#include <nmmintrin.h>` (SSE4.2: the CRC32 instruction, CRC-32C) under its feature test. -/
def nmmInclude : List String :=
  ["#if defined(__SSE4_2__) && !defined(CLEVER_NO_HW)", "#include <nmmintrin.h>", "#endif"]

/-- `#include <wmmintrin.h>` (AES-NI and PCLMULQDQ) under its feature test. -/
def wmmInclude : List String :=
  ["#if (defined(__AES__) || defined(__PCLMUL__)) && !defined(CLEVER_NO_HW)",
   "#include <wmmintrin.h>", "#endif"]

def sha256Rounds4 : Intrinsic where
  name := "sha256Rounds4"
  feature := "__ARM_FEATURE_SHA2"
  uses := ["vsha256hq_u32", "vsha256h2q_u32"]
  body ps r := match ps with
    | [abcd, efgh, wk] =>
      [s!"  uint32x4_t hw_x = {u32x4 abcd}, hw_y = {u32x4 efgh}, hw_k = {u32x4 wk};",
       s!"  {r} hw_r;",
       "  hw_r.r0 = (clv_v4u32)vsha256hq_u32(hw_x, hw_y, hw_k);",
       "  hw_r.r1 = (clv_v4u32)vsha256h2q_u32(hw_y, hw_x, hw_k);",
       "  return hw_r;"]
    | _ => ["#error \"sha256Rounds4: wrong arity\""]

def sha256Sched4 : Intrinsic where
  name := "sha256Sched4"
  feature := "__ARM_FEATURE_SHA2"
  uses := ["vsha256su0q_u32", "vsha256su1q_u32"]
  body ps _ := match ps with
    | [w0, w1, w2, w3] =>
      [s!"  return (clv_v4u32)vsha256su1q_u32(vsha256su0q_u32({u32x4 w0}, {u32x4 w1}), {u32x4 w2}, {u32x4 w3});"]
    | _ => ["#error \"sha256Sched4: wrong arity\""]

/-- Two rounds, rotating: `(ab, cd, ef, gh)` becomes `(H2, ab, cd + H, ef)` where `H` holds
`(T1 of round t+1, T1 of round t)` and `H2 = (a'', a')` (§8.2). -/
def sha512Rounds2 : Intrinsic where
  name := "sha512Rounds2"
  feature := "__ARM_FEATURE_SHA512"
  uses := ["vsha512hq_u64", "vsha512h2q_u64"]
  body ps r := match ps with
    | [ab, cd, ef, gh, wk] =>
      [s!"  uint64x2_t hw_ab = {u64x2 ab}, hw_cd = {u64x2 cd}, hw_ef = {u64x2 ef}, hw_gh = {u64x2 gh}, hw_k = {u64x2 wk};",
       "  uint64x2_t hw_s = vaddq_u64(vextq_u64(hw_k, hw_k, 1), hw_gh);",
       "  uint64x2_t hw_t = vsha512hq_u64(hw_s, vextq_u64(hw_ef, hw_gh, 1), vextq_u64(hw_cd, hw_ef, 1));",
       s!"  {r} hw_r;",
       "  hw_r.r0 = (clv_v2u64)vsha512h2q_u64(hw_t, hw_cd, hw_ab);",
       s!"  hw_r.r1 = {ab};",
       "  hw_r.r2 = (clv_v2u64)vaddq_u64(hw_cd, hw_t);",
       s!"  hw_r.r3 = {ef};",
       "  return hw_r;"]
    | _ => ["#error \"sha512Rounds2: wrong arity\""]

def sha512Sched2 : Intrinsic where
  name := "sha512Sched2"
  feature := "__ARM_FEATURE_SHA512"
  uses := ["vsha512su0q_u64", "vsha512su1q_u64"]
  body ps _ := match ps with
    | [w0, w1, w4, w5, w7] =>
      [s!"  return (clv_v2u64)vsha512su1q_u64(vsha512su0q_u64({u64x2 w0}, {u64x2 w1}), {u64x2 w7}, vextq_u64({u64x2 w4}, {u64x2 w5}, 1));"]
    | _ => ["#error \"sha512Sched2: wrong arity\""]

/-! ### Keccak-f[1600] on the SHA-3 instructions

Lane (x, y) of the state (index x + 5y) is one `uint64x2_t`: the state in its low half
(`keccakP1600`), or two states in the two halves (`keccakP1600x2`). A round is

* theta: `c[x] = EOR3(EOR3(a[x,0], a[x,1], a[x,2]), a[x,3], a[x,4])`,
  `d[x] = RAX1(c[x-1], c[x+1]) = c[x-1] ^ rotl(c[x+1], 1)`;
* rho and pi: `b[y, 2x+3y] = XAR(a[x,y], d[x], 64 - r[x,y]) = rotl(a[x,y] ^ d[x], r[x,y])`
  (`EOR` for lane (0, 0), whose offset is 0);
* chi: `a[x,y] = BCAX(b[x,y], b[x+2,y], b[x+1,y]) = b[x,y] ^ (~b[x+1,y] & b[x+2,y])`;
* iota: `a[0,0] ^= RC[round]`.

ACLE (Crypto, SHA-3): `veor3q_u64(a, b, c) = a ^ b ^ c`, `vrax1q_u64(a, b) = a ^ rotl(b, 1)`,
`vxarq_u64(a, b, k) = rotr(a ^ b, k)`, `vbcaxq_u64(a, b, c) = a ^ (b & ~c)`. -/

/-- The rho offsets r[x][y] (FIPS 202 Table 2). -/
def keccakRho : Array (Array Nat) :=
  #[#[0, 36, 3, 41, 18], #[1, 44, 10, 45, 2], #[62, 6, 43, 15, 61], #[28, 55, 25, 21, 56],
    #[27, 20, 39, 8, 14]]

/-- The round constants (FIPS 202 §3.2.5). -/
def keccakRC : List String :=
  ["0x0000000000000001", "0x0000000000008082", "0x800000000000808a", "0x8000000080008000",
   "0x000000000000808b", "0x0000000080000001", "0x8000000080008081", "0x8000000000008009",
   "0x000000000000008a", "0x0000000000000088", "0x0000000080008009", "0x000000008000000a",
   "0x000000008000808b", "0x800000000000008b", "0x8000000000008089", "0x8000000000008003",
   "0x8000000000008002", "0x8000000000000080", "0x000000000000800a", "0x800000008000000a",
   "0x8000000080008081", "0x8000000000008080", "0x0000000080000001", "0x8000000080008008"]

/-- The single 24-lane Pi cycle `1 → 10 → 7 → … → 6 → 1` (`dst = y + 5*((2x+3y)%5)`). -/
private def keccakPiCycle : Array Nat :=
  #[1, 10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6]

/-- In-place per-row Chi on `hw_a0 .. hw_a24` (at most 27 live SIMD vectors). -/
private def keccakChiInPlace (indent : String) : List String := Id.run do
  let a (i : Nat) := s!"hw_a{i}"
  let mut out : Array String := #[]
  for y in [0:5] do
    let b := 5 * y
    out := out.push s!"{indent}\{ uint64x2_t hw_t0 = {a b}, hw_t1 = {a (b+1)};"
    out := out.push s!"{indent}  {a b} = vbcaxq_u64(hw_t0, {a (b+2)}, hw_t1);"
    out := out.push s!"{indent}  {a (b+1)} = vbcaxq_u64(hw_t1, {a (b+3)}, {a (b+2)});"
    out := out.push s!"{indent}  {a (b+2)} = vbcaxq_u64({a (b+2)}, {a (b+4)}, {a (b+3)});"
    out := out.push s!"{indent}  {a (b+3)} = vbcaxq_u64({a (b+3)}, hw_t0, {a (b+4)});"
    out := out.push s!"{indent}  {a (b+4)} = vbcaxq_u64({a (b+4)}, hw_t1, hw_t0); }"
  return out.toList

/-- Rounds `lo .. hi - 1` on `hw_a0 .. hw_a24`, walking the 24-lane Pi cycle in reverse
in-place so peak live SIMD vectors stay at 31 (within `v0..v31`, avoiding register spills). -/
def keccakRoundsRange (lo hi : Nat) : List String := Id.run do
  let a (i : Nat) := s!"hw_a{i}"
  let mut out : Array String := #[
    s!"  static const uint64_t hw_rc[24] = \{{", ".intercalate keccakRC}};",
    s!"  for (int hw_r = {lo}; hw_r < {hi}; hw_r++) \{"]
  for x in [0:5] do
    out := out.push s!"    uint64x2_t hw_c{x} = veor3q_u64(veor3q_u64({a x}, {a (x+5)}, {a (x+10)}), {a (x+15)}, {a (x+20)});"
  for x in [0:5] do
    out := out.push s!"    uint64x2_t hw_d{x} = vrax1q_u64(hw_c{(x+4)%5}, hw_c{(x+1)%5});"
  out := out.push "    hw_a0 = veorq_u64(hw_a0, hw_d0);"
  let first := keccakPiCycle[0]!
  let rFirst := keccakRho[first % 5]![first / 5]!
  out := out.push s!"    uint64x2_t hw_t = vxarq_u64({a first}, hw_d{first % 5}, {64 - rFirst});"
  -- Walk the cycle in reverse: dst = cycle[k], src = cycle[k-1] (wrapping k=0 from cycle[23]).
  for step in [0:23] do
    let dstIdx := (24 - step) % 24
    let srcIdx := (23 - step) % 24
    let dst := keccakPiCycle[dstIdx]!
    let src := keccakPiCycle[srcIdx]!
    let r := keccakRho[src % 5]![src / 5]!
    out := out.push s!"    {a dst} = vxarq_u64({a src}, hw_d{src % 5}, {64 - r});"
  out := out.push s!"    {a keccakPiCycle[1]!} = hw_t;"
  out := out ++ keccakChiInPlace "    "
  out := out.push "    hw_a0 = veorq_u64(hw_a0, vdupq_n_u64(hw_rc[hw_r]));"
  out := out.push "  }"
  return out.toList

/-- The 24 rounds on `hw_a0 .. hw_a24` (declared by the caller). -/
def keccakRounds : List String := keccakRoundsRange 0 24

/-- Specialized Round 0 when only `nonzero` lanes are initialized (`hw_i{k}`); declares all
25 `hw_a0 .. hw_a24` after Round 0 with zero unused lane loads or `EOR3`s on zero lanes. -/
private def keccakShortRound0 (nonzero : List Nat) : List String := Id.run do
  let mut out : Array String := #["  uint64x2_t hw_z = vdupq_n_u64(0);"]
  for x in [0:5] do
    let col := ([0, 1, 2, 3, 4].map (fun y => x + 5 * y)).filter (nonzero.contains ·)
    let expr := match col with
      | [] => "hw_z"
      | [i] => s!"hw_i{i}"
      | [i, j] => s!"veorq_u64(hw_i{i}, hw_i{j})"
      | [i, j, k] => s!"veor3q_u64(hw_i{i}, hw_i{j}, hw_i{k})"
      | i :: j :: k :: rest =>
        rest.foldl (fun acc m => s!"veorq_u64({acc}, hw_i{m})") s!"veor3q_u64(hw_i{i}, hw_i{j}, hw_i{k})"
    out := out.push s!"  uint64x2_t hw_c{x} = {expr};"
  for x in [0:5] do
    out := out.push s!"  uint64x2_t hw_d{x} = vrax1q_u64(hw_c{(x+4)%5}, hw_c{(x+1)%5});"
  let mut lanes : Array String := Array.replicate 25 ""
  for x in [0:5] do
    for y in [0:5] do
      let idx := x + 5 * y
      let r := keccakRho[x]![y]!
      let dst := y + 5 * ((2 * x + 3 * y) % 5)
      let e :=
        if r == 0 then
          if nonzero.contains idx then s!"veorq_u64(hw_i{idx}, hw_d{x})" else s!"hw_d{x}"
        else if nonzero.contains idx then
          s!"vxarq_u64(hw_i{idx}, hw_d{x}, {64 - r})"
        else
          s!"vxarq_u64(hw_z, hw_d{x}, {64 - r})"
      lanes := lanes.set! dst s!"  uint64x2_t hw_a{dst} = {e};"
  out := out ++ lanes
  out := out ++ keccakChiInPlace "  "
  out := out.push "  hw_a0 = veorq_u64(hw_a0, vdupq_n_u64(0x0000000000000001ULL));"
  return out.toList

/-- Row-0-only Round 23: computes only `hw_a0 .. hw_a3` (skipping 19 XARs and 21 BCAXs). -/
private def keccakFinalRow0 : List String := Id.run do
  let a (i : Nat) := s!"hw_a{i}"
  let mut out : Array String := #[]
  for x in [0:5] do
    out := out.push s!"  uint64x2_t hw_f{x} = veor3q_u64(veor3q_u64({a x}, {a (x+5)}, {a (x+10)}), {a (x+15)}, {a (x+20)});"
  for x in [0:5] do
    out := out.push s!"  uint64x2_t hw_g{x} = vrax1q_u64(hw_f{(x+4)%5}, hw_f{(x+1)%5});"
  out := out.push "  uint64x2_t hw_r0 = veorq_u64(hw_a0, hw_g0);"
  out := out.push "  uint64x2_t hw_r1 = vxarq_u64(hw_a6, hw_g1, 20);"
  out := out.push "  uint64x2_t hw_r2 = vxarq_u64(hw_a12, hw_g2, 21);"
  out := out.push "  uint64x2_t hw_r3 = vxarq_u64(hw_a18, hw_g3, 43);"
  out := out.push "  uint64x2_t hw_r4 = vxarq_u64(hw_a24, hw_g4, 50);"
  out := out.push "  hw_a0 = veorq_u64(vbcaxq_u64(hw_r0, hw_r2, hw_r1), vdupq_n_u64(0x8000000080008008ULL));"
  out := out.push "  hw_a1 = vbcaxq_u64(hw_r1, hw_r3, hw_r2);"
  out := out.push "  hw_a2 = vbcaxq_u64(hw_r2, hw_r4, hw_r3);"
  out := out.push "  hw_a3 = vbcaxq_u64(hw_r3, hw_r0, hw_r4);"
  return out.toList

def keccakP1600 : Intrinsic where
  name := "keccakP1600"
  feature := "__ARM_FEATURE_SHA3"
  uses := ["veor3q_u64", "vrax1q_u64", "vxarq_u64", "vbcaxq_u64"]
  alwaysInline := false
  body ps _ := match ps with
    | [s] =>
      (List.range 25).map (fun i => s!"  uint64x2_t hw_a{i} = vdupq_n_u64(clv_ld64({s} + {8*i}));") ++
      keccakRounds ++
      (List.range 25).map (fun i => s!"  clv_st64({s} + {8*i}, vgetq_lane_u64(hw_a{i}, 0));")
    | _ => ["#error \"keccakP1600: wrong arity\""]

def keccakP1600x2 : Intrinsic where
  name := "keccakP1600x2"
  feature := "__ARM_FEATURE_SHA3"
  uses := ["veor3q_u64", "vrax1q_u64", "vxarq_u64", "vbcaxq_u64"]
  alwaysInline := false
  body ps _ := match ps with
    | [s0, s1] =>
      (List.range 25).map (fun i =>
        s!"  uint64x2_t hw_a{i} = vcombine_u64(vcreate_u64(clv_ld64({s0} + {8*i})), vcreate_u64(clv_ld64({s1} + {8*i})));") ++
      keccakRounds ++
      (List.range 25).flatMap (fun i =>
        [s!"  clv_st64({s0} + {8*i}, vgetq_lane_u64(hw_a{i}, 0));",
         s!"  clv_st64({s1} + {8*i}, vgetq_lane_u64(hw_a{i}, 1));"])
    | _ => ["#error \"keccakP1600x2: wrong arity\""]

def keccak256_32 : Intrinsic where
  name := "keccak256_32"
  feature := "__ARM_FEATURE_SHA3"
  uses := ["veor3q_u64", "vrax1q_u64", "vxarq_u64", "vbcaxq_u64"]
  alwaysInline := false
  body ps _ := match ps with
    | [src, out] =>
      (List.range 4).map (fun i => s!"  uint64x2_t hw_i{i} = vdupq_n_u64(clv_ld64({src} + {8*i}));") ++
      ["  uint64x2_t hw_i4 = vdupq_n_u64(1ULL);",
       "  uint64x2_t hw_i16 = vdupq_n_u64(0x8000000000000000ULL);"] ++
      keccakShortRound0 [0, 1, 2, 3, 4, 16] ++
      keccakRoundsRange 1 23 ++
      keccakFinalRow0 ++
      (List.range 4).map (fun i => s!"  clv_st64({out} + {8*i}, vgetq_lane_u64(hw_a{i}, 0));")
    | _ => ["#error \"keccak256_32: wrong arity\""]

def keccak256_64 : Intrinsic where
  name := "keccak256_64"
  feature := "__ARM_FEATURE_SHA3"
  uses := ["veor3q_u64", "vrax1q_u64", "vxarq_u64", "vbcaxq_u64"]
  alwaysInline := false
  body ps _ := match ps with
    | [src, out] =>
      (List.range 8).map (fun i => s!"  uint64x2_t hw_i{i} = vdupq_n_u64(clv_ld64({src} + {8*i}));") ++
      ["  uint64x2_t hw_i8 = vdupq_n_u64(1ULL);",
       "  uint64x2_t hw_i16 = vdupq_n_u64(0x8000000000000000ULL);"] ++
      keccakShortRound0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 16] ++
      keccakRoundsRange 1 23 ++
      keccakFinalRow0 ++
      (List.range 4).map (fun i => s!"  clv_st64({out} + {8*i}, vgetq_lane_u64(hw_a{i}, 0));")
    | _ => ["#error \"keccak256_64: wrong arity\""]

/-- The carry-less product of the low lanes: PMULL `Vd.1Q, Vn.1D, Vm.1D`, whose 128-bit result
is the low 64 bits in lane 0 and the high in lane 1. ACLE: `vmull_p64(poly64_t, poly64_t)`
returns a `poly128_t`; the AES feature macro covers PMULL on 64-bit elements. -/
def clmulLo : Intrinsic where
  name := "clmulLo"
  feature := "__ARM_FEATURE_AES"
  uses := ["vmull_p64"]
  body ps _ := match ps with
    | [a, b] =>
      [s!"  return (clv_v2u64)vreinterpretq_u64_p128(vmull_p64((poly64_t)vgetq_lane_u64({u64x2 a}, 0), (poly64_t)vgetq_lane_u64({u64x2 b}, 0)));"]
    | _ => ["#error \"clmulLo: wrong arity\""]
  x86 := [{ feature := "__PCLMUL__", uses := ["_mm_clmulepi64_si128"], body := fun ps _ => match ps with
    | [a, b] => [s!"  return (clv_v2u64)_mm_clmulepi64_si128({m128 a}, {m128 b}, 0x00);"]
    | _ => ["#error \"clmulLo: wrong arity\""] }]

/-- The carry-less product of the high lanes: PMULL2 `Vd.1Q, Vn.2D, Vm.2D`. ACLE:
`vmull_high_p64(poly64x2_t, poly64x2_t)` returns a `poly128_t`. -/
def clmulHi : Intrinsic where
  name := "clmulHi"
  feature := "__ARM_FEATURE_AES"
  uses := ["vmull_high_p64"]
  body ps _ := match ps with
    | [a, b] =>
      [s!"  return (clv_v2u64)vreinterpretq_u64_p128(vmull_high_p64(vreinterpretq_p64_u64({u64x2 a}), vreinterpretq_p64_u64({u64x2 b})));"]
    | _ => ["#error \"clmulHi: wrong arity\""]
  x86 := [{ feature := "__PCLMUL__", uses := ["_mm_clmulepi64_si128"], body := fun ps _ => match ps with
    | [a, b] => [s!"  return (clv_v2u64)_mm_clmulepi64_si128({m128 a}, {m128 b}, 0x11);"]
    | _ => ["#error \"clmulHi: wrong arity\""] }]

/-- IEEE 802.3 CRC-32 byte step: CRC32B (`__crc32b`). -/
def crc32u8 : Intrinsic where
  name := "crc32u8"
  feature := "__ARM_FEATURE_CRC32"
  uses := ["__crc32b"]
  usesNeon := false
  usesAcle := true
  body ps _ := match ps with
    | [crc, data] => [s!"  return __crc32b({crc}, {data});"]
    | _ => ["#error \"crc32u8: wrong arity\""]

/-- IEEE 802.3 CRC-32 32-bit word step: CRC32W (`__crc32w`). -/
def crc32u32 : Intrinsic where
  name := "crc32u32"
  feature := "__ARM_FEATURE_CRC32"
  uses := ["__crc32w"]
  usesNeon := false
  usesAcle := true
  body ps _ := match ps with
    | [crc, data] => [s!"  return __crc32w({crc}, {data});"]
    | _ => ["#error \"crc32u32: wrong arity\""]

/-- IEEE 802.3 CRC-32 64-bit word step: CRC32X (`__crc32d`). -/
def crc32u64 : Intrinsic where
  name := "crc32u64"
  feature := "__ARM_FEATURE_CRC32"
  uses := ["__crc32d"]
  usesNeon := false
  usesAcle := true
  body ps _ := match ps with
    | [crc, data] => [s!"  return __crc32d({crc}, {data});"]
    | _ => ["#error \"crc32u64: wrong arity\""]

/-- Castagnoli CRC-32C byte step: CRC32CB (`__crc32cb`); x86 SSE4.2 `_mm_crc32_u8`. -/
def crc32cu8 : Intrinsic where
  name := "crc32cu8"
  feature := "__ARM_FEATURE_CRC32"
  uses := ["__crc32cb"]
  usesNeon := false
  usesAcle := true
  usesSse42 := true
  body ps _ := match ps with
    | [crc, data] => [s!"  return __crc32cb({crc}, {data});"]
    | _ => ["#error \"crc32cu8: wrong arity\""]
  x86 := [{ feature := "__SSE4_2__", uses := ["_mm_crc32_u8"], body := fun ps _ => match ps with
    | [crc, data] => [s!"  return _mm_crc32_u8({crc}, {data});"]
    | _ => ["#error \"crc32cu8: wrong arity\""] }]

/-- Castagnoli CRC-32C 32-bit word step: CRC32CW (`__crc32cw`); x86 SSE4.2 `_mm_crc32_u32`. -/
def crc32cu32 : Intrinsic where
  name := "crc32cu32"
  feature := "__ARM_FEATURE_CRC32"
  uses := ["__crc32cw"]
  usesNeon := false
  usesAcle := true
  usesSse42 := true
  body ps _ := match ps with
    | [crc, data] => [s!"  return __crc32cw({crc}, {data});"]
    | _ => ["#error \"crc32cu32: wrong arity\""]
  x86 := [{ feature := "__SSE4_2__", uses := ["_mm_crc32_u32"], body := fun ps _ => match ps with
    | [crc, data] => [s!"  return _mm_crc32_u32({crc}, {data});"]
    | _ => ["#error \"crc32cu32: wrong arity\""] }]

/-- Castagnoli CRC-32C 64-bit word step: CRC32CX (`__crc32cd`); x86 SSE4.2 `_mm_crc32_u64`
on x86-64, two `_mm_crc32_u32` (low word first) on 32-bit x86. -/
def crc32cu64 : Intrinsic where
  name := "crc32cu64"
  feature := "__ARM_FEATURE_CRC32"
  uses := ["__crc32cd"]
  usesNeon := false
  usesAcle := true
  usesSse42 := true
  body ps _ := match ps with
    | [crc, data] => [s!"  return __crc32cd({crc}, {data});"]
    | _ => ["#error \"crc32cu64: wrong arity\""]
  x86 := [{ feature := "__SSE4_2__", uses := ["_mm_crc32_u64"], body := fun ps _ => match ps with
    | [crc, data] =>
      ["#if defined(__x86_64__)",
       s!"  return (uint32_t)_mm_crc32_u64({crc}, {data});",
       "#else",
       s!"  return _mm_crc32_u32(_mm_crc32_u32({crc}, (uint32_t){data}), (uint32_t)({data} >> 32));",
       "#endif"]
    | _ => ["#error \"crc32cu64: wrong arity\""] }]

/-- Unsigned 8-bit 4-way dot product accumulating into 4xU32: UDOT (`vdotq_u32`). -/
def udotU8 : Intrinsic where
  name := "udotU8"
  feature := "__ARM_FEATURE_DOTPROD"
  uses := ["vdotq_u32"]
  body ps _ := match ps with
    | [acc, a, b] =>
      [s!"  return (clv_v4u32)vdotq_u32({u32x4 acc}, {u8x16 a}, {u8x16 b});"]
    | _ => ["#error \"udotU8: wrong arity\""]

/-! ### AES rounds

The round key is added last, as AESENC does. AESE adds its key first, so the Arm arm passes it
a zero key and adds the round key with EOR; LLVM folds `AESE(x ^ k, 0)` into `AESE(x, k)`, so
in a run of rounds every EOR but the last disappears into the next AESE, and AESE/AESMC stay
the adjacent pairs the cores fuse (`tests/asm/aes_ctr.toml`). ACLE: `vaeseq_u8(s, k)` is
`SubBytes(ShiftRows(s ^ k))`, `vaesdq_u8(s, k)` is `InvSubBytes(InvShiftRows(s ^ k))`,
`vaesmcq_u8` and `vaesimcq_u8` are MixColumns and InvMixColumns. -/

/-- The C expressions of one round: Arm and x86. -/
private def aesRound (dec last : Bool) : (String → String → String) × (String → String → String) :=
  let sub (s : String) := s!"{if dec then "vaesdq_u8" else "vaeseq_u8"}({u8x16 s}, vdupq_n_u8(0))"
  let mix (e : String) := if last then e else s!"{if dec then "vaesimcq_u8" else "vaesmcq_u8"}({e})"
  let x := s!"_mm_aes{if dec then "dec" else "enc"}{if last then "last" else ""}_si128"
  (fun s k => s!"(clv_v16u8)veorq_u8({mix (sub s)}, {u8x16 k})",
   fun s k => s!"(clv_v16u8){x}({m128 s}, {m128 k})")

private def aesUses (dec last : Bool) : List String × List String :=
  ((if dec then ["vaesdq_u8"] else ["vaeseq_u8"]) ++
     (if last then [] else if dec then ["vaesimcq_u8"] else ["vaesmcq_u8"]),
   [s!"_mm_aes{if dec then "dec" else "enc"}{if last then "last" else ""}_si128"])

/-- One block, one round. -/
private def aes1 (name : String) (dec last : Bool) : Intrinsic where
  name
  feature := "__ARM_FEATURE_AES"
  uses := (aesUses dec last).1
  body := emit (aesRound dec last).1
  x86 := [{ feature := "__AES__", uses := (aesUses dec last).2, body := emit (aesRound dec last).2 }]
where emit (e : String → String → String) (ps : List String) (_ : String) : List String :=
  match ps with
  | [s, k] => [s!"  return {e s k};"]
  | _ => [s!"#error \"{name}: wrong arity\""]

/-- Four blocks, one round under one key. -/
private def aes4 (name : String) (last : Bool) : Intrinsic where
  name
  feature := "__ARM_FEATURE_AES"
  uses := (aesUses false last).1
  body := emit (aesRound false last).1
  x86 := [{ feature := "__AES__", uses := (aesUses false last).2, body := emit (aesRound false last).2 }]
where emit (e : String → String → String) (ps : List String) (r : String) : List String :=
  match ps with
  | [s0, s1, s2, s3, k] =>
    [s!"  {r} hw_r;"] ++
    ([s0, s1, s2, s3].zipIdx.map fun (s, j) => s!"  hw_r.r{j} = {e s k};") ++ ["  return hw_r;"]
  | _ => [s!"#error \"{name}: wrong arity\""]

def aesEncRound := aes1 "aesEncRound" false false
def aesEncLastRound := aes1 "aesEncLastRound" false true
def aesDecRound := aes1 "aesDecRound" true false
def aesDecLastRound := aes1 "aesDecLastRound" true true
def aesEncRound4 := aes4 "aesEncRound4" false
def aesEncLastRound4 := aes4 "aesEncLastRound4" true

def aesInvMixColumns : Intrinsic where
  name := "aesInvMixColumns"
  feature := "__ARM_FEATURE_AES"
  uses := ["vaesimcq_u8"]
  body ps _ := match ps with
    | [s] => [s!"  return (clv_v16u8)vaesimcq_u8({u8x16 s});"]
    | _ => ["#error \"aesInvMixColumns: wrong arity\""]
  x86 := [{ feature := "__AES__", uses := ["_mm_aesimc_si128"], body := fun ps _ => match ps with
    | [s] => [s!"  return (clv_v16u8)_mm_aesimc_si128({m128 s});"]
    | _ => ["#error \"aesInvMixColumns: wrong arity\""] }]

/-- The last round with a zero key on four copies of the word: ShiftRows permutes equal
columns into themselves, so each column is SubWord of the word. -/
def aesSubWord : Intrinsic where
  name := "aesSubWord"
  feature := "__ARM_FEATURE_AES"
  uses := ["vaeseq_u8"]
  body ps _ := match ps with
    | [w] => [s!"  return vgetq_lane_u32(vreinterpretq_u32_u8(vaeseq_u8(vreinterpretq_u8_u32(vdupq_n_u32({w})), vdupq_n_u8(0))), 0);"]
    | _ => ["#error \"aesSubWord: wrong arity\""]
  x86 := [{ feature := "__AES__", uses := ["_mm_aesenclast_si128"], body := fun ps _ => match ps with
    | [w] => [s!"  return (uint32_t)_mm_cvtsi128_si32(_mm_aesenclast_si128(_mm_set1_epi32((int){w}), _mm_setzero_si128()));"]
    | _ => ["#error \"aesSubWord: wrong arity\""] }]

/-! ### Queries

`aesHardware()` is not a computation but a question about the build: does AES-GCM run on the
AES and carry-less multiply instructions? Its reference body returns `false`, which is what the
interpreter, the Lean model, both wasm routes and `-DCLEVER_NO_HW` run; its arms return `true`
where the AES intrinsics and `clmulLo`/`clmulHi` all take their instructions. A program uses
it to choose between equally correct paths (TLS 1.3 prefers ChaCha20-Poly1305 over AES-GCM
when AES runs on the constant-time reference, which is far slower). -/

def aesHardware : Intrinsic where
  name := "aesHardware"
  feature := "__ARM_FEATURE_AES"
  uses := []
  usesNeon := false
  query := true
  body ps _ := match ps with
    | [] => ["  return true;"]
    | _ => ["#error \"aesHardware: wrong arity\""]
  x86 := [{ feature := "__AES__", also := ["__PCLMUL__"], uses := [], body := fun ps _ => match ps with
    | [] => ["  return true;"]
    | _ => ["#error \"aesHardware: wrong arity\""] }]

def table : List Intrinsic :=
  [sha256Rounds4, sha256Sched4, sha512Rounds2, sha512Sched2, keccakP1600, keccakP1600x2,
   keccak256_32, keccak256_64,
   clmulLo, clmulHi, aesEncRound, aesEncLastRound, aesDecRound, aesDecLastRound,
   aesInvMixColumns, aesSubWord, aesEncRound4, aesEncLastRound4,
   crc32u8, crc32u32, crc32u64, crc32cu8, crc32cu32, crc32cu64, udotU8, aesHardware]

def find? (name : String) : Option Intrinsic := table.find? (·.name == name)

/-- The condition of a hardware arm. `-DCLEVER_NO_HW` selects the reference body, which is
how the two are tested against each other. -/
def Arm.cond (a : Arm) : String :=
  " && ".intercalate ((a.feature :: a.also).map fun m => s!"defined({m})") ++ " && !defined(CLEVER_NO_HW)"

/-- The feature macros of an arm, for messages: `__AES__ and __PCLMUL__`. -/
def Arm.features (a : Arm) : String := " and ".intercalate (a.feature :: a.also)

/-- `#if arm 1 / #elif arm 2 / .. / #else otherwise / #endif`. -/
def selectArm (i : Intrinsic) (arm : Arm → List String) (otherwise : List String) : List String :=
  (i.arms.zipIdx.flatMap fun (a, k) => s!"{if k == 0 then "#if" else "#elif"} {a.cond}" :: arm a) ++
  ["#else"] ++ otherwise ++ ["#endif"]

/-! ### Selection at run time (§8.6)

A C build without the feature macros (a release build for `linux-arm64` or `linux-x86_64`, which
names no CPU) would take every reference body. For the AES rounds and the carry-less multiply
(and `aesHardware`) the C backend instead prints two versions of the code that reaches them:
the functions as always, and a copy of each, `f$hw`, compiled for the instructions with a
`target` attribute (`CLV_HW_TARGET_AES`). The first function on the way up that C does not
inline (`gcmSeal`, say) becomes a dispatcher that tests `clv_hw_aes()` once and calls `f$hw` or
`f$ref` (`Backend.C.hwDispatch`). The test is a load and a branch on a per-unit cache of one
probe of the CPU (`cpuid` leaf 1 on x86-64, `getauxval(AT_HWCAP)` on Linux AArch64; every
Apple arm64 CPU has AES and PMULL), so it depends on the CPU alone, never on data.

The same C still serves every build: with the feature macros (`-mcpu=native`, macOS arm64)
`CLV_HW_RT_AES` is not defined, `clv_hw_aes()` is `0` and the dispatcher always calls `f$ref`,
which is the code of before; `-DCLEVER_NO_HW` forces the reference bodies as before;
`-DCLEVER_HW_DETECT=0` or `=1` replaces the probe's answer (tests: both copies on one CPU).
`--freestanding` and wasm get none of this. -/

/-- The intrinsics chosen at run time: one group, the instructions AES-GCM needs. -/
def rtNames : List String :=
  ["clmulLo", "clmulHi", "aesEncRound", "aesEncLastRound", "aesDecRound", "aesDecLastRound",
   "aesInvMixColumns", "aesSubWord", "aesEncRound4", "aesEncLastRound4", "aesHardware"]

def rtMember (n : String) : Bool := rtNames.contains n

/-- The Flow function that answers whether the CPU has the group (`bv 8`, 0 or 1): its
reference body returns 0; the C printer prints `clv_hw_aes()`. -/
def rtPredName : String := "clv$hw$aes"

/-- The attribute of every `$hw` copy. -/
def rtTarget : String := "CLV_HW_TARGET_AES"

/-- File-level lines of a unit with `$hw` copies, before the includes and the report: whether
the group is chosen at run time, the target attribute, and the probe. -/
def rtPrelude : List String := [
  "/* AES and carry-less multiply chosen at run time (SPEC-v1 §8.6): where the build names no",
  "   CPU with them, the code that reaches them is printed twice and `clv_hw_aes()` picks the",
  "   copy compiled for the instructions or the reference, once per call of the dispatcher.",
  "   -DCLEVER_NO_HW forces the reference; -DCLEVER_HW_DETECT=0|1 replaces the probe. */",
  "#if !defined(CLEVER_NO_HW) && !defined(__ARM_FEATURE_AES) && !(defined(__AES__) && defined(__PCLMUL__)) && \\",
  "    (defined(__clang__) || defined(__GNUC__)) && \\",
  "    (defined(__x86_64__) || (defined(__aarch64__) && (defined(__linux__) || defined(__APPLE__))))",
  "#define CLV_HW_RT_AES 1",
  "#endif",
  "#if defined(CLV_HW_RT_AES) && defined(__x86_64__)",
  "#include <wmmintrin.h>",
  "#include <cpuid.h>",
  "#define CLV_HW_TARGET_AES __attribute__((target(\"aes,pclmul\")))",
  "#elif defined(CLV_HW_RT_AES)",
  "#include <arm_neon.h>",
  "#if defined(__linux__)",
  "#include <sys/auxv.h>",
  "#endif",
  "#if defined(__clang__)",
  "#define CLV_HW_TARGET_AES __attribute__((target(\"aes\")))",
  "#else",
  "#define CLV_HW_TARGET_AES __attribute__((target(\"+crypto\")))",
  "#endif",
  "#else",
  "#define CLV_HW_TARGET_AES",
  "#endif",
  "#if defined(CLV_HW_RT_AES)",
  "#define CLV_HW_SPLIT __attribute__((noinline))",
  "#else",
  "#define CLV_HW_SPLIT",
  "#endif",
  "#if defined(CLV_HW_RT_AES)",
  "static int clv_hw_aes_s; /* 0: not probed, 1: absent, 2: present */",
  "static __attribute__((noinline, cold)) int clv_hw_aes_probe(void) {",
  "#if defined(CLEVER_HW_DETECT)",
  "  int ok = (CLEVER_HW_DETECT) != 0;",
  "#elif defined(__x86_64__)",
  "  unsigned a = 0, b = 0, c = 0, d = 0;",
  "  int ok = __get_cpuid(1, &a, &b, &c, &d) && (c >> 25 & 1u) && (c >> 1 & 1u); /* AES, PCLMULQDQ */",
  "#elif defined(__APPLE__)",
  "  int ok = 1; /* every Apple arm64 CPU */",
  "#else",
  "  unsigned long h = getauxval(16 /* AT_HWCAP */);",
  "  int ok = (h >> 3 & 1u) && (h >> 4 & 1u); /* HWCAP_AES, HWCAP_PMULL */",
  "#endif",
  "  __atomic_store_n(&clv_hw_aes_s, ok ? 2 : 1, __ATOMIC_RELAXED);",
  "  return ok;",
  "}",
  "static inline __attribute__((always_inline, unused)) int clv_hw_aes(void) {",
  "  int s = __atomic_load_n(&clv_hw_aes_s, __ATOMIC_RELAXED);",
  "  return __builtin_expect(s != 0, 1) ? s == 2 : clv_hw_aes_probe();",
  "}",
  "#else",
  "#define clv_hw_aes() 0",
  "#endif"]

/-- The body of an intrinsic's `$hw` copy: the Arm or the x86 arm where the group is chosen at
run time (the feature macros are not defined there; the `target` attribute enables the
instructions), else what `selectArm` prints. -/
def selectRt (i : Intrinsic) (arm : Arm → List String) (otherwise : List String) : List String :=
  let x86 := match i.x86.head? with
    | some a => "#elif defined(CLV_HW_RT_AES) && defined(__x86_64__)" :: arm a
    | none => []
  match i.arms.head? with
  | some a0 => ["#if defined(CLV_HW_RT_AES) && defined(__aarch64__)"] ++ arm a0 ++ x86 ++
      ["#else"] ++ selectArm i arm otherwise ++ ["#endif"]
  | none => selectArm i arm otherwise

/-- File-level lines for the intrinsics a module uses: under `-DCLEVER_HW_REPORT` the build
log says which arm each one took (§8.4). -/
def report (used : List Intrinsic) (rt : Bool := false) : List String :=
  if used.isEmpty then [] else
  ["#if defined(CLEVER_HW_REPORT)"] ++
  used.flatMap (fun i =>
    (if rt && rtMember i.name then
      ["#if defined(CLV_HW_RT_AES)",
       (let us := ", ".intercalate (i.arms.flatMap (·.uses))
        s!"#pragma message(\"clever hw: {i.name}: chosen at run time{if us.isEmpty then "" else s!" ({us} or the reference body)"}\")"),
       "#else"] else []) ++
    selectArm i
      (fun a => [s!"#pragma message(\"clever hw: {i.name}: instructions ({", ".intercalate a.uses})\")"])
      [s!"#pragma message(\"clever hw: {i.name}: reference body\")"] ++
    (if rt && rtMember i.name then ["#endif"] else [])) ++
  ["#endif"]

/-- The trust report line of an intrinsic (§12). -/
def trustLine (i : Intrinsic) : String :=
  if i.query then
    let arms := " or ".intercalate (i.arms.map (·.features))
    s!"assumed     intrinsic {i.name}: a query of the build, or of the CPU at run time where the AES group is chosen at run time (SPEC-v1 §8.6), true under {arms} or when the CPU has the instructions, and false in its reference body in Clever/Prelude/hw.clvr (interpreter, Lean model, wasm, -DCLEVER_NO_HW), so proofs and the interpreter cover the false case only (tested by tests/hw/run.sh)"
  else
  let arms := " or ".intercalate (i.arms.map fun a => s!"{", ".intercalate a.uses} (under {a.features})")
  s!"assumed     intrinsic {i.name}: {arms} compute its reference body in Clever/Prelude/hw.clvr (tested by tests/hw/run.sh)"

end Clever.Prim.Hw
