/-!
# Clever.Prim.Hw — hardware intrinsics: the instruction side (SPEC-v1 §8)

An intrinsic **is** its reference implementation, an ordinary Clever function marked
`@hw("name")` in the embedded prelude `Clever/Prelude/hw.clv`. The interpreter, the Lean
model and both wasm routes compile that body. This file holds what only the C printer
needs: for each intrinsic name, the feature macro that selects the instruction and the C
statements of the hardware arm. The printer emits

```c
static inline R clv_fK_name(params) {   /* always_inline: it takes or returns a Vec */
#if defined(FEATURE) && !defined(CLEVER_NO_HW)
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

/-- One intrinsic's hardware arm. -/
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
  /-- Whether the C wrapper should be `static inline __attribute__((always_inline))`. -/
  alwaysInline : Bool := true
  /-- The C statements of the hardware arm, given the C names of the parameters (in order)
  and the C result type (`struct clv_ret_…` with fields `r0, r1, …` for a tuple). -/
  body         : List String → String → List String

private def u8x16 (x : String) : String := s!"(uint8x16_t){x}"
private def u32x4 (x : String) : String := s!"(uint32x4_t){x}"
private def u64x2 (x : String) : String := s!"(uint64x2_t){x}"

/-- `#include <arm_acle.h>` under its feature test (CRC32). -/
def acleInclude : List String :=
  ["#if defined(__ARM_FEATURE_CRC32) && !defined(CLEVER_NO_HW)", "#include <arm_acle.h>", "#endif"]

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

/-- The 24 rounds on `hw_a0 .. hw_a24` (declared by the caller). -/
def keccakRounds : List String := Id.run do
  let a (i : Nat) := s!"hw_a{i}"
  let mut out : Array String := #[
    s!"  static const uint64_t hw_rc[24] = \{{", ".intercalate keccakRC}};",
    "  for (int hw_r = 0; hw_r < 24; hw_r++) {"]
  for x in [0:5] do
    out := out.push s!"    uint64x2_t hw_c{x} = veor3q_u64(veor3q_u64({a x}, {a (x+5)}, {a (x+10)}), {a (x+15)}, {a (x+20)});"
  for x in [0:5] do
    out := out.push s!"    uint64x2_t hw_d{x} = vrax1q_u64(hw_c{(x+4)%5}, hw_c{(x+1)%5});"
  -- b[y + 5 ((2x + 3y) mod 5)] from a[x + 5y]
  let mut bs : Array String := Array.replicate 25 ""
  for x in [0:5] do
    for y in [0:5] do
      let r := keccakRho[x]![y]!
      let dst := y + 5 * ((2 * x + 3 * y) % 5)
      let e := if r == 0 then s!"veorq_u64({a (x + 5*y)}, hw_d{x})"
        else s!"vxarq_u64({a (x + 5*y)}, hw_d{x}, {64 - r})"
      bs := bs.set! dst s!"    uint64x2_t hw_b{dst} = {e};"
  out := out ++ bs
  for y in [0:5] do
    for x in [0:5] do
      out := out.push s!"    {a (x + 5*y)} = vbcaxq_u64(hw_b{x + 5*y}, hw_b{(x+2)%5 + 5*y}, hw_b{(x+1)%5 + 5*y});"
  out := out.push "    hw_a0 = veorq_u64(hw_a0, vdupq_n_u64(hw_rc[hw_r]));"
  out := out.push "  }"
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

/-- Unsigned 8-bit 4-way dot product accumulating into 4xU32: UDOT (`vdotq_u32`). -/
def udotU8 : Intrinsic where
  name := "udotU8"
  feature := "__ARM_FEATURE_DOTPROD"
  uses := ["vdotq_u32"]
  body ps _ := match ps with
    | [acc, a, b] =>
      [s!"  return (clv_v4u32)vdotq_u32({u32x4 acc}, {u8x16 a}, {u8x16 b});"]
    | _ => ["#error \"udotU8: wrong arity\""]

def table : List Intrinsic :=
  [sha256Rounds4, sha256Sched4, sha512Rounds2, sha512Sched2, keccakP1600, keccakP1600x2,
   clmulLo, clmulHi, crc32u8, crc32u32, crc32u64, udotU8]

def find? (name : String) : Option Intrinsic := table.find? (·.name == name)

/-- The condition of the hardware arm. `-DCLEVER_NO_HW` selects the reference body, which
is how the two are tested against each other. -/
def cond (i : Intrinsic) : String := s!"#if defined({i.feature}) && !defined(CLEVER_NO_HW)"

/-- File-level lines for the intrinsics a module uses: under `-DCLEVER_HW_REPORT` the build
log says which arm each one took (§8.4). -/
def report (used : List Intrinsic) : List String :=
  if used.isEmpty then [] else
  ["#if defined(CLEVER_HW_REPORT)"] ++
  used.flatMap (fun i =>
    [cond i,
     s!"#pragma message(\"clever hw: {i.name}: instructions ({", ".intercalate i.uses})\")",
     "#else",
     s!"#pragma message(\"clever hw: {i.name}: reference body\")",
     "#endif"]) ++
  ["#endif"]

/-- The trust report line of an intrinsic (§12). -/
def trustLine (i : Intrinsic) : String :=
  s!"assumed     intrinsic {i.name}: {", ".intercalate i.uses} (under {i.feature}) compute its reference body in Clever/Prelude/hw.clv (tested by tests/hw/run.sh)"

end Clever.Prim.Hw
