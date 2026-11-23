import Clever.Flow.IR

/-!
# Clever.Prim.GpuHw — the GPU intrinsics of the intrinsic prelude

Like the CPU intrinsics of `Clever.Prim.Hw`, each is an `@hw` function of
`Clever/Prelude/gpu.clv` whose body **is** its meaning: the interpreter, the Lean model, C,
wasm, JS, Metal and WGSL all run that body. Only `clever cuda` replaces them:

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

The C printer prints a GPU intrinsic's reference body alone: no CPU has the instruction.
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
  /-- How many values it reduces at once (`warpSumF32x2`: 2): the lane function returns that
  many, each combined on its own as the one-value reduction combines its value. -/
  arity   : Nat := 1
  deriving Repr, Inhabited

structure Scalar where
  name : String
  /-- The CUDA body of the function, given the C names of its parameters (after
  `Legalize.legalizeCuda`, so 16-bit values travel as `clv_u32`). -/
  cuda : List String → List String

def warps : List Warp :=
  [⟨"warpSumF32", .w32, .fadd, 1⟩, ⟨"warpMaxF32", .w32, .fmax, 1⟩, ⟨"warpMaxU64", .w64, .umax, 1⟩,
   ⟨"warpSumF32x2", .w32, .fadd, 2⟩, ⟨"warpSumF32x3", .w32, .fadd, 3⟩, ⟨"warpSumF32x4", .w32, .fadd, 4⟩,
   ⟨"warpSumF32x6", .w32, .fadd, 6⟩, ⟨"warpSumF32x8", .w32, .fadd, 8⟩]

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

/-- The warp updates: each lane of a warp updates its own elements of a chunk. -/
def updates : List String := ["warpUpdateF32", "warpUpdateU32"]

def findWarp? (name : String) : Option Warp := warps.find? (·.name == name)

def findScalar? (name : String) : Option Scalar := scalars.find? (·.name == name)

/-- Every GPU intrinsic's name. -/
def names : List String := warps.map (·.name) ++ updates ++ scalars.map (·.name)

end Clever.Prim.GpuHw
