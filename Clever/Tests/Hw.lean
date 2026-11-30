import Clever.Driver

/-!
# Tests for the hardware-intrinsic prelude (SPEC-v1 §8.1, §8.3)

Not part of the main build. Run by `tests/hw/run.sh`, or from the repository root:
```
lake build && lake env lean Clever/Tests/Hw.lean
```
1. The `@hw` functions of `Clever/Prelude/hw.clv` and the C table `Prim.Hw.table` name the
   same intrinsics.
2. **No reference body has a trap site** after `Optimize` on the C pipeline: the instruction
   cannot trap, so its reference must not either (§8.1). "No trap site" rests on the
   optimizer's interval analysis, so it is tested here, not proven.
3. **Constant time** (§8.3): `Secrecy.checkConstantTime` accepts every intrinsic with every
   value secret, and rejects mutants of them.
4. `Driver.parse`: `@hw` is rejected in a user file; a program gets exactly the prelude
   declarations it uses (and their helpers), and none if it names no intrinsic; a program
   that declares a helper's name while using the intrinsic is an error.
-/

open Clever

namespace HwTest

/-- The prelude through the frontend (it may carry `@hw`, so it bypasses `Driver.parse`). -/
def frontendOf (src : String) : Except String Core.Program := do
  let ast ← Syntax.Parser.parseProgram src
  let core ← Core.Elab.elabProgram ast
  let core ← Core.Secrecy.check core
  Core.Ownership.checkProgram core
  pure core

def prelude : Except String Core.Program := frontendOf Driver.hwPrelude

def isOk {α : Type} : Except String α → Bool
  | .ok _ => true
  | .error _ => false

def errorHas {α : Type} (r : Except String α) (s : String) : Bool :=
  match r with
  | .ok _ => false
  | .error e => (e.splitOn s).length > 1

/-! ## 1. The prelude and the C table agree -/

def hwNames : List String := match prelude with
  | .ok c => c.funcs.filterMap (·.hw)
  | .error _ => []

#guard isOk prelude
#guard hwNames.length == Prim.Hw.table.length
#guard Prim.Hw.table.all fun i => hwNames.contains i.name
-- the intrinsic's name is its function's name
#guard match prelude with
  | .ok c => c.funcs.all fun f => f.hw.all (· == f.name)
  | .error _ => false

/-! ## 2. No trap site in a reference body after `Optimize` -/

/-- `(function, trap sites)` of every intrinsic in the optimized C module. -/
def trapCounts : Except String (List (String × Nat)) := do
  let m ← Driver.toFlow (← prelude) .c
  pure ((m.funcs.filter (·.hw.isSome)).map fun f => (f.name, (Flow.Optimize.trapSites f.body).length))

#guard match trapCounts with
  | .ok xs => xs.length == Prim.Hw.table.length && xs.all (·.2 == 0)
  | .error _ => false
-- the check has teeth: a checked `+` in a reference body leaves an overflow check (the
-- program is not run through `Secrecy`, which rejects the trap first)
#guard match Syntax.Parser.parseProgram (Driver.hwPrelude.replace "(d +% t1, t1 +% t2)" "(d + t1, t1 +% t2)") >>=
    Core.Elab.elabProgram >>= (Driver.toFlow · .c) with
  | .ok m => m.funcs.any fun f => f.hw.isSome && !(Flow.Optimize.trapSites f.body).isEmpty
  | .error _ => false

/-! ## 3. Constant time: every value secret -/

-- `frontendOf` runs `Secrecy.check`, which checks every intrinsic with every value secret
-- (`checkConstantTime`); the check sees every intrinsic and helper of the prelude
#guard match prelude with
  | .ok c => (Core.Secrecy.intrinsicClosure c).length == c.funcs.length && (Core.Secrecy.checkConstantTime c).toBool
  | .error _ => false

def mutant (old new : String) : Except String Core.Program :=
  if (Driver.hwPrelude.splitOn old).length < 2 then .error "the text to replace is not in the prelude"
  else frontendOf (Driver.hwPrelude.replace old new)

-- the check has teeth: a branch, an index, a trap, a `Bool` turned into data and a
-- `declassify` in a helper, and the same in an intrinsic's own body, are rejected
#guard errorHas (mutant "val t2 = hwSha256BigSigma0(a)"
  "val t2 = if (a == 0) { a } else { hwSha256BigSigma0(a) }") "no secret control flow"
#guard errorHas (mutant "val m = v & Vec<U32, 4>.splat(0x80808080)"
  "val m = v & Vec<U32, 4>.splat(HW_KECCAK_RC[v.lane(0) & 15].truncU32())") "no secret addresses"
#guard errorHas (mutant "(d +% t1, t1 +% t2)" "(d + t1, t1 +% t2)") "no secret traps"
#guard errorHas (mutant "val m = 0u64 -% (y & 1u64)" "val m = 0u64 -% ((y & 1u64) == 1u64).toU64()")
  "a `Bool` becomes data"
#guard errorHas (mutant "lo.truncU32()\n}" "declassify(lo).truncU32()\n}") "`declassify`"
#guard errorHas (mutant "  lo.truncU32()\n}" "  if (w == 0u32) { 0u32 } else { lo.truncU32() }\n}")
  "no secret control flow"

/-! ## 4. `Driver.parse` -/

def declNames (src : String) : List String := match Driver.parse src with
  | .ok p => p.decls.map (·.name)
  | .error _ => []

-- `@hw` belongs to the prelude
#guard errorHas (Driver.parse "@hw(\"sha256Sched4\")\nfun f(x: U32): U32 = x") "reserved for the compiler's intrinsic prelude"
#guard errorHas (Driver.parse "@intrinsic\nfun f(x: U32): U32 = x") "unknown attribute"
#guard errorHas (Driver.parse "@inline\nfun f(x: U32): U32 = x") "is written `@inline(always)`"
#guard errorHas (Syntax.Parser.parseProgram "@hw\nfun f(x: U32): U32 = x") "needs the intrinsic's name"
-- a program that names no intrinsic is unchanged
#guard declNames "export fun f(x: U32): U32 = rotr(x, 3)" == ["f"]
-- the intrinsic and its helpers, nothing else
#guard declNames "fun f(a: Vec<U32, 4>): Vec<U32, 4> = sha256Sched4(a, a, a, a)" ==
  ["f", "hwSha256SmallSigma0", "hwSha256SmallSigma1", "sha256Sched4"]
-- the program's own declaration of an intrinsic's name wins
#guard declNames "fun sha256Sched4(x: U32): U32 = x\nexport fun f(x: U32): U32 = sha256Sched4(x)" ==
  ["sha256Sched4", "f"]
-- a helper's name declared by the program while the intrinsic is used
#guard errorHas (Driver.parse ("fun hwSha256SmallSigma0(x: U32): U32 = x\n" ++
  "fun f(a: Vec<U32, 4>): Vec<U32, 4> = sha256Sched4(a, a, a, a)")) "rename the program's"

-- Native packed float instructions can have operand-dependent timing.
#guard errorHas (Driver.parse ("fun f(a: Vec<U32, 8>, b: Vec<U32, 8>, s: Secret<U32>): Vec<U32, 8> = " ++
    "addScaledI32x8(a, b, F32.fromBits(s), 1.0f32)") >>= Core.Elab.elabProgram >>= Core.Secrecy.check)
  "secret argument for the public parameter"
#guard errorHas (Driver.parse ("fun f(w: Secret<U32>, d: &Array<F32, 16>) {\n" ++
    "var sums = [0.0f32; 16]\n" ++
    "accumulateBiasedI32x16(sums, Vec<U32, 16>.splat(0u32), d, d, F32.fromBits(w))\n}") >>=
  Core.Elab.elabProgram >>= Core.Secrecy.check) "secret argument for the public parameter"
#guard errorHas (Driver.parse ("fun f(w: Secret<U32>, d: Vec<U32, 8>) {\n" ++
    "var sums = [0.0f32; 16]\n" ++
    "accumulateScaledF16x16(sums, d, F32.fromBits(w))\n}") >>=
  Core.Elab.elabProgram >>= Core.Secrecy.check) "secret argument for the public parameter"
#guard errorHas (Driver.parse ("fun f(q: &Array<F32, 16>, d: Secret<Vec<U32, 8>>) {\n" ++
    "var sums = [0.0f32; 16]\n" ++
    "accumulateF16F32x16(sums, d, q)\n}") >>= Core.Elab.elabProgram >>= Core.Secrecy.check)
  "secret argument for the public parameter"

end HwTest
