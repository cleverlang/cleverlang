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
3. **Constant time** (§8.3): `Secrecy` accepts the whole prelude with every value secret
   (no AES-style `vartime` intrinsic exists yet, so there is no exemption).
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
-- the check has teeth: a checked `+` in a reference body leaves an overflow check
#guard match frontendOf (Driver.hwPrelude.replace "(d +% t1, t1 +% t2)" "(d + t1, t1 +% t2)") >>=
    (Driver.toFlow · .c) with
  | .ok m => m.funcs.any fun f => f.hw.isSome && !(Flow.Optimize.trapSites f.body).isEmpty
  | .error _ => false

/-! ## 3. Constant time: every value secret -/

/-- The prelude with every `U8` / `U32` / `U64` type and every vector type of them `Secret`
(vector constructors `Vec<..>(lanes)` and conversion/function names stay as they are). -/
def secretPrelude : String :=
  Driver.hwPrelude
    |>.replace "Vec<U8, 16>(" "CONS8("
    |>.replace "Vec<U32, 4>(" "CONS32("
    |>.replace "Vec<U64, 2>(" "CONS64("
    |>.replace "Vec<U8, 16>" "VEC8"
    |>.replace "Vec<U32, 4>" "VEC32"
    |>.replace "Vec<U64, 2>" "VEC64"
    |>.replace ".toU32" ".TO32"
    |>.replace ".truncU32" ".TRUNC32"
    |>.replace "udotU8" "UDOT8"
    |>.replace "U8" "Secret<U8>"
    |>.replace "U32" "Secret<U32>"
    |>.replace "U64" "Secret<U64>"
    |>.replace "VEC8" "Secret<Vec<U8, 16>>"
    |>.replace "VEC32" "Secret<Vec<U32, 4>>"
    |>.replace "VEC64" "Secret<Vec<U64, 2>>"
    |>.replace ".TO32" ".toU32"
    |>.replace ".TRUNC32" ".truncU32"
    |>.replace "UDOT8" "udotU8"
    |>.replace "CONS8(" "Vec<U8, 16>("
    |>.replace "CONS32(" "Vec<U32, 4>("
    |>.replace "CONS64(" "Vec<U64, 2>("

#guard (secretPrelude.splitOn "abcd: Secret<Vec<U32, 4>>").length == 2
#guard (secretPrelude.splitOn "kw: Secret<U64>").length == 2
#guard (secretPrelude.splitOn "v: Secret<U8>").length == 2
#guard (secretPrelude.splitOn "a: Secret<Vec<U8, 16>>").length == 2
#guard (secretPrelude.splitOn "Vec<U64, 2>(a2, a1)").length == 2
#guard isOk (frontendOf secretPrelude)
-- the check has teeth: a branch on a secret is rejected
#guard errorHas (frontendOf (secretPrelude.replace "val t2 = hwSha256BigSigma0(a)"
  "val t2 = if (a == 0) { a } else { hwSha256BigSigma0(a) }")) "secret"

/-! ## 4. `Driver.parse` -/

def declNames (src : String) : List String := match Driver.parse src with
  | .ok p => p.decls.map (·.name)
  | .error _ => []

-- `@hw` belongs to the prelude
#guard errorHas (Driver.parse "@hw(\"sha256Sched4\")\nfun f(x: U32): U32 = x") "reserved for the compiler's intrinsic prelude"
#guard errorHas (Driver.parse "@inline\nfun f(x: U32): U32 = x") "unknown attribute"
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

end HwTest
