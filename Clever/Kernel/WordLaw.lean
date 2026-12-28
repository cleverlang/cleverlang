import Clever.Kernel.FromCore
import Clever.Kernel.Script

/-!
# Clever.Kernel.WordLaw — which laws the word kernel decides, and what they then say

One rule, read by `clever prove`, the Lean model and the trust report:

* a law over scalars goes to the word kernel, whatever its Clever script;
* a law with records, tuples or arrays goes to it when its proof is `by bv` (`bv` has no lemmas and
  names no expressions, so it needs nothing but the claim) and `fromCore` translates it. With any
  other script it stays with the data kernel, which has induction and rewriting over such values.

A law of the second kind over a value class with `requires` is proven for the values the class has
(`CoreSem.guarded`), so that is what everything else must take it to say: the axiom the Lean model
gets for it, and the lemma the data kernel gets (`claimOf`, `ensuresClaimOf`, `asDecided`). Stating
the claim alone there would be a false axiom: `C(v)` with a `v` that `requires` excludes is a value
of the model's `structure C`.
-/

namespace Clever.Kernel

open Clever.Core

/-- Is the proof `by bv` (with or without a time limit)? -/
def onlyBV (proof : Option String) : Bool :=
  match route proof with
  | .ok (.clever [.bv _]) => true
  | _ => false

/-- `tr aggs`, by the rule of the module doc. -/
def byRule (proof : Option String) (tr : Bool → Except String FromCore.KLaw) :
    Except String FromCore.KLaw :=
  match tr false with
  | .ok kl => .ok kl
  | .error m => if onlyBV proof then tr true else .error m

/-- The word kernel's statement of a law, if the word kernel decides it. -/
def wordLaw (p : Program) (l : Law) : Except String FromCore.KLaw :=
  byRule l.proof fun aggs => FromCore.law p l aggs

/-- The word kernel's statement of clause `k` of the `ensures` of `f`, if it decides it. -/
def wordEnsures (p : Program) (f : String) (k : Nat) : Except String FromCore.KLaw :=
  byRule (((p.findFunc? f).bind (·.ensures[k]?)).bind (·.proof)) fun aggs => FromCore.ensuresLaw p f k aggs

/-- `claim`, or what the word kernel proves instead of it when it decides the law. Only a law with
parameters that are aggregates can have a guard. -/
private def decided (p : Program) (ps : List Param) (proof : Option String) (claim : Expr)
    (kl : Unit → Except String FromCore.KLaw) : Expr :=
  if onlyBV proof && !(CoreSem.paramInvariants p ps).isEmpty && (kl ()).isOk then
    CoreSem.guarded p ps claim
  else claim

/-- What a proof of law `l` shows. -/
def claimOf (p : Program) (l : Law) : Expr :=
  decided p l.params l.proof l.claim fun _ => wordLaw p l

/-- What a proof of clause `k` of the `ensures` of `f`, `e`, shows of a call that returns. -/
def ensuresClaimOf (p : Program) (f : Func) (k : Nat) (e : Ensures) : Expr :=
  decided p f.params e.proof e.claim fun _ => wordEnsures p f.name k

/-- The program with every law and `ensures` clause saying what its proof shows. -/
def asDecided (p : Program) : Program :=
  { p with
    laws := p.laws.map fun l => { l with claim := claimOf p l }
    funcs := p.funcs.map fun f =>
      if f.ensures.isEmpty then f else
        { f with ensures := f.ensures.zipIdx.map fun (e, k) => { e with claim := ensuresClaimOf p f k e } } }

end Clever.Kernel
