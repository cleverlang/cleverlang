import Clever.Kernel.Rec.Term
import Std.Data.DHashMap

/-! Memoized execution for differential tests. A checked operation can mention a
recursive call in both its guard and its value. Repeating that work at every
level makes even a simple counter exponential. Each entry stores its equality
to the reference semantics, erased by the compiler. -/

namespace Clever.Kernel.Rec

deriving instance Hashable for Val

namespace Memo

private abbrev Key := Nat × Nat × Val
private abbrev Answer (v : Res) := { r : Res // r = v }
private abbrev Cache (S : Sig) :=
  Std.DHashMap Key (fun k => Answer (run S k.1 k.2.1 k.2.2))

private def eval (S : Sig) (n : Nat)
    (call : ∀ f x, StateM (Cache S) (Answer (run S n f x)))
    (A : Env) : ∀ t, StateM (Cache S) (Answer (denWith (run S n) A t))
  | .var i => return ⟨.ok (A i), rfl⟩
  | .lit v => return ⟨.ok v, rfl⟩
  | .trap _ => return ⟨.trap, rfl⟩
  | .op1 op a => do
    let ⟨v, hv⟩ ← eval S n call A a
    return ⟨v.bind fun x => .ofOption (op.eval x), by rw [denWith, hv]⟩
  | .op2 op a b => do
    let ⟨v, hv⟩ ← eval S n call A a
    match he : v with
    | .trap => return ⟨.trap, by rw [denWith, ← hv, he]; rfl⟩
    | .more => return ⟨.more, by rw [denWith, ← hv, he]; rfl⟩
    | .ok x =>
      let ⟨w, hw⟩ ← eval S n call A b
      return ⟨w.bind fun y => .ofOption (op.eval x y), by rw [denWith, ← hv, he, ← hw]; rfl⟩
  | .ite c a b => do
    let ⟨v, hv⟩ ← eval S n call A c
    match he : v with
    | .trap => return ⟨.trap, by rw [denWith, ← hv, he]; rfl⟩
    | .more => return ⟨.more, by rw [denWith, ← hv, he]; rfl⟩
    | .ok x =>
      match hx : x with
      | .bool true =>
        let ⟨r, hr⟩ ← eval S n call A a
        return ⟨r, by rw [denWith, ← hv, he, hx, hr]; rfl⟩
      | .bool false =>
        let ⟨r, hr⟩ ← eval S n call A b
        return ⟨r, by rw [denWith, ← hv, he, hx, hr]; rfl⟩
      | .bv .. | .unit | .tag .. | .pair .. =>
        return ⟨.trap, by rw [denWith, ← hv, he, hx]; rfl⟩
  | .call f a => do
    let ⟨v, hv⟩ ← eval S n call A a
    match he : v with
    | .trap => return ⟨.trap, by rw [denWith, ← hv, he]; rfl⟩
    | .more => return ⟨.more, by rw [denWith, ← hv, he]; rfl⟩
    | .ok x =>
      let ⟨r, hr⟩ ← call f x
      return ⟨r, by rw [denWith, ← hv, he, hr]; rfl⟩

private def invoke (S : Sig) : ∀ n f x, StateM (Cache S) (Answer (run S n f x))
  | 0, _, _ => pure ⟨.more, rfl⟩
  | n + 1, f, x => do
    let key : Key := (n+1, f, x)
    if let some r := (← get).get? key then return r
    match h : S.fns[f]? with
    | none => return ⟨.trap, by rw [run, h]⟩
    | some fn =>
      let ⟨r, hr⟩ ← eval S n (invoke S n) (fun _ => x) fn.body
      let answer : Answer (run S (n+1) f x) := ⟨r, by rw [run, h]; exact hr⟩
      -- Bound the retained arguments of long loops. Eviction only costs recomputation.
      modify fun cache =>
        let cache := if cache.size ≥ 8192 then ({} : Cache S) else cache
        cache.insert key answer
      return answer

def execute (S : Sig) (n f : Nat) (x : Val) : Res :=
  ((invoke S n f x).run {}).1.val

theorem execute_eq (S : Sig) (n f : Nat) (x : Val) : execute S n f x = run S n f x :=
  ((invoke S n f x).run {}).1.property

end Memo
end Clever.Kernel.Rec
