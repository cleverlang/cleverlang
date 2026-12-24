import Clever.Backend.LeanModel
import Clever.Core.Recursion

/-!
# Clever.Tests.LoopsProofs — the Lean model's `while` loop is total (SPEC-v2 §5.3)

The Lean model runs `while (c) decreases (m) { body }` as

    let mut first := true
    let mut prev : Nat := 0
    for _ in WhileFuel.mk (2^w + 1) do
      <c>; if !c then break
      let cur := (<m>).toNat
      chkMeasure first cur prev
      prev := cur
      first := false
      <body>

where `for` over `WhileFuel` is the prelude's `whileNat`: at most `fuel` iterations, and
`Trap.unreachable` if the fuel runs out. The interpreter has no fuel. This file proves,
once for the prelude's combinator, that the fuel never runs out when the measure check is
in place, so the model computes what the interpreter computes:

* `whileNat_fuel`: if every iteration that continues (`yield`) makes a rank smaller, and the
  rank starts below the fuel, then more fuel changes nothing: the fuel branch is never
  reached.
* `chkMeasure_rank`: an iteration that passes `chkMeasure` and stores its measure as the
  next `prev` makes the rank `if first then 2^w else prev` smaller (the measure is a `w`-bit
  value, so it is below `2^w` on the first iteration too). The rank starts at `2^w`, below
  the fuel `2^w + 1`.
* `while_fuel_dead`: the two together, for a loop of exactly the emitted shape (`iter`):
  any condition, any measure, any body.

The definitions below are the prelude text that `LeanModel.preludeWhile` emits (checked by
the `#guard` at the end), with `Trap` as the model declares it.

What is not proven: that Lean's `do` elaboration of the emitted loop has the shape of `iter`
(the emitter writes `first` and `prev` under fresh names nothing else assigns, and every
path to the next iteration passes the check; tested by `tests/cases/loop_*` on every
target), and that the model's other helpers agree with the interpreter (tested).

Check with `lake env lean Clever/Tests/LoopsProofs.lean` (tests/run.sh does).
-/

namespace Clever.Tests.LoopsProofs

inductive Trap where
  | overflow | divByZero | outOfBounds | badShift | unreachable | contract | overlap | measure
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A `while` loop: at most `fuel` iterations of `f`. Running out of fuel is
`Trap.unreachable`; with fuel `2^w + 1` for a `w`-bit measure that never happens, because
every iteration but the last passes `chkMeasure` (`Clever/Tests/LoopsProofs.lean`). -/
def whileNat {β : Type} : (fuel : Nat) → β → (Unit → β → Except Trap (ForInStep β)) →
    Except Trap β
  | 0, _, _ => .error .unreachable
  | n + 1, b, f => do
    match ← f () b with
    | .done b => pure b
    | .yield b => whileNat n b f

/-- The iterations of a `while` loop: `for _ in WhileFuel.mk fuel do ..`. -/
structure WhileFuel where
  fuel : Nat

instance : ForIn (Except Trap) WhileFuel Unit := ⟨fun r b f => whileNat r.fuel b f⟩

/-- The measure check at the head of a `while` iteration (after the condition and the
measure): the first iteration passes, every later one needs a smaller measure. -/
@[simp] def chkMeasure (first : Bool) (cur prev : Nat) : Except Trap Unit :=
  if first || decide (cur < prev) then .ok () else .error .measure

/-! ## More fuel changes nothing -/

theorem whileNat_succ {β : Type} (n : Nat) (b : β) (f : Unit → β → Except Trap (ForInStep β)) :
    whileNat (n + 1) b f = match f () b with
      | .error e => .error e
      | .ok (.done b) => .ok b
      | .ok (.yield b) => whileNat n b f := by
  simp only [whileNat]
  cases f () b with
  | error e => rfl
  | ok s => cases s <;> rfl

/-- If every continuing iteration lowers `rank`, and `rank b < n`, the result with fuel `n`
is the result with any larger fuel: the fuel branch (`Trap.unreachable`) is not reached. -/
theorem whileNat_fuel {β : Type} (rank : β → Nat) (f : Unit → β → Except Trap (ForInStep β))
    (hf : ∀ b b', f () b = .ok (.yield b') → rank b' < rank b) :
    ∀ (n : Nat) (b : β) (k : Nat), rank b < n → whileNat n b f = whileNat (n + k) b f := by
  intro n
  induction n with
  | zero => intro b k h; omega
  | succ n ih =>
    intro b k h
    rw [show n + 1 + k = (n + k) + 1 by omega, whileNat_succ, whileNat_succ]
    cases hfb : f () b with
    | error e => rfl
    | ok s =>
      cases s with
      | done b' => rfl
      | yield b' =>
        have := hf b b' hfb
        exact ih b' k (by omega)

/-! ## The measure check lowers the rank -/

/-- The rank of a loop state: `2^w` before the first iteration, then the last measure. -/
def rank (w : Nat) (first : Bool) (prev : Nat) : Nat := if first then 2 ^ w else prev

theorem chkMeasure_rank (w : Nat) (first : Bool) (cur prev : Nat) (hw : cur < 2 ^ w)
    (h : chkMeasure first cur prev = .ok ()) : rank w false cur < rank w first prev := by
  cases first with
  | true => simpa [rank] using hw
  | false =>
    by_cases hc : cur < prev
    · simpa [rank] using hc
    · simp [chkMeasure, hc] at h

/-- One iteration of `while` as the model emits it, over a program state `σ`: the
condition, the measure (a `w`-bit value), the check, then the body. The loop state is
`(first, prev, s)`. -/
def iter {σ : Type} (w : Nat) (cond : σ → Except Trap (Bool × σ))
    (meas : σ → Except Trap (Nat × σ)) (body : σ → Except Trap (ForInStep σ)) :
    Unit → Bool × Nat × σ → Except Trap (ForInStep (Bool × Nat × σ))
  | (), (first, prev, s) => do
    let (c, s) ← cond s
    if !c then return .done (first, prev, s)
    let (m, s) ← meas s
    let cur := m % 2 ^ w
    chkMeasure first cur prev
    match ← body s with
    | .done s => pure (.done (false, cur, s))
    | .yield s => pure (.yield (false, cur, s))

theorem iter_rank {σ : Type} (w : Nat) (cond : σ → Except Trap (Bool × σ))
    (meas : σ → Except Trap (Nat × σ)) (body : σ → Except Trap (ForInStep σ))
    (b b' : Bool × Nat × σ) (h : iter w cond meas body () b = .ok (.yield b')) :
    rank w b'.1 b'.2.1 < rank w b.1 b.2.1 := by
  obtain ⟨first, prev, s⟩ := b
  have hw : ∀ m, m % 2 ^ w < 2 ^ w := fun m => Nat.mod_lt _ (Nat.two_pow_pos w)
  cases hc : cond s with
  | error e => simp only [iter, hc, bind, Except.bind, reduceCtorEq] at h
  | ok cs =>
    obtain ⟨c, s₁⟩ := cs
    cases c with
    | false =>
      simp only [iter, hc, bind, Except.bind, pure, Except.pure, Bool.not_false,
        ite_true, reduceCtorEq, Except.ok.injEq] at h
    | true =>
      cases hm : meas s₁ with
      | error e =>
        simp only [iter, hc, hm, bind, Except.bind, Bool.not_true, Bool.false_eq_true,
          ite_false, reduceCtorEq] at h
      | ok ms =>
        obtain ⟨m, s₂⟩ := ms
        cases hk : chkMeasure first (m % 2 ^ w) prev with
        | error e =>
          simp only [iter, hc, hm, hk, bind, Except.bind, Bool.not_true, Bool.false_eq_true,
            ite_false, reduceCtorEq] at h
        | ok u =>
          have hr := chkMeasure_rank w first (m % 2 ^ w) prev (hw m) hk
          cases hb : body s₂ with
          | error e =>
            simp only [iter, hc, hm, hk, hb, bind, Except.bind, Bool.not_true,
              Bool.false_eq_true, ite_false, reduceCtorEq] at h
          | ok st =>
            cases st with
            | done s₃ =>
              simp only [iter, hc, hm, hk, hb, bind, Except.bind, pure, Except.pure,
                Bool.not_true, Bool.false_eq_true, ite_false, Except.ok.injEq,
                reduceCtorEq] at h
            | yield s₃ =>
              simp only [iter, hc, hm, hk, hb, bind, Except.bind, pure, Except.pure,
                Bool.not_true, Bool.false_eq_true, ite_false, Except.ok.injEq,
                ForInStep.yield.injEq] at h
              subst h
              exact hr

/-- The fuel `2^w + 1` the model gives a `while` loop with a `w`-bit measure is never
exhausted: for any condition, measure and body, more fuel gives the same result. -/
theorem while_fuel_dead {σ : Type} (w : Nat) (cond : σ → Except Trap (Bool × σ))
    (meas : σ → Except Trap (Nat × σ)) (body : σ → Except Trap (ForInStep σ)) (s : σ)
    (k : Nat) :
    whileNat (2 ^ w + 1) (true, 0, s) (iter w cond meas body) =
      whileNat (2 ^ w + 1 + k) (true, 0, s) (iter w cond meas body) :=
  whileNat_fuel (fun b => rank w b.1 b.2.1) (iter w cond meas body)
    (fun b b' h => iter_rank w cond meas body b b' h) (2 ^ w + 1) (true, 0, s) k
    (by simp [rank])

/-- The Flow tuple guard and the model's natural-number rank order the same triples.
The pair is the first reduction, and the third digit repeats it at a new width. -/
theorem lexTriple_wf (p q r : Nat) : WellFounded
    (fun (a b : BitVec p × BitVec q × BitVec r) =>
      a.1.toNat < b.1.toNat ∨ (a.1 = b.1 ∧
        (a.2.1.toNat < b.2.1.toNat ∨ (a.2.1 = b.2.1 ∧ a.2.2.toNat < b.2.2.toNat)))) := by
  let rank (a : BitVec p × BitVec q × BitVec r) :=
    (a.1.toNat * 2 ^ q + a.2.1.toNat) * 2 ^ r + a.2.2.toNat
  apply Subrelation.wf (r := fun a b => rank a < rank b) _ (measure rank).wf
  intro a b h
  simp only [rank, Core.Recursion.packed_lt_iff _ _ _ _ _ (BitVec.isLt _) (BitVec.isLt _)]
  rcases h with h | ⟨h₁, h₂ | ⟨h₂, h₃⟩⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr ⟨congrArg BitVec.toNat h₁, h₂⟩)
  · exact Or.inr ⟨by rw [h₁, h₂], h₃⟩

theorem lexStep_le_iff (a b : Nat) (rest : Prop) :
    (a < b ∨ (a ≤ b ∧ rest)) ↔ (a < b ∨ (a = b ∧ rest)) := by
  constructor
  · rintro (h | ⟨hle, hr⟩)
    · exact Or.inl h
    · exact (Nat.lt_or_eq_of_le hle).elim Or.inl (fun he => Or.inr ⟨he, hr⟩)
  · rintro (h | ⟨rfl, hr⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Nat.le_refl _, hr⟩

#print axioms lexTriple_wf
#print axioms lexStep_le_iff

/-! ## The definitions above are the emitted prelude -/

/-- The prelude text the definitions above were copied from. -/
def preludeText : String := "/-- A `while` loop: at most `fuel` iterations of `f`. Running out of fuel is
`Trap.unreachable`; with fuel `2^w + 1` for a `w`-bit measure that never happens, because
every iteration but the last passes `chkMeasure` (`Clever/Tests/LoopsProofs.lean`). -/
def whileNat {β : Type} : (fuel : Nat) → β → (Unit → β → Except Trap (ForInStep β)) →
    Except Trap β
  | 0, _, _ => .error .unreachable
  | n + 1, b, f => do
    match ← f () b with
    | .done b => pure b
    | .yield b => whileNat n b f

/-- The iterations of a `while` loop: `for _ in WhileFuel.mk fuel do ..`. -/
structure WhileFuel where
  fuel : Nat

instance : ForIn (Except Trap) WhileFuel Unit := ⟨fun r b f => whileNat r.fuel b f⟩

/-- The measure check at the head of a `while` iteration (after the condition and the
measure): the first iteration passes, every later one needs a smaller measure. -/
@[simp] def chkMeasure (first : Bool) (cur prev : Nat) : Except Trap Unit :=
  if first || decide (cur < prev) then .ok () else .error .measure
"

#guard Clever.Backend.LeanModel.preludeWhile == preludeText

-- the model's `Trap` has the constructors above, `measure` included
#guard (Clever.Backend.LeanModel.preludeCommon.splitOn
  "| overflow | divByZero | outOfBounds | badShift | unreachable | contract | overlap | measure").length == 2

end Clever.Tests.LoopsProofs
