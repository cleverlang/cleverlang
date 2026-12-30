import Clever.Kernel.Rec.Array

/-! Half-open ranges in the list model of sequences. All mathematical endpoints use
natural numbers. Word predicates use ordered subtraction so the endpoint never wraps. -/

namespace Clever.Kernel.Rec

def inRange (i off len : Nat) : Prop := off ≤ i ∧ i < off + len

def disjointRanges (off₁ len₁ off₂ len₂ : Nat) : Prop :=
  off₁ + len₁ ≤ off₂ ∨ off₂ + len₂ ≤ off₁

def subRange (off len outerOff outerLen : Nat) : Prop :=
  outerOff ≤ off ∧ off + len ≤ outerOff + outerLen

/-- Every read in the range exists on both sides and has the same value. -/
def rangeEq (a b : List α) (off len : Nat) : Prop :=
  ∀ i, inRange i off len → ∃ v, a[i]? = some v ∧ b[i]? = some v

theorem disjointRanges_symm (h : disjointRanges a n b m) : disjointRanges b m a n :=
  h.symm

/-- "Before" is transitive, so a chain of ranges ordered in the same direction
remains disjoint at the two ends. -/
theorem disjointRanges_trans_ordered (hab : a + n ≤ b) (hbc : b + m ≤ c) :
    disjointRanges a n c k := Or.inl (by omega)

theorem disjointRanges_of_subRanges (h : disjointRanges a n b m)
    (ha : subRange a' n' a n) (hb : subRange b' m' b m) : disjointRanges a' n' b' m' := by
  unfold disjointRanges subRange at *
  omega

theorem disjointRanges_index_ne (h : disjointRanges a n b m)
    (hi : inRange i a n) (hj : inRange j b m) : i ≠ j := by
  unfold disjointRanges inRange at *
  omega

theorem rangeEq_empty (a b : List α) (off : Nat) : rangeEq a b off 0 :=
  fun _ h => False.elim (by unfold inRange at h; omega)

theorem rangeEq_refl (a : List α) (off len : Nat) (h : off + len ≤ a.length) :
    rangeEq a a off len := by
  intro i hi
  have hk : i < a.length := Nat.lt_of_lt_of_le hi.2 h
  exact ⟨a[i], List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk⟩

theorem rangeEq_symm (h : rangeEq a b off len) : rangeEq b a off len := by
  intro i hi
  obtain ⟨v, ha, hb⟩ := h i hi
  exact ⟨v, hb, ha⟩

theorem rangeEq_trans (hab : rangeEq a b off len) (hbc : rangeEq b c off len) :
    rangeEq a c off len := by
  intro i hi
  obtain ⟨v, ha, hb⟩ := hab i hi
  obtain ⟨w, hb', hc⟩ := hbc i hi
  rw [hb] at hb'
  cases hb'
  exact ⟨v, ha, hc⟩

theorem rangeEq_of_subRange (h : rangeEq a b outerOff outerLen)
    (hs : subRange off len outerOff outerLen) : rangeEq a b off len := by
  intro i hi
  apply h i
  unfold inRange subRange at *
  omega

theorem rangeEq_set_of_outside (h : rangeEq a b off len) (hw : ¬ inRange w off len) :
    rangeEq (a.set w v) b off len := by
  intro i hi
  obtain ⟨x, ha, hb⟩ := h i hi
  have hne : w ≠ i := fun he => hw (he ▸ hi)
  exact ⟨x, by simpa [List.getElem?_set_ne hne] using ha, hb⟩

theorem rangeEq_set (a : List α) (v : α) (hb : off + len ≤ a.length)
    (hw : w < off ∨ off + len ≤ w) : rangeEq (a.set w v) a off len :=
  rangeEq_set_of_outside (rangeEq_refl a off len hb) (by unfold inRange; omega)

theorem rangeEq_set_disjoint (h : rangeEq a b off₂ len₂) (hw : inRange w off₁ len₁)
    (hd : disjointRanges off₁ len₁ off₂ len₂) : rangeEq (a.set w v) b off₂ len₂ :=
  rangeEq_set_of_outside h (fun hr => disjointRanges_index_ne hd hw hr rfl)

theorem get_set_disjoint (a : List α) (v : α) (hw : inRange w off₁ len₁)
    (hr : inRange r off₂ len₂) (hd : disjointRanges off₁ len₁ off₂ len₂) :
    (a.set w v)[r]? = a[r]? :=
  List.getElem?_set_ne (disjointRanges_index_ne hd hw hr)

/-- The same invariant holds through a write trace even when the values written
were selected from intermediate states. -/
theorem rangeEq_foldl_set_disjoint (writes : List (Nat × α))
    (hw : ∀ p ∈ writes, inRange p.1 off₁ len₁) (hd : disjointRanges off₁ len₁ off₂ len₂)
    (h : rangeEq a b off₂ len₂) :
    rangeEq (writes.foldl (fun xs (i, v) => xs.set i v) a) b off₂ len₂ := by
  induction writes generalizing a with
  | nil => exact h
  | cons w ws ih =>
    exact ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
      (rangeEq_set_disjoint h (hw w (List.mem_cons_self ..)) hd)

namespace Frame

open Arr

def le (a b : Tm) : Tm := .op2 (.cmp .ule) a b
def lt (a b : Tm) : Tm := .op2 (.cmp .ult) a b
def sub (a b : Tm) : Tm := .op2 (.bin .sub) a b

/-- The two conjuncts can be supplied separately to a read certificate. -/
def lower (i off : Tm) : Tm := le off i
def upper (i off len : Tm) : Tm := lt (sub i off) len

/-- One-past-the-end is at most the boundary, with no wrapped addition. -/
def fits (off len bound : Tm) : Tm := (le off bound).band (le len (sub bound off))

def disjoint (off₁ len₁ off₂ len₂ : Tm) : Tm :=
  (fits off₁ len₁ off₂).bor (fits off₂ len₂ off₁)

/-- The checked body of the proof predicate. It walks the two sequences together,
skipping the prefix first. An empty interval has no read obligations. -/
def body (me : Nat) : Tm :=
  let a := Tm.op1 .fst v0
  let rest := Tm.op1 .snd v0
  let b := Tm.op1 .fst rest
  let args := Tm.op1 .snd rest
  let off := Tm.op1 .fst args
  let len := Tm.op1 .snd args
  let next (o n : Tm) := Tm.call me (pr (tail a) (pr (tail b) (pr o n)))
  .ite (.eq len (u64 0)) .tt
    (.ite (isNil a) .ff (.ite (isNil b) .ff
      (.ite (.eq off (u64 0))
        ((Tm.eq (head a) (head b)).band (next off (sub len (u64 1))))
        (next (sub off (u64 1)) len))))

def eq (f : Nat) (a b off len : Tm) : Tm :=
  .call f (pr a (pr b (pr off len)))

def ok (S : Sig) (f : Nat) : Bool :=
  decide ((S.fns[f]?).map (·.body) = some (body f))

inductive Rule where
  | empty | refl | write | read | symm | defined
  deriving DecidableEq, Repr, Inhabited

end Frame
end Clever.Kernel.Rec
