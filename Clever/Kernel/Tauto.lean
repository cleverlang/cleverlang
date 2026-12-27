import Clever.Kernel.AC

/-!
# Clever.Kernel.Tauto — `tauto` (propositional tautologies) and `by_contra`

**`tauto`.** A claim that cannot trap is read as a propositional formula: `true`/`false`, `!`,
`&&`, `||`, Boolean `==` and `if` are connectives; every other Boolean subterm (a comparison
of words, an `assert`, a `seq`, a `letE`) is an **atom**, and equal atoms are the same proposition. The
checker first puts the claim in AC canonical form (`Clever/Kernel/AC.lean`, so `a & b == c` and
`c == b & a` are one atom), then evaluates it under every truth assignment of its distinct atoms
(`tautAll`). Every real assignment of the variables gives its atoms some truth values, so a
formula true under all of them is valid (`checkTauto_sound`). At most `maxAtoms` atoms.

**`by_contra`.** From a proof of `!(!C) || false` (assume `!C`, derive `false`), `C`
(`contra_valid`): the double negation keeps every trap of `C`, so this holds for every claim,
trapping or not.
-/

namespace Clever.Kernel

/-- The truth value an assignment of atoms gives `t` (`false` for an atom it does not list). -/
def lookupA (σ : List (Tm .bool × Bool)) (t : Tm .bool) : Bool :=
  match σ.find? (fun p => decide (p.1 = t)) with
  | some p => p.2
  | none => false

/-- Propositional evaluation: connectives evaluated, atoms looked up. -/
def peval (σ : List (Tm .bool × Bool)) : Tm .bool → Bool
  | .blit b => b
  | .bnot a => !peval σ a
  | .band a b => peval σ a && peval σ b
  | .bor a b => peval σ a || peval σ b
  | .beq a b => peval σ a == peval σ b
  | .ite c a b => if peval σ c then peval σ a else peval σ b
  | x@(.cmp ..) | x@(.assert ..) | x@(.seq ..) | x@(.letE ..) => lookupA σ x

/-- The atoms of a formula. -/
def atoms : Tm .bool → List (Tm .bool)
  | .blit _ => []
  | .bnot a => atoms a
  | .band a b | .bor a b | .beq a b => atoms a ++ atoms b
  | .ite c a b => atoms c ++ atoms a ++ atoms b
  | x@(.cmp ..) | x@(.assert ..) | x@(.seq ..) | x@(.letE ..) => [x]

/-- Without repetitions. -/
def nub : List (Tm .bool) → List (Tm .bool)
  | [] => []
  | x :: xs => if x ∈ nub xs then nub xs else x :: nub xs

theorem mem_nub {x : Tm .bool} : ∀ {l : List (Tm .bool)}, x ∈ l → x ∈ nub l
  | [], h => by simp at h
  | y :: ys, h => by
    simp only [nub]
    rcases List.mem_cons.mp h with h | h
    · subst h; split
      · assumption
      · exact List.mem_cons_self
    · split
      · exact mem_nub h
      · exact List.mem_cons_of_mem _ (mem_nub h)

/-- An assignment of atoms that agrees with the variables' values. -/
def Agrees (A : Env) (σ : List (Tm .bool × Bool)) : Prop := ∀ p ∈ σ, val A p.1 = p.2

theorem lookupA_agrees (A : Env) (σ : List (Tm .bool × Bool)) (hσ : Agrees A σ) (t : Tm .bool)
    (ht : ∃ b, (t, b) ∈ σ) : lookupA σ t = val A t := by
  unfold lookupA
  split
  · rename_i p hp
    have hm := List.mem_of_find?_eq_some hp
    have he := List.find?_some hp
    simp only [decide_eq_true_eq] at he
    rw [← hσ p hm, he]
  · rename_i hn
    obtain ⟨b, hb⟩ := ht
    have := List.find?_eq_none.mp hn (t, b) hb
    simp at this

theorem peval_agrees (A : Env) (σ : List (Tm .bool × Bool)) (hσ : Agrees A σ) :
    (c : Tm .bool) → (∀ a ∈ atoms c, ∃ b, (a, b) ∈ σ) → peval σ c = val A c
  | .blit _, _ => by simp only [peval, val]
  | .bnot a, h => by
    simp only [peval, val, peval_agrees A σ hσ a (by simpa [atoms] using h)]
  | .band a b, h => by
    simp only [atoms, List.mem_append] at h
    simp only [peval, val, peval_agrees A σ hσ a (fun x hx => h x (Or.inl hx)),
      peval_agrees A σ hσ b (fun x hx => h x (Or.inr hx))]
  | .bor a b, h => by
    simp only [atoms, List.mem_append] at h
    simp only [peval, val, peval_agrees A σ hσ a (fun x hx => h x (Or.inl hx)),
      peval_agrees A σ hσ b (fun x hx => h x (Or.inr hx))]
  | .beq a b, h => by
    simp only [atoms, List.mem_append] at h
    simp only [peval, val, peval_agrees A σ hσ a (fun x hx => h x (Or.inl hx)),
      peval_agrees A σ hσ b (fun x hx => h x (Or.inr hx))]
  | .ite c a b, h => by
    simp only [atoms, List.mem_append] at h
    simp only [peval, val, peval_agrees A σ hσ c (fun x hx => h x (Or.inl (Or.inl hx))),
      peval_agrees A σ hσ a (fun x hx => h x (Or.inl (Or.inr hx))),
      peval_agrees A σ hσ b (fun x hx => h x (Or.inr hx))]
  | .cmp .., h | .assert .., h | .seq .., h | .letE .., h => by
    simp only [peval]
    exact lookupA_agrees A σ hσ _ (h _ (by simp [atoms]))

/-- `c` is true under every assignment of the atoms `as` (on top of `σ`). -/
def tautAll (c : Tm .bool) : List (Tm .bool) → List (Tm .bool × Bool) → Bool
  | [], σ => peval σ c
  | a :: as, σ => tautAll c as ((a, true) :: σ) && tautAll c as ((a, false) :: σ)

theorem tautAll_sound (A : Env) (c : Tm .bool) : ∀ (as : List (Tm .bool)) (σ : List (Tm .bool × Bool)),
    tautAll c as σ = true → Agrees A σ → (∀ a ∈ atoms c, a ∈ as ∨ ∃ b, (a, b) ∈ σ) →
    val A c = true
  | [], σ, h, hσ, hc => by
    simp only [tautAll] at h
    rw [← peval_agrees A σ hσ c (fun a ha => by simpa using hc a ha)]; exact h
  | a :: as, σ, h, hσ, hc => by
    simp only [tautAll, Bool.and_eq_true] at h
    have hσ' : Agrees A ((a, val A a) :: σ) := by
      intro p hp
      rcases List.mem_cons.mp hp with hp | hp
      · subst hp; rfl
      · exact hσ p hp
    have hc' : ∀ x ∈ atoms c, x ∈ as ∨ ∃ b, (x, b) ∈ (a, val A a) :: σ := by
      intro x hx
      rcases hc x hx with h1 | ⟨b, hb⟩
      · rcases List.mem_cons.mp h1 with h1 | h1
        · subst h1; exact Or.inr ⟨val A x, List.mem_cons_self⟩
        · exact Or.inl h1
      · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb⟩
    cases hv : val A a
    · rw [hv] at hσ' hc'; exact tautAll_sound A c as _ h.2 hσ' hc'
    · rw [hv] at hσ' hc'; exact tautAll_sound A c as _ h.1 hσ' hc'

/-- At most this many distinct atoms (`2 ^ maxAtoms` evaluations). -/
def maxAtoms : Nat := 16

/-- The `tauto` rule: `c` cannot trap and its AC canonical form is a propositional tautology. -/
def checkTauto (c : Tm .bool) : Bool :=
  let c' := canon c
  let as := nub (atoms c')
  c.total && decide (as.length ≤ maxAtoms) && tautAll c' as []

theorem checkTauto_sound (c : Tm .bool) (h : checkTauto c = true) : Valid c := by
  intro A
  simp only [checkTauto, Bool.and_eq_true] at h
  obtain ⟨⟨ht, _⟩, h⟩ := h
  have hv := tautAll_sound A (canon c) _ [] h (by intro p hp; simp at hp)
    (fun a ha => Or.inl (mem_nub ha))
  rw [val_canon] at hv
  rw [den_total A c ht, hv]

/-! ## Proof by contradiction -/

/-- The goal `by_contra` leaves: assume `!C`, derive `false`. -/
def contraGoal (C : Tm .bool) : Tm .bool := .bor (.bnot (.bnot C)) (.blit false)

theorem contra_valid (C : Tm .bool) (h : Valid (contraGoal C)) : Valid C := by
  intro A
  have := h A
  simp only [contraGoal, den] at this
  cases hc : den A C with
  | none => simp [hc] at this
  | some b => cases b <;> simp_all

end Clever.Kernel
