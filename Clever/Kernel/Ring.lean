import Clever.Kernel.Term
import Clever.Kernel.Rules

/-!
# Clever.Kernel.Ring — verified polynomial ring identity checker over `BitVec w`

Proves polynomial identities over `ℤ / 2^w ℤ` (machine words of arbitrary width `w`, including
64-bit and 128-bit multipliers where SAT bit-blasting is intractable) and conditional ring
identities via ideal-membership certificates:

    h₁ == k₁ ∧ … ∧ hₘ == kₘ  →  lhs == rhs

verified by normalizing `lhs - rhs - Σ cᵢ · (hᵢ - kᵢ)` into a sparse multivariate polynomial
over `ℤ / 2^w ℤ` and checking that every coefficient cancels modulo `2^w`.

Non-ring subterms (shifts, bitwise ops, casts, divisions, etc.) are treated as opaque ring
atoms, so identities such as `(x *% M) *% M_inv == x` or
`((a ^ b) +% c) *% (d +% e) == (a ^ b) *% d +% (a ^ b) *% e +% c *% d +% c *% e`
close in microseconds.

Zero `sorry`; standard Lean axioms only (`checkRing_sound`).
-/

namespace Clever.Kernel

/-! ## Multivariate polynomials over `BitVec w` -/

/-- A monomial: sorted list of `(atomIdx, exponent)` pairs with `exponent > 0`. -/
abbrev Mono := List (Nat × Nat)

/-- A sparse polynomial over `ℤ / 2^w ℤ`: list of `(monomial, coeff)` pairs. -/
abbrev Poly := List (Mono × Nat)

/-- Natural-number power in `BitVec w`. -/
def bvPow (x : BitVec w) : Nat → BitVec w
  | 0 => 1#w
  | n + 1 => x * bvPow x n

theorem bvPow_add (x : BitVec w) (a b : Nat) : bvPow x (a + b) = bvPow x a * bvPow x b := by
  induction a with
  | zero => simp [bvPow]
  | succ a ih =>
    rw [Nat.succ_add, bvPow, bvPow, ih, BitVec.mul_assoc]

/-- Compare two monomials lexicographically (for canonical merging). -/
def cmpMono : Mono → Mono → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | (x, e) :: xs, (y, f) :: ys =>
    if x < y then .lt
    else if y < x then .gt
    else if e < f then .lt
    else if f < e then .gt
    else cmpMono xs ys

theorem cmpMono_eq : ∀ (m₁ m₂ : Mono), cmpMono m₁ m₂ = .eq → m₁ = m₂
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [cmpMono] at h
  | _ :: _, [], h => by simp [cmpMono] at h
  | (x, e) :: xs, (y, f) :: ys, h => by
    simp only [cmpMono] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · have hx : x = y := by omega
            have he : e = f := by omega
            subst hx; subst he
            rw [cmpMono_eq xs ys h]

/-- Multiply two monomials, merging equal variables by adding exponents. -/
def mulMono : Mono → Mono → Mono
  | [], ys => ys
  | xs, [] => xs
  | (x, e) :: xs, (y, f) :: ys =>
    if x < y then (x, e) :: mulMono xs ((y, f) :: ys)
    else if y < x then (y, f) :: mulMono ((x, e) :: xs) ys
    else (x, e + f) :: mulMono xs ys

def evalMono (v : Nat → BitVec w) : Mono → BitVec w
  | [] => 1#w
  | (x, e) :: rest => bvPow (v x) e * evalMono v rest

theorem evalMono_mul (v : Nat → BitVec w) :
    ∀ (m₁ m₂ : Mono), evalMono v (mulMono m₁ m₂) = evalMono v m₁ * evalMono v m₂
  | [], ys => by simp [mulMono, evalMono]
  | _ :: _, [] => by simp [mulMono, evalMono]
  | (x, e) :: xs, (y, f) :: ys => by
    simp only [mulMono]
    split
    · simp only [evalMono, evalMono_mul v xs ((y, f) :: ys), BitVec.mul_assoc]
    · split
      · simp only [evalMono, evalMono_mul v ((x, e) :: xs) ys]
        rw [← BitVec.mul_assoc (bvPow (v y) f),
          BitVec.mul_comm (bvPow (v y) f) (bvPow (v x) e * evalMono v xs),
          BitVec.mul_assoc (bvPow (v x) e * evalMono v xs)]
      · have hxy : x = y := by omega
        subst hxy
        simp only [evalMono, evalMono_mul v xs ys, bvPow_add]
        rw [BitVec.mul_assoc, ← BitVec.mul_assoc (bvPow (v x) f),
          BitVec.mul_comm (bvPow (v x) f) (evalMono v xs), BitVec.mul_assoc, BitVec.mul_assoc]

def evalPoly (v : Nat → BitVec w) : Poly → BitVec w
  | [] => 0#w
  | (m, c) :: rest => BitVec.ofNat w c * evalMono v m + evalPoly v rest

/-- Reduce a coefficient modulo `2^w` and keep only nonzero terms. -/
def consTerm (w : Nat) (m : Mono) (c : Nat) (rest : Poly) : Poly :=
  if c % 2 ^ w == 0 then rest else (m, c % 2 ^ w) :: rest

theorem evalPoly_consTerm (v : Nat → BitVec w) (m : Mono) (c : Nat) (rest : Poly) :
    evalPoly v (consTerm w m c rest) = BitVec.ofNat w c * evalMono v m + evalPoly v rest := by
  unfold consTerm
  have hmod : BitVec.ofNat w (c % 2 ^ w) = BitVec.ofNat w c := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]
  split
  · rename_i h0
    simp only [beq_iff_eq] at h0
    rw [← hmod, h0]
    simp
  · simp only [evalPoly, hmod]

/-- Add two polynomials mod `2^w`, cancelling equal monomials. -/
def addPoly (w : Nat) : Poly → Poly → Poly
  | [], ys => ys
  | xs, [] => xs
  | (m₁, c₁) :: xs, (m₂, c₂) :: ys =>
    match cmpMono m₁ m₂ with
    | .lt => (m₁, c₁) :: addPoly w xs ((m₂, c₂) :: ys)
    | .gt => (m₂, c₂) :: addPoly w ((m₁, c₁) :: xs) ys
    | .eq => consTerm w m₁ (c₁ + c₂) (addPoly w xs ys)

theorem evalPoly_add (v : Nat → BitVec w) :
    ∀ (p q : Poly), evalPoly v (addPoly w p q) = evalPoly v p + evalPoly v q
  | [], ys => by simp [addPoly, evalPoly]
  | _ :: _, [] => by simp [addPoly, evalPoly]
  | (m₁, c₁) :: xs, (m₂, c₂) :: ys => by
    simp only [addPoly]
    cases hc : cmpMono m₁ m₂ with
    | lt =>
      simp only [evalPoly, evalPoly_add v xs ((m₂, c₂) :: ys), BitVec.add_assoc]
    | gt =>
      simp only [evalPoly, evalPoly_add v ((m₁, c₁) :: xs) ys]
      rw [← BitVec.add_assoc (BitVec.ofNat w c₂ * evalMono v m₂),
        BitVec.add_comm (BitVec.ofNat w c₂ * evalMono v m₂)
          (BitVec.ofNat w c₁ * evalMono v m₁ + evalPoly v xs),
        BitVec.add_assoc (BitVec.ofNat w c₁ * evalMono v m₁ + evalPoly v xs)]
    | eq =>
      have hm := cmpMono_eq m₁ m₂ hc
      subst hm
      rw [evalPoly_consTerm, evalPoly_add v xs ys]
      simp only [evalPoly, BitVec.ofNat_add, BitVec.add_mul]
      rw [BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat w c₂ * evalMono v m₁),
        BitVec.add_comm (BitVec.ofNat w c₂ * evalMono v m₁) (evalPoly v xs),
        BitVec.add_assoc, BitVec.add_assoc]

/-- Negate a polynomial mod `2^w`. -/
def negPoly (w : Nat) : Poly → Poly
  | [] => []
  | (m, c) :: rest => consTerm w m (2 ^ w - c % 2 ^ w) (negPoly w rest)

private theorem bv_ofNat_neg_mod (w c : Nat) :
    BitVec.ofNat w (2 ^ w - c % 2 ^ w) = -(BitVec.ofNat w c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_neg]

theorem evalPoly_neg (v : Nat → BitVec w) :
    ∀ (p : Poly), evalPoly v (negPoly w p) = -(evalPoly v p)
  | [] => by simp [negPoly, evalPoly]
  | (m, c) :: rest => by
    simp only [negPoly, evalPoly_consTerm, evalPoly_neg v rest, evalPoly, bv_ofNat_neg_mod]
    rw [BitVec.neg_mul, BitVec.neg_add, BitVec.sub_eq_add_neg]

def subPoly (w : Nat) (p q : Poly) : Poly := addPoly w p (negPoly w q)

theorem evalPoly_sub (v : Nat → BitVec w) (p q : Poly) :
    evalPoly v (subPoly w p q) = evalPoly v p - evalPoly v q := by
  simp only [subPoly, evalPoly_add, evalPoly_neg, BitVec.sub_eq_add_neg]

/-- Multiply a polynomial by a single term `(m, c)`. -/
def scalePoly (w : Nat) (m : Mono) (c : Nat) : Poly → Poly
  | [] => []
  | (m', c') :: rest =>
    addPoly w (consTerm w (mulMono m m') (c * c') []) (scalePoly w m c rest)

theorem evalPoly_scale (v : Nat → BitVec w) (m : Mono) (c : Nat) :
    ∀ (p : Poly), evalPoly v (scalePoly w m c p) = BitVec.ofNat w c * evalMono v m * evalPoly v p
  | [] => by simp [scalePoly, evalPoly]
  | (m', c') :: rest => by
    simp only [scalePoly, evalPoly_add, evalPoly_consTerm, evalPoly_scale v m c rest, evalPoly,
      BitVec.add_zero, evalMono_mul, BitVec.ofNat_mul, BitVec.mul_add]
    congr 1
    rw [BitVec.mul_assoc (BitVec.ofNat w c) (evalMono v m),
      ← BitVec.mul_assoc (evalMono v m) (BitVec.ofNat w c'),
      BitVec.mul_comm (evalMono v m) (BitVec.ofNat w c'),
      BitVec.mul_assoc (BitVec.ofNat w c'),
      ← BitVec.mul_assoc (BitVec.ofNat w c)]

/-- Multiply two polynomials mod `2^w`. -/
def mulPoly (w : Nat) : Poly → Poly → Poly
  | [], _ => []
  | (m, c) :: xs, q => addPoly w (scalePoly w m c q) (mulPoly w xs q)

theorem evalPoly_mul (v : Nat → BitVec w) :
    ∀ (p q : Poly), evalPoly v (mulPoly w p q) = evalPoly v p * evalPoly v q
  | [], _ => by simp [mulPoly, evalPoly]
  | (m, c) :: xs, q => by
    simp only [mulPoly, evalPoly_add, evalPoly_scale, evalPoly_mul v xs q, evalPoly, BitVec.add_mul]

def constPoly (w n : Nat) : Poly := consTerm w [] n []

theorem evalPoly_const (v : Nat → BitVec w) (n : Nat) :
    evalPoly v (constPoly w n) = BitVec.ofNat w n := by
  simp [constPoly, evalPoly_consTerm, evalMono, evalPoly]

def atomPoly (w k : Nat) : Poly := consTerm w [(k, 1)] 1 []

theorem evalPoly_atom (v : Nat → BitVec w) (k : Nat) :
    evalPoly v (atomPoly w k) = v k := by
  simp [atomPoly, evalPoly_consTerm, evalMono, evalPoly, bvPow]

/-! ## Extracting polynomials from `Tm (.bv w)` -/

/-- Look up an existing atom in `atoms`, or append it and return its index. -/
def internAtom (atoms : List (Tm (.bv w))) (t : Tm (.bv w)) : Nat × List (Tm (.bv w)) :=
  match atoms.findIdx? (· == t) with
  | some k => (k, atoms)
  | none => (atoms.length, atoms ++ [t])

def evalRingAtoms (atoms : List (Tm (.bv w))) (A : Env) (k : Nat) : BitVec w :=
  match atoms[k]? with
  | some t => val A t
  | none => 0#w

theorem internAtom_prefix (atoms : List (Tm (.bv w))) (t : Tm (.bv w)) :
    ∃ extra, (internAtom atoms t).2 = atoms ++ extra := by
  unfold internAtom
  split
  · exact ⟨[], by simp⟩
  · exact ⟨[t], rfl⟩

theorem internAtom_get (atoms : List (Tm (.bv w))) (t : Tm (.bv w)) :
    (internAtom atoms t).2[(internAtom atoms t).1]? = some t := by
  unfold internAtom
  split
  · rename_i k hk
    have hlt : k < atoms.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hk).1
    have hpred := List.findIdx?_eq_some_iff_getElem.mp hk
    rw [List.getElem?_eq_getElem hlt]
    simpa [beq_iff_eq] using hpred.2.1
  · simp

theorem evalMono_prefix {w : Nat} (atoms extra : List (Tm (.bv w))) (A : Env) :
    ∀ (m : Mono), (∀ p ∈ m, p.1 < atoms.length) →
      evalMono (evalRingAtoms (atoms ++ extra) A) m = evalMono (evalRingAtoms atoms A) m
  | [], _ => rfl
  | (x, e) :: rest, h => by
    have hx : x < atoms.length := h (x, e) (by simp)
    have hrest : ∀ p ∈ rest, p.1 < atoms.length := fun p hp => h p (by simp [hp])
    simp only [evalMono, evalMono_prefix atoms extra A rest hrest]
    simp only [evalRingAtoms, List.getElem?_append_left hx]

theorem evalPoly_prefix {w : Nat} (atoms extra : List (Tm (.bv w))) (A : Env) :
    ∀ (p : Poly), (∀ t ∈ p, ∀ q ∈ t.1, q.1 < atoms.length) →
      evalPoly (evalRingAtoms (atoms ++ extra) A) p = evalPoly (evalRingAtoms atoms A) p
  | [], _ => rfl
  | (m, c) :: rest, h => by
    have hm : ∀ q ∈ m, q.1 < atoms.length := h (m, c) (by simp)
    have hrest : ∀ t ∈ rest, ∀ q ∈ t.1, q.1 < atoms.length := fun t ht => h t (by simp [ht])
    simp only [evalPoly, evalMono_prefix atoms extra A m hm, evalPoly_prefix atoms extra A rest hrest]

def Mono.wf (n : Nat) (m : Mono) : Prop := ∀ p ∈ m, p.1 < n
def Poly.wf (n : Nat) (p : Poly) : Prop := ∀ t ∈ p, t.1.wf n

theorem Mono.wf_mono {n m : Nat} (h : n ≤ m) {mo : Mono} (hw : mo.wf n) : mo.wf m :=
  fun p hp => Nat.lt_of_lt_of_le (hw p hp) h

theorem Poly.wf_mono {n m : Nat} (h : n ≤ m) {p : Poly} (hw : p.wf n) : p.wf m :=
  fun t ht => Mono.wf_mono h (hw t ht)

theorem Mono.wf_mul {n : Nat} : ∀ {m₁ m₂ : Mono}, m₁.wf n → m₂.wf n → (mulMono m₁ m₂).wf n
  | [], _, _, h₂ => by simpa [mulMono] using h₂
  | _ :: _, [], h₁, _ => by simpa [mulMono] using h₁
  | (x, e) :: xs, (y, f) :: ys, h₁, h₂ => by
    have hx : x < n := h₁ (x, e) (by simp)
    have hy : y < n := h₂ (y, f) (by simp)
    have hxs : Mono.wf n xs := fun p hp => h₁ p (by simp [hp])
    have hys : Mono.wf n ys := fun p hp => h₂ p (by simp [hp])
    simp only [mulMono]
    split
    · intro p hp; simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hx
      · exact Mono.wf_mul hxs h₂ p hp
    · split
      · intro p hp; simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hy
        · exact Mono.wf_mul h₁ hys p hp
      · intro p hp; simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hx
        · exact Mono.wf_mul hxs hys p hp

theorem Poly.wf_consTerm {n w : Nat} {m : Mono} {c : Nat} {rest : Poly}
    (hm : m.wf n) (hr : rest.wf n) : (consTerm w m c rest).wf n := by
  unfold consTerm
  split
  · exact hr
  · intro t ht; simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact hm
    · exact hr t ht

theorem Poly.wf_add {n w : Nat} : ∀ {p q : Poly}, p.wf n → q.wf n → (addPoly w p q).wf n
  | [], _, _, hq => by simpa [addPoly] using hq
  | _ :: _, [], hp, _ => by simpa [addPoly] using hp
  | (m₁, c₁) :: xs, (m₂, c₂) :: ys, hp, hq => by
    have hm₁ : m₁.wf n := hp (m₁, c₁) (by simp)
    have hm₂ : m₂.wf n := hq (m₂, c₂) (by simp)
    have hxs : Poly.wf n xs := fun t ht => hp t (by simp [ht])
    have hys : Poly.wf n ys := fun t ht => hq t (by simp [ht])
    simp only [addPoly]
    cases cmpMono m₁ m₂
    · intro t ht; simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact hm₁
      · exact Poly.wf_add hxs hq t ht
    · exact Poly.wf_consTerm hm₁ (Poly.wf_add hxs hys)
    · intro t ht; simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact hm₂
      · exact Poly.wf_add hp hys t ht

theorem Poly.wf_neg {n w : Nat} : ∀ {p : Poly}, p.wf n → (negPoly w p).wf n
  | [], _ => fun _ h => by cases h
  | (m, c) :: rest, hp =>
    Poly.wf_consTerm (hp (m, c) (by simp)) (Poly.wf_neg (fun t ht => hp t (by simp [ht])))

theorem Poly.wf_sub {n w : Nat} {p q : Poly} (hp : p.wf n) (hq : q.wf n) :
    (subPoly w p q).wf n := Poly.wf_add hp (Poly.wf_neg hq)

theorem Poly.wf_scale {n w : Nat} {m : Mono} {c : Nat} (hm : m.wf n) :
    ∀ {p : Poly}, p.wf n → (scalePoly w m c p).wf n
  | [], _ => fun _ h => by cases h
  | (m', c') :: rest, hp =>
    Poly.wf_add (Poly.wf_consTerm (Mono.wf_mul hm (hp (m', c') (by simp))) (fun _ h => by cases h))
      (Poly.wf_scale hm (fun t ht => hp t (by simp [ht])))

theorem Poly.wf_mul {n w : Nat} : ∀ {p q : Poly}, p.wf n → q.wf n → (mulPoly w p q).wf n
  | [], _, _, _ => fun _ h => by cases h
  | (m, c) :: xs, q, hp, hq =>
    Poly.wf_add (Poly.wf_scale (hp (m, c) (by simp)) hq)
      (Poly.wf_mul (fun t ht => hp t (by simp [ht])) hq)

def toAtomPoly {w : Nat} (atoms : List (Tm (.bv w))) (t : Tm (.bv w)) : Poly × List (Tm (.bv w)) :=
  let (k, as1) := internAtom atoms t
  (atomPoly w k, as1)

theorem toAtomPoly_spec {w : Nat} (A : Env) (atoms : List (Tm (.bv w))) (t : Tm (.bv w)) :
    let (p, atoms') := toAtomPoly atoms t
    (∃ extra, atoms' = atoms ++ extra) ∧
    p.wf atoms'.length ∧
    evalPoly (evalRingAtoms atoms' A) p = val A t := by
  simp only [toAtomPoly]
  have hg := internAtom_get atoms t
  have hlt : (internAtom atoms t).1 < (internAtom atoms t).2.length :=
    (List.getElem?_eq_some_iff.mp hg).1
  refine ⟨internAtom_prefix atoms t,
    Poly.wf_consTerm (fun p hp => by simp at hp; subst hp; exact hlt) (fun _ h => by cases h),
    ?_⟩
  simp only [evalPoly_atom, evalRingAtoms, hg]

/-- Convert a `w`-bit term into a multivariate polynomial over `ℤ / 2^w ℤ`, interning
non-ring subterms as opaque atoms. -/
def toPoly {w : Nat} (atoms : List (Tm (.bv w))) : Tm (.bv w) → Poly × List (Tm (.bv w))
  | .lit _ n => (constPoly w n, atoms)
  | .bin op a b =>
    match op with
    | .add =>
      let (pa, as1) := toPoly atoms a
      let (pb, as2) := toPoly as1 b
      (addPoly w pa pb, as2)
    | .sub =>
      let (pa, as1) := toPoly atoms a
      let (pb, as2) := toPoly as1 b
      (subPoly w pa pb, as2)
    | .mul =>
      let (pa, as1) := toPoly atoms a
      let (pb, as2) := toPoly as1 b
      (mulPoly w pa pb, as2)
    | _ => toAtomPoly atoms (.bin op a b)
  | .var i v => toAtomPoly atoms (.var i v)
  | .not a => toAtomPoly atoms (.not a)
  | .cast v a => toAtomPoly atoms (.cast v a)
  | .extract lo len a => toAtomPoly atoms (.extract lo len a)
  | .ite c a b => toAtomPoly atoms (.ite c a b)
  | .assert c a => toAtomPoly atoms (.assert c a)
  | .seq a b => toAtomPoly atoms (.seq a b)
  | .letE i a b => toAtomPoly atoms (.letE i a b)

theorem toPoly_spec {w : Nat} (A : Env) :
    ∀ (t : Tm (.bv w)) (atoms : List (Tm (.bv w))),
      let (p, atoms') := toPoly atoms t
      (∃ extra, atoms' = atoms ++ extra) ∧
      p.wf atoms'.length ∧
      evalPoly (evalRingAtoms atoms' A) p = val A t
  | .lit _ n, atoms => by
    refine ⟨⟨[], by simp [toPoly]⟩, ?_, ?_⟩
    · simp only [toPoly]; exact Poly.wf_consTerm (fun _ h => by cases h) (fun _ h => by cases h)
    · simp [toPoly, evalPoly_const, val]
  | .bin op a b, atoms => by
    cases op with
    | add =>
      simp only [toPoly]
      have ha := toPoly_spec A a atoms
      have hb := toPoly_spec A b (toPoly atoms a).2
      rcases ha with ⟨⟨ea, hea⟩, hwa, hva⟩
      rcases hb with ⟨⟨eb, heb⟩, hwb, hvb⟩
      have hlen : (toPoly atoms a).2.length ≤ (toPoly (toPoly atoms a).2 b).2.length := by
        rw [heb, List.length_append]; omega
      refine ⟨⟨ea ++ eb, by rw [heb, hea, List.append_assoc]⟩,
        Poly.wf_add (Poly.wf_mono hlen hwa) hwb, ?_⟩
      simp only [evalPoly_add, val, BOp.eval]
      rw [heb, evalPoly_prefix (toPoly atoms a).2 eb A (toPoly atoms a).1 hwa, hva, ← heb, hvb]
    | sub =>
      simp only [toPoly]
      have ha := toPoly_spec A a atoms
      have hb := toPoly_spec A b (toPoly atoms a).2
      rcases ha with ⟨⟨ea, hea⟩, hwa, hva⟩
      rcases hb with ⟨⟨eb, heb⟩, hwb, hvb⟩
      have hlen : (toPoly atoms a).2.length ≤ (toPoly (toPoly atoms a).2 b).2.length := by
        rw [heb, List.length_append]; omega
      refine ⟨⟨ea ++ eb, by rw [heb, hea, List.append_assoc]⟩,
        Poly.wf_sub (Poly.wf_mono hlen hwa) hwb, ?_⟩
      simp only [evalPoly_sub, val, BOp.eval]
      rw [heb, evalPoly_prefix (toPoly atoms a).2 eb A (toPoly atoms a).1 hwa, hva, ← heb, hvb]
    | mul =>
      simp only [toPoly]
      have ha := toPoly_spec A a atoms
      have hb := toPoly_spec A b (toPoly atoms a).2
      rcases ha with ⟨⟨ea, hea⟩, hwa, hva⟩
      rcases hb with ⟨⟨eb, heb⟩, hwb, hvb⟩
      have hlen : (toPoly atoms a).2.length ≤ (toPoly (toPoly atoms a).2 b).2.length := by
        rw [heb, List.length_append]; omega
      refine ⟨⟨ea ++ eb, by rw [heb, hea, List.append_assoc]⟩,
        Poly.wf_mul (Poly.wf_mono hlen hwa) hwb, ?_⟩
      simp only [evalPoly_mul, val, BOp.eval]
      rw [heb, evalPoly_prefix (toPoly atoms a).2 eb A (toPoly atoms a).1 hwa, hva, ← heb, hvb]
    | and | or | xor | udiv | urem | shl | lshr =>
      simpa [toPoly] using toAtomPoly_spec A atoms _
  | .var .., atoms => by simpa [toPoly] using toAtomPoly_spec A atoms _
  | .not .., atoms => by simpa [toPoly] using toAtomPoly_spec A atoms _
  | .cast .., atoms => by simpa [toPoly] using toAtomPoly_spec A atoms _
  | .extract .., atoms => by simpa [toPoly] using toAtomPoly_spec A atoms _
  | .ite .., atoms => by simpa [toPoly] using toAtomPoly_spec A atoms _
  | .assert .., atoms => by simpa [toPoly] using toAtomPoly_spec A atoms _
  | .seq .., atoms => by simpa [toPoly] using toAtomPoly_spec A atoms _
  | .letE .., atoms => by simpa [toPoly] using toAtomPoly_spec A atoms _

/-! ## Checking equational and conditional ring claims -/

/-- A ring certificate: optional polynomial multipliers `cᵢ` for equational hypotheses
`!(h₁ == k₁) || … || !(hₘ == kₘ) || (lhs == rhs)` at a single width `w`.
For an unconditional identity `lhs == rhs`, `certs = []`. -/
abbrev RingCert := List Poly

/-- Peel leading equational hypotheses `! (h == k) || rest` at width `w`. -/
def peelRingHyps (w : Nat) : Tm .bool → List (Tm (.bv w) × Tm (.bv w)) × Tm .bool
  | .bor (.bnot (.cmp (w := v) .eq h k)) rest =>
    if heq : v = w then
      let (hs, concl) := peelRingHyps w rest
      ((heq ▸ h, heq ▸ k) :: hs, concl)
    else ([], .bor (.bnot (.cmp .eq h k)) rest)
  | t => ([], t)

/-- Convert a list of equational hypotheses `(hᵢ, kᵢ)` into difference polynomials `hᵢ - kᵢ`. -/
def hypsToPolys {w : Nat} (atoms : List (Tm (.bv w))) :
    List (Tm (.bv w) × Tm (.bv w)) → List Poly × List (Tm (.bv w))
  | [] => ([], atoms)
  | (h, k) :: rest =>
    let (ph, as1) := toPoly atoms h
    let (pk, as2) := toPoly as1 k
    let (ps, as3) := hypsToPolys as2 rest
    (subPoly w ph pk :: ps, as3)

theorem hypsToPolys_spec {w : Nat} (A : Env) :
    ∀ (hs : List (Tm (.bv w) × Tm (.bv w))) (atoms : List (Tm (.bv w))),
      let (ps, atoms') := hypsToPolys atoms hs
      (∃ extra, atoms' = atoms ++ extra) ∧
      (∀ p ∈ ps, p.wf atoms'.length) ∧
      ps.length = hs.length ∧
      ((∀ hk ∈ hs, val A hk.1 = val A hk.2) →
        ∀ p ∈ ps, evalPoly (evalRingAtoms atoms' A) p = 0#w)
  | [], atoms => by
    simp only [hypsToPolys]
    exact ⟨⟨[], by simp⟩, (fun _ h => nomatch h), rfl, (fun _ _ h => nomatch h)⟩
  | (h, k) :: rest, atoms => by
    have hh := toPoly_spec A h atoms
    have hk := toPoly_spec A k (toPoly atoms h).2
    have hr := hypsToPolys_spec A rest (toPoly (toPoly atoms h).2 k).2
    rcases hh with ⟨⟨e1, he1⟩, hw1, hv1⟩
    rcases hk with ⟨⟨e2, he2⟩, hw2, hv2⟩
    rcases hr with ⟨⟨e3, he3⟩, hw3, hlen, hv3⟩
    have hle1 : (toPoly atoms h).2.length ≤ (hypsToPolys (toPoly (toPoly atoms h).2 k).2 rest).2.length := by
      rw [he3, he2, List.length_append, List.length_append]; omega
    have hle2 : (toPoly (toPoly atoms h).2 k).2.length ≤ (hypsToPolys (toPoly (toPoly atoms h).2 k).2 rest).2.length := by
      rw [he3, List.length_append]; omega
    simp only [hypsToPolys]
    refine ⟨⟨e1 ++ e2 ++ e3, by rw [he3, he2, he1]; simp [List.append_assoc]⟩,
      ?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact Poly.wf_sub (Poly.wf_mono hle1 hw1) (Poly.wf_mono hle2 hw2)
      · exact hw3 p hp
    · simp [hlen]
    · intro hAll p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · have hhk : val A h = val A k := hAll (h, k) (by simp)
        simp only [evalPoly_sub]
        have h1 : evalPoly (evalRingAtoms (hypsToPolys (toPoly (toPoly atoms h).2 k).2 rest).2 A)
            (toPoly atoms h).1 = val A h := by
          rw [he3, he2, List.append_assoc,
            evalPoly_prefix (toPoly atoms h).2 (e2 ++ e3) A (toPoly atoms h).1 hw1, hv1]
        have h2 : evalPoly (evalRingAtoms (hypsToPolys (toPoly (toPoly atoms h).2 k).2 rest).2 A)
            (toPoly (toPoly atoms h).2 k).1 = val A k := by
          rw [he3, evalPoly_prefix (toPoly (toPoly atoms h).2 k).2 e3 A
            (toPoly (toPoly atoms h).2 k).1 hw2, hv2]
        rw [h1, h2, hhk, BitVec.sub_self]
      · exact hv3 (fun hk' hmem => hAll hk' (by simp [hmem])) p hp

/-- Subtract `Σ cᵢ · pᵢ` from `target`. -/
def subCombo (w : Nat) : Poly → List (Poly × Poly) → Poly
  | acc, [] => acc
  | acc, (c, p) :: rest => subCombo w (subPoly w acc (mulPoly w c p)) rest

theorem evalPoly_subCombo (v : Nat → BitVec w) :
    ∀ (acc : Poly) (pairs : List (Poly × Poly)),
      (∀ cp ∈ pairs, evalPoly v cp.2 = 0#w) →
      evalPoly v (subCombo w acc pairs) = evalPoly v acc
  | acc, [], _ => rfl
  | acc, (c, p) :: rest, h0 => by
    have hp : evalPoly v p = 0#w := h0 (c, p) (by simp)
    have hrest : ∀ cp ∈ rest, evalPoly v cp.2 = 0#w := fun cp hcp => h0 cp (by simp [hcp])
    simp only [subCombo, evalPoly_subCombo v _ rest hrest, evalPoly_sub, evalPoly_mul, hp,
      BitVec.mul_zero, BitVec.sub_zero]

/-- Find the conclusion width of a ring claim (peeling leading equational hypotheses). -/
def ringConclWidth : Tm .bool → Option Nat
  | .cmp (w := w) .eq _ _ => some w
  | .bor (.bnot (.cmp .eq _ _)) rest => ringConclWidth rest
  | _ => none

/-- Verify that `claim` is a valid polynomial ring identity (with optional ideal-membership
certificate `cert` for equational hypotheses). -/
def checkRing (claim : Tm .bool) (cert : RingCert := []) : Bool :=
  if !claim.total then false
  else match ringConclWidth claim with
    | none => false
    | some w =>
      let (hs, concl) := peelRingHyps w claim
      match concl with
      | .cmp (w := v) .eq lhs rhs =>
        if hvw : v = w then
          let lhs' : Tm (.bv w) := hvw ▸ lhs
          let rhs' : Tm (.bv w) := hvw ▸ rhs
          let (pl, as1) := toPoly ([] : List (Tm (.bv w))) lhs'
          let (pr, as2) := toPoly as1 rhs'
          let (hps, _) := hypsToPolys as2 hs
          let diff := subPoly w pl pr
          if cert.isEmpty then
            diff.isEmpty
          else if cert.length == hps.length then
            (subCombo w diff (cert.zip hps)).isEmpty
          else false
        else false
      | _ => false

theorem peelRingHyps_sound (w : Nat) (A : Env) :
    ∀ (claim : Tm .bool),
      ((∀ hk ∈ (peelRingHyps w claim).1, val A hk.1 = val A hk.2) →
        val A (peelRingHyps w claim).2 = true) →
      val A claim = true
  | .bor (.bnot (.cmp (w := v) .eq h k)) rest => by
    intro hImp
    simp only [peelRingHyps] at hImp ⊢
    split at hImp
    · rename_i heq
      subst heq
      simp only [val, COp.eval]
      by_cases hhk : val A h = val A k
      · simp only [hhk, beq_self_eq_true, Bool.not_true, Bool.false_or]
        exact peelRingHyps_sound v A rest (fun hRest => hImp fun x hx => by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hhk
          · exact hRest x hx)
      · simp [hhk]
    · exact hImp (fun _ hx => by cases hx)
  | .blit _ | .cmp .. | .bnot _ | .band .. | .beq .. | .ite .. | .assert .. | .seq .. | .letE ..
  | .bor (.letE ..) _ | .bor (.bnot (.letE ..)) _
  | .bor (.blit _) _ | .bor (.cmp ..) _ | .bor (.band ..) _ | .bor (.bor ..) _
  | .bor (.beq ..) _ | .bor (.ite ..) _ | .bor (.assert ..) _ | .bor (.seq ..) _
  | .bor (.bnot (.blit _)) _ | .bor (.bnot (.bnot _)) _ | .bor (.bnot (.band ..)) _
  | .bor (.bnot (.bor ..)) _ | .bor (.bnot (.beq ..)) _ | .bor (.bnot (.ite ..)) _
  | .bor (.bnot (.assert ..)) _ | .bor (.bnot (.seq ..)) _
  | .bor (.bnot (.cmp .ult _ _)) _ | .bor (.bnot (.cmp .ule _ _)) _ => by
    intro hImp
    simp only [peelRingHyps] at hImp
    exact hImp (fun _ hx => by cases hx)

theorem checkRing_sound (claim : Tm .bool) (cert : RingCert)
    (h : checkRing claim cert = true) : Valid claim := by
  unfold checkRing at h
  cases htot : claim.total with
  | false => simp [htot] at h
  | true =>
    simp only [htot, Bool.not_true, Bool.false_eq_true, ite_false] at h
    cases hw : ringConclWidth claim with
    | none => simp [hw] at h
    | some w =>
      simp only [hw] at h
      rw [valid_iff]
      intro A
      have hval : val A claim = true := by
        apply peelRingHyps_sound w A claim
        intro hHyps
        cases hpeel : peelRingHyps w claim with
        | mk hs concl =>
          rw [hpeel] at h hHyps
          simp only at h hHyps ⊢
          cases concl with
          | cmp op lhs rhs =>
            cases op with
            | eq =>
              rename_i v
              simp only at h
              split at h
              · rename_i hvw
                subst hvw
                have hl := toPoly_spec A lhs ([] : List (Tm (.bv v)))
                have hr := toPoly_spec A rhs (toPoly ([] : List (Tm (.bv v))) lhs).2
                have hh := hypsToPolys_spec A hs (toPoly (toPoly ([] : List (Tm (.bv v))) lhs).2 rhs).2
                rcases hl with ⟨⟨e1, he1⟩, hw1, hv1⟩
                rcases hr with ⟨⟨e2, he2⟩, hw2, hv2⟩
                rcases hh with ⟨⟨e3, he3⟩, hw3, hlen, hv3⟩
                let as3 := (hypsToPolys (toPoly (toPoly ([] : List (Tm (.bv v))) lhs).2 rhs).2 hs).2
                let pl := (toPoly ([] : List (Tm (.bv v))) lhs).1
                let pr := (toPoly (toPoly ([] : List (Tm (.bv v))) lhs).2 rhs).1
                let hps := (hypsToPolys (toPoly (toPoly ([] : List (Tm (.bv v))) lhs).2 rhs).2 hs).1
                have hval_l : evalPoly (evalRingAtoms as3 A) pl = val A lhs := by
                  change evalPoly (evalRingAtoms (hypsToPolys (toPoly (toPoly [] lhs).2 rhs).2 hs).2 A)
                    (toPoly [] lhs).1 = val A lhs
                  rw [he3, he2, List.append_assoc,
                    evalPoly_prefix (toPoly [] lhs).2 (e2 ++ e3) A (toPoly [] lhs).1 hw1, hv1]
                have hval_r : evalPoly (evalRingAtoms as3 A) pr = val A rhs := by
                  change evalPoly (evalRingAtoms (hypsToPolys (toPoly (toPoly [] lhs).2 rhs).2 hs).2 A)
                    (toPoly (toPoly [] lhs).2 rhs).1 = val A rhs
                  rw [he3, evalPoly_prefix (toPoly (toPoly [] lhs).2 rhs).2 e3 A
                    (toPoly (toPoly [] lhs).2 rhs).1 hw2, hv2]
                have hdiff_zero : evalPoly (evalRingAtoms as3 A) (subPoly v pl pr) = 0#v := by
                  split at h
                  · have hempty : subPoly v pl pr = [] := List.isEmpty_iff.mp h
                    rw [hempty]; rfl
                  · split at h
                    · have hempty : subCombo v (subPoly v pl pr) (cert.zip hps) = [] :=
                        List.isEmpty_iff.mp h
                      have hz : ∀ cp ∈ cert.zip hps, evalPoly (evalRingAtoms as3 A) cp.2 = 0#v := by
                        intro cp hcp
                        exact hv3 hHyps cp.2 (List.of_mem_zip hcp).2
                      have hsc := evalPoly_subCombo (evalRingAtoms as3 A) (subPoly v pl pr)
                        (cert.zip hps) hz
                      rw [hempty] at hsc
                      exact hsc.symm
                    · cases h
                rw [evalPoly_sub, hval_l, hval_r] at hdiff_zero
                have heq_val : val A lhs = val A rhs := by
                  have := congrArg (· + val A rhs) hdiff_zero
                  simpa [BitVec.sub_add_cancel] using this
                simp [val, COp.eval, heq_val]
              · cases h
            | ult | ule => cases h
          | _ => cases h
      simp [ok_total A claim htot, hval]

/-- Untrusted helper: returns `some []` if `claim` is a direct unconditional ring identity. -/
def proveRing? (claim : Tm .bool) : Option RingCert :=
  if checkRing claim [] then some [] else none

end Clever.Kernel
