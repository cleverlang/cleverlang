import Clever.Kernel.Linear

/-!
# Clever.Kernel.Nonlinear — verified degree-2 Positivstellensatz products (`nlinarith`)

`linear` (`Clever/Kernel/Linear.lean`) refutes each negated branch of a claim with a Farkas
certificate over the branch's linear facts. A variable product `x * y` in the claim is an
exact **product atom** `P = x·y` there (`addMulVar`, `addDivVar`), interned so that every
occurrence of `x·y` is one atom; but the linear facts alone cannot bound `P` by anything
better than McCormick's `P ≤ (2^w - 1)·y`.

`nlinarith` adds, before the Farkas certificate runs, the product of two facts of the
branch. For facts `Lf ≤ F` and `Lg ≤ G` (linear forms over atoms), `(F - Lf)·(G - Lg) ≥ 0`.
Expanded, it is linear in the atoms and in products of atoms:

  `F·G - F·Lg - G·Lf + Σₖ Σₗ fₖ·gₗ · xₖ·xₗ ≥ 0`,

and each monomial `xₖ·xₗ` is the interned product atom `prodDef k l atoms[k] atoms[l]`, whose
value is `xₖ·xₗ` by definition. So the new fact holds whenever the branch's facts do
(`productFact_spec`), and `checkNonlinear_sound` reuses `Linear.check_sound` on the extended
branch. Typical uses: `i < rows ∧ j < cols ⇒ i·cols + j < rows·cols` from
`(rows - 1 - i)·cols ≥ 0`; `0 ≤ a ∧ 0 ≤ b ⇒ 0 ≤ a·b`; and the no-overflow side condition of
a checked `a * b` from `(B - a)·b ≥ 0`.

The certificate names the pairs of fact indices to multiply per branch, then a Farkas
certificate (`NlCert`). Which pairs to try is untrusted search (`Clever/Proof/Tactic/Nlinarith.lean`).
Zero `sorry`; standard Lean axioms only.
-/

namespace Clever.Kernel

open Clever.Flow.Linear (Atom Fact evalRow Cert)

/-! ## Expanding the product of two rows into product atoms -/

/-- `acc + Σ_{d ∈ ds} c·d · x_k·x_{m+i}` with each product an interned product atom
(`none` when an index has no atom). -/
def prodInner (b : Branch) (acc : LExpr) (c : Int) (k : Nat) : Nat → List Int → Option (LExpr × Branch)
  | _, [] => some (acc, b)
  | m, d :: ds =>
    if c * d = 0 then prodInner b acc c k (m + 1) ds
    else
      match b.atoms[k]?, b.atoms[m]? with
      | some dk, some dm =>
        let (p, b1) := b.intern (prodDef k m dk dm)
        prodInner b1 (acc.add ((LExpr.atom p).scale (c * d))) c k (m + 1) ds
      | _, _ => none

/-- `acc + (Σ cs[i]·x_{k+i}) · (Σ ds[j]·x_j)` with product atoms. -/
def prodOuter (b : Branch) (acc : LExpr) (ds : List Int) : Nat → List Int → Option (LExpr × Branch)
  | _, [] => some (acc, b)
  | k, c :: cs =>
    match prodInner b acc c k 0 ds with
    | some (acc1, b1) => prodOuter b1 acc1 ds (k + 1) cs
    | none => none

theorem evalAtoms_of_get {atoms : List AtomDef} {k : Nat} {d : AtomDef} (A : Env)
    (h : atoms[k]? = some d) : evalAtoms atoms A k = d.eval A := by
  simp [evalAtoms, h]

theorem evalRow_ext {A : Env} {b b' : Branch} (h : Branch.Ext A b b') (m : Nat) (ds : List Int)
    (hm : m + ds.length ≤ b.atoms.length) :
    evalRow (evalAtoms b'.atoms A) m ds = evalRow (evalAtoms b.atoms A) m ds := by
  obtain ⟨⟨e, he⟩, _, _⟩ := h
  rw [he]; exact evalRow_prefix b.atoms e A m ds hm

theorem prodInner_spec (A : Env) (c : Int) (k : Nat) :
    ∀ (ds : List Int) (m : Nat) (b : Branch) (acc : LExpr) (acc' : LExpr) (b' : Branch),
      b.wf → b.sat A → acc.bounded b.atoms.length → m + ds.length ≤ b.atoms.length →
      prodInner b acc c k m ds = some (acc', b') →
      Branch.Ext A b b' ∧ acc'.bounded b'.atoms.length ∧
      acc'.eval (evalAtoms b'.atoms A) =
        acc.eval (evalAtoms b.atoms A) +
          c * evalAtoms b.atoms A k * evalRow (evalAtoms b.atoms A) m ds
  | [], m, b, acc, acc', b', hwf, hsat, hacc, _, h => by
    simp only [prodInner, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Branch.Ext.refl A b hwf hsat, hacc, by simp [evalRow]⟩
  | d :: ds, m, b, acc, acc', b', hwf, hsat, hacc, hlen, h => by
    simp only [List.length_cons] at hlen
    simp only [prodInner] at h
    split at h
    · rename_i hz
      obtain ⟨hx, hb, hv⟩ := prodInner_spec A c k ds (m + 1) b acc acc' b' hwf hsat hacc
        (by omega) h
      refine ⟨hx, hb, ?_⟩
      rw [hv]; simp only [evalRow]
      have : c * evalAtoms b.atoms A k * (d * evalAtoms b.atoms A m) =
          (c * d) * (evalAtoms b.atoms A k * evalAtoms b.atoms A m) := by
        simp only [Int.mul_assoc, Int.mul_left_comm]
      rw [Int.mul_add, this, hz, Int.zero_mul, Int.zero_add]
    · split at h
      · rename_i dk dm hk hm
        have i1 := Branch.intern_spec A b (prodDef k m dk dm) hwf hsat
        rcases h1 : b.intern (prodDef k m dk dm) with ⟨p, b1⟩
        rw [h1] at i1 h
        obtain ⟨x1, hp_lt, hp_v⟩ := i1
        dsimp only at h hp_lt hp_v x1
        have hk_lt : k < b.atoms.length := (List.getElem?_eq_some_iff.mp hk).1
        have hm_lt : m < b.atoms.length := (List.getElem?_eq_some_iff.mp hm).1
        have hacc1 : (acc.add ((LExpr.atom p).scale (c * d))).bounded b1.atoms.length :=
          LExpr.bounded_add (x1.bounded hacc) (LExpr.bounded_scale (LExpr.bounded_atom hp_lt))
        obtain ⟨hx, hb, hv⟩ := prodInner_spec A c k ds (m + 1) b1 _ acc' b' x1.2.1 x1.2.2 hacc1
          (by have := x1.len; omega) h
        refine ⟨x1.trans hx, hb, ?_⟩
        rw [hv, LExpr.eval_add, LExpr.eval_scale, LExpr.eval_atom, hp_v, prodDef_eval,
          x1.eval hacc, x1.evalAtoms hk_lt, evalRow_ext x1 (m + 1) ds (by omega)]
        rw [← evalAtoms_of_get A hk, ← evalAtoms_of_get A hm]
        simp only [evalRow]
        generalize evalAtoms b.atoms A k = xk
        generalize evalAtoms b.atoms A m = xm
        generalize evalRow (evalAtoms b.atoms A) (m + 1) ds = R
        have e : c * xk * (d * xm + R) = c * d * (xk * xm) + c * xk * R := by
          rw [Int.mul_add]; congr 1; simp only [Int.mul_assoc, Int.mul_left_comm]
        rw [e, Int.add_assoc]
      · cases h

theorem prodOuter_spec (A : Env) (ds : List Int) :
    ∀ (cs : List Int) (k : Nat) (b : Branch) (acc : LExpr) (acc' : LExpr) (b' : Branch),
      b.wf → b.sat A → acc.bounded b.atoms.length → ds.length ≤ b.atoms.length →
      k + cs.length ≤ b.atoms.length →
      prodOuter b acc ds k cs = some (acc', b') →
      Branch.Ext A b b' ∧ acc'.bounded b'.atoms.length ∧
      acc'.eval (evalAtoms b'.atoms A) =
        acc.eval (evalAtoms b.atoms A) +
          evalRow (evalAtoms b.atoms A) k cs * evalRow (evalAtoms b.atoms A) 0 ds
  | [], k, b, acc, acc', b', hwf, hsat, hacc, _, _, h => by
    simp only [prodOuter, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Branch.Ext.refl A b hwf hsat, hacc, by simp [evalRow]⟩
  | c :: cs, k, b, acc, acc', b', hwf, hsat, hacc, hds, hlen, h => by
    simp only [List.length_cons] at hlen
    simp only [prodOuter] at h
    split at h
    · rename_i acc1 b1 h1
      obtain ⟨x1, hb1, hv1⟩ := prodInner_spec A c k ds 0 b acc acc1 b1 hwf hsat hacc
        (by omega) h1
      obtain ⟨x2, hb2, hv2⟩ := prodOuter_spec A ds cs (k + 1) b1 acc1 acc' b' x1.2.1 x1.2.2 hb1
        (by have := x1.len; omega) (by have := x1.len; omega) h
      refine ⟨x1.trans x2, hb2, ?_⟩
      rw [hv2, hv1, evalRow_ext x1 (k + 1) cs (by omega), evalRow_ext x1 0 ds (by omega)]
      simp only [evalRow, Int.add_mul, Int.add_assoc]
    · cases h

/-! ## The product of two facts -/

/-- The branch with the fact `(F - Lf)·(G - Lg) ≥ 0` for facts `f : Lf ≤ F`, `g : Lg ≤ G`. -/
def productFact (b : Branch) (f g : Fact) : Option Branch :=
  match prodOuter b (LExpr.ofInt 0) g.coeffs 0 f.coeffs with
  | some (acc, b1) =>
    let lf : LExpr := { coeffs := f.coeffs, const := 0 }
    let lg : LExpr := { coeffs := g.coeffs, const := 0 }
    let e := ((acc.add (LExpr.ofInt (f.bound * g.bound))).sub (lg.scale f.bound)).sub
      (lf.scale g.bound)
    some (b1.addHyps [LExpr.le (LExpr.ofInt 0) e])
  | none => none

theorem productFact_spec (A : Env) (b b' : Branch) (f g : Fact) (hwf : b.wf) (hsat : b.sat A)
    (hf : f ∈ b.hyps) (hg : g ∈ b.hyps) (h : productFact b f g = some b') :
    Branch.Ext A b b' := by
  unfold productFact at h
  split at h
  · rename_i acc b1 hpo
    simp only [Option.some.injEq] at h
    subst h
    have hfb : f.coeffs.length ≤ b.atoms.length := hwf f hf
    have hgb : g.coeffs.length ≤ b.atoms.length := hwf g hg
    obtain ⟨x1, hacc_b, hacc_v⟩ := prodOuter_spec A g.coeffs f.coeffs 0 b (LExpr.ofInt 0) acc b1
      hwf hsat (LExpr.bounded_ofInt _ _) hgb (by omega) hpo
    have bf : ({ coeffs := f.coeffs, const := 0 } : LExpr).bounded b1.atoms.length :=
      rowBounded_mono x1.len hfb
    have bg : ({ coeffs := g.coeffs, const := 0 } : LExpr).bounded b1.atoms.length :=
      rowBounded_mono x1.len hgb
    refine x1.trans (Branch.addHyps_ext A b1 _ x1.2.1 x1.2.2 ?_ ?_)
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      exact LExpr.bounded_le (LExpr.bounded_ofInt _ _)
        (LExpr.bounded_sub (LExpr.bounded_sub (LExpr.bounded_add hacc_b (LExpr.bounded_ofInt _ _))
          (LExpr.bounded_scale bg)) (LExpr.bounded_scale bf))
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      have hfh : evalRow (evalAtoms b.atoms A) 0 f.coeffs ≤ f.bound := hsat f hf
      have hgh : evalRow (evalAtoms b.atoms A) 0 g.coeffs ≤ g.bound := hsat g hg
      rw [LExpr.le_holds, LExpr.eval_ofInt, LExpr.eval_sub, LExpr.eval_sub, LExpr.eval_add,
        LExpr.eval_scale, LExpr.eval_scale, hacc_v, LExpr.eval_ofInt, LExpr.eval_ofInt]
      simp only [LExpr.eval, Int.add_zero]
      rw [evalRow_ext x1 0 f.coeffs (by omega), evalRow_ext x1 0 g.coeffs (by omega)]
      generalize evalRow (evalAtoms b.atoms A) 0 f.coeffs = x at hfh ⊢
      generalize evalRow (evalAtoms b.atoms A) 0 g.coeffs = y at hgh ⊢
      have hprod : 0 ≤ (f.bound - x) * (g.bound - y) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm x g.bound] at hprod
      omega
  · cases h

/-- Multiply the pairs of facts `(i, j)` (indices into the branch's facts, which grow as
products are added) into the branch. -/
def Branch.addProducts (b : Branch) : List (Nat × Nat) → Option Branch
  | [] => some b
  | (i, j) :: ps =>
    match b.hyps[i]?, b.hyps[j]? with
    | some f, some g =>
      match productFact b f g with
      | some b' => b'.addProducts ps
      | none => none
    | _, _ => none

theorem Branch.addProducts_spec (A : Env) :
    ∀ (ps : List (Nat × Nat)) (b b' : Branch), b.wf → b.sat A →
      b.addProducts ps = some b' → Branch.Ext A b b'
  | [], b, b', hwf, hsat, h => by
    simp only [Branch.addProducts, Option.some.injEq] at h
    subst h; exact Branch.Ext.refl A b hwf hsat
  | (i, j) :: ps, b, b', hwf, hsat, h => by
    simp only [Branch.addProducts] at h
    split at h
    · rename_i f g hf hg
      split at h
      · rename_i b1 h1
        have x1 := productFact_spec A b b1 f g hwf hsat (List.mem_of_getElem? hf)
          (List.mem_of_getElem? hg) h1
        exact x1.trans (Branch.addProducts_spec A ps b1 b' x1.2.1 x1.2.2 h)
      · cases h
    · cases h

/-! ## The verified checker -/

/-- One negated branch's certificate: the fact products to add, then a Farkas certificate. -/
structure NlBranch where
  prods : List (Nat × Nat) := []
  cert  : Cert := []
  deriving Repr, Inhabited

/-- A `nlinarith` certificate: one `NlBranch` per negated branch of the claim. -/
abbrev NlCert := List NlBranch

def checkNlBranch (b : Branch) (c : NlBranch) : Bool :=
  match b.addProducts c.prods with
  | some b' => Clever.Flow.Linear.check b'.hyps c.cert
  | none => false

def checkNlBranches : List Branch → NlCert → Bool
  | [], [] => true
  | b :: bs, c :: cs => checkNlBranch b c && checkNlBranches bs cs
  | _, _ => false

theorem checkNlBranches_sound :
    ∀ (bs : List Branch) (cs : NlCert),
      checkNlBranches bs cs = true → ∀ b ∈ bs, ∃ c, checkNlBranch b c = true
  | [], [], _, _, h => by cases h
  | b :: bs, c :: cs, hc, b', hb' => by
    simp only [checkNlBranches, Bool.and_eq_true] at hc
    simp only [List.mem_cons] at hb'
    rcases hb' with rfl | hb'
    · exact ⟨c, hc.1⟩
    · exact checkNlBranches_sound bs cs hc.2 b' hb'
  | [], _ :: _, hc, _, _ => by cases hc
  | _ :: _, [], hc, _, _ => by cases hc

theorem checkNlBranch_sound (A : Env) (b : Branch) (c : NlBranch) (hwf : b.wf) (hsat : b.sat A)
    (h : checkNlBranch b c = true) : False := by
  unfold checkNlBranch at h
  split at h
  · rename_i b' hp
    have x := Branch.addProducts_spec A c.prods b b' hwf hsat hp
    exact Clever.Flow.Linear.check_sound b'.hyps c.cert (evalAtoms b'.atoms A) h x.2.2
  · cases h

/-- Check a `nlinarith` certificate for `claim`. -/
def checkNonlinear (claim : Tm .bool) (cert : NlCert) : Bool :=
  let c := liftIteConj 2048 8 claim
  if negBranchCountUpTo cert.length c > cert.length then false
  else checkNlBranches (negBranchesCore c) cert

/-- Soundness of `checkNonlinear`: an accepted certificate proves `Valid claim`. -/
theorem checkNonlinear_sound (claim : Tm .bool) (cert : NlCert)
    (h : checkNonlinear claim cert = true) : Valid claim := by
  intro A
  exact Classical.byContradiction fun hne => by
    unfold checkNonlinear at h
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨b, hb, hwf, hsat⟩ := negBranches_complete claim A hne
      obtain ⟨c, hc⟩ := checkNlBranches_sound (negBranches claim) cert h b hb
      exact checkNlBranch_sound A b c hwf hsat hc

/-! ## The single rules, stated on their own (audited by `tests/kernel/audit.lean`) -/

/-- Euclid for a variable divisor, as the kernel uses it (`addDivVar`): `d > 0 ⇒
a = (a / d)·d + a % d ∧ a % d < d`, and for `d = 0` (`BitVec`) `a / 0 = 0`, `a % 0 = a`. -/
theorem euclid_bv {w : Nat} (a d : BitVec w) :
    (a / d).toNat * d.toNat + (a % d).toNat = a.toNat ∧
    (0 < d.toNat → (a % d).toNat < d.toNat) ∧ (a / d).toNat ≤ a.toNat ∧
    (a % d).toNat ≤ a.toNat := by
  rw [BitVec.toNat_udiv, BitVec.toNat_umod]
  exact ⟨Nat.div_add_mod' _ _, Nat.mod_lt _, Nat.div_le_self _ _, Nat.mod_le _ _⟩

/-- Nonnegative product (`nlinarith`'s basic product): `0 ≤ a ∧ 0 ≤ b ⇒ 0 ≤ a·b`. -/
theorem nonneg_product {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Int.mul_nonneg ha hb

/-- Product-of-gap bound for row-major indexing: `i < rows ∧ j < cols ⇒ i·cols + j < rows·cols`,
from `(rows - 1 - i)·cols ≥ 0`. -/
theorem index2d_lt {i j rows cols : Nat} (hi : i < rows) (hj : j < cols) :
    i * cols + j < rows * cols := by
  have h : (i + 1) * cols ≤ rows * cols := Nat.mul_le_mul_right cols hi
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

/-- `bv ↔ linear`: a mask bounds the value (`(x & m) ≤ m`, `(x & m) ≤ x`). -/
theorem and_le_mask {w : Nat} (x m : BitVec w) :
    (x &&& m).toNat ≤ m.toNat ∧ (x &&& m).toNat ≤ x.toNat := by
  rw [BitVec.toNat_and]; exact ⟨Nat.and_le_right, Nat.and_le_left⟩

/-- `bv ↔ linear`: a logical right shift is a division by a power of two. -/
theorem lshr_eq_div {w : Nat} (x : BitVec w) (k : Nat) :
    (x >>> k).toNat = x.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- `bv ↔ linear`: a wrapping addition that does not overflow is the exact sum. -/
theorem wrap_add_exact {w : Nat} (a b : BitVec w) (h : a.toNat + b.toNat < 2 ^ w) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

/-- `bv ↔ linear`: a wrapping product that does not overflow is the exact product. -/
theorem wrap_mul_exact {w : Nat} (a b : BitVec w) (h : a.toNat * b.toNat < 2 ^ w) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

end Clever.Kernel
