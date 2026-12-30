import Clever.Kernel.LinearBase

/-!
# Clever.Kernel.LinearRules — variable divisors, variable products and bit bounds

The rules `linear` gained for `div`/`mod` by a variable, products of two variables (the
atoms `nlinarith` multiplies facts into, `Clever/Kernel/Nonlinear.lean`) and the
`bv ↔ linear` bridge for `&` and `|`. Each extends a branch only by atoms and facts that
hold under every assignment of that branch (`Branch.Ext`), which is all `linWord_spec`
needs. Zero `sorry`; standard Lean axioms only.
-/

namespace Clever.Kernel

open Clever.Flow.Linear (Atom Fact evalRow addRow scaleRow Cert)

/-! ## Branch extension, interning, and canonical operand atoms

The rules below (variable-divisor Euclid, variable products, bit-operation bounds) are stated
once against `Branch.Ext`: the new branch only appends atoms and stays well-formed and
satisfied. Product atoms are interned so a product created by `nlinarith` (`Nonlinear.lean`)
is the same atom as the product a `*` in the claim created. -/

/-- `b'` extends `b`: atoms appended, still well-formed and satisfied under `A`. -/
def Branch.Ext (A : Env) (b b' : Branch) : Prop :=
  (∃ extra, b'.atoms = b.atoms ++ extra) ∧ b'.wf ∧ b'.sat A

theorem Branch.Ext.trans {A : Env} {b b1 b2 : Branch} (h1 : Branch.Ext A b b1)
    (h2 : Branch.Ext A b1 b2) : Branch.Ext A b b2 := by
  obtain ⟨⟨e1, he1⟩, _, _⟩ := h1
  obtain ⟨⟨e2, he2⟩, hw, hs⟩ := h2
  exact ⟨⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw, hs⟩

theorem Branch.Ext.len {A : Env} {b b' : Branch} (h : Branch.Ext A b b') :
    b.atoms.length ≤ b'.atoms.length := by
  obtain ⟨⟨e, he⟩, _, _⟩ := h
  rw [he, List.length_append]; omega

theorem Branch.Ext.evalAtoms {A : Env} {b b' : Branch} (h : Branch.Ext A b b') {k : Nat}
    (hk : k < b.atoms.length) : evalAtoms b'.atoms A k = evalAtoms b.atoms A k := by
  obtain ⟨⟨e, he⟩, _, _⟩ := h
  simp [he, Clever.Kernel.evalAtoms, List.getElem?_append_left hk]

theorem Branch.Ext.eval {A : Env} {b b' : Branch} (h : Branch.Ext A b b') {e : LExpr}
    (hb : e.bounded b.atoms.length) :
    e.eval (Clever.Kernel.evalAtoms b'.atoms A) = e.eval (Clever.Kernel.evalAtoms b.atoms A) := by
  obtain ⟨⟨x, hx⟩, _, _⟩ := h
  rw [hx]; exact LExpr.eval_prefix _ _ A e hb

theorem Branch.Ext.bounded {A : Env} {b b' : Branch} (h : Branch.Ext A b b') {e : LExpr}
    (hb : e.bounded b.atoms.length) : e.bounded b'.atoms.length :=
  rowBounded_mono h.len hb

theorem Branch.Ext.refl (A : Env) (b : Branch) (hwf : b.wf) (hsat : b.sat A) : Branch.Ext A b b :=
  ⟨⟨[], by simp⟩, hwf, hsat⟩

theorem Branch.addHyps_ext (A : Env) (b : Branch) (fs : List Fact) (hwf : b.wf) (hsat : b.sat A)
    (hb : ∀ f ∈ fs, factBounded b.atoms.length f)
    (hh : ∀ f ∈ fs, f.holds (evalAtoms b.atoms A)) : Branch.Ext A b (b.addHyps fs) :=
  let h := Branch.addHyps_spec b fs A hwf hsat hb hh
  ⟨⟨[], by simp [Branch.addHyps]⟩, h.1, h.2⟩

/-- The index of atom `d`, appending it when absent. -/
def Branch.intern (b : Branch) (d : AtomDef) : Nat × Branch :=
  match b.atoms.findIdx? (fun x => decide (x = d)) with
  | some k => (k, b)
  | none => b.addAtom d

theorem Branch.intern_spec (A : Env) (b : Branch) (d : AtomDef) (hwf : b.wf) (hsat : b.sat A) :
    Branch.Ext A b (b.intern d).2 ∧ (b.intern d).1 < (b.intern d).2.atoms.length ∧
    evalAtoms (b.intern d).2.atoms A (b.intern d).1 = d.eval A := by
  unfold Branch.intern
  cases hk : b.atoms.findIdx? (fun x => decide (x = d)) with
  | some k =>
    have hlt : k < b.atoms.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hk).1
    have hpred := (List.findIdx?_eq_some_iff_getElem.mp hk).2.1
    simp only [decide_eq_true_eq] at hpred
    refine ⟨Branch.Ext.refl A b hwf hsat, hlt, ?_⟩
    simp [evalAtoms, List.getElem?_eq_getElem hlt, hpred]
  | none =>
    have h := Branch.addAtom_spec b d A hwf hsat
    simp only [Branch.addAtom] at h ⊢
    obtain ⟨_, _, hw, hs, hv⟩ := h
    exact ⟨⟨⟨[d], rfl⟩, hw, hs⟩, by simp, hv⟩

/-- The atom standing for a word operand: traps and zero-extensions do not change the value,
so `assert`/`seq` and widening casts are looked through (`x`, `cast128(x)` and
`assert(c, x)` are the same atom). -/
def canonDef : {w : Nat} → Tm (.bv w) → AtomDef
  | _, .assert _ a => canonDef a
  | _, .seq _ a => canonDef a
  | _, .cast (w := u) v a => if u ≤ v then canonDef a else .tm v (.cast v a)
  | _, .var i v => .tm v (.var i v)
  | _, .lit v n => .tm v (.lit v n)
  | w, .bin op a c => .tm w (.bin op a c)
  | w, .not a => .tm w (.not a)
  | _, .extract lo len a => .tm len (.extract lo len a)
  | w, .ite c a d => .tm w (.ite c a d)
  | w, .letE i a d => .tm w (.letE i a d)

theorem canonDef_eval (A : Env) : ∀ {w : Nat} (t : Tm (.bv w)),
    (canonDef t).eval A = ((val A t).toNat : Int)
  | _, .assert _ a => by simp only [canonDef, val]; exact canonDef_eval A a
  | _, .seq _ a => by simp only [canonDef, val]; exact canonDef_eval A a
  | _, .cast (w := u) v a => by
    simp only [canonDef, val]
    split
    · rename_i huv
      rw [canonDef_eval A a, BitVec.toNat_setWidth]
      have hlt : (val A a).toNat < 2 ^ u := (val A a).isLt
      have hpow : 2 ^ u ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) huv
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow)]
    · simp [AtomDef.eval, val]
  | _, .var .. | _, .lit .. | _, .bin .. | _, .not .. | _, .extract .. | _, .ite ..
  | _, .letE .. => by
    simp [canonDef, AtomDef.eval]

/-- The product atom of atoms `ka`, `kb` (defined by `da`, `db`), ordered by index so that a
product met twice is one atom. -/
def prodDef (ka kb : Nat) (da db : AtomDef) : AtomDef :=
  if ka ≤ kb then .prod da db else .prod db da

theorem prodDef_eval (A : Env) (ka kb : Nat) (da db : AtomDef) :
    (prodDef ka kb da db).eval A = da.eval A * db.eval A := by
  unfold prodDef; split <;> simp [AtomDef.eval, Int.mul_comm]

/-- `bv ↔ linear` bridge for bitwise operations: `x & y ≤ x`, `x & y ≤ y` (so a mask bounds
an index: `(x & 15) ≤ 15`), and `x ≤ x | y`, `y ≤ x | y`. -/
def addBitRel (b : Branch) (ea ec : LExpr) (w : Nat) (op : BOp) (a c : Tm (.bv w)) :
    LExpr × Branch :=
  let (er, b1) := b.addTmAtom w (.bin op a c)
  match op with
  | .and => (er, b1.addHyps [LExpr.le er ea, LExpr.le er ec])
  | .or => (er, b1.addHyps [LExpr.le ea er, LExpr.le ec er])
  | _ => (er, b1)

theorem addBitRel_spec (A : Env) (b : Branch) (ea ec : LExpr) (w : Nat) (op : BOp)
    (a c : Tm (.bv w)) (hwf : b.wf) (hsat : b.sat A)
    (hea_b : ea.bounded b.atoms.length) (hec_b : ec.bounded b.atoms.length)
    (hea_v : ea.eval (evalAtoms b.atoms A) = ((val A a).toNat : Int))
    (hec_v : ec.eval (evalAtoms b.atoms A) = ((val A c).toNat : Int)) :
    Branch.Ext A b (addBitRel b ea ec w op a c).2 ∧
    (addBitRel b ea ec w op a c).1.bounded (addBitRel b ea ec w op a c).2.atoms.length ∧
    (addBitRel b ea ec w op a c).1.eval (evalAtoms (addBitRel b ea ec w op a c).2.atoms A) =
      ((val A (.bin op a c)).toNat : Int) := by
  have ht := Branch.addTmAtom_spec b w (.bin op a c) A hwf hsat
  rcases hT : b.addTmAtom w (.bin op a c) with ⟨er, b1⟩
  rw [hT] at ht
  obtain ⟨hp, hw1, hs1, hrb, hrv⟩ := ht
  have hx : Branch.Ext A b b1 := ⟨hp, hw1, hs1⟩
  have hea' := hx.eval hea_b
  have hec' := hx.eval hec_b
  have hea_b' := hx.bounded hea_b
  have hec_b' := hx.bounded hec_b
  cases op with
  | and =>
    simp only [addBitRel, hT]
    refine ⟨hx.trans (Branch.addHyps_ext A b1 _ hw1 hs1 ?_ ?_), hrb, hrv⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro f (rfl | rfl)
      · exact LExpr.bounded_le hrb hea_b'
      · exact LExpr.bounded_le hrb hec_b'
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      have h1 := @Nat.and_le_left (val A a).toNat (val A c).toNat
      have h2 := @Nat.and_le_right (val A a).toNat (val A c).toNat
      rintro f (rfl | rfl)
      · rw [LExpr.le_holds, hrv, hea', hea_v]
        simp only [val, BOp.eval, BitVec.toNat_and]; omega
      · rw [LExpr.le_holds, hrv, hec', hec_v]
        simp only [val, BOp.eval, BitVec.toNat_and]; omega
  | or =>
    simp only [addBitRel, hT]
    refine ⟨hx.trans (Branch.addHyps_ext A b1 _ hw1 hs1 ?_ ?_), hrb, hrv⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro f (rfl | rfl)
      · exact LExpr.bounded_le hea_b' hrb
      · exact LExpr.bounded_le hec_b' hrb
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      have h1 := @Nat.left_le_or (val A a).toNat (val A c).toNat
      have h2 := @Nat.right_le_or (val A a).toNat (val A c).toNat
      rintro f (rfl | rfl)
      · rw [LExpr.le_holds, hrv, hea', hea_v]
        simp only [val, BOp.eval, BitVec.toNat_or]; omega
      · rw [LExpr.le_holds, hrv, hec', hec_v]
        simp only [val, BOp.eval, BitVec.toNat_or]; omega
  | xor | add | sub | mul | udiv | urem | shl | lshr =>
    simp only [addBitRel, hT]; exact ⟨hx, hrb, hrv⟩

/-- `r = a *% c` for non-constant operands (`nlinarith`'s entry point): the exact product
`P = a · c` is a product atom shared with every other occurrence of `a · c`, and
`r = P - 2^w·Q`, `0 ≤ r < 2^w`, plus the McCormick bounds `0 ≤ P ≤ (2^w - 1)·c`,
`P ≤ (2^w - 1)·a`. -/
def addMulVar (b : Branch) (ea ec : LExpr) (w : Nat) (a c : Tm (.bv w)) : LExpr × Branch :=
  let (ka, b1) := b.intern (canonDef a)
  let (kc, b2) := b1.intern (canonDef c)
  let (kp, b3) := b2.intern (prodDef ka kc (canonDef a) (canonDef c))
  let (kq, b4) := b3.intern (.prodQuot w (canonDef a) (canonDef c))
  let xa := LExpr.atom ka
  let xc := LExpr.atom kc
  let P := LExpr.atom kp
  let Q := LExpr.atom kq
  let M : Int := (2 ^ w : Nat)
  let r := P.sub (Q.scale M)
  (r, b4.addHyps [
    LExpr.le ea xa, LExpr.le xa ea, LExpr.le ec xc, LExpr.le xc ec,
    LExpr.le (LExpr.ofInt 0) Q, LExpr.le (LExpr.ofInt 0) r, LExpr.le r (LExpr.ofInt (M - 1)),
    LExpr.le (LExpr.ofInt 0) P, LExpr.le P (xc.scale (M - 1)), LExpr.le P (xa.scale (M - 1))])

theorem addMulVar_spec (A : Env) (b : Branch) (ea ec : LExpr) (w : Nat) (a c : Tm (.bv w))
    (hwf : b.wf) (hsat : b.sat A)
    (hea_b : ea.bounded b.atoms.length) (hec_b : ec.bounded b.atoms.length)
    (hea_v : ea.eval (evalAtoms b.atoms A) = ((val A a).toNat : Int))
    (hec_v : ec.eval (evalAtoms b.atoms A) = ((val A c).toNat : Int)) :
    Branch.Ext A b (addMulVar b ea ec w a c).2 ∧
    (addMulVar b ea ec w a c).1.bounded (addMulVar b ea ec w a c).2.atoms.length ∧
    (addMulVar b ea ec w a c).1.eval (evalAtoms (addMulVar b ea ec w a c).2.atoms A) =
      (((val A a).toNat * (val A c).toNat % 2 ^ w : Nat) : Int) := by
  have i1 := Branch.intern_spec A b (canonDef a) hwf hsat
  rcases h1 : b.intern (canonDef a) with ⟨ka, b1⟩
  rw [h1] at i1; obtain ⟨x1, ka_lt, ka_v⟩ := i1
  have i2 := Branch.intern_spec A b1 (canonDef c) x1.2.1 x1.2.2
  rcases h2 : b1.intern (canonDef c) with ⟨kc, b2⟩
  rw [h2] at i2; obtain ⟨x2, kc_lt, kc_v⟩ := i2
  have i3 := Branch.intern_spec A b2 (prodDef ka kc (canonDef a) (canonDef c)) x2.2.1 x2.2.2
  rcases h3 : b2.intern (prodDef ka kc (canonDef a) (canonDef c)) with ⟨kp, b3⟩
  rw [h3] at i3; obtain ⟨x3, kp_lt, kp_v⟩ := i3
  have i4 := Branch.intern_spec A b3 (.prodQuot w (canonDef a) (canonDef c)) x3.2.1 x3.2.2
  rcases h4 : b3.intern (.prodQuot w (canonDef a) (canonDef c)) with ⟨kq, b4⟩
  rw [h4] at i4; obtain ⟨x4, kq_lt, kq_v⟩ := i4
  simp only [addMulVar, h1, h2, h3, h4]
  dsimp only at ka_lt ka_v kc_lt kc_v kp_lt kp_v kq_lt kq_v x1 x2 x3 x4
  have x14 := x1.trans (x2.trans (x3.trans x4))
  have x24 := x2.trans (x3.trans x4)
  have x34 := x3.trans x4
  have l2 := x2.len; have l3 := x3.len; have l4 := x4.len
  -- values under the final atoms
  have va : (LExpr.atom ka).eval (evalAtoms b4.atoms A) = ((val A a).toNat : Int) := by
    rw [LExpr.eval_atom, x24.evalAtoms ka_lt, ka_v, canonDef_eval]
  have vc : (LExpr.atom kc).eval (evalAtoms b4.atoms A) = ((val A c).toNat : Int) := by
    rw [LExpr.eval_atom, x34.evalAtoms kc_lt, kc_v, canonDef_eval]
  have vp : (LExpr.atom kp).eval (evalAtoms b4.atoms A) =
      ((val A a).toNat : Int) * ((val A c).toNat : Int) := by
    rw [LExpr.eval_atom, x4.evalAtoms kp_lt, kp_v, prodDef_eval, canonDef_eval, canonDef_eval]
  have vq : (LExpr.atom kq).eval (evalAtoms b4.atoms A) =
      ((val A a).toNat : Int) * ((val A c).toNat : Int) / ((2 ^ w : Nat) : Int) := by
    rw [LExpr.eval_atom, kq_v]; simp only [AtomDef.eval, canonDef_eval]
  have vea : ea.eval (evalAtoms b4.atoms A) = ((val A a).toNat : Int) := by
    rw [x14.eval hea_b, hea_v]
  have vec : ec.eval (evalAtoms b4.atoms A) = ((val A c).toNat : Int) := by
    rw [x14.eval hec_b, hec_v]
  have bea := x14.bounded hea_b
  have bec := x14.bounded hec_b
  have bxa : (LExpr.atom ka).bounded b4.atoms.length := LExpr.bounded_atom (by omega)
  have bxc : (LExpr.atom kc).bounded b4.atoms.length := LExpr.bounded_atom (by omega)
  have bP : (LExpr.atom kp).bounded b4.atoms.length := LExpr.bounded_atom (by omega)
  have bQ : (LExpr.atom kq).bounded b4.atoms.length := LExpr.bounded_atom kq_lt
  have b0 : ∀ k : Int, (LExpr.ofInt k).bounded b4.atoms.length := fun k => LExpr.bounded_ofInt _ _
  have br : ((LExpr.atom kp).sub ((LExpr.atom kq).scale ((2 ^ w : Nat) : Int))).bounded
      b4.atoms.length := LExpr.bounded_sub bP (LExpr.bounded_scale bQ)
  -- the arithmetic
  generalize hn : (val A a).toNat = n at *
  generalize hm : (val A c).toNat = m at *
  have hnlt : n < 2 ^ w := hn ▸ (val A a).isLt
  have hmlt : m < 2 ^ w := hm ▸ (val A c).isLt
  have hMpos : (0 : Int) < ((2 ^ w : Nat) : Int) := by have := Nat.two_pow_pos w; omega
  have hres : ((LExpr.atom kp).sub ((LExpr.atom kq).scale ((2 ^ w : Nat) : Int))).eval
      (evalAtoms b4.atoms A) = ((n * m % 2 ^ w : Nat) : Int) := by
    rw [LExpr.eval_sub, LExpr.eval_scale, vp, vq, Int.natCast_emod, Int.natCast_mul, ← Int.emod_def]
  have hrlt : n * m % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
  have hprod1 : (n : Int) * (m : Int) ≤ (((2 ^ w : Nat) : Int) - 1) * (m : Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hprod2 : (n : Int) * (m : Int) ≤ (((2 ^ w : Nat) : Int) - 1) * (n : Int) := by
    rw [Int.mul_comm (n : Int)]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hnn : (0 : Int) ≤ (n : Int) * (m : Int) := Int.mul_nonneg (by omega) (by omega)
  refine ⟨x14.trans (Branch.addHyps_ext A b4 _ x4.2.1 x4.2.2 ?_ ?_), br, hres⟩
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact LExpr.bounded_le bea bxa
    · exact LExpr.bounded_le bxa bea
    · exact LExpr.bounded_le bec bxc
    · exact LExpr.bounded_le bxc bec
    · exact LExpr.bounded_le (b0 _) bQ
    · exact LExpr.bounded_le (b0 _) br
    · exact LExpr.bounded_le br (b0 _)
    · exact LExpr.bounded_le (b0 _) bP
    · exact LExpr.bounded_le bP (LExpr.bounded_scale bxc)
    · exact LExpr.bounded_le bP (LExpr.bounded_scale bxa)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [LExpr.le_holds, LExpr.eval_ofInt, LExpr.eval_scale, va, vc, vp, vea, vec, hres]
    · omega
    · omega
    · omega
    · omega
    · rw [vq]; exact Int.ediv_nonneg hnn (by omega)
    · omega
    · omega
    · exact hnn
    · exact hprod1
    · exact hprod2

/-- Euclid for a variable divisor `c` (`a / c`, `a % c`; `BitVec` gives `a / 0 = 0`,
`a % 0 = a`): `a = q·c + r` with the product atom `P = q·c`, `q ≤ a`, `r ≤ a`, and a zero
flag `z` (`z = 1` iff `c = 0`) splitting `r < c` by big-M: `r + 1 ≤ c + 2^w·z`,
`1 ≤ c + z`, `c ≤ (2^w - 1)(1 - z)`. Returns `(q, r, b')`. -/
def addDivVar (b : Branch) (ea ec : LExpr) (w : Nat) (a c : Tm (.bv w)) :
    LExpr × LExpr × Branch :=
  let dq : AtomDef := .tm w (.bin .udiv a c)
  let (kq, b1) := b.intern dq
  let (kr, b2) := b1.intern (.tm w (.bin .urem a c))
  let (kc, b3) := b2.intern (canonDef c)
  let (kp, b4) := b3.intern (prodDef kq kc dq (canonDef c))
  let (kz, b5) := b4.intern (.zeroFlag w c)
  let q := LExpr.atom kq
  let r := LExpr.atom kr
  let xc := LExpr.atom kc
  let P := LExpr.atom kp
  let z := LExpr.atom kz
  let M : Int := (2 ^ w : Nat)
  (q, r, b5.addHyps [
    LExpr.le ec xc, LExpr.le xc ec,
    LExpr.le ea (P.add r), LExpr.le (P.add r) ea,
    LExpr.le (LExpr.ofInt 0) q, LExpr.le q ea,
    LExpr.le (LExpr.ofInt 0) r, LExpr.le r ea,
    LExpr.le (LExpr.ofInt 0) P,
    LExpr.le (LExpr.ofInt 0) z, LExpr.le z (LExpr.ofInt 1),
    LExpr.le (LExpr.ofInt 1) (ec.add z),
    LExpr.le ec ((LExpr.ofInt (M - 1)).sub (z.scale (M - 1))),
    LExpr.lt r (ec.add (z.scale M))])

theorem addDivVar_spec (A : Env) (b : Branch) (ea ec : LExpr) (w : Nat) (a c : Tm (.bv w))
    (hwf : b.wf) (hsat : b.sat A)
    (hea_b : ea.bounded b.atoms.length) (hec_b : ec.bounded b.atoms.length)
    (hea_v : ea.eval (evalAtoms b.atoms A) = ((val A a).toNat : Int))
    (hec_v : ec.eval (evalAtoms b.atoms A) = ((val A c).toNat : Int)) :
    Branch.Ext A b (addDivVar b ea ec w a c).2.2 ∧
    (addDivVar b ea ec w a c).1.bounded (addDivVar b ea ec w a c).2.2.atoms.length ∧
    (addDivVar b ea ec w a c).2.1.bounded (addDivVar b ea ec w a c).2.2.atoms.length ∧
    (addDivVar b ea ec w a c).1.eval (evalAtoms (addDivVar b ea ec w a c).2.2.atoms A) =
      (((val A a).toNat / (val A c).toNat : Nat) : Int) ∧
    (addDivVar b ea ec w a c).2.1.eval (evalAtoms (addDivVar b ea ec w a c).2.2.atoms A) =
      (((val A a).toNat % (val A c).toNat : Nat) : Int) := by
  have i1 := Branch.intern_spec A b (.tm w (.bin .udiv a c)) hwf hsat
  rcases h1 : b.intern (.tm w (.bin .udiv a c)) with ⟨kq, b1⟩
  rw [h1] at i1; obtain ⟨x1, kq_lt, kq_v⟩ := i1
  have i2 := Branch.intern_spec A b1 (.tm w (.bin .urem a c)) x1.2.1 x1.2.2
  rcases h2 : b1.intern (.tm w (.bin .urem a c)) with ⟨kr, b2⟩
  rw [h2] at i2; obtain ⟨x2, kr_lt, kr_v⟩ := i2
  have i3 := Branch.intern_spec A b2 (canonDef c) x2.2.1 x2.2.2
  rcases h3 : b2.intern (canonDef c) with ⟨kc, b3⟩
  rw [h3] at i3; obtain ⟨x3, kc_lt, kc_v⟩ := i3
  have i4 := Branch.intern_spec A b3 (prodDef kq kc (.tm w (.bin .udiv a c)) (canonDef c))
    x3.2.1 x3.2.2
  rcases h4 : b3.intern (prodDef kq kc (.tm w (.bin .udiv a c)) (canonDef c)) with ⟨kp, b4⟩
  rw [h4] at i4; obtain ⟨x4, kp_lt, kp_v⟩ := i4
  have i5 := Branch.intern_spec A b4 (.zeroFlag w c) x4.2.1 x4.2.2
  rcases h5 : b4.intern (.zeroFlag w c) with ⟨kz, b5⟩
  rw [h5] at i5; obtain ⟨x5, kz_lt, kz_v⟩ := i5
  simp only [addDivVar, h1, h2, h3, h4, h5]
  dsimp only at kq_lt kq_v kr_lt kr_v kc_lt kc_v kp_lt kp_v kz_lt kz_v x1 x2 x3 x4 x5
  have x15 := x1.trans (x2.trans (x3.trans (x4.trans x5)))
  have x25 := x2.trans (x3.trans (x4.trans x5))
  have x35 := x3.trans (x4.trans x5)
  have x45 := x4.trans x5
  have l2 := x2.len; have l3 := x3.len; have l4 := x4.len; have l5 := x5.len
  generalize hn : (val A a).toNat = n at *
  generalize hm : (val A c).toNat = m at *
  have vq0 : (LExpr.atom kq).eval (evalAtoms b5.atoms A) = ((n / m : Nat) : Int) := by
    rw [LExpr.eval_atom, x25.evalAtoms kq_lt, kq_v]
    simp [AtomDef.eval, val, BOp.eval, BitVec.toNat_udiv, hn, hm]
  have vr0 : (LExpr.atom kr).eval (evalAtoms b5.atoms A) = ((n % m : Nat) : Int) := by
    rw [LExpr.eval_atom, x35.evalAtoms kr_lt, kr_v]
    simp [AtomDef.eval, val, BOp.eval, BitVec.toNat_umod, hn, hm]
  have vc : (LExpr.atom kc).eval (evalAtoms b5.atoms A) = (m : Int) := by
    rw [LExpr.eval_atom, x45.evalAtoms kc_lt, kc_v, canonDef_eval, hm]
  have vp0 : (LExpr.atom kp).eval (evalAtoms b5.atoms A) = ((n / m * m : Nat) : Int) := by
    rw [LExpr.eval_atom, x5.evalAtoms kp_lt, kp_v, prodDef_eval, canonDef_eval, hm]
    simp [AtomDef.eval, val, BOp.eval, BitVec.toNat_udiv, hn, hm, Int.natCast_mul]
  have vz0 : (LExpr.atom kz).eval (evalAtoms b5.atoms A) = if m = 0 then 1 else 0 := by
    rw [LExpr.eval_atom, kz_v]; simp [AtomDef.eval, hm]
  have vea : ea.eval (evalAtoms b5.atoms A) = (n : Int) := by rw [x15.eval hea_b, hea_v]
  have vec : ec.eval (evalAtoms b5.atoms A) = (m : Int) := by rw [x15.eval hec_b, hec_v]
  have bea := x15.bounded hea_b
  have bec := x15.bounded hec_b
  have bq : (LExpr.atom kq).bounded b5.atoms.length := LExpr.bounded_atom (by omega)
  have br : (LExpr.atom kr).bounded b5.atoms.length := LExpr.bounded_atom (by omega)
  have bxc : (LExpr.atom kc).bounded b5.atoms.length := LExpr.bounded_atom (by omega)
  have bP : (LExpr.atom kp).bounded b5.atoms.length := LExpr.bounded_atom (by omega)
  have bz : (LExpr.atom kz).bounded b5.atoms.length := LExpr.bounded_atom kz_lt
  have b0 : ∀ k : Int, (LExpr.ofInt k).bounded b5.atoms.length := fun k => LExpr.bounded_ofInt _ _
  have hnlt : n < 2 ^ w := hn ▸ (val A a).isLt
  have hmlt : m < 2 ^ w := hm ▸ (val A c).isLt
  have hdm := Nat.div_add_mod' n m
  have hdle := Nat.div_le_self n m
  have hmle := Nat.mod_le n m
  have hcase : (m = 0 ∧ n % m = n) ∨ (m ≠ 0 ∧ n % m < m) := by
    by_cases h0 : m = 0
    · exact Or.inl ⟨h0, by simp [h0]⟩
    · exact Or.inr ⟨h0, Nat.mod_lt _ (by omega)⟩
  refine ⟨x15.trans (Branch.addHyps_ext A b5 _ x5.2.1 x5.2.2 ?_ ?_), bq, br, vq0, vr0⟩
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact LExpr.bounded_le bec bxc
    · exact LExpr.bounded_le bxc bec
    · exact LExpr.bounded_le bea (LExpr.bounded_add bP br)
    · exact LExpr.bounded_le (LExpr.bounded_add bP br) bea
    · exact LExpr.bounded_le (b0 _) bq
    · exact LExpr.bounded_le bq bea
    · exact LExpr.bounded_le (b0 _) br
    · exact LExpr.bounded_le br bea
    · exact LExpr.bounded_le (b0 _) bP
    · exact LExpr.bounded_le (b0 _) bz
    · exact LExpr.bounded_le bz (b0 _)
    · exact LExpr.bounded_le (b0 _) (LExpr.bounded_add bec bz)
    · exact LExpr.bounded_le bec (LExpr.bounded_sub (b0 _) (LExpr.bounded_scale bz))
    · exact LExpr.bounded_lt br (LExpr.bounded_add bec (LExpr.bounded_scale bz))
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [LExpr.le_holds, LExpr.lt_holds, LExpr.eval_ofInt, LExpr.eval_scale,
        LExpr.eval_add, LExpr.eval_sub, vq0, vr0, vp0, vz0, vc, vea, vec] <;>
      rcases hcase with ⟨h0, hr⟩ | ⟨h0, hr⟩ <;> (try rw [if_pos h0]) <;> (try rw [if_neg h0]) <;>
      (try simp only [Int.mul_one, Int.mul_zero, Int.sub_zero, Int.add_zero]) <;>
      generalize n / _ * _ = pn at * <;>
      generalize n / _ = qn at * <;>
      generalize n % _ = rn at * <;>
      omega

end Clever.Kernel
