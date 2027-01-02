import Clever.Kernel.LinearRules

/-!
# Clever.Kernel.Linear — verified linear integer arithmetic over `BitVec` / `Tm`

Reuses Clever's proven linear certificate checker (`Clever.Flow.Linear.Cert` and
`Clever.Flow.Linear.CertProofs.check_sound`) to discharge word-level linear arithmetic laws
(checked/wrapping addition, subtraction, multiplication by constants, division/modulo/shifts
by constants, zero-extension, truncation, bit extraction, comparisons, `assert` traps,
`ite`, `&&`, `||`, `!`) inside `Clever.Kernel` without SAT bit-blasting. Division and
remainder by a variable (Euclid with a zero flag), products of two variables (exact product
atoms, which `nlinarith` multiplies facts into: `Clever/Kernel/Nonlinear.lean`) and the
bounds of `&`/`|` come from `Clever/Kernel/LinearRules.lean`; atoms, branches and the
constant-operand helpers from `Clever/Kernel/LinearBase.lean`.

## Soundness architecture

`negBranches claim` turns `den A claim ≠ some true` (i.e. either `ok A claim = false` or
`val A claim = false`) into a finite list of conjunctive linear branches. Each branch carries:
* `atoms : List AtomDef` — how each integer atom evaluates under any `A : Env`, and
* `hyps : List Clever.Flow.Linear.Fact` — dense linear inequalities `Σ cₖ · xₖ ≤ d` that are
  provably satisfied by `evalAtoms atoms A` whenever `A` falls in that branch.

A `LinearCert` supplies one `Clever.Flow.Linear.Cert` per branch; `checkLinear` runs the
verified `Clever.Flow.Linear.check` on every branch. `checkLinear_sound` composes
`negBranches_complete` with `Clever.Flow.Linear.check_sound` to prove `Valid claim`.

`proveLinear?` is the untrusted certificate producer using `Clever.Flow.Linear.Search`.
Zero `sorry`; standard Lean axioms only (`checkLinear_sound`).
-/

namespace Clever.Kernel

open Clever.Flow.Linear (Atom Fact evalRow addRow scaleRow Cert)

/-- If `n = 2^k - 1` with `k ≥ 1`, return `some k`. Used to translate exact low-bit masks
`x & (2^k - 1)` as `x % 2^k` in `linWord`. -/
private def lowMaskBits? (n : Nat) : Option Nat :=
  if n == 0 then none
  else
    let k := (n + 1).log2
    if 2 ^ k == n + 1 && k > 0 then some k else none

private theorem lowMaskBits?_spec {n k : Nat} (h : lowMaskBits? n = some k) :
    n = 2 ^ k - 1 ∧ k > 0 := by
  unfold lowMaskBits? at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      omega
    · cases h

/-- Extract a linear expression (with exact integer value equal to `(val A t).toNat`) and
any auxiliary atoms/range constraints added to `b`. -/
def linWord (b : Branch) : Tm (.bv w) → LExpr × Branch
  | .lit w n => (LExpr.ofInt ((n % 2 ^ w : Nat) : Int), b)
  | .cast (w := u) v a =>
    if u ≤ v then
      linWord b a
    else
      let (ea, b1) := linWord b a
      let (_, er, b2) := addDivRem b1 ea (2 ^ v) (.truncQuot u v a) (.truncRem u v a)
      (er, b2)
  | .bin op a b' =>
    match op with
    | .add =>
      let (ea, b1) := linWord b a
      let (eb, b2) := linWord b1 b'
      addWrapAdd b2 ea eb w a b'
    | .sub =>
      let (ea, b1) := linWord b a
      let (eb, b2) := linWord b1 b'
      addWrapSub b2 ea eb w a b'
    | .mul =>
      match a, b' with
      | .lit _ k, x =>
        let (ea, b1) := linWord b x
        addMulConst b1 ea w (k % 2 ^ w) x
      | x, .lit _ k =>
        let (ea, b1) := linWord b x
        addMulConst b1 ea w (k % 2 ^ w) x
      | x, y =>
        let (ea, b1) := linWord b x
        let (ec, b2) := linWord b1 y
        addMulVar b2 ea ec w x y
    | .udiv =>
      match b' with
      | .lit _ k =>
        let km := k % 2 ^ w
        if km == 0 then
          (LExpr.ofInt 0, b)
        else
          let (ea, b1) := linWord b a
          let (eq, _, b2) := addDivRem b1 ea km (.divQuot w a km) (.remAtom w a km)
          (eq, b2)
      | y =>
        let (ea, b1) := linWord b a
        let (ec, b2) := linWord b1 y
        let (q, _, b3) := addDivVar b2 ea ec w a y
        (q, b3)
    | .urem =>
      match b' with
      | .lit _ k =>
        let km := k % 2 ^ w
        if km == 0 then
          linWord b a
        else
          let (ea, b1) := linWord b a
          let (_, er, b2) := addDivRem b1 ea km (.divQuot w a km) (.remAtom w a km)
          (er, b2)
      | y =>
        let (ea, b1) := linWord b a
        let (ec, b2) := linWord b1 y
        let (_, r, b3) := addDivVar b2 ea ec w a y
        (r, b3)
    | .lshr =>
      match b' with
      | .lit _ s =>
        let sm := s % 2 ^ w
        if sm < w then
          let (ea, b1) := linWord b a
          let d := 2 ^ sm
          let (eq, _, b2) := addDivRem b1 ea d (.divQuot w a d) (.remAtom w a d)
          (eq, b2)
        else
          (LExpr.ofInt 0, b)
      | y => b.addTmAtom w (.bin .lshr a y)
    | .shl =>
      match b' with
      | .lit _ s =>
        let sm := s % 2 ^ w
        if sm < w then
          let (ea, b1) := linWord b a
          addMulConst b1 ea w (2 ^ sm) a
        else
          (LExpr.ofInt 0, b)
      | y => b.addTmAtom w (.bin .shl a y)
    | .and =>
      match a, b' with
      | .lit _ mask, x =>
        match lowMaskBits? (mask % 2 ^ w) with
        | some k =>
          let (ea, b1) := linWord b x
          let (_, er, b2) := addDivRem b1 ea (2 ^ k) (.divQuot w x (2 ^ k)) (.remAtom w x (2 ^ k))
          (er, b2)
        | none =>
          let (ea, b1) := linWord b (.lit w mask)
          let (ec, b2) := linWord b1 x
          addBitRel b2 ea ec w .and (.lit w mask) x
      | x, .lit _ mask =>
        match lowMaskBits? (mask % 2 ^ w) with
        | some k =>
          let (ea, b1) := linWord b x
          let (_, er, b2) := addDivRem b1 ea (2 ^ k) (.divQuot w x (2 ^ k)) (.remAtom w x (2 ^ k))
          (er, b2)
        | none =>
          let (ea, b1) := linWord b x
          let (ec, b2) := linWord b1 (.lit w mask)
          addBitRel b2 ea ec w .and x (.lit w mask)
      | x, y =>
        let (ea, b1) := linWord b x
        let (ec, b2) := linWord b1 y
        addBitRel b2 ea ec w .and x y
    | .or =>
      let (ea, b1) := linWord b a
      let (ec, b2) := linWord b1 b'
      addBitRel b2 ea ec w .or a b'
    | .xor => b.addTmAtom w (.bin .xor a b')
  | .assert _ a => linWord b a
  | .seq _ a => linWord b a
  | .var i v => b.addTmAtom v (.var i v)
  | .not a => b.addTmAtom w (.not a)
  | .extract (w := u) lo len a =>
    let (ea, b1) := linWord b a
    let (e1, _, b2) := addDivRem b1 ea (2 ^ lo) (.divQuot u a (2 ^ lo)) (.remAtom u a (2 ^ lo))
    let (_, er, b3) := addDivRem b2 e1 (2 ^ len) (.extQuot u lo len a) (.tm len (.extract lo len a))
    (er, b3)
  | .ite c a d => b.addTmAtom w (.ite c a d)
  | .letE i a d => b.addTmAtom w (.letE i a d)

theorem linWord_spec {w : Nat} (A : Env) :
    ∀ (t : Tm (.bv w)) (b : Branch), b.wf → b.sat A →
      let (e, b') := linWord b t
      (∃ extra, b'.atoms = b.atoms ++ extra) ∧
      b'.wf ∧
      b'.sat A ∧
      e.bounded b'.atoms.length ∧
      e.eval (evalAtoms b'.atoms A) = ((val A t).toNat : Int)
  | .lit w n, b, hwf, hsat => by
    simp only [linWord]
    refine ⟨⟨[], by simp⟩, hwf, hsat, LExpr.bounded_ofInt _ _, ?_⟩
    simp [LExpr.eval_ofInt, val, BitVec.toNat_ofNat]
  | .assert _ a, b, hwf, hsat => by
    simpa [linWord, val] using linWord_spec A a b hwf hsat
  | .seq _ a, b, hwf, hsat => by
    simpa [linWord, val] using linWord_spec A a b hwf hsat
  | .cast (w := u) v a, b, hwf, hsat => by
    simp only [linWord]
    split
    · rename_i huv
      have ha := linWord_spec A a b hwf hsat
      rcases ha with ⟨hp, hw1, hs1, hb1, hv1⟩
      refine ⟨hp, hw1, hs1, hb1, ?_⟩
      rw [hv1]; simp only [val, BitVec.toNat_setWidth]
      have hlt : (val A a).toNat < 2 ^ u := (val A a).isLt
      have hpow : 2 ^ u ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) huv
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow)]
    · have ha := linWord_spec A a b hwf hsat
      rcases ha with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
      have hd := addDivRem_spec A (linWord b a).2 (linWord b a).1 (val A a).toNat (2 ^ v)
        (Nat.two_pow_pos v) (.truncQuot u v a) (.truncRem u v a) hw1 hs1 hb1 hv1 rfl rfl
      rcases hd with ⟨⟨e2, he2⟩, hw2, hs2, _, hrb, _, hrv⟩
      refine ⟨⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hrb, ?_⟩
      simpa [val, BitVec.toNat_setWidth] using hrv
  | .bin op a b', b, hwf, hsat => by
    cases op with
    | add =>
      simp only [linWord]
      have ha := linWord_spec A a b hwf hsat
      rcases ha with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
      have hb_res := linWord_spec A b' (linWord b a).2 hw1 hs1
      rcases hb_res with ⟨⟨e2, he2⟩, hw2, hs2, hb2, hv2⟩
      have hlen : (linWord b a).2.atoms.length ≤ (linWord (linWord b a).2 b').2.atoms.length := by
        rw [he2, List.length_append]; omega
      have hea_b : (linWord b a).1.bounded (linWord (linWord b a).2 b').2.atoms.length :=
        rowBounded_mono hlen hb1
      have hea_v : (linWord b a).1.eval (evalAtoms (linWord (linWord b a).2 b').2.atoms A) =
          ((val A a).toNat : Int) := by
        rw [he2, LExpr.eval_prefix (linWord b a).2.atoms e2 A (linWord b a).1 hb1, hv1]
      have hw := addWrapAdd_spec A (linWord (linWord b a).2 b').2 (linWord b a).1
        (linWord (linWord b a).2 b').1 w a b' hw2 hs2 hea_b hb2 hea_v hv2
      rcases hw with ⟨⟨e3, he3⟩, hw3, hs3, hrb, hrv⟩
      exact ⟨⟨e1 ++ e2 ++ e3,
        by rw [he3, he2, he1]; simp [List.append_assoc]⟩, hw3, hs3, hrb, hrv⟩
    | sub =>
      simp only [linWord]
      have ha := linWord_spec A a b hwf hsat
      rcases ha with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
      have hb_res := linWord_spec A b' (linWord b a).2 hw1 hs1
      rcases hb_res with ⟨⟨e2, he2⟩, hw2, hs2, hb2, hv2⟩
      have hlen : (linWord b a).2.atoms.length ≤ (linWord (linWord b a).2 b').2.atoms.length := by
        rw [he2, List.length_append]; omega
      have hea_b : (linWord b a).1.bounded (linWord (linWord b a).2 b').2.atoms.length :=
        rowBounded_mono hlen hb1
      have hea_v : (linWord b a).1.eval (evalAtoms (linWord (linWord b a).2 b').2.atoms A) =
          ((val A a).toNat : Int) := by
        rw [he2, LExpr.eval_prefix (linWord b a).2.atoms e2 A (linWord b a).1 hb1, hv1]
      have hw := addWrapSub_spec A (linWord (linWord b a).2 b').2 (linWord b a).1
        (linWord (linWord b a).2 b').1 w a b' hw2 hs2 hea_b hb2 hea_v hv2
      rcases hw with ⟨⟨e3, he3⟩, hw3, hs3, hrb, hrv⟩
      exact ⟨⟨e1 ++ e2 ++ e3,
        by rw [he3, he2, he1]; simp [List.append_assoc]⟩, hw3, hs3, hrb, hrv⟩
    | mul =>
      by_cases hl : ∃ k, a = .lit w k
      · obtain ⟨k, rfl⟩ := hl
        simp only [linWord]
        have hx := linWord_spec A b' b hwf hsat
        rcases hx with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
        have hm := addMulConst_spec A (linWord b b').2 (linWord b b').1 w (k % 2 ^ w) b' hw1 hs1 hb1 hv1
        rcases hm with ⟨⟨e2, he2⟩, hw2, hs2, hrb, hrv⟩
        refine ⟨⟨e1 ++ e2,
          by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hrb, ?_⟩
        simpa [val, BOp.eval, BitVec.toNat_mul, BitVec.toNat_ofNat] using hrv
      · by_cases hr : ∃ k, b' = .lit w k
        · obtain ⟨k, rfl⟩ := hr
          have hlin : linWord b (.bin .mul a (.lit w k)) =
              addMulConst (linWord b a).2 (linWord b a).1 w (k % 2 ^ w) a := by
            cases a <;> first | exact absurd ⟨_, rfl⟩ hl | simp [linWord]
          rw [hlin]
          have hx := linWord_spec A a b hwf hsat
          rcases hx with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
          have hm := addMulConst_spec A (linWord b a).2 (linWord b a).1 w (k % 2 ^ w) a hw1 hs1 hb1 hv1
          rcases hmc : addMulConst (linWord b a).2 (linWord b a).1 w (k % 2 ^ w) a with ⟨res, b2⟩
          rw [hmc] at hm
          rcases hm with ⟨⟨e2, he2⟩, hw2, hs2, hrb, hrv⟩
          refine ⟨⟨e1 ++ e2,
            by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hrb, ?_⟩
          simpa [val, BOp.eval, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm] using hrv
        · have hlin : linWord b (.bin .mul a b') =
              ((addMulVar (linWord (linWord b a).2 b').2 (linWord b a).1 (linWord (linWord b a).2 b').1
                w a b').1, (addMulVar (linWord (linWord b a).2 b').2 (linWord b a).1
                (linWord (linWord b a).2 b').1 w a b').2) := by
            cases a <;> cases b' <;> first | exact absurd ⟨_, rfl⟩ hl | exact absurd ⟨_, rfl⟩ hr | simp [linWord]
          rw [hlin]
          have ha := linWord_spec A a b hwf hsat
          rcases ha with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
          have hb_res := linWord_spec A b' (linWord b a).2 hw1 hs1
          rcases hb_res with ⟨⟨e2, he2⟩, hw2, hs2, hb2, hv2⟩
          have hlen : (linWord b a).2.atoms.length ≤ (linWord (linWord b a).2 b').2.atoms.length := by
            rw [he2, List.length_append]; omega
          have hea_b : (linWord b a).1.bounded (linWord (linWord b a).2 b').2.atoms.length :=
            rowBounded_mono hlen hb1
          have hea_v : (linWord b a).1.eval (evalAtoms (linWord (linWord b a).2 b').2.atoms A) =
              ((val A a).toNat : Int) := by
            rw [he2, LExpr.eval_prefix (linWord b a).2.atoms e2 A (linWord b a).1 hb1, hv1]
          obtain ⟨⟨⟨e3, he3⟩, hw3, hs3⟩, hrb, hrv⟩ :=
            addMulVar_spec A _ _ _ w a b' hw2 hs2 hea_b hb2 hea_v hv2
          refine ⟨⟨e1 ++ e2 ++ e3, by rw [he3, he2, he1]; simp [List.append_assoc]⟩, hw3, hs3, hrb, ?_⟩
          simpa [val, BOp.eval, BitVec.toNat_mul] using hrv
    | udiv =>
      by_cases hr : ∃ k, b' = .lit w k
      · obtain ⟨k, rfl⟩ := hr
        simp only [linWord]
        split
        · rename_i h0
          simp only [beq_iff_eq] at h0
          refine ⟨⟨[], by simp⟩, hwf, hsat, LExpr.bounded_ofInt _ _, ?_⟩
          simp [LExpr.eval_ofInt, val, BOp.eval, BitVec.toNat_udiv, BitVec.toNat_ofNat, h0]
        · rename_i hne
          simp only [beq_iff_eq] at hne
          have ha := linWord_spec A a b hwf hsat
          rcases ha with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
          have hd := addDivRem_spec A (linWord b a).2 (linWord b a).1 (val A a).toNat (k % 2 ^ w)
            (Nat.pos_of_ne_zero hne) (.divQuot w a (k % 2 ^ w)) (.remAtom w a (k % 2 ^ w))
            hw1 hs1 hb1 hv1 rfl rfl
          rcases hd with ⟨⟨e2, he2⟩, hw2, hs2, hqb, _, hqv, _⟩
          refine ⟨⟨e1 ++ e2,
            by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hqb, ?_⟩
          simpa [val, BOp.eval, BitVec.toNat_udiv, BitVec.toNat_ofNat] using hqv
      · have hlin : linWord b (.bin .udiv a b') =
            ((addDivVar (linWord (linWord b a).2 b').2 (linWord b a).1 (linWord (linWord b a).2 b').1
              w a b').1, (addDivVar (linWord (linWord b a).2 b').2 (linWord b a).1
              (linWord (linWord b a).2 b').1 w a b').2.2) := by
          cases b' <;> first | exact absurd ⟨_, rfl⟩ hr | simp [linWord]
        rw [hlin]
        have ha := linWord_spec A a b hwf hsat
        rcases ha with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
        have hb_res := linWord_spec A b' (linWord b a).2 hw1 hs1
        rcases hb_res with ⟨⟨e2, he2⟩, hw2, hs2, hb2, hv2⟩
        have hlen : (linWord b a).2.atoms.length ≤ (linWord (linWord b a).2 b').2.atoms.length := by
          rw [he2, List.length_append]; omega
        have hea_b : (linWord b a).1.bounded (linWord (linWord b a).2 b').2.atoms.length :=
          rowBounded_mono hlen hb1
        have hea_v : (linWord b a).1.eval (evalAtoms (linWord (linWord b a).2 b').2.atoms A) =
            ((val A a).toNat : Int) := by
          rw [he2, LExpr.eval_prefix (linWord b a).2.atoms e2 A (linWord b a).1 hb1, hv1]
        obtain ⟨⟨⟨e3, he3⟩, hw3, hs3⟩, hqb, hrb, hqv, hrv⟩ :=
          addDivVar_spec A _ _ _ w a b' hw2 hs2 hea_b hb2 hea_v hv2
        refine ⟨⟨e1 ++ e2 ++ e3, by rw [he3, he2, he1]; simp [List.append_assoc]⟩, hw3, hs3, hqb, ?_⟩
        simpa [val, BOp.eval, BitVec.toNat_udiv] using hqv
    | urem =>
      by_cases hr : ∃ k, b' = .lit w k
      · obtain ⟨k, rfl⟩ := hr
        simp only [linWord]
        split
        · rename_i h0
          simp only [beq_iff_eq] at h0
          have ha := linWord_spec A a b hwf hsat
          rcases ha with ⟨hp, hw1, hs1, hb1, hv1⟩
          refine ⟨hp, hw1, hs1, hb1, ?_⟩
          simp [hv1, val, BOp.eval, BitVec.toNat_umod, BitVec.toNat_ofNat, h0]
        · rename_i hne
          simp only [beq_iff_eq] at hne
          have ha := linWord_spec A a b hwf hsat
          rcases ha with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
          have hd := addDivRem_spec A (linWord b a).2 (linWord b a).1 (val A a).toNat (k % 2 ^ w)
            (Nat.pos_of_ne_zero hne) (.divQuot w a (k % 2 ^ w)) (.remAtom w a (k % 2 ^ w))
            hw1 hs1 hb1 hv1 rfl rfl
          rcases hd with ⟨⟨e2, he2⟩, hw2, hs2, _, hrb, _, hrv⟩
          refine ⟨⟨e1 ++ e2,
            by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hrb, ?_⟩
          simpa [val, BOp.eval, BitVec.toNat_umod, BitVec.toNat_ofNat] using hrv
      · have hlin : linWord b (.bin .urem a b') =
            ((addDivVar (linWord (linWord b a).2 b').2 (linWord b a).1 (linWord (linWord b a).2 b').1
              w a b').2.1, (addDivVar (linWord (linWord b a).2 b').2 (linWord b a).1
              (linWord (linWord b a).2 b').1 w a b').2.2) := by
          cases b' <;> first | exact absurd ⟨_, rfl⟩ hr | simp [linWord]
        rw [hlin]
        have ha := linWord_spec A a b hwf hsat
        rcases ha with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
        have hb_res := linWord_spec A b' (linWord b a).2 hw1 hs1
        rcases hb_res with ⟨⟨e2, he2⟩, hw2, hs2, hb2, hv2⟩
        have hlen : (linWord b a).2.atoms.length ≤ (linWord (linWord b a).2 b').2.atoms.length := by
          rw [he2, List.length_append]; omega
        have hea_b : (linWord b a).1.bounded (linWord (linWord b a).2 b').2.atoms.length :=
          rowBounded_mono hlen hb1
        have hea_v : (linWord b a).1.eval (evalAtoms (linWord (linWord b a).2 b').2.atoms A) =
            ((val A a).toNat : Int) := by
          rw [he2, LExpr.eval_prefix (linWord b a).2.atoms e2 A (linWord b a).1 hb1, hv1]
        obtain ⟨⟨⟨e3, he3⟩, hw3, hs3⟩, hqb, hrb, hqv, hrv⟩ :=
          addDivVar_spec A _ _ _ w a b' hw2 hs2 hea_b hb2 hea_v hv2
        refine ⟨⟨e1 ++ e2 ++ e3, by rw [he3, he2, he1]; simp [List.append_assoc]⟩, hw3, hs3, hrb, ?_⟩
        simpa [val, BOp.eval, BitVec.toNat_umod] using hrv
    | lshr =>
      cases b' with
      | lit _ s =>
        simp only [linWord]
        split
        · have ha := linWord_spec A a b hwf hsat
          rcases ha with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
          let d := 2 ^ (s % 2 ^ w)
          have hd := addDivRem_spec A (linWord b a).2 (linWord b a).1 (val A a).toNat d
            (Nat.two_pow_pos _) (.divQuot w a d) (.remAtom w a d) hw1 hs1 hb1 hv1 rfl rfl
          rcases hd with ⟨⟨e2, he2⟩, hw2, hs2, hqb, _, hqv, _⟩
          refine ⟨⟨e1 ++ e2,
            by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hqb, ?_⟩
          simpa [val, BOp.eval, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
            Nat.shiftRight_eq_div_pow, d] using hqv
        · rename_i hge
          refine ⟨⟨[], by simp⟩, hwf, hsat, LExpr.bounded_ofInt _ _, ?_⟩
          have hlt := (val A a).isLt
          have hpow : 2 ^ w ≤ 2 ^ (s % 2 ^ w) := Nat.pow_le_pow_right (by omega) (by omega)
          have hzero : (val A a).toNat >>> (s % 2 ^ w) = 0 := by
            rw [Nat.shiftRight_eq_div_pow]
            exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow)
          simp [LExpr.eval_ofInt, val, BOp.eval, hzero]
      | _ => simpa [linWord] using Branch.addTmAtom_spec b w _ A hwf hsat
    | shl =>
      cases b' with
      | lit _ s =>
        simp only [linWord]
        split
        · have ha := linWord_spec A a b hwf hsat
          rcases ha with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
          have hm := addMulConst_spec A (linWord b a).2 (linWord b a).1 w (2 ^ (s % 2 ^ w)) a hw1 hs1 hb1 hv1
          rcases hm with ⟨⟨e2, he2⟩, hw2, hs2, hrb, hrv⟩
          refine ⟨⟨e1 ++ e2,
            by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hrb, ?_⟩
          simpa [val, BOp.eval, BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
            Nat.shiftLeft_eq, Nat.mul_comm] using hrv
        · rename_i hge
          refine ⟨⟨[], by simp⟩, hwf, hsat, LExpr.bounded_ofInt _ _, ?_⟩
          have hpow : 2 ^ w ∣ 2 ^ (s % 2 ^ w) := Nat.pow_dvd_pow 2 (by omega)
          obtain ⟨q, hq⟩ := hpow
          have hzero : (val A a).toNat <<< (s % 2 ^ w) % 2 ^ w = 0 := by
            rw [Nat.shiftLeft_eq, hq, ← Nat.mul_assoc, Nat.mul_comm (val A a).toNat (2 ^ w),
              Nat.mul_assoc, Nat.mul_mod_right]
          simp [LExpr.eval_ofInt, val, BOp.eval, hzero]
      | _ => simpa [linWord] using Branch.addTmAtom_spec b w _ A hwf hsat
    | and =>
      by_cases hl : ∃ mask, a = .lit w mask
      · obtain ⟨mask, rfl⟩ := hl
        simp only [linWord]
        cases hk : lowMaskBits? (mask % 2 ^ w) with
        | some k =>
          dsimp only
          obtain ⟨hmask, _⟩ := lowMaskBits?_spec hk
          have hb_res := linWord_spec A b' b hwf hsat
          rcases hb_res with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
          have hd := addDivRem_spec A (linWord b b').2 (linWord b b').1 (val A b').toNat (2 ^ k)
            (Nat.two_pow_pos k) (.divQuot w b' (2 ^ k)) (.remAtom w b' (2 ^ k)) hw1 hs1 hb1 hv1 rfl rfl
          rcases hd with ⟨⟨e2, he2⟩, hw2, hs2, _, hrb, _, hrv⟩
          refine ⟨⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hrb, ?_⟩
          rw [hrv]
          simp only [val, BOp.eval, BitVec.toNat_and, BitVec.toNat_ofNat, hmask]
          rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
        | none =>
          have hb_res := linWord_spec A b' b hwf hsat
          rcases hb_res with ⟨⟨e2, he2⟩, hw2, hs2, hb2, hv2⟩
          obtain ⟨⟨⟨e3, he3⟩, hw3, hs3⟩, hrb, hrv⟩ :=
            addBitRel_spec A (linWord b b').2 (LExpr.ofInt ((mask % 2 ^ w : Nat) : Int)) (linWord b b').1 w .and
              (.lit w mask) b' hw2 hs2 (LExpr.bounded_ofInt _ _) hb2
              (by simp [LExpr.eval_ofInt, val, BitVec.toNat_ofNat]) hv2
          exact ⟨⟨e2 ++ e3, by rw [he3, he2, List.append_assoc]⟩, hw3, hs3, hrb, hrv⟩
      · by_cases hr : ∃ mask, b' = .lit w mask
        · obtain ⟨mask, rfl⟩ := hr
          have hlin : linWord b (.bin .and a (.lit w mask)) =
              match lowMaskBits? (mask % 2 ^ w) with
              | some k =>
                ((addDivRem (linWord b a).2 (linWord b a).1 (2 ^ k) (.divQuot w a (2 ^ k)) (.remAtom w a (2 ^ k))).2.1,
                 (addDivRem (linWord b a).2 (linWord b a).1 (2 ^ k) (.divQuot w a (2 ^ k)) (.remAtom w a (2 ^ k))).2.2)
              | none =>
                ((addBitRel (linWord (linWord b a).2 (.lit w mask)).2 (linWord b a).1 (linWord (linWord b a).2 (.lit w mask)).1 w .and a (.lit w mask)).1,
                 (addBitRel (linWord (linWord b a).2 (.lit w mask)).2 (linWord b a).1 (linWord (linWord b a).2 (.lit w mask)).1 w .and a (.lit w mask)).2) := by
            cases a <;> first | exact absurd ⟨_, rfl⟩ hl | (simp only [linWord]; try (cases lowMaskBits? (mask % 2 ^ w) <;> rfl))
          rw [hlin]
          cases hk : lowMaskBits? (mask % 2 ^ w) with
          | some k =>
            dsimp only
            obtain ⟨hmask, _⟩ := lowMaskBits?_spec hk
            have ha := linWord_spec A a b hwf hsat
            rcases ha with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
            have hd := addDivRem_spec A (linWord b a).2 (linWord b a).1 (val A a).toNat (2 ^ k)
              (Nat.two_pow_pos k) (.divQuot w a (2 ^ k)) (.remAtom w a (2 ^ k)) hw1 hs1 hb1 hv1 rfl rfl
            rcases hd with ⟨⟨e2, he2⟩, hw2, hs2, _, hrb, _, hrv⟩
            refine ⟨⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hrb, ?_⟩
            rw [hrv]
            simp only [val, BOp.eval, BitVec.toNat_and, BitVec.toNat_ofNat, hmask]
            rw [Nat.and_two_pow_sub_one_eq_mod]
          | none =>
            dsimp only
            have ha := linWord_spec A a b hwf hsat
            rcases ha with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
            have hb_res := linWord_spec A (.lit w mask) (linWord b a).2 hw1 hs1
            rcases hb_res with ⟨⟨e2, he2⟩, hw2, hs2, hb2, hv2⟩
            have hlen : (linWord b a).2.atoms.length ≤ (linWord (linWord b a).2 (.lit w mask)).2.atoms.length := by
              rw [he2, List.length_append]; omega
            have hea_b : (linWord b a).1.bounded (linWord (linWord b a).2 (.lit w mask)).2.atoms.length :=
              rowBounded_mono hlen hb1
            have hea_v : (linWord b a).1.eval (evalAtoms (linWord (linWord b a).2 (.lit w mask)).2.atoms A) =
                ((val A a).toNat : Int) := by
              rw [he2, LExpr.eval_prefix (linWord b a).2.atoms e2 A (linWord b a).1 hb1, hv1]
            obtain ⟨⟨⟨e3, he3⟩, hw3, hs3⟩, hrb, hrv⟩ :=
              addBitRel_spec A _ _ _ w .and a (.lit w mask) hw2 hs2 hea_b hb2 hea_v hv2
            exact ⟨⟨e1 ++ e2 ++ e3, by rw [he3, he2, he1]; simp [List.append_assoc]⟩, hw3, hs3, hrb, hrv⟩
        · have hlin : linWord b (.bin .and a b') =
              ((addBitRel (linWord (linWord b a).2 b').2 (linWord b a).1 (linWord (linWord b a).2 b').1 w .and a b').1,
               (addBitRel (linWord (linWord b a).2 b').2 (linWord b a).1 (linWord (linWord b a).2 b').1 w .and a b').2) := by
            cases a <;> cases b' <;> first | exact absurd ⟨_, rfl⟩ hl | exact absurd ⟨_, rfl⟩ hr | simp only [linWord]
          rw [hlin]
          have ha := linWord_spec A a b hwf hsat
          rcases ha with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
          have hb_res := linWord_spec A b' (linWord b a).2 hw1 hs1
          rcases hb_res with ⟨⟨e2, he2⟩, hw2, hs2, hb2, hv2⟩
          have hlen : (linWord b a).2.atoms.length ≤ (linWord (linWord b a).2 b').2.atoms.length := by
            rw [he2, List.length_append]; omega
          have hea_b : (linWord b a).1.bounded (linWord (linWord b a).2 b').2.atoms.length :=
            rowBounded_mono hlen hb1
          have hea_v : (linWord b a).1.eval (evalAtoms (linWord (linWord b a).2 b').2.atoms A) =
              ((val A a).toNat : Int) := by
            rw [he2, LExpr.eval_prefix (linWord b a).2.atoms e2 A (linWord b a).1 hb1, hv1]
          obtain ⟨⟨⟨e3, he3⟩, hw3, hs3⟩, hrb, hrv⟩ :=
            addBitRel_spec A _ _ _ w .and a b' hw2 hs2 hea_b hb2 hea_v hv2
          exact ⟨⟨e1 ++ e2 ++ e3, by rw [he3, he2, he1]; simp [List.append_assoc]⟩, hw3, hs3, hrb, hrv⟩
    | or =>
      simp only [linWord]
      have ha := linWord_spec A a b hwf hsat
      rcases ha with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
      have hb_res := linWord_spec A b' (linWord b a).2 hw1 hs1
      rcases hb_res with ⟨⟨e2, he2⟩, hw2, hs2, hb2, hv2⟩
      have hlen : (linWord b a).2.atoms.length ≤ (linWord (linWord b a).2 b').2.atoms.length := by
        rw [he2, List.length_append]; omega
      have hea_b : (linWord b a).1.bounded (linWord (linWord b a).2 b').2.atoms.length :=
        rowBounded_mono hlen hb1
      have hea_v : (linWord b a).1.eval (evalAtoms (linWord (linWord b a).2 b').2.atoms A) =
          ((val A a).toNat : Int) := by
        rw [he2, LExpr.eval_prefix (linWord b a).2.atoms e2 A (linWord b a).1 hb1, hv1]
      obtain ⟨⟨⟨e3, he3⟩, hw3, hs3⟩, hrb, hrv⟩ :=
        addBitRel_spec A _ _ _ w .or a b' hw2 hs2 hea_b hb2 hea_v hv2
      exact ⟨⟨e1 ++ e2 ++ e3, by rw [he3, he2, he1]; simp [List.append_assoc]⟩, hw3, hs3, hrb, hrv⟩
    | xor => simpa [linWord] using Branch.addTmAtom_spec b w _ A hwf hsat
  | .var .., b, hwf, hsat => by simpa [linWord] using Branch.addTmAtom_spec b _ _ A hwf hsat
  | .not .., b, hwf, hsat => by simpa [linWord] using Branch.addTmAtom_spec b _ _ A hwf hsat
  | .extract (w := u) lo len a, b, hwf, hsat => by
    simp only [linWord]
    have ha := linWord_spec A a b hwf hsat
    rcases ha with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
    have hd := addDivRem_spec A (linWord b a).2 (linWord b a).1 (val A a).toNat (2 ^ lo)
      (Nat.two_pow_pos lo) (.divQuot u a (2 ^ lo)) (.remAtom u a (2 ^ lo)) hw1 hs1 hb1 hv1 rfl rfl
    rcases hB : addDivRem (linWord b a).2 (linWord b a).1 (2 ^ lo) (.divQuot u a (2 ^ lo))
      (.remAtom u a (2 ^ lo)) with ⟨q1, r1, b2⟩
    rw [hB] at hd
    rcases hd with ⟨⟨e2, he2⟩, hw2, hs2, hqb, _, hqv, _⟩
    have hd2 := addDivRem_spec A b2 q1 ((val A a).toNat / 2 ^ lo) (2 ^ len) (Nat.two_pow_pos len)
      (.extQuot u lo len a) (.tm len (.extract lo len a)) hw2 hs2 hqb hqv rfl
      (by simp [AtomDef.eval, val, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow])
    rcases hd2 with ⟨⟨e3, he3⟩, hw3, hs3, _, hrb, _, hrv⟩
    refine ⟨⟨e1 ++ e2 ++ e3,
      by rw [he3, he2, he1]; simp [List.append_assoc]⟩, hw3, hs3, hrb, ?_⟩
    simpa [val, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] using hrv
  | .ite .., b, hwf, hsat => by simpa [linWord] using Branch.addTmAtom_spec b _ _ A hwf hsat
  | .letE .., b, hwf, hsat => by simpa [linWord] using Branch.addTmAtom_spec b _ _ A hwf hsat

/-! ## Extracting branches for `val A t = want` and `ok A t = false` -/

private def isZeroLit : Tm (.bv w) → Bool
  | .lit _ n => n % 2 ^ w == 0
  | _ => false

private def isMaxLit : Tm (.bv w) → Bool
  | .lit _ n => n % 2 ^ w == 2 ^ w - 1
  | _ => false

private theorem isZeroLit_val (A : Env) {t : Tm (.bv w)} (h : isZeroLit t = true) :
    (val A t).toNat = 0 := by
  cases t with
  | lit _ n =>
    simp only [isZeroLit, beq_iff_eq] at h
    simp [val, BitVec.toNat_ofNat, h]
  | _ => simp [isZeroLit] at h

private theorem isMaxLit_val (A : Env) {t : Tm (.bv w)} (h : isMaxLit t = true) :
    (val A t).toNat = 2 ^ w - 1 := by
  cases t with
  | lit _ n =>
    simp only [isMaxLit, beq_iff_eq] at h
    simp [val, BitVec.toNat_ofNat, h]
  | _ => simp [isMaxLit] at h

/-- Branches extending `b` that cover every assignment with `val A t = want`. -/
def valBranches (b : Branch) (want : Bool) : Tm .bool → List Branch
  | .blit v => if v == want then [b] else []
  | .bnot a => valBranches b (!want) a
  | .band a c =>
    if want then
      (valBranches b true a).flatMap fun b' => valBranches b' true c
    else
      valBranches b false a ++ valBranches b false c
  | .bor a c =>
    if want then
      valBranches b true a ++ valBranches b true c
    else
      (valBranches b false a).flatMap fun b' => valBranches b' false c
  | .beq a c =>
    if want then
      (valBranches b true a).flatMap (fun b' => valBranches b' true c) ++
      (valBranches b false a).flatMap (fun b' => valBranches b' false c)
    else
      (valBranches b true a).flatMap (fun b' => valBranches b' false c) ++
      (valBranches b false a).flatMap (fun b' => valBranches b' true c)
  | .ite c a d =>
    (valBranches b true c).flatMap (fun b' => valBranches b' want a) ++
    (valBranches b false c).flatMap (fun b' => valBranches b' want d)
  | .assert _ a => valBranches b want a
  | .seq _ a => valBranches b want a
  -- opaque: no fact, which covers every assignment
  | .letE .. => [b]
  | .cmp op a c =>
    let (ea, b1) := linWord b a
    let (ec, b2) := linWord b1 c
    match op, want with
    | .ult, true => [b2.addHyp (LExpr.lt ea ec)]
    | .ult, false => [b2.addHyp (LExpr.le ec ea)]
    | .ule, true => [b2.addHyp (LExpr.le ea ec)]
    | .ule, false => [b2.addHyp (LExpr.lt ec ea)]
    | .eq, true => [b2.addHyps (LExpr.eqFacts ea ec)]
    | .eq, false =>
      if isZeroLit a || isMaxLit c then [b2.addHyp (LExpr.lt ea ec)]
      else if isZeroLit c || isMaxLit a then [b2.addHyp (LExpr.lt ec ea)]
      else [b2.addHyp (LExpr.lt ea ec), b2.addHyp (LExpr.lt ec ea)]

theorem valBranches_complete (A : Env) :
    ∀ (t : Tm .bool) (b : Branch) (want : Bool),
      b.wf → b.sat A → val A t = want →
      ∃ b' ∈ valBranches b want t, b'.wf ∧ b'.sat A
  | .blit v, b, want, hwf, hsat, hv => by
    simp only [val] at hv; subst hv
    exact ⟨b, by simp [valBranches], hwf, hsat⟩
  | .bnot a, b, want, hwf, hsat, hv => by
    simp only [val] at hv
    simpa [valBranches] using valBranches_complete A a b (!want) hwf hsat (by cases h : val A a <;> cases want <;> simp_all)
  | .band a c, b, want, hwf, hsat, hv => by
    simp only [val] at hv
    cases want with
    | true =>
      simp only [Bool.and_eq_true] at hv
      obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A a b true hwf hsat hv.1
      obtain ⟨b2, hb2, hw2, hs2⟩ := valBranches_complete A c b1 true hw1 hs1 hv.2
      exact ⟨b2, by simp only [valBranches, ite_true, List.mem_flatMap]; exact ⟨b1, hb1, hb2⟩, hw2, hs2⟩
    | false =>
      simp only [Bool.and_eq_false_iff] at hv
      rcases hv with ha | hc
      · obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A a b false hwf hsat ha
        exact ⟨b1, by simp [valBranches, hb1], hw1, hs1⟩
      · obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A c b false hwf hsat hc
        exact ⟨b1, by simp [valBranches, hb1], hw1, hs1⟩
  | .bor a c, b, want, hwf, hsat, hv => by
    simp only [val] at hv
    cases want with
    | true =>
      simp only [Bool.or_eq_true] at hv
      rcases hv with ha | hc
      · obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A a b true hwf hsat ha
        exact ⟨b1, by simp [valBranches, hb1], hw1, hs1⟩
      · obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A c b true hwf hsat hc
        exact ⟨b1, by simp [valBranches, hb1], hw1, hs1⟩
    | false =>
      simp only [Bool.or_eq_false_iff] at hv
      obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A a b false hwf hsat hv.1
      obtain ⟨b2, hb2, hw2, hs2⟩ := valBranches_complete A c b1 false hw1 hs1 hv.2
      exact ⟨b2, by simp only [valBranches, Bool.false_eq_true, ite_false, List.mem_flatMap]; exact ⟨b1, hb1, hb2⟩, hw2, hs2⟩
  | .beq a c, b, want, hwf, hsat, hv => by
    simp only [val] at hv
    cases want with
    | true =>
      simp only [beq_iff_eq] at hv
      cases hval : val A a with
      | true =>
        obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A a b true hwf hsat hval
        obtain ⟨b2, hb2, hw2, hs2⟩ := valBranches_complete A c b1 true hw1 hs1 (by rw [← hv, hval])
        exact ⟨b2, by simp only [valBranches, ite_true, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨b1, hb1, hb2⟩, hw2, hs2⟩
      | false =>
        obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A a b false hwf hsat hval
        obtain ⟨b2, hb2, hw2, hs2⟩ := valBranches_complete A c b1 false hw1 hs1 (by rw [← hv, hval])
        exact ⟨b2, by simp only [valBranches, ite_true, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨b1, hb1, hb2⟩, hw2, hs2⟩
    | false =>
      cases hval : val A a with
      | true =>
        have hvc : val A c = false := by cases h : val A c <;> simp_all
        obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A a b true hwf hsat hval
        obtain ⟨b2, hb2, hw2, hs2⟩ := valBranches_complete A c b1 false hw1 hs1 hvc
        exact ⟨b2, by simp only [valBranches, Bool.false_eq_true, ite_false, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨b1, hb1, hb2⟩, hw2, hs2⟩
      | false =>
        have hvc : val A c = true := by cases h : val A c <;> simp_all
        obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A a b false hwf hsat hval
        obtain ⟨b2, hb2, hw2, hs2⟩ := valBranches_complete A c b1 true hw1 hs1 hvc
        exact ⟨b2, by simp only [valBranches, Bool.false_eq_true, ite_false, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨b1, hb1, hb2⟩, hw2, hs2⟩
  | .ite c a d, b, want, hwf, hsat, hv => by
    simp only [val] at hv
    cases hc : val A c with
    | true =>
      simp only [hc, ite_true] at hv
      obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A c b true hwf hsat hc
      obtain ⟨b2, hb2, hw2, hs2⟩ := valBranches_complete A a b1 want hw1 hs1 hv
      exact ⟨b2, by simp only [valBranches, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨b1, hb1, hb2⟩, hw2, hs2⟩
    | false =>
      simp only [hc, Bool.false_eq_true, ite_false] at hv
      obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A c b false hwf hsat hc
      obtain ⟨b2, hb2, hw2, hs2⟩ := valBranches_complete A d b1 want hw1 hs1 hv
      exact ⟨b2, by simp only [valBranches, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨b1, hb1, hb2⟩, hw2, hs2⟩
  | .assert _ a, b, want, hwf, hsat, hv => by simpa [valBranches] using valBranches_complete A a b want hwf hsat hv
  | .seq _ a, b, want, hwf, hsat, hv => by simpa [valBranches] using valBranches_complete A a b want hwf hsat hv
  | .letE .., b, want, hwf, hsat, hv => ⟨b, by simp [valBranches], hwf, hsat⟩
  | .cmp op a c, b, want, hwf, hsat, hv => by
    have ha := linWord_spec A a b hwf hsat
    rcases ha with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
    let ea := (linWord b a).1
    let b1 := (linWord b a).2
    have hc := linWord_spec A c b1 hw1 hs1
    rcases hc with ⟨⟨e2, he2⟩, hw2, hs2, hb2, hv2⟩
    let ec := (linWord b1 c).1
    let b2 := (linWord b1 c).2
    have hlen : b1.atoms.length ≤ b2.atoms.length := by rw [he2, List.length_append]; omega
    have hea_b : ea.bounded b2.atoms.length := rowBounded_mono hlen hb1
    have hea_v : ea.eval (evalAtoms b2.atoms A) = ((val A a).toNat : Int) := by
      rw [he2, LExpr.eval_prefix b1.atoms e2 A ea hb1, hv1]
    simp only [val, COp.eval] at hv
    cases op with
    | ult =>
      cases want with
      | true =>
        have hlt : (val A a).toNat < (val A c).toNat := by simpa [BitVec.ult] using hv
        have hh := Branch.addHyps_spec b2 [LExpr.lt ea ec] A hw2 hs2
          (fun f hf => by simp at hf; subst hf; exact LExpr.bounded_lt hea_b hb2)
          (fun f hf => by simp at hf; subst hf; rw [LExpr.lt_holds, hea_v, hv2]; omega)
        exact ⟨b2.addHyp (LExpr.lt ea ec), by simp [valBranches, ea, ec, b1, b2], hh.1, hh.2⟩
      | false =>
        have hge : (val A c).toNat ≤ (val A a).toNat := by
          simp [BitVec.ult] at hv; omega
        have hh := Branch.addHyps_spec b2 [LExpr.le ec ea] A hw2 hs2
          (fun f hf => by simp at hf; subst hf; exact LExpr.bounded_le hb2 hea_b)
          (fun f hf => by simp at hf; subst hf; rw [LExpr.le_holds, hea_v, hv2]; omega)
        exact ⟨b2.addHyp (LExpr.le ec ea), by simp [valBranches, ea, ec, b1, b2], hh.1, hh.2⟩
    | ule =>
      cases want with
      | true =>
        have hle : (val A a).toNat ≤ (val A c).toNat := by simpa [BitVec.ule] using hv
        have hh := Branch.addHyps_spec b2 [LExpr.le ea ec] A hw2 hs2
          (fun f hf => by simp at hf; subst hf; exact LExpr.bounded_le hea_b hb2)
          (fun f hf => by simp at hf; subst hf; rw [LExpr.le_holds, hea_v, hv2]; omega)
        exact ⟨b2.addHyp (LExpr.le ea ec), by simp [valBranches, ea, ec, b1, b2], hh.1, hh.2⟩
      | false =>
        have hgt : (val A c).toNat < (val A a).toNat := by
          simp [BitVec.ule] at hv; omega
        have hh := Branch.addHyps_spec b2 [LExpr.lt ec ea] A hw2 hs2
          (fun f hf => by simp at hf; subst hf; exact LExpr.bounded_lt hb2 hea_b)
          (fun f hf => by simp at hf; subst hf; rw [LExpr.lt_holds, hea_v, hv2]; omega)
        exact ⟨b2.addHyp (LExpr.lt ec ea), by simp [valBranches, ea, ec, b1, b2], hh.1, hh.2⟩
    | eq =>
      cases want with
      | true =>
        have heq : (val A a).toNat = (val A c).toNat := by
          simp only [beq_iff_eq] at hv; exact congrArg BitVec.toNat hv
        have hh := Branch.addHyps_spec b2 (LExpr.eqFacts ea ec) A hw2 hs2
          (fun f hf => by
            simp only [LExpr.eqFacts, List.mem_cons, List.not_mem_nil, or_false] at hf
            rcases hf with rfl | rfl
            · exact LExpr.bounded_le hea_b hb2
            · exact LExpr.bounded_le hb2 hea_b)
          (fun f hf => by
            simp only [LExpr.eqFacts, List.mem_cons, List.not_mem_nil, or_false] at hf
            rcases hf with rfl | rfl
            · rw [LExpr.le_holds, hea_v, hv2]; omega
            · rw [LExpr.le_holds, hea_v, hv2]; omega)
        exact ⟨b2.addHyps (LExpr.eqFacts ea ec), by simp [valBranches, ea, ec, b1, b2], hh.1, hh.2⟩
      | false =>
        have hne : (val A a).toNat ≠ (val A c).toNat := by
          intro heq
          have : val A a = val A c := BitVec.eq_of_toNat_eq heq
          simp [this] at hv
        have ha_lt := (val A a).isLt
        have hc_lt := (val A c).isLt
        have mkLt : (val A a).toNat < (val A c).toNat →
            (b2.addHyp (LExpr.lt ea ec)).wf ∧ (b2.addHyp (LExpr.lt ea ec)).sat A := fun hlt =>
          Branch.addHyps_spec b2 [LExpr.lt ea ec] A hw2 hs2
            (fun f hf => by simp at hf; subst hf; exact LExpr.bounded_lt hea_b hb2)
            (fun f hf => by simp at hf; subst hf; rw [LExpr.lt_holds, hea_v, hv2]; omega)
        have mkGt : (val A c).toNat < (val A a).toNat →
            (b2.addHyp (LExpr.lt ec ea)).wf ∧ (b2.addHyp (LExpr.lt ec ea)).sat A := fun hgt =>
          Branch.addHyps_spec b2 [LExpr.lt ec ea] A hw2 hs2
            (fun f hf => by simp at hf; subst hf; exact LExpr.bounded_lt hb2 hea_b)
            (fun f hf => by simp at hf; subst hf; rw [LExpr.lt_holds, hea_v, hv2]; omega)
        simp only [valBranches]
        split
        · rename_i h1
          have hlt : (val A a).toNat < (val A c).toNat := by
            rcases Bool.or_eq_true_iff.mp h1 with hz | hm
            · have := isZeroLit_val A hz; omega
            · have := isMaxLit_val A hm; omega
          have hh := mkLt hlt
          exact ⟨b2.addHyp (LExpr.lt ea ec), by simp [ea, ec, b1, b2], hh.1, hh.2⟩
        · split
          · rename_i h2
            have hgt : (val A c).toNat < (val A a).toNat := by
              rcases Bool.or_eq_true_iff.mp h2 with hz | hm
              · have := isZeroLit_val A hz; omega
              · have := isMaxLit_val A hm; omega
            have hh := mkGt hgt
            exact ⟨b2.addHyp (LExpr.lt ec ea), by simp [ea, ec, b1, b2], hh.1, hh.2⟩
          · rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · have hh := mkLt hlt
              exact ⟨b2.addHyp (LExpr.lt ea ec), by simp [ea, ec, b1, b2], hh.1, hh.2⟩
            · have hh := mkGt hgt
              exact ⟨b2.addHyp (LExpr.lt ec ea), by simp [ea, ec, b1, b2], hh.1, hh.2⟩

/-- Branches extending `b` that cover every assignment with `ok A t = false` (a trap). -/
def trapBranches (b : Branch) : Tm ty → List Branch
  | .var .. | .lit .. | .blit _ => []
  | .bin _ a c | .cmp _ a c | .beq a c | .seq a c =>
    trapBranches b a ++ trapBranches b c
  | .not a | .cast _ a | .extract _ _ a | .bnot a =>
    trapBranches b a
  | .band a c =>
    trapBranches b a ++
    if c.total then [] else (valBranches b true a).flatMap fun b' => trapBranches b' c
  | .bor a c =>
    trapBranches b a ++
    if c.total then [] else (valBranches b false a).flatMap fun b' => trapBranches b' c
  | .ite c a d =>
    trapBranches b c ++
    (if a.total then [] else (valBranches b true c).flatMap fun b' => trapBranches b' a) ++
    (if d.total then [] else (valBranches b false c).flatMap fun b' => trapBranches b' d)
  | .assert c a =>
    trapBranches b c ++ valBranches b false c ++ trapBranches b a
  | .letE _ a c => if a.total && c.total then [] else [b]

theorem trapBranches_complete (A : Env) :
    ∀ {ty : Ty} (t : Tm ty) (b : Branch),
      b.wf → b.sat A → ok A t = false →
      ∃ b' ∈ trapBranches b t, b'.wf ∧ b'.sat A := by
  intro ty t
  induction t with
  | var | lit | blit => intro b _ _ h; simp [ok] at h
  | not a ih | cast _ a ih | extract _ _ a ih | bnot a ih =>
    intro b hwf hsat h; exact ih b hwf hsat h
  | bin _ a c iha ihc | cmp _ a c iha ihc | beq a c iha ihc | seq a c iha ihc =>
    intro b hwf hsat h
    simp only [ok, Bool.and_eq_false_iff] at h
    rcases h with ha | hc
    · obtain ⟨b', hb', hw', hs'⟩ := iha b hwf hsat ha
      exact ⟨b', by simp [trapBranches, hb'], hw', hs'⟩
    · obtain ⟨b', hb', hw', hs'⟩ := ihc b hwf hsat hc
      exact ⟨b', by simp [trapBranches, hb'], hw', hs'⟩
  | band a c iha ihc =>
    intro b hwf hsat h
    simp only [ok, Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    rcases h with ha | ⟨hva, hc⟩
    · obtain ⟨b', hb', hw', hs'⟩ := iha b hwf hsat ha
      exact ⟨b', by simp [trapBranches, hb'], hw', hs'⟩
    · obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A a b true hwf hsat hva
      obtain ⟨b2, hb2, hw2, hs2⟩ := ihc b1 hw1 hs1 hc
      by_cases ht : c.total = true
      · rw [ok_total A c ht] at hc; cases hc
      · exact ⟨b2, by simp only [trapBranches, ht, ite_false, Bool.false_eq_true, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨b1, hb1, hb2⟩, hw2, hs2⟩
  | bor a c iha ihc =>
    intro b hwf hsat h
    simp only [ok, Bool.and_eq_false_iff, Bool.or_eq_false_iff] at h
    rcases h with ha | ⟨hva, hc⟩
    · obtain ⟨b', hb', hw', hs'⟩ := iha b hwf hsat ha
      exact ⟨b', by simp [trapBranches, hb'], hw', hs'⟩
    · obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A a b false hwf hsat hva
      obtain ⟨b2, hb2, hw2, hs2⟩ := ihc b1 hw1 hs1 hc
      by_cases ht : c.total = true
      · rw [ok_total A c ht] at hc; cases hc
      · exact ⟨b2, by simp only [trapBranches, ht, ite_false, Bool.false_eq_true, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨b1, hb1, hb2⟩, hw2, hs2⟩
  | ite c a d ihc iha ihd =>
    intro b hwf hsat h
    simp only [ok, Bool.and_eq_false_iff] at h
    rcases h with hc | hbr
    · obtain ⟨b', hb', hw', hs'⟩ := ihc b hwf hsat hc
      exact ⟨b', by simp [trapBranches, hb'], hw', hs'⟩
    · cases hvc : val A c with
      | true =>
        simp only [hvc, ite_true] at hbr
        obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A c b true hwf hsat hvc
        obtain ⟨b2, hb2, hw2, hs2⟩ := iha b1 hw1 hs1 hbr
        by_cases ht : a.total = true
        · rw [ok_total A a ht] at hbr; cases hbr
        · exact ⟨b2, by simp only [trapBranches, ht, ite_false, Bool.false_eq_true, List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inr ⟨b1, hb1, hb2⟩), hw2, hs2⟩
      | false =>
        simp only [hvc, Bool.false_eq_true, ite_false] at hbr
        obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A c b false hwf hsat hvc
        obtain ⟨b2, hb2, hw2, hs2⟩ := ihd b1 hw1 hs1 hbr
        by_cases ht : d.total = true
        · rw [ok_total A d ht] at hbr; cases hbr
        · exact ⟨b2, by simp only [trapBranches, ht, ite_false, Bool.false_eq_true, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨b1, hb1, hb2⟩, hw2, hs2⟩
  | assert c a ihc iha =>
    intro b hwf hsat h
    simp only [ok, Bool.and_eq_false_iff] at h
    rcases h with (hc | hvc) | ha
    · obtain ⟨b', hb', hw', hs'⟩ := ihc b hwf hsat hc
      exact ⟨b', by simp [trapBranches, hb'], hw', hs'⟩
    · obtain ⟨b', hb', hw', hs'⟩ := valBranches_complete A c b false hwf hsat hvc
      exact ⟨b', by simp [trapBranches, hb'], hw', hs'⟩
    · obtain ⟨b', hb', hw', hs'⟩ := iha b hwf hsat ha
      exact ⟨b', by simp [trapBranches, hb'], hw', hs'⟩
  | letE i a c =>
    intro b hwf hsat h
    by_cases ht : (a.total && c.total) = true
    · rw [ok_total A (.letE i a c) ht] at h; cases h
    · exact ⟨b, by simp only [trapBranches, ht]; simp, hwf, hsat⟩

/-- Bounded AST size of a `Tm`, stopping once `lim` is exceeded. -/
def tmSizeUpTo (lim : Nat) : Tm ty → Nat
  | .var .. | .lit .. | .blit _ => 1
  | .not a | .cast _ a | .extract _ _ a | .bnot a => 1 + tmSizeUpTo lim a
  | .bin _ a b | .cmp _ a b | .band a b | .bor a b | .beq a b | .assert a b | .seq a b
  | .letE _ a b =>
    let sa := tmSizeUpTo lim a
    if sa > lim then sa else 1 + sa + tmSizeUpTo lim b
  | .ite c a b =>
    let sc := tmSizeUpTo lim c
    if sc > lim then sc else
      let sa := tmSizeUpTo lim a
      if sc + sa > lim then sc + sa else 1 + sc + sa + tmSizeUpTo lim b

private def liftIteCmpR (op : COp) (a b : Tm (.bv w)) : Tm .bool :=
  match b with
  | .ite c x y => .ite c (.cmp op a x) (.cmp op a y)
  | _ => .cmp op a b

private def liftIteCmp (op : COp) (a b : Tm (.bv w)) : Tm .bool :=
  match a with
  | .ite c x y => .ite c (.cmp op x b) (.cmp op y b)
  | _ => liftIteCmpR op a b

private def liftIteBinR (op : BOp) (a b : Tm (.bv w)) : Tm (.bv w) :=
  match b with
  | .ite c x y => .ite c (.bin op a x) (.bin op a y)
  | _ => .bin op a b

private def liftIteBin (op : BOp) (a b : Tm (.bv w)) : Tm (.bv w) :=
  match a with
  | .ite c x y => .ite c (.bin op x b) (.bin op y b)
  | _ => liftIteBinR op a b

private def liftIteCast (v : Nat) (a : Tm (.bv w)) : Tm (.bv v) :=
  match a with
  | .ite c x y => .ite c (.cast v x) (.cast v y)
  | _ => .cast v a

private def liftIteExtract (lo len : Nat) (a : Tm (.bv w)) : Tm (.bv len) :=
  match a with
  | .ite c x y => .ite c (.extract lo len x) (.extract lo len y)
  | _ => .extract lo len a

private def liftIteNot (a : Tm (.bv w)) : Tm (.bv w) :=
  match a with
  | .ite c x y => .ite c (.not x) (.not y)
  | _ => .not a

private def liftIteAssert (p : Tm .bool) (a : Tm ty) : Tm ty :=
  match a with
  | .ite c x y => .ite c (.assert p x) (.assert p y)
  | _ => .assert p a

private def liftIteSeq (a : Tm s) (b : Tm ty) : Tm ty :=
  match b with
  | .ite c x y => .ite c (.seq a x) (.seq a y)
  | _ => .seq a b

private theorem den_liftIteCmpR (A : Env) (op : COp) (a b : Tm (.bv w)) :
    den A (liftIteCmpR op a b) = den A (.cmp op a b) := by
  cases b with
  | ite c x y =>
    simp only [liftIteCmpR, den]
    cases den A a <;> cases den A c with
    | none => rfl
    | some vc => cases vc <;> rfl
  | _ => rfl

private theorem den_liftIteCmp (A : Env) (op : COp) (a b : Tm (.bv w)) :
    den A (liftIteCmp op a b) = den A (.cmp op a b) := by
  cases a with
  | ite c x y =>
    simp only [liftIteCmp, den]
    cases den A c with
    | none => rfl
    | some vc => cases vc <;> rfl
  | _ => exact den_liftIteCmpR A op _ b

private theorem den_liftIteBinR (A : Env) (op : BOp) (a b : Tm (.bv w)) :
    den A (liftIteBinR op a b) = den A (.bin op a b) := by
  cases b with
  | ite c x y =>
    simp only [liftIteBinR, den]
    cases den A a <;> cases den A c with
    | none => rfl
    | some vc => cases vc <;> rfl
  | _ => rfl

private theorem den_liftIteBin (A : Env) (op : BOp) (a b : Tm (.bv w)) :
    den A (liftIteBin op a b) = den A (.bin op a b) := by
  cases a with
  | ite c x y =>
    simp only [liftIteBin, den]
    cases den A c with
    | none => rfl
    | some vc => cases vc <;> rfl
  | _ => exact den_liftIteBinR A op _ b

private theorem den_liftIteCast (A : Env) (v : Nat) (a : Tm (.bv w)) :
    den A (liftIteCast v a) = den A (.cast v a) := by
  cases a with
  | ite c x y =>
    simp only [liftIteCast, den]
    cases den A c with
    | none => rfl
    | some vc => cases vc <;> rfl
  | _ => rfl

private theorem den_liftIteExtract (A : Env) (lo len : Nat) (a : Tm (.bv w)) :
    den A (liftIteExtract lo len a) = den A (.extract lo len a) := by
  cases a with
  | ite c x y =>
    simp only [liftIteExtract, den]
    cases den A c with
    | none => rfl
    | some vc => cases vc <;> rfl
  | _ => rfl

private theorem den_liftIteNot (A : Env) (a : Tm (.bv w)) :
    den A (liftIteNot a) = den A (.not a) := by
  cases a with
  | ite c x y =>
    simp only [liftIteNot, den]
    cases den A c with
    | none => rfl
    | some vc => cases vc <;> rfl
  | _ => rfl

private theorem den_liftIteAssert (A : Env) (p : Tm .bool) (a : Tm ty) :
    den A (liftIteAssert p a) = den A (.assert p a) := by
  cases a with
  | ite c x y =>
    simp only [liftIteAssert, den]
    cases den A p with
    | none =>
      cases den A c with
      | none => rfl
      | some vc => cases vc <;> rfl
    | some vp =>
      cases vp with
      | false =>
        cases den A c with
        | none => rfl
        | some vc => cases vc <;> rfl
      | true =>
        cases den A c with
        | none => rfl
        | some vc => cases vc <;> rfl
  | _ => rfl

private theorem den_liftIteSeq (A : Env) (a : Tm s) (b : Tm ty) :
    den A (liftIteSeq a b) = den A (.seq a b) := by
  cases b with
  | ite c x y =>
    simp only [liftIteSeq, den]
    cases den A a <;> cases den A c with
    | none => rfl
    | some vc => cases vc <;> rfl
  | _ => rfl

/-- One bottom-up pass lifting word-valued `ite` subterms out of surrounding operations. -/
def liftItePass : Tm ty → Tm ty
  | .bin op a b => liftIteBin op (liftItePass a) (liftItePass b)
  | .not a => liftIteNot (liftItePass a)
  | .cast v a => liftIteCast v (liftItePass a)
  | .extract lo len a => liftIteExtract lo len (liftItePass a)
  | .cmp op a b => liftIteCmp op (liftItePass a) (liftItePass b)
  | .bnot a => .bnot (liftItePass a)
  | .band a b => .band (liftItePass a) (liftItePass b)
  | .bor a b => .bor (liftItePass a) (liftItePass b)
  | .beq a b => .beq (liftItePass a) (liftItePass b)
  | .ite c a b => .ite (liftItePass c) (liftItePass a) (liftItePass b)
  | .assert c a => liftIteAssert (liftItePass c) (liftItePass a)
  | .seq a b => liftIteSeq (liftItePass a) (liftItePass b)
  | x => x

theorem den_liftItePass (A : Env) {ty : Ty} (t : Tm ty) : den A (liftItePass t) = den A t := by
  induction t with
  | var | lit | blit => rfl
  | bin op a b iha ihb => simp only [liftItePass]; rw [den_liftIteBin]; simp only [den, iha, ihb]
  | not a ih => simp only [liftItePass]; rw [den_liftIteNot]; simp only [den, ih]
  | cast v a ih => simp only [liftItePass]; rw [den_liftIteCast]; simp only [den, ih]
  | extract lo len a ih => simp only [liftItePass]; rw [den_liftIteExtract]; simp only [den, ih]
  | cmp op a b iha ihb => simp only [liftItePass]; rw [den_liftIteCmp]; simp only [den, iha, ihb]
  | bnot a ih => simp only [liftItePass, den, ih]
  | band a b iha ihb | bor a b iha ihb | beq a b iha ihb => simp only [liftItePass, den, iha, ihb]
  | ite c a b ihc iha ihb => simp only [liftItePass, den, ihc, iha, ihb]
  | assert c a ihc iha => simp only [liftItePass]; rw [den_liftIteAssert]; simp only [den, ihc, iha]
  | seq a b iha ihb => simp only [liftItePass]; rw [den_liftIteSeq]; simp only [den, iha, ihb]
  | letE => rfl

/-- Lift word-valued `ite` subterms up to `n` passes, stopping early if the term grows past
`maxNodes` (prevents exponential blowup on deeply nested `ite` expressions). -/
def liftIte (maxNodes : Nat) : Nat → Tm .bool → Tm .bool
  | 0, x => x
  | n + 1, x =>
    if tmSizeUpTo maxNodes x > maxNodes then x
    else
      let y := liftItePass x
      if y = x || tmSizeUpTo maxNodes y > maxNodes then x else liftIte maxNodes n y

theorem den_liftIte (A : Env) (maxNodes : Nat) :
    ∀ (n : Nat) (x : Tm .bool), den A (liftIte maxNodes n x) = den A x
  | 0, _ => rfl
  | n + 1, x => by
    simp only [liftIte]
    split
    · rfl
    · split
      · rfl
      · rw [den_liftIte A maxNodes n, den_liftItePass]

/-- Lift word-valued `ite` subterms per top-level conjunct (`&&`) so independent conjuncts
do not share a single AST size cap, stopping early if any conjunct grows past `maxNodes`. -/
def liftIteConj (maxNodes n : Nat) : Tm .bool → Tm .bool
  | .band a b => .band (liftIteConj maxNodes n a) (liftIteConj maxNodes n b)
  | x => liftIte maxNodes n x

theorem den_liftIteConj (A : Env) (maxNodes n : Nat) :
    ∀ (x : Tm .bool), den A (liftIteConj maxNodes n x) = den A x
  | .band a b => by
    simp only [liftIteConj, den, den_liftIteConj A maxNodes n a, den_liftIteConj A maxNodes n b]
  | .blit _ | .cmp .. | .bnot _ | .bor .. | .beq .. | .ite .. | .assert .. | .seq ..
  | .letE .. => by
    simp only [liftIteConj]; exact den_liftIte A maxNodes n _

private def addCap (lim a b : Nat) : Nat := min (lim + 1) (a + b)

private def mulCap (lim a b : Nat) : Nat :=
  if a == 0 || b == 0 then 0 else min (lim + 1) (a * b)

/-- Single-pass O(|t|) saturating branch count: `(isTotal, trapBranches, valFalse, valTrue)`,
each count capped at `lim + 1`. Computes the exact branch count of `negBranchesCore` without
allocating any branches so exponential DNF formulas are detected in linear time. -/
private def branchStats (lim : Nat) : Tm ty → Bool × Nat × Nat × Nat
  | .var .. | .lit .. => (true, 0, 0, 0)
  | .blit true => (true, 0, 0, min (lim + 1) 1)
  | .blit false => (true, 0, min (lim + 1) 1, 0)
  | .bin _ a c =>
    let (ta, tra, _, _) := branchStats lim a
    let (tc, trc, _, _) := branchStats lim c
    (ta && tc, addCap lim tra trc, 0, 0)
  | .not a | .cast _ a | .extract _ _ a => branchStats lim a
  | .cmp op a c =>
    let (ta, tra, _, _) := branchStats lim a
    let (tc, trc, _, _) := branchStats lim c
    let fCnt := match op with
      | .eq => if isZeroLit a || isMaxLit c || isZeroLit c || isMaxLit a then 1 else 2
      | _ => 1
    (ta && tc, addCap lim tra trc, min (lim + 1) fCnt, min (lim + 1) 1)
  | .bnot a =>
    let (ta, tra, af, at_) := branchStats lim a
    (ta, tra, at_, af)
  | .band a c =>
    let (ta, tra, af, at_) := branchStats lim a
    let (tc, trc, cf, ct) := branchStats lim c
    let tr := if tc then tra else addCap lim tra (mulCap lim at_ trc)
    (ta && tc, tr, addCap lim af cf, mulCap lim at_ ct)
  | .bor a c =>
    let (ta, tra, af, at_) := branchStats lim a
    let (tc, trc, cf, ct) := branchStats lim c
    let tr := if tc then tra else addCap lim tra (mulCap lim af trc)
    (ta && tc, tr, mulCap lim af cf, addCap lim at_ ct)
  | .beq a c =>
    let (ta, tra, af, at_) := branchStats lim a
    let (tc, trc, cf, ct) := branchStats lim c
    (ta && tc, addCap lim tra trc,
     addCap lim (mulCap lim at_ cf) (mulCap lim af ct),
     addCap lim (mulCap lim at_ ct) (mulCap lim af cf))
  | .ite c a d =>
    let (tc, trc, cf, ct) := branchStats lim c
    let (ta, tra, af, at_) := branchStats lim a
    let (td, trd, df, dt) := branchStats lim d
    let tr := addCap lim
      (addCap lim trc (if ta then 0 else mulCap lim ct tra))
      (if td then 0 else mulCap lim cf trd)
    (tc && ta && td, tr,
     addCap lim (mulCap lim ct af) (mulCap lim cf df),
     addCap lim (mulCap lim ct at_) (mulCap lim cf dt))
  | .assert c a =>
    let (_, trc, cf, _) := branchStats lim c
    let (_, tra, af, at_) := branchStats lim a
    (false, addCap lim (addCap lim trc cf) tra, af, at_)
  | .seq a c =>
    let (ta, tra, _, _) := branchStats lim a
    let (tc, trc, cf, ct) := branchStats lim c
    (ta && tc, addCap lim tra trc, cf, ct)
  | .letE _ a c =>
    let (ta, _, _, _) := branchStats lim a
    let (tc, _, _, _) := branchStats lim c
    let ok := ta && tc
    (ok, if ok then 0 else min (lim + 1) 1, min (lim + 1) 1, min (lim + 1) 1)

/-- Exact count of `negBranchesCore c` capped at `lim + 1`, in O(|c|) time and O(1) space. -/
def negBranchCountUpTo (lim : Nat) (c : Tm .bool) : Nat :=
  let (tot, tr, f, _) := branchStats lim c
  addCap lim (if tot then 0 else tr) f

/-- Negated branches on an already `liftIteConj`-normalized claim. -/
def negBranchesCore (c : Tm .bool) : List Branch :=
  (if c.total then [] else trapBranches {} c) ++ valBranches {} false c

/-- Every assignment that refutes `claim` (either traps or evaluates to `false`) satisfies
at least one branch of `negBranches claim`. -/
def negBranches (claim : Tm .bool) : List Branch :=
  negBranchesCore (liftIteConj 2048 8 claim)

/-- Materialize `negBranches claim` only if `claim` has at most `maxNodes` AST nodes and at most
`maxBranches` negated branches; otherwise return `none` without expanding an exponential DNF. -/
def negBranchesBounded? (maxNodes maxBranches : Nat) (claim : Tm .bool) : Option (List Branch) :=
  if tmSizeUpTo maxNodes claim > maxNodes then none
  else
    let c := liftIteConj 2048 8 claim
    if negBranchCountUpTo maxBranches c > maxBranches then none
    else some (negBranchesCore c)

theorem negBranches_complete (claim : Tm .bool) (A : Env)
    (hne : den A claim ≠ some true) :
    ∃ b ∈ negBranches claim, b.wf ∧ b.sat A := by
  have hwf0 : ({} : Branch).wf := fun _ h => by cases h
  have hsat0 : ({} : Branch).sat A := fun _ h => by cases h
  let c := liftIteConj 2048 8 claim
  have hne' : den A c ≠ some true := by simpa [c, den_liftIteConj] using hne
  rw [den_eq] at hne'
  cases hok : ok A c with
  | false =>
    by_cases ht : c.total = true
    · rw [ok_total A c ht] at hok; cases hok
    · obtain ⟨b, hb, hw, hs⟩ := trapBranches_complete A c {} hwf0 hsat0 hok
      exact ⟨b, by simp [negBranches, negBranchesCore, c, ht, hb], hw, hs⟩
  | true =>
    cases hval : val A c with
    | true => simp [hok, hval] at hne'
    | false =>
      obtain ⟨b, hb, hw, hs⟩ := valBranches_complete A c {} false hwf0 hsat0 hval
      exact ⟨b, by simp [negBranches, negBranchesCore, c, hb], hw, hs⟩

/-! ## The verified certificate checker and soundness theorem -/

/-- A linear arithmetic proof certificate: one `Clever.Flow.Linear.Cert` per negated branch. -/
abbrev LinearCert := List Cert

def checkBranches : List Branch → List Cert → Bool
  | [], [] => true
  | b :: bs, c :: cs => Clever.Flow.Linear.check b.hyps c && checkBranches bs cs
  | _, _ => false

theorem checkBranches_sound :
    ∀ (bs : List Branch) (cs : List Cert),
      checkBranches bs cs = true →
      ∀ b ∈ bs, ∃ c, Clever.Flow.Linear.check b.hyps c = true
  | [], [], _, _, h => by cases h
  | b :: bs, c :: cs, hc, b', hb' => by
    simp only [checkBranches, Bool.and_eq_true] at hc
    simp only [List.mem_cons] at hb'
    rcases hb' with rfl | hb'
    · exact ⟨c, hc.1⟩
    · exact checkBranches_sound bs cs hc.2 b' hb'
  | [], _ :: _, hc, _, _ => by cases hc
  | _ :: _, [], hc, _, _ => by cases hc

/-- Check a linear arithmetic refutation certificate for `claim`. -/
def checkLinear (claim : Tm .bool) (cert : LinearCert) : Bool :=
  let c := liftIteConj 2048 8 claim
  if negBranchCountUpTo cert.length c > cert.length then false
  else checkBranches (negBranchesCore c) cert

/-- Soundness of `checkLinear`: an accepted certificate proves `Valid claim`. -/
theorem checkLinear_sound (claim : Tm .bool) (cert : LinearCert)
    (h : checkLinear claim cert = true) : Valid claim := by
  intro A
  exact Classical.byContradiction fun hne => by
    unfold checkLinear at h
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨b, hb, _, hsat⟩ := negBranches_complete claim A hne
      obtain ⟨c, hc⟩ := checkBranches_sound (negBranches claim) cert h b hb
      exact Clever.Flow.Linear.check_sound b.hyps c (evalAtoms b.atoms A) hc hsat

/-! ## Untrusted certificate producer (uses `Clever.Flow.Linear.Search`) -/

/-- Convert a dense `Fact` into a sparse `LFact` for `Linear.Search`. -/
private def factToLFact (f : Fact) : Clever.Flow.Linear.LFact :=
  let rec go (k : Nat) : List Int → List (Nat × Int)
    | [] => []
    | c :: cs => if c == 0 then go (k + 1) cs else (k, c) :: go (k + 1) cs
  ⟨{ terms := go 0 f.coeffs, const := -f.bound }⟩

/-- Untrusted Fourier–Motzkin search that eliminates non-quotient/carry atoms before
integer-scaled quotient/carry/borrow atoms so GCD tightening fires on `2^w · c` and `d · q`. -/
private def AtomDef.isDivisorAtom : AtomDef → Bool
  | .addCarry .. | .subBorrow .. | .mulQuot .. | .divQuot .. | .truncQuot .. | .prodQuot ..
  | .zeroFlag .. | .extQuot .. => true
  | .tm .. | .remAtom .. | .truncRem .. | .prod .. => false

private partial def searchOrdered (atoms : List AtomDef) (hyps : Array Clever.Flow.Linear.LFact)
    (lim : Clever.Flow.Linear.Limits := {}) : Clever.Flow.Linear.Outcome := Id.run do
  let mut rows : Array Clever.Flow.Linear.Row := #[]
  let mut active : Array Nat := #[]
  let mut seen : Std.HashSet Clever.Flow.Linear.Lin := {}
  for h : k in [0:hyps.size] do
    let (rs, i) := Clever.Flow.Linear.pushRow rows { lin := hyps[k].lin, d := .hyp k }
    rows := rs
    let l := rows[i]!.lin
    if Clever.Flow.Linear.isContra l then return .refuted rows i
    if Clever.Flow.Linear.isTrivial l || seen.contains l then continue
    seen := seen.insert l
    active := active.push i
  for _ in [0:lim.elim] do
    let mut counts : Std.HashMap Nat (Nat × Nat) := {}
    for i in active do
      for (x, c) in rows[i]!.lin.terms do
        let (p, n) := counts.getD x (0, 0)
        counts := counts.insert x (if c > 0 then (p + 1, n) else (p, n + 1))
    if counts.isEmpty then return .unknown false
    -- Prioritize eliminating regular atoms (tier 0) before carry/borrow/quotient atoms (tier 1)
    let best := counts.fold (fun (acc : Option (Nat × Nat × Nat)) x (p, n) =>
      let tier := match atoms[x]? with
        | some d => if d.isDivisorAtom then 1 else 0
        | none => 0
      let cost := p * n
      match acc with
      | none => some (x, tier, cost)
      | some (y, yt, cy) =>
        if tier < yt || (tier == yt && (cost < cy || (cost == cy && x < y))) then
          some (x, tier, cost)
        else acc) none
    let some (x, _, _) := best | return .unknown false
    let mut next : Array Nat := #[]
    let mut pos : Array Nat := #[]
    let mut neg : Array Nat := #[]
    for i in active do
      let c := rows[i]!.lin.coeff x
      if c > 0 then pos := pos.push i
      else if c < 0 then neg := neg.push i
      else next := next.push i
    for p in pos do
      for n in neg do
        let cp := rows[p]!.lin.coeff x
        let cn := -(rows[n]!.lin.coeff x)
        let g : Int := Nat.gcd cp.natAbs cn.natAbs
        let a := cn / g
        let b := cp / g
        let lin := rows[p]!.lin.scale a + rows[n]!.lin.scale b
        let (rs, i) := Clever.Flow.Linear.pushRow rows { lin, d := .comb a p b n }
        rows := rs
        let l := rows[i]!.lin
        if Clever.Flow.Linear.isContra l then return .refuted rows i
        if rows.size > lim.rows then return .unknown true
        if Clever.Flow.Linear.isTrivial l || seen.contains l then continue
        seen := seen.insert l
        next := next.push i
    active := next
    if active.isEmpty then return .unknown false
  return .unknown true

/-- Search for a Farkas certificate refuting one branch (checked before it is returned).
When the branch contains carry/borrow/quotient divisor atoms, run the fast flat-array tiered
search first so 0/1 carries pin immediately and GCD tightening fires before fallback. -/
def proveBranch? (b : Branch) (lim : Clever.Flow.Linear.Limits := {}) : Option Cert :=
  let lfacts := (b.hyps.map factToLFact).toArray
  let tryOutcome (out : Clever.Flow.Linear.Outcome) : Option Cert :=
    match out with
    | .refuted rows last =>
      let cert := Clever.Flow.Linear.extractCert rows last
      if Clever.Flow.Linear.check b.hyps cert then some cert else none
    | .unknown _ => none
  let hasDiv := b.atoms.any AtomDef.isDivisorAtom
  if hasDiv then
    let tiers : Array Nat := (b.atoms.map fun d => if d.isDivisorAtom then 1 else 0).toArray
    match Clever.Flow.Linear.searchTiered lfacts tiers lim with
    | .refuted rows last =>
      let cert := Clever.Flow.Linear.extractCert rows last
      if Clever.Flow.Linear.check b.hyps cert then some cert else none
    | .unknown false =>
      -- Exhausted with dominance: retry once with small budget without dominance (for rare integer cases)
      tryOutcome (Clever.Flow.Linear.searchTiered lfacts tiers { lim with rows := min lim.rows 256 } false)
    | .unknown true =>
      tryOutcome (Clever.Flow.Linear.search lfacts { lim with rows := min lim.rows 512 })
  else
    tryOutcome (Clever.Flow.Linear.search lfacts lim)

/-- Default maximum negated branches `proveLinear?` / `proveNonlinear?` will materialize before
declining. Speculative callers (`fastBV?`, `Rec.bvClose`) pass a smaller limit so branch-heavy
Boolean/`ite` goals go directly to bit-blasting (`bv`) without exponential DNF expansion. -/
def defaultMaxLinearBranches : Nat := 256

/-- Search for a verified `LinearCert` refuting `claim`, or `none` if any branch is not refuted
or if `claim` expands to more than `maxBranches` negated branches.
Every branch certificate is already checked by `Clever.Flow.Linear.check` inside `proveBranch?`. -/
def proveLinear? (claim : Tm .bool) (lim : Clever.Flow.Linear.Limits := {})
    (maxBranches : Nat := defaultMaxLinearBranches) : Option LinearCert := do
  let bs ← negBranchesBounded? 4096 maxBranches claim
  bs.mapM fun b => proveBranch? b lim

end Clever.Kernel
