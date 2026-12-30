import Clever.Kernel.Term
import Clever.Kernel.Rules
import Clever.Flow.Linear.Cert
import Clever.Flow.Linear.CertProofs
import Clever.Flow.Linear.Fact
import Clever.Flow.Linear.Search


/-!
# Clever.Kernel.LinearBase — linear expressions, atoms and branches of `linear`

The data of the verified linear-arithmetic rule (`Clever/Kernel/Linear.lean`): dense linear
expressions over numbered atoms (`LExpr`), what each atom means under an assignment
(`AtomDef`), conjunctive branches of facts (`Branch`), and the word-arithmetic helpers with
constant operands (`addDivRem`, `addMulConst`, `addWrapAdd`, `addWrapSub`), each with its
soundness lemma. Zero `sorry`; standard Lean axioms only.
-/

namespace Clever.Kernel

open Clever.Flow.Linear (Atom Fact evalRow addRow scaleRow Cert)

/-! ## Dense linear expressions over numbered atoms -/

/-- `Σ coeffs[k] · xₖ + const` over `Int`. -/
structure LExpr where
  coeffs : List Int := []
  const  : Int := 0
  deriving Repr, BEq, Inhabited

def LExpr.eval (ν : Atom → Int) (e : LExpr) : Int :=
  evalRow ν 0 e.coeffs + e.const

def LExpr.ofInt (c : Int) : LExpr := { coeffs := [], const := c }

def LExpr.atom (k : Nat) : LExpr := { coeffs := List.replicate k 0 ++ [1], const := 0 }

def LExpr.add (a b : LExpr) : LExpr :=
  { coeffs := addRow a.coeffs b.coeffs, const := a.const + b.const }

def LExpr.scale (c : Int) (a : LExpr) : LExpr :=
  { coeffs := scaleRow c a.coeffs, const := c * a.const }

def LExpr.sub (a b : LExpr) : LExpr := a.add (b.scale (-1))

/-- `a ≤ b` as a dense `Fact`. -/
def LExpr.le (a b : LExpr) : Fact :=
  let d := a.sub b
  { coeffs := d.coeffs, bound := -d.const }

/-- `a < b` (over `Int`, `a + 1 ≤ b`) as a dense `Fact`. -/
def LExpr.lt (a b : LExpr) : Fact :=
  let d := a.sub b
  { coeffs := d.coeffs, bound := -d.const - 1 }

/-- `a = b` as two inequalities `a ≤ b` and `b ≤ a`. -/
def LExpr.eqFacts (a b : LExpr) : List Fact := [LExpr.le a b, LExpr.le b a]

private theorem evalRow_replicate_zero (ν : Atom → Int) :
    ∀ (k n : Nat), evalRow ν k (List.replicate n 0 ++ [1]) = ν (k + n)
  | k, 0 => by simp [evalRow]
  | k, n + 1 => by
    simp only [List.replicate_succ, List.cons_append, evalRow, Int.zero_mul, Int.zero_add,
      evalRow_replicate_zero ν (k + 1) n]
    rw [show k + 1 + n = k + (n + 1) by omega]

theorem LExpr.eval_ofInt (ν : Atom → Int) (c : Int) : (LExpr.ofInt c).eval ν = c := by
  simp [LExpr.eval, LExpr.ofInt, evalRow]

theorem LExpr.eval_atom (ν : Atom → Int) (k : Nat) : (LExpr.atom k).eval ν = ν k := by
  simp [LExpr.eval, LExpr.atom, evalRow_replicate_zero]

theorem LExpr.eval_add (ν : Atom → Int) (a b : LExpr) :
    (a.add b).eval ν = a.eval ν + b.eval ν := by
  simp only [LExpr.eval, LExpr.add, Clever.Flow.Linear.evalRow_addRow]
  omega

theorem LExpr.eval_scale (ν : Atom → Int) (c : Int) (a : LExpr) :
    (a.scale c).eval ν = c * a.eval ν := by
  simp only [LExpr.eval, LExpr.scale, Clever.Flow.Linear.evalRow_scaleRow, Int.mul_add]

theorem LExpr.eval_sub (ν : Atom → Int) (a b : LExpr) :
    (a.sub b).eval ν = a.eval ν - b.eval ν := by
  simp only [LExpr.sub, LExpr.eval_add, LExpr.eval_scale]
  omega

theorem LExpr.le_holds (ν : Atom → Int) (a b : LExpr) :
    (LExpr.le a b).holds ν ↔ a.eval ν ≤ b.eval ν := by
  simp only [Fact.holds, LExpr.le]
  have h := LExpr.eval_sub ν a b
  simp only [LExpr.eval] at h ⊢
  omega

theorem LExpr.lt_holds (ν : Atom → Int) (a b : LExpr) :
    (LExpr.lt a b).holds ν ↔ a.eval ν < b.eval ν := by
  simp only [Fact.holds, LExpr.lt]
  have h := LExpr.eval_sub ν a b
  simp only [LExpr.eval] at h ⊢
  omega

/-! ## Atoms and branch state -/

/-- Exact integer meaning of each atom under an assignment `A : Env`. -/
inductive AtomDef where
  /-- Unsigned value of a `w`-bit term: `(val A t).toNat`. -/
  | tm (w : Nat) (t : Tm (.bv w))
  /-- Carry bit of `a + b` at width `w`: `((val A a).toNat + (val A b).toNat) / 2^w ∈ {0, 1}`. -/
  | addCarry (w : Nat) (a b : Tm (.bv w))
  /-- Borrow bit of `a - b` at width `w`: `1` if `a < b` else `0`. -/
  | subBorrow (w : Nat) (a b : Tm (.bv w))
  /-- Wrap quotient of `k * a` at width `w`: `(k * (val A a).toNat) / 2^w`. -/
  | mulQuot (w k : Nat) (a : Tm (.bv w))
  /-- Quotient of `a / k` (for `k > 0`): `(val A a).toNat / k`. -/
  | divQuot (w : Nat) (a : Tm (.bv w)) (k : Nat)
  /-- Remainder of `a % k` (for `k > 0`): `(val A a).toNat % k`. -/
  | remAtom (w : Nat) (a : Tm (.bv w)) (k : Nat)
  /-- Quotient for truncating `w`-bit `a` to `v` bits (`v < w`): `(val A a).toNat / 2^v`. -/
  | truncQuot (w v : Nat) (a : Tm (.bv w))
  /-- Remainder for truncating `w`-bit `a` to `v` bits: `(val A a).toNat % 2^v`. -/
  | truncRem (w v : Nat) (a : Tm (.bv w))
  /-- Exact (unbounded) integer product of two atoms' values (`nlinarith`, var × var). -/
  | prod (a b : AtomDef)
  /-- Wrap quotient of a variable product at width `w`: `(a · b) / 2^w` (values of `a`, `b`). -/
  | prodQuot (w : Nat) (a b : AtomDef)
  /-- `1` when the `w`-bit divisor `y` is zero, else `0` (big-M split of variable `/` and `%`). -/
  | zeroFlag (w : Nat) (y : Tm (.bv w))
  /-- High quotient of a bit extraction: `(val A a).toNat / 2^lo / 2^len`. -/
  | extQuot (w lo len : Nat) (a : Tm (.bv w))
  deriving Repr, DecidableEq

def AtomDef.eval (A : Env) : AtomDef → Int
  | .tm _ t => ((val A t).toNat : Int)
  | .addCarry w a b => ((((val A a).toNat + (val A b).toNat) / 2 ^ w : Nat) : Int)
  | .subBorrow _ a b => if (val A a).toNat < (val A b).toNat then 1 else 0
  | .mulQuot w k a => (((k * (val A a).toNat) / 2 ^ w : Nat) : Int)
  | .divQuot _ a k => (((val A a).toNat / k : Nat) : Int)
  | .remAtom _ a k => (((val A a).toNat % k : Nat) : Int)
  | .truncQuot _ v a => (((val A a).toNat / 2 ^ v : Nat) : Int)
  | .truncRem _ v a => (((val A a).toNat % 2 ^ v : Nat) : Int)
  | .prod a b => a.eval A * b.eval A
  | .prodQuot w a b => (a.eval A * b.eval A) / ((2 ^ w : Nat) : Int)
  | .zeroFlag _ y => if (val A y).toNat = 0 then 1 else 0
  | .extQuot _ lo len a => (((val A a).toNat / 2 ^ lo / 2 ^ len : Nat) : Int)

def evalAtoms (atoms : List AtomDef) (A : Env) (k : Atom) : Int :=
  match atoms[k]? with
  | some d => d.eval A
  | none => 0

/-- A conjunctive branch: atom definitions and linear inequalities guaranteed to hold on it. -/
structure Branch where
  atoms : List AtomDef := []
  hyps  : List Fact := []
  deriving Repr, Inhabited

/-- Every coefficient list in `cs` only references atoms `< n`. -/
def rowBounded (n : Nat) (cs : List Int) : Prop := cs.length ≤ n

theorem rowBounded_mono {n m : Nat} (h : n ≤ m) {cs : List Int} (hb : rowBounded n cs) :
    rowBounded m cs := Nat.le_trans hb h

theorem rowBounded_addRow {n : Nat} :
    ∀ {xs ys : List Int}, rowBounded n xs → rowBounded n ys → rowBounded n (addRow xs ys)
  | [], _, _, hy => hy
  | _ :: _, [], hx, _ => hx
  | _ :: xs, _ :: ys, hx, hy => by
    cases n with
    | zero => simp [rowBounded] at hx
    | succ n =>
      simp only [rowBounded, List.length_cons, Nat.succ_le_succ_iff] at hx hy ⊢
      simp only [addRow, List.length_cons, Nat.succ_le_succ_iff]
      exact rowBounded_addRow hx hy

theorem rowBounded_scaleRow {n : Nat} {c : Int} {xs : List Int} (hx : rowBounded n xs) :
    rowBounded n (scaleRow c xs) := by
  simpa [rowBounded, scaleRow] using hx

def LExpr.bounded (n : Nat) (e : LExpr) : Prop := rowBounded n e.coeffs
def factBounded (n : Nat) (f : Fact) : Prop := rowBounded n f.coeffs
def Branch.wf (b : Branch) : Prop := ∀ f ∈ b.hyps, factBounded b.atoms.length f

theorem evalRow_prefix (atoms extra : List AtomDef) (A : Env) :
    ∀ (k : Nat) (cs : List Int), k + cs.length ≤ atoms.length →
      evalRow (evalAtoms (atoms ++ extra) A) k cs = evalRow (evalAtoms atoms A) k cs
  | _, [], _ => rfl
  | k, c :: cs, h => by
    have hk : k < atoms.length := by simp at h; omega
    have hcs : (k + 1) + cs.length ≤ atoms.length := by simp at h; omega
    simp only [evalRow, evalRow_prefix atoms extra A (k + 1) cs hcs]
    simp only [evalAtoms, List.getElem?_append_left hk]

theorem LExpr.eval_prefix (atoms extra : List AtomDef) (A : Env) (e : LExpr)
    (hb : e.bounded atoms.length) :
    e.eval (evalAtoms (atoms ++ extra) A) = e.eval (evalAtoms atoms A) := by
  simp only [LExpr.eval]
  rw [evalRow_prefix atoms extra A 0 e.coeffs (by simpa [LExpr.bounded, rowBounded] using hb)]

theorem fact_holds_prefix (atoms extra : List AtomDef) (A : Env) (f : Fact)
    (hb : factBounded atoms.length f) :
    f.holds (evalAtoms (atoms ++ extra) A) ↔ f.holds (evalAtoms atoms A) := by
  simp only [Fact.holds]
  rw [evalRow_prefix atoms extra A 0 f.coeffs (by simpa [factBounded, rowBounded] using hb)]

theorem LExpr.bounded_ofInt (n : Nat) (c : Int) : (LExpr.ofInt c).bounded n := by
  simp [LExpr.bounded, LExpr.ofInt, rowBounded]

theorem LExpr.bounded_atom {n k : Nat} (hk : k < n) : (LExpr.atom k).bounded n := by
  simp [LExpr.bounded, LExpr.atom, rowBounded]; omega

theorem LExpr.bounded_add {n : Nat} {a b : LExpr} (ha : a.bounded n) (hb : b.bounded n) :
    (a.add b).bounded n := rowBounded_addRow ha hb

theorem LExpr.bounded_scale {n : Nat} {c : Int} {a : LExpr} (ha : a.bounded n) :
    (a.scale c).bounded n := rowBounded_scaleRow ha

theorem LExpr.bounded_sub {n : Nat} {a b : LExpr} (ha : a.bounded n) (hb : b.bounded n) :
    (a.sub b).bounded n := LExpr.bounded_add ha (LExpr.bounded_scale hb)

theorem LExpr.bounded_le {n : Nat} {a b : LExpr} (ha : a.bounded n) (hb : b.bounded n) :
    factBounded n (LExpr.le a b) := LExpr.bounded_sub ha hb

theorem LExpr.bounded_lt {n : Nat} {a b : LExpr} (ha : a.bounded n) (hb : b.bounded n) :
    factBounded n (LExpr.lt a b) := LExpr.bounded_sub ha hb

/-- Branch validity under `A`: every hypothesis in `b.hyps` holds for `evalAtoms b.atoms A`. -/
def Branch.sat (b : Branch) (A : Env) : Prop :=
  ∀ f ∈ b.hyps, f.holds (evalAtoms b.atoms A)

/-- Append a new atom `d` to branch `b`, returning its index and the updated branch. -/
def Branch.addAtom (b : Branch) (d : AtomDef) : Nat × Branch :=
  (b.atoms.length, { b with atoms := b.atoms ++ [d] })

/-- Append a linear hypothesis `f` to branch `b`. -/
def Branch.addHyp (b : Branch) (f : Fact) : Branch :=
  { b with hyps := b.hyps ++ [f] }

def Branch.addHyps (b : Branch) (fs : List Fact) : Branch :=
  { b with hyps := b.hyps ++ fs }

theorem Branch.addAtom_spec (b : Branch) (d : AtomDef) (A : Env)
    (hwf : b.wf) (hsat : b.sat A) :
    let (k, b') := b.addAtom d
    k = b.atoms.length ∧
    b'.atoms = b.atoms ++ [d] ∧
    b'.wf ∧
    b'.sat A ∧
    evalAtoms b'.atoms A k = d.eval A := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro f hf
    exact rowBounded_mono (by simp only [List.length_append, List.length_singleton]; omega) (hwf f hf)
  · intro f hf
    exact (fact_holds_prefix b.atoms [d] A f (hwf f hf)).2 (hsat f hf)
  · simp [evalAtoms]

theorem Branch.addHyps_spec (b : Branch) (fs : List Fact) (A : Env)
    (hwf : b.wf) (hsat : b.sat A)
    (hf_wf : ∀ f ∈ fs, factBounded b.atoms.length f)
    (hf_sat : ∀ f ∈ fs, f.holds (evalAtoms b.atoms A)) :
    (b.addHyps fs).wf ∧ (b.addHyps fs).sat A := by
  constructor
  · intro f hf
    simp only [Branch.addHyps, List.mem_append] at hf
    rcases hf with hf | hf
    · exact hwf f hf
    · exact hf_wf f hf
  · intro f hf
    simp only [Branch.addHyps, List.mem_append] at hf
    rcases hf with hf | hf
    · exact hsat f hf
    · exact hf_sat f hf

def AtomDef.beq : AtomDef → AtomDef → Bool
  | .tm w1 t1, .tm w2 t2 => if h : w1 = w2 then (h ▸ t1) == t2 else false
  | _, _ => false

theorem AtomDef.beq_tm_true {w : Nat} {t : Tm (.bv w)} :
    ∀ {d : AtomDef}, d.beq (.tm w t) = true → d = .tm w t
  | .tm w1 t1, h => by
    simp only [AtomDef.beq] at h
    split at h
    · rename_i hw; subst hw
      simp only [beq_iff_eq] at h; subst h; rfl
    · cases h
  | .addCarry .., h | .subBorrow .., h | .mulQuot .., h | .divQuot .., h
  | .remAtom .., h | .truncQuot .., h | .truncRem .., h | .prod .., h | .prodQuot .., h
  | .zeroFlag .., h | .extQuot .., h => by simp [AtomDef.beq] at h

/-- Add an opaque `w`-bit term atom `t` (reusing its index if already interned), together
with its range `[0, 2^w - 1]` when newly added. -/
def Branch.addTmAtom (b : Branch) (w : Nat) (t : Tm (.bv w)) : LExpr × Branch :=
  match b.atoms.findIdx? (fun d => d.beq (.tm w t)) with
  | some k => (LExpr.atom k, b)
  | none =>
    let (k, b1) := b.addAtom (.tm w t)
    let e := LExpr.atom k
    let b2 := b1.addHyps [LExpr.le (LExpr.ofInt 0) e, LExpr.le e (LExpr.ofInt ((2 ^ w : Nat) - 1))]
    (e, b2)

theorem Branch.addTmAtom_spec (b : Branch) (w : Nat) (t : Tm (.bv w)) (A : Env)
    (hwf : b.wf) (hsat : b.sat A) :
    let (e, b') := b.addTmAtom w t
    (∃ extra, b'.atoms = b.atoms ++ extra) ∧
    b'.wf ∧
    b'.sat A ∧
    e.bounded b'.atoms.length ∧
    e.eval (evalAtoms b'.atoms A) = ((val A t).toNat : Int) := by
  unfold Branch.addTmAtom
  cases hk : b.atoms.findIdx? (fun d => d.beq (.tm w t)) with
  | some k =>
    have hlt : k < b.atoms.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hk).1
    have hpred := (List.findIdx?_eq_some_iff_getElem.mp hk).2.1
    have hget : b.atoms[k]? = some (.tm w t) := by
      rw [List.getElem?_eq_getElem hlt]
      exact congrArg some (AtomDef.beq_tm_true hpred)
    refine ⟨⟨[], by simp⟩, hwf, hsat, LExpr.bounded_atom hlt, ?_⟩
    simp [LExpr.eval_atom, evalAtoms, hget, AtomDef.eval]
  | none =>
    simp only [Branch.addAtom]
    have hw1 : ({ atoms := b.atoms ++ [AtomDef.tm w t], hyps := b.hyps } : Branch).wf :=
      fun f hf => rowBounded_mono (by simp only [List.length_append, List.length_singleton]; omega) (hwf f hf)
    have hs1 : ({ atoms := b.atoms ++ [AtomDef.tm w t], hyps := b.hyps } : Branch).sat A :=
      fun f hf => (fact_holds_prefix b.atoms [AtomDef.tm w t] A f (hwf f hf)).2 (hsat f hf)
    have hk_lt : b.atoms.length < (b.atoms ++ [AtomDef.tm w t]).length := by simp
    have hb_e : (LExpr.atom b.atoms.length).bounded (b.atoms ++ [AtomDef.tm w t]).length :=
      LExpr.bounded_atom hk_lt
    have hv : (LExpr.atom b.atoms.length).eval (evalAtoms (b.atoms ++ [AtomDef.tm w t]) A) =
        ((val A t).toNat : Int) := by
      simp [LExpr.eval_atom, evalAtoms, AtomDef.eval]
    have hlt := (val A t).isLt
    let fs := [LExpr.le (LExpr.ofInt 0) (LExpr.atom b.atoms.length),
      LExpr.le (LExpr.atom b.atoms.length) (LExpr.ofInt ((2 ^ w : Nat) - 1))]
    have hhyps := Branch.addHyps_spec { atoms := b.atoms ++ [AtomDef.tm w t], hyps := b.hyps } fs A hw1 hs1 (by
      intro f hf; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact LExpr.bounded_le (LExpr.bounded_ofInt _ _) hb_e
      · exact LExpr.bounded_le hb_e (LExpr.bounded_ofInt _ _)) (by
      intro f hf; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · rw [LExpr.le_holds, LExpr.eval_ofInt, hv]; omega
      · rw [LExpr.le_holds, LExpr.eval_ofInt, hv]; omega)
    exact ⟨⟨[AtomDef.tm w t], rfl⟩, hhyps.1, hhyps.2, hb_e, hv⟩

/-! ## Extracting linear expressions from `Tm (.bv w)` -/

/-- Check whether `n` is `2^k - 1` (a low-bit mask), returning `some (2^k)` if so. -/
def maskModulus? (n : Nat) : Option Nat :=
  let m := n + 1
  if m > 0 && (m &&& (m - 1)) == 0 then some m else none

/-- Helper: add a division-with-remainder relation `ea = d * eq + er, 0 ≤ eq, 0 ≤ er ≤ d - 1`
where `d > 0`, returning `(eq, er, b')`. Reuses existing atoms if both `qDef` and `rDef` are
already interned in `b`. -/
def addDivRem (b : Branch) (ea : LExpr) (d : Nat) (qDef rDef : AtomDef) : LExpr × LExpr × Branch :=
  match b.atoms.findIdx? (fun x => decide (x = qDef)), b.atoms.findIdx? (fun x => decide (x = rDef)) with
  | some kq, some kr => (LExpr.atom kq, LExpr.atom kr, b)
  | _, _ =>
    let (kq, b1) := b.addAtom qDef
    let (kr, b2) := b1.addAtom rDef
    let eq := LExpr.atom kq
    let er := LExpr.atom kr
    let b3 := b2.addHyps (
      LExpr.eqFacts ea ((eq.scale (d : Int)).add er) ++
      [LExpr.le (LExpr.ofInt 0) eq,
       LExpr.le (LExpr.ofInt 0) er,
       LExpr.le er (LExpr.ofInt ((d : Int) - 1))])
    (eq, er, b3)

theorem addDivRem_spec (A : Env) (b : Branch) (ea : LExpr) (n d : Nat) (hd : 0 < d)
    (qDef rDef : AtomDef)
    (hwf : b.wf) (hsat : b.sat A)
    (hea_b : ea.bounded b.atoms.length)
    (hea_v : ea.eval (evalAtoms b.atoms A) = (n : Int))
    (hq_def : qDef.eval A = ((n / d : Nat) : Int))
    (hr_def : rDef.eval A = ((n % d : Nat) : Int)) :
    (∃ extra, (addDivRem b ea d qDef rDef).2.2.atoms = b.atoms ++ extra) ∧
    (addDivRem b ea d qDef rDef).2.2.wf ∧
    (addDivRem b ea d qDef rDef).2.2.sat A ∧
    (addDivRem b ea d qDef rDef).1.bounded (addDivRem b ea d qDef rDef).2.2.atoms.length ∧
    (addDivRem b ea d qDef rDef).2.1.bounded (addDivRem b ea d qDef rDef).2.2.atoms.length ∧
    (addDivRem b ea d qDef rDef).1.eval (evalAtoms (addDivRem b ea d qDef rDef).2.2.atoms A) = ((n / d : Nat) : Int) ∧
    (addDivRem b ea d qDef rDef).2.1.eval (evalAtoms (addDivRem b ea d qDef rDef).2.2.atoms A) = ((n % d : Nat) : Int) := by
  have hfresh :
      let (kq, b1) := b.addAtom qDef
      let (kr, b2) := b1.addAtom rDef
      let eq := LExpr.atom kq
      let er := LExpr.atom kr
      let b3 := b2.addHyps (
        LExpr.eqFacts ea ((eq.scale (d : Int)).add er) ++
        [LExpr.le (LExpr.ofInt 0) eq,
         LExpr.le (LExpr.ofInt 0) er,
         LExpr.le er (LExpr.ofInt ((d : Int) - 1))])
      (∃ extra, b3.atoms = b.atoms ++ extra) ∧ b3.wf ∧ b3.sat A ∧
      eq.bounded b3.atoms.length ∧ er.bounded b3.atoms.length ∧
      eq.eval (evalAtoms b3.atoms A) = ((n / d : Nat) : Int) ∧
      er.eval (evalAtoms b3.atoms A) = ((n % d : Nat) : Int) := by
    simp only [Branch.addAtom, Branch.addHyps]
    have hw1 : ({ atoms := b.atoms ++ [qDef], hyps := b.hyps } : Branch).wf :=
      fun f hf => rowBounded_mono (by simp only [List.length_append, List.length_singleton]; omega) (hwf f hf)
    have hs1 : ({ atoms := b.atoms ++ [qDef], hyps := b.hyps } : Branch).sat A :=
      fun f hf => (fact_holds_prefix b.atoms [qDef] A f (hwf f hf)).2 (hsat f hf)
    have hw2 : ({ atoms := b.atoms ++ [qDef] ++ [rDef], hyps := b.hyps } : Branch).wf :=
      fun f hf => rowBounded_mono (by simp only [List.length_append, List.length_singleton]; omega) (hw1 f hf)
    have hs2 : ({ atoms := b.atoms ++ [qDef] ++ [rDef], hyps := b.hyps } : Branch).sat A :=
      fun f hf => (fact_holds_prefix (b.atoms ++ [qDef]) [rDef] A f (hw1 f hf)).2 (hs1 f hf)
    have hcat : b.atoms ++ [qDef] ++ [rDef] = b.atoms ++ [qDef, rDef] := by simp [List.append_assoc]
    have hlen : (b.atoms ++ [qDef] ++ [rDef]).length = b.atoms.length + 2 := by simp
    have hea_b' : ea.bounded (b.atoms ++ [qDef] ++ [rDef]).length :=
      rowBounded_mono (by omega) hea_b
    have heq_b : (LExpr.atom b.atoms.length).bounded (b.atoms ++ [qDef] ++ [rDef]).length :=
      LExpr.bounded_atom (by omega)
    have her_b : (LExpr.atom (b.atoms ++ [qDef]).length).bounded (b.atoms ++ [qDef] ++ [rDef]).length :=
      LExpr.bounded_atom (by simp)
    have hea_v' : ea.eval (evalAtoms (b.atoms ++ [qDef] ++ [rDef]) A) = (n : Int) := by
      rw [hcat, LExpr.eval_prefix b.atoms [qDef, rDef] A ea hea_b, hea_v]
    have hq_v : (LExpr.atom b.atoms.length).eval (evalAtoms (b.atoms ++ [qDef] ++ [rDef]) A) =
        ((n / d : Nat) : Int) := by
      rw [LExpr.eval_atom, hcat, evalAtoms, List.getElem?_append_right (Nat.le_refl _)]
      simp [hq_def]
    have hr_v : (LExpr.atom (b.atoms ++ [qDef]).length).eval (evalAtoms (b.atoms ++ [qDef] ++ [rDef]) A) =
        ((n % d : Nat) : Int) := by
      rw [LExpr.eval_atom, evalAtoms, List.getElem?_append_right (Nat.le_refl _)]
      simp [hr_def]
    have hdiv := Nat.div_add_mod n d
    have hmod_lt := Nat.mod_lt n hd
    have hmul : (d : Int) * ((n / d : Nat) : Int) = ((d * (n / d) : Nat) : Int) := by
      simp [Int.natCast_mul]
    let fs := LExpr.eqFacts ea (((LExpr.atom b.atoms.length).scale (d : Int)).add (LExpr.atom (b.atoms ++ [qDef]).length)) ++
      [LExpr.le (LExpr.ofInt 0) (LExpr.atom b.atoms.length),
       LExpr.le (LExpr.ofInt 0) (LExpr.atom (b.atoms ++ [qDef]).length),
       LExpr.le (LExpr.atom (b.atoms ++ [qDef]).length) (LExpr.ofInt ((d : Int) - 1))]
    have hhyps := Branch.addHyps_spec { atoms := b.atoms ++ [qDef] ++ [rDef], hyps := b.hyps } fs A hw2 hs2
      (by
        intro f hf
        simp only [fs, LExpr.eqFacts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with (rfl | rfl) | (rfl | rfl | rfl)
        · exact LExpr.bounded_le hea_b' (LExpr.bounded_add (LExpr.bounded_scale heq_b) her_b)
        · exact LExpr.bounded_le (LExpr.bounded_add (LExpr.bounded_scale heq_b) her_b) hea_b'
        · exact LExpr.bounded_le (LExpr.bounded_ofInt _ _) heq_b
        · exact LExpr.bounded_le (LExpr.bounded_ofInt _ _) her_b
        · exact LExpr.bounded_le her_b (LExpr.bounded_ofInt _ _))
      (by
        intro f hf
        simp only [fs, LExpr.eqFacts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with (rfl | rfl) | (rfl | rfl | rfl)
        · rw [LExpr.le_holds, LExpr.eval_add, LExpr.eval_scale, hea_v', hq_v, hr_v, hmul]; omega
        · rw [LExpr.le_holds, LExpr.eval_add, LExpr.eval_scale, hea_v', hq_v, hr_v, hmul]; omega
        · rw [LExpr.le_holds, LExpr.eval_ofInt, hq_v]; exact Int.natCast_nonneg _
        · rw [LExpr.le_holds, LExpr.eval_ofInt, hr_v]; exact Int.natCast_nonneg _
        · rw [LExpr.le_holds, LExpr.eval_ofInt, hr_v]; omega)
    exact ⟨⟨[qDef, rDef], hcat⟩, hhyps.1, hhyps.2, heq_b, her_b, hq_v, hr_v⟩
  unfold addDivRem
  cases hq : b.atoms.findIdx? (fun x => decide (x = qDef)) with
  | none => exact hfresh
  | some kq =>
    cases hr : b.atoms.findIdx? (fun x => decide (x = rDef)) with
    | none => exact hfresh
    | some kr =>
      have hq_lt : kq < b.atoms.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hq).1
      have hq_eq : b.atoms[kq] = qDef := of_decide_eq_true (List.findIdx?_eq_some_iff_getElem.mp hq).2.1
      have hr_lt : kr < b.atoms.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hr).1
      have hr_eq : b.atoms[kr] = rDef := of_decide_eq_true (List.findIdx?_eq_some_iff_getElem.mp hr).2.1
      refine ⟨⟨[], by simp⟩, hwf, hsat, LExpr.bounded_atom hq_lt, LExpr.bounded_atom hr_lt, ?_, ?_⟩
      · simp [LExpr.eval_atom, evalAtoms, List.getElem?_eq_getElem hq_lt, hq_eq, hq_def]
      · simp [LExpr.eval_atom, evalAtoms, List.getElem?_eq_getElem hr_lt, hr_eq, hr_def]

/-- Helper: add a constant multiplication modulo `2^w`: `res = km * ea - 2^w * eq`. Reuses the
quotient atom if already interned in `b`. -/
def addMulConst (b : Branch) (ea : LExpr) (w km : Nat) (x : Tm (.bv w)) : LExpr × Branch :=
  let M : Int := (2 ^ w : Nat)
  match b.atoms.findIdx? (fun d => decide (d = .mulQuot w km x)) with
  | some kq => ((ea.scale (km : Int)).sub ((LExpr.atom kq).scale M), b)
  | none =>
    let (kq, b1) := b.addAtom (.mulQuot w km x)
    let eq := LExpr.atom kq
    let res := (ea.scale (km : Int)).sub (eq.scale M)
    let b2 := b1.addHyps [
      LExpr.le (LExpr.ofInt 0) eq,
      LExpr.le (LExpr.ofInt 0) res,
      LExpr.le res (LExpr.ofInt (M - 1))]
    (res, b2)

theorem addMulConst_spec (A : Env) (b : Branch) (ea : LExpr) (w km : Nat) (x : Tm (.bv w))
    (hwf : b.wf) (hsat : b.sat A)
    (hea_b : ea.bounded b.atoms.length)
    (hea_v : ea.eval (evalAtoms b.atoms A) = ((val A x).toNat : Int)) :
    (∃ extra, (addMulConst b ea w km x).2.atoms = b.atoms ++ extra) ∧
    (addMulConst b ea w km x).2.wf ∧
    (addMulConst b ea w km x).2.sat A ∧
    (addMulConst b ea w km x).1.bounded (addMulConst b ea w km x).2.atoms.length ∧
    (addMulConst b ea w km x).1.eval (evalAtoms (addMulConst b ea w km x).2.atoms A) =
      ((km * (val A x).toNat % 2 ^ w : Nat) : Int) := by
  have hdiv := Nat.div_add_mod (km * (val A x).toNat) (2 ^ w)
  have hmod_lt := Nat.mod_lt (km * (val A x).toNat) (Nat.two_pow_pos w)
  have h1 : (km : Int) * ((val A x).toNat : Int) = ((km * (val A x).toNat : Nat) : Int) := by
    simp [Int.natCast_mul]
  have h2 : ((2 ^ w : Nat) : Int) * ((km * (val A x).toNat / 2 ^ w : Nat) : Int) =
      (((2 ^ w) * (km * (val A x).toNat / 2 ^ w) : Nat) : Int) := by
    simp [Int.natCast_mul]
  unfold addMulConst
  cases hk : b.atoms.findIdx? (fun d => decide (d = .mulQuot w km x)) with
  | some kq =>
    have hq_lt : kq < b.atoms.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hk).1
    have hq_eq : b.atoms[kq] = .mulQuot w km x := of_decide_eq_true (List.findIdx?_eq_some_iff_getElem.mp hk).2.1
    have heq_b : (LExpr.atom kq).bounded b.atoms.length := LExpr.bounded_atom hq_lt
    have heq_v : (LExpr.atom kq).eval (evalAtoms b.atoms A) =
        ((km * (val A x).toNat / 2 ^ w : Nat) : Int) := by
      simp [LExpr.eval_atom, evalAtoms, List.getElem?_eq_getElem hq_lt, hq_eq, AtomDef.eval]
    refine ⟨⟨[], by simp⟩, hwf, hsat,
      LExpr.bounded_sub (LExpr.bounded_scale hea_b) (LExpr.bounded_scale heq_b), ?_⟩
    simp only [LExpr.eval_sub, LExpr.eval_scale, hea_v, heq_v, h1, h2]; omega
  | none =>
    simp only [Branch.addAtom, Branch.addHyps]
    have hw1 : ({ atoms := b.atoms ++ [AtomDef.mulQuot w km x], hyps := b.hyps } : Branch).wf :=
      fun f hf => rowBounded_mono (by simp only [List.length_append, List.length_singleton]; omega) (hwf f hf)
    have hs1 : ({ atoms := b.atoms ++ [AtomDef.mulQuot w km x], hyps := b.hyps } : Branch).sat A :=
      fun f hf => (fact_holds_prefix b.atoms [AtomDef.mulQuot w km x] A f (hwf f hf)).2 (hsat f hf)
    have hlen : (b.atoms ++ [AtomDef.mulQuot w km x]).length = b.atoms.length + 1 := by simp
    have hea_b' : ea.bounded (b.atoms ++ [AtomDef.mulQuot w km x]).length :=
      rowBounded_mono (by omega) hea_b
    have heq_b : (LExpr.atom b.atoms.length).bounded (b.atoms ++ [AtomDef.mulQuot w km x]).length :=
      LExpr.bounded_atom (by omega)
    let res := (ea.scale (km : Int)).sub ((LExpr.atom b.atoms.length).scale ((2 ^ w : Nat) : Int))
    have hres_b : res.bounded (b.atoms ++ [AtomDef.mulQuot w km x]).length :=
      LExpr.bounded_sub (LExpr.bounded_scale hea_b') (LExpr.bounded_scale heq_b)
    have hea_v' : ea.eval (evalAtoms (b.atoms ++ [AtomDef.mulQuot w km x]) A) = ((val A x).toNat : Int) := by
      rw [LExpr.eval_prefix b.atoms [AtomDef.mulQuot w km x] A ea hea_b, hea_v]
    have heq_v : (LExpr.atom b.atoms.length).eval (evalAtoms (b.atoms ++ [AtomDef.mulQuot w km x]) A) =
        ((km * (val A x).toNat / 2 ^ w : Nat) : Int) := by
      rw [LExpr.eval_atom, evalAtoms, List.getElem?_append_right (Nat.le_refl _)]
      simp [AtomDef.eval]
    have hres_v : res.eval (evalAtoms (b.atoms ++ [AtomDef.mulQuot w km x]) A) =
        ((km * (val A x).toNat % 2 ^ w : Nat) : Int) := by
      simp only [res, LExpr.eval_sub, LExpr.eval_scale, hea_v', heq_v, h1, h2]; omega
    let fs := [LExpr.le (LExpr.ofInt 0) (LExpr.atom b.atoms.length),
      LExpr.le (LExpr.ofInt 0) res,
      LExpr.le res (LExpr.ofInt (((2 ^ w : Nat) : Int) - 1))]
    have hhyps := Branch.addHyps_spec { atoms := b.atoms ++ [AtomDef.mulQuot w km x], hyps := b.hyps } fs A hw1 hs1
      (by
        intro f hf; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · exact LExpr.bounded_le (LExpr.bounded_ofInt _ _) heq_b
        · exact LExpr.bounded_le (LExpr.bounded_ofInt _ _) hres_b
        · exact LExpr.bounded_le hres_b (LExpr.bounded_ofInt _ _))
      (by
        intro f hf; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · rw [LExpr.le_holds, LExpr.eval_ofInt, heq_v]; exact Int.natCast_nonneg _
        · rw [LExpr.le_holds, LExpr.eval_ofInt, hres_v]; exact Int.natCast_nonneg _
        · rw [LExpr.le_holds, LExpr.eval_ofInt, hres_v]; omega)
    exact ⟨⟨[AtomDef.mulQuot w km x], rfl⟩, hhyps.1, hhyps.2, hres_b, hres_v⟩

/-- Helper: add wrapping addition `res = ea + eb - 2^w * carry`. Reuses the carry atom if
already interned in `b`. -/
def addWrapAdd (b : Branch) (ea eb : LExpr) (w : Nat) (a b' : Tm (.bv w)) : LExpr × Branch :=
  let M : Int := (2 ^ w : Nat)
  match b.atoms.findIdx? (fun d => decide (d = .addCarry w a b')) with
  | some kc => ((ea.add eb).sub ((LExpr.atom kc).scale M), b)
  | none =>
    let (kc, b1) := b.addAtom (.addCarry w a b')
    let ec := LExpr.atom kc
    let res := (ea.add eb).sub (ec.scale M)
    let b2 := b1.addHyps [
      LExpr.le (LExpr.ofInt 0) ec,
      LExpr.le ec (LExpr.ofInt 1),
      LExpr.le (LExpr.ofInt 0) res,
      LExpr.le res (LExpr.ofInt (M - 1))]
    (res, b2)

theorem addWrapAdd_spec (A : Env) (b : Branch) (ea eb : LExpr) (w : Nat) (a b' : Tm (.bv w))
    (hwf : b.wf) (hsat : b.sat A)
    (hea_b : ea.bounded b.atoms.length) (heb_b : eb.bounded b.atoms.length)
    (hea_v : ea.eval (evalAtoms b.atoms A) = ((val A a).toNat : Int))
    (heb_v : eb.eval (evalAtoms b.atoms A) = ((val A b').toNat : Int)) :
    (∃ extra, (addWrapAdd b ea eb w a b').2.atoms = b.atoms ++ extra) ∧
    (addWrapAdd b ea eb w a b').2.wf ∧
    (addWrapAdd b ea eb w a b').2.sat A ∧
    (addWrapAdd b ea eb w a b').1.bounded (addWrapAdd b ea eb w a b').2.atoms.length ∧
    (addWrapAdd b ea eb w a b').1.eval (evalAtoms (addWrapAdd b ea eb w a b').2.atoms A) =
      (((val A a + val A b').toNat : Nat) : Int) := by
  have hlt_a := (val A a).isLt
  have hlt_b := (val A b').isLt
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  have hdiv := Nat.div_add_mod ((val A a).toNat + (val A b').toNat) (2 ^ w)
  have hmod_lt := Nat.mod_lt ((val A a).toNat + (val A b').toNat) hpos
  have hmul : ((2 ^ w : Nat) : Int) * ((((val A a).toNat + (val A b').toNat) / 2 ^ w : Nat) : Int) =
      (((2 ^ w) * (((val A a).toNat + (val A b').toNat) / 2 ^ w) : Nat) : Int) := by
    simp [Int.natCast_mul]
  unfold addWrapAdd
  cases hk : b.atoms.findIdx? (fun d => decide (d = .addCarry w a b')) with
  | some kc =>
    have hc_lt : kc < b.atoms.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hk).1
    have hc_eq : b.atoms[kc] = .addCarry w a b' := of_decide_eq_true (List.findIdx?_eq_some_iff_getElem.mp hk).2.1
    have hec_b : (LExpr.atom kc).bounded b.atoms.length := LExpr.bounded_atom hc_lt
    have hec_v : (LExpr.atom kc).eval (evalAtoms b.atoms A) =
        ((((val A a).toNat + (val A b').toNat) / 2 ^ w : Nat) : Int) := by
      simp [LExpr.eval_atom, evalAtoms, List.getElem?_eq_getElem hc_lt, hc_eq, AtomDef.eval]
    refine ⟨⟨[], by simp⟩, hwf, hsat,
      LExpr.bounded_sub (LExpr.bounded_add hea_b heb_b) (LExpr.bounded_scale hec_b), ?_⟩
    simp only [LExpr.eval_sub, LExpr.eval_add, LExpr.eval_scale, hea_v, heb_v, hec_v, hmul, BitVec.toNat_add]
    omega
  | none =>
    simp only [Branch.addAtom, Branch.addHyps]
    have hw1 : ({ atoms := b.atoms ++ [AtomDef.addCarry w a b'], hyps := b.hyps } : Branch).wf :=
      fun f hf => rowBounded_mono (by simp only [List.length_append, List.length_singleton]; omega) (hwf f hf)
    have hs1 : ({ atoms := b.atoms ++ [AtomDef.addCarry w a b'], hyps := b.hyps } : Branch).sat A :=
      fun f hf => (fact_holds_prefix b.atoms [AtomDef.addCarry w a b'] A f (hwf f hf)).2 (hsat f hf)
    have hlen : (b.atoms ++ [AtomDef.addCarry w a b']).length = b.atoms.length + 1 := by simp
    have hea_b' : ea.bounded (b.atoms ++ [AtomDef.addCarry w a b']).length := rowBounded_mono (by omega) hea_b
    have heb_b' : eb.bounded (b.atoms ++ [AtomDef.addCarry w a b']).length := rowBounded_mono (by omega) heb_b
    have hec_b : (LExpr.atom b.atoms.length).bounded (b.atoms ++ [AtomDef.addCarry w a b']).length :=
      LExpr.bounded_atom (by omega)
    let res := (ea.add eb).sub ((LExpr.atom b.atoms.length).scale ((2 ^ w : Nat) : Int))
    have hres_b : res.bounded (b.atoms ++ [AtomDef.addCarry w a b']).length :=
      LExpr.bounded_sub (LExpr.bounded_add hea_b' heb_b') (LExpr.bounded_scale hec_b)
    have hea_v' : ea.eval (evalAtoms (b.atoms ++ [AtomDef.addCarry w a b']) A) = ((val A a).toNat : Int) := by
      rw [LExpr.eval_prefix b.atoms [AtomDef.addCarry w a b'] A ea hea_b, hea_v]
    have heb_v' : eb.eval (evalAtoms (b.atoms ++ [AtomDef.addCarry w a b']) A) = ((val A b').toNat : Int) := by
      rw [LExpr.eval_prefix b.atoms [AtomDef.addCarry w a b'] A eb heb_b, heb_v]
    have hec_v : (LExpr.atom b.atoms.length).eval (evalAtoms (b.atoms ++ [AtomDef.addCarry w a b']) A) =
        ((((val A a).toNat + (val A b').toNat) / 2 ^ w : Nat) : Int) := by
      rw [LExpr.eval_atom, evalAtoms, List.getElem?_append_right (Nat.le_refl _)]
      simp [AtomDef.eval]
    have hres_v : res.eval (evalAtoms (b.atoms ++ [AtomDef.addCarry w a b']) A) =
        (((val A a + val A b').toNat : Nat) : Int) := by
      simp only [res, LExpr.eval_sub, LExpr.eval_add, LExpr.eval_scale, hea_v', heb_v', hec_v, hmul, BitVec.toNat_add]
      omega
    have hsum_lt := (val A a + val A b').isLt
    let fs := [LExpr.le (LExpr.ofInt 0) (LExpr.atom b.atoms.length),
      LExpr.le (LExpr.atom b.atoms.length) (LExpr.ofInt 1),
      LExpr.le (LExpr.ofInt 0) res,
      LExpr.le res (LExpr.ofInt (((2 ^ w : Nat) : Int) - 1))]
    have hhyps := Branch.addHyps_spec { atoms := b.atoms ++ [AtomDef.addCarry w a b'], hyps := b.hyps } fs A hw1 hs1
      (by
        intro f hf; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl
        · exact LExpr.bounded_le (LExpr.bounded_ofInt _ _) hec_b
        · exact LExpr.bounded_le hec_b (LExpr.bounded_ofInt _ _)
        · exact LExpr.bounded_le (LExpr.bounded_ofInt _ _) hres_b
        · exact LExpr.bounded_le hres_b (LExpr.bounded_ofInt _ _))
      (by
        intro f hf; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl
        · rw [LExpr.le_holds, LExpr.eval_ofInt, hec_v]; exact Int.natCast_nonneg _
        · rw [LExpr.le_holds, LExpr.eval_ofInt, hec_v]
          have hlt2 : ((val A a).toNat + (val A b').toNat) / 2 ^ w < 2 :=
            (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
          omega
        · rw [LExpr.le_holds, LExpr.eval_ofInt, hres_v]; exact Int.natCast_nonneg _
        · rw [LExpr.le_holds, LExpr.eval_ofInt, hres_v]; omega)
    exact ⟨⟨[AtomDef.addCarry w a b'], rfl⟩, hhyps.1, hhyps.2, hres_b, hres_v⟩

/-- Helper: add wrapping subtraction `res = ea - eb + 2^w * borrow`. Reuses the borrow atom if
already interned in `b`. -/
def addWrapSub (b : Branch) (ea eb : LExpr) (w : Nat) (a b' : Tm (.bv w)) : LExpr × Branch :=
  let M : Int := (2 ^ w : Nat)
  match b.atoms.findIdx? (fun d => decide (d = .subBorrow w a b')) with
  | some kb => ((ea.sub eb).add ((LExpr.atom kb).scale M), b)
  | none =>
    let (kb, b1) := b.addAtom (.subBorrow w a b')
    let ebw := LExpr.atom kb
    let res := (ea.sub eb).add (ebw.scale M)
    let b2 := b1.addHyps [
      LExpr.le (LExpr.ofInt 0) ebw,
      LExpr.le ebw (LExpr.ofInt 1),
      LExpr.le (LExpr.ofInt 0) res,
      LExpr.le res (LExpr.ofInt (M - 1))]
    (res, b2)

theorem addWrapSub_spec (A : Env) (b : Branch) (ea eb : LExpr) (w : Nat) (a b' : Tm (.bv w))
    (hwf : b.wf) (hsat : b.sat A)
    (hea_b : ea.bounded b.atoms.length) (heb_b : eb.bounded b.atoms.length)
    (hea_v : ea.eval (evalAtoms b.atoms A) = ((val A a).toNat : Int))
    (heb_v : eb.eval (evalAtoms b.atoms A) = ((val A b').toNat : Int)) :
    (∃ extra, (addWrapSub b ea eb w a b').2.atoms = b.atoms ++ extra) ∧
    (addWrapSub b ea eb w a b').2.wf ∧
    (addWrapSub b ea eb w a b').2.sat A ∧
    (addWrapSub b ea eb w a b').1.bounded (addWrapSub b ea eb w a b').2.atoms.length ∧
    (addWrapSub b ea eb w a b').1.eval (evalAtoms (addWrapSub b ea eb w a b').2.atoms A) =
      (((val A a - val A b').toNat : Nat) : Int) := by
  have hlt_a := (val A a).isLt
  have hlt_b := (val A b').isLt
  unfold addWrapSub
  cases hk : b.atoms.findIdx? (fun d => decide (d = .subBorrow w a b')) with
  | some kb =>
    have hb_lt : kb < b.atoms.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hk).1
    have hb_eq : b.atoms[kb] = .subBorrow w a b' := of_decide_eq_true (List.findIdx?_eq_some_iff_getElem.mp hk).2.1
    have hebw_b : (LExpr.atom kb).bounded b.atoms.length := LExpr.bounded_atom hb_lt
    have hebw_v : (LExpr.atom kb).eval (evalAtoms b.atoms A) =
        (if (val A a).toNat < (val A b').toNat then 1 else 0) := by
      simp [LExpr.eval_atom, evalAtoms, List.getElem?_eq_getElem hb_lt, hb_eq, AtomDef.eval]
    refine ⟨⟨[], by simp⟩, hwf, hsat,
      LExpr.bounded_add (LExpr.bounded_sub hea_b heb_b) (LExpr.bounded_scale hebw_b), ?_⟩
    simp only [LExpr.eval_add, LExpr.eval_sub, LExpr.eval_scale, hea_v, heb_v, hebw_v, BitVec.toNat_sub]
    split
    · rename_i hlt
      have hmod : (2 ^ w - (val A b').toNat + (val A a).toNat) % 2 ^ w =
          2 ^ w - (val A b').toNat + (val A a).toNat := Nat.mod_eq_of_lt (by omega)
      rw [hmod]; omega
    · rename_i hge
      have hmod : (2 ^ w - (val A b').toNat + (val A a).toNat) % 2 ^ w =
          (val A a).toNat - (val A b').toNat := by
        have : 2 ^ w - (val A b').toNat + (val A a).toNat =
            ((val A a).toNat - (val A b').toNat) + 2 ^ w := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; omega
  | none =>
    simp only [Branch.addAtom, Branch.addHyps]
    have hw1 : ({ atoms := b.atoms ++ [AtomDef.subBorrow w a b'], hyps := b.hyps } : Branch).wf :=
      fun f hf => rowBounded_mono (by simp only [List.length_append, List.length_singleton]; omega) (hwf f hf)
    have hs1 : ({ atoms := b.atoms ++ [AtomDef.subBorrow w a b'], hyps := b.hyps } : Branch).sat A :=
      fun f hf => (fact_holds_prefix b.atoms [AtomDef.subBorrow w a b'] A f (hwf f hf)).2 (hsat f hf)
    have hlen : (b.atoms ++ [AtomDef.subBorrow w a b']).length = b.atoms.length + 1 := by simp
    have hea_b' : ea.bounded (b.atoms ++ [AtomDef.subBorrow w a b']).length := rowBounded_mono (by omega) hea_b
    have heb_b' : eb.bounded (b.atoms ++ [AtomDef.subBorrow w a b']).length := rowBounded_mono (by omega) heb_b
    have hebw_b : (LExpr.atom b.atoms.length).bounded (b.atoms ++ [AtomDef.subBorrow w a b']).length :=
      LExpr.bounded_atom (by omega)
    let res := (ea.sub eb).add ((LExpr.atom b.atoms.length).scale ((2 ^ w : Nat) : Int))
    have hres_b : res.bounded (b.atoms ++ [AtomDef.subBorrow w a b']).length :=
      LExpr.bounded_add (LExpr.bounded_sub hea_b' heb_b') (LExpr.bounded_scale hebw_b)
    have hea_v' : ea.eval (evalAtoms (b.atoms ++ [AtomDef.subBorrow w a b']) A) = ((val A a).toNat : Int) := by
      rw [LExpr.eval_prefix b.atoms [AtomDef.subBorrow w a b'] A ea hea_b, hea_v]
    have heb_v' : eb.eval (evalAtoms (b.atoms ++ [AtomDef.subBorrow w a b']) A) = ((val A b').toNat : Int) := by
      rw [LExpr.eval_prefix b.atoms [AtomDef.subBorrow w a b'] A eb heb_b, heb_v]
    have hebw_v : (LExpr.atom b.atoms.length).eval (evalAtoms (b.atoms ++ [AtomDef.subBorrow w a b']) A) =
        (if (val A a).toNat < (val A b').toNat then 1 else 0) := by
      rw [LExpr.eval_atom, evalAtoms, List.getElem?_append_right (Nat.le_refl _)]
      simp [AtomDef.eval]
    have hres_v : res.eval (evalAtoms (b.atoms ++ [AtomDef.subBorrow w a b']) A) =
        (((val A a - val A b').toNat : Nat) : Int) := by
      simp only [res, LExpr.eval_add, LExpr.eval_sub, LExpr.eval_scale, hea_v', heb_v', hebw_v, BitVec.toNat_sub]
      split
      · rename_i hlt
        have hmod : (2 ^ w - (val A b').toNat + (val A a).toNat) % 2 ^ w =
            2 ^ w - (val A b').toNat + (val A a).toNat := Nat.mod_eq_of_lt (by omega)
        rw [hmod]; omega
      · rename_i hge
        have hmod : (2 ^ w - (val A b').toNat + (val A a).toNat) % 2 ^ w =
            (val A a).toNat - (val A b').toNat := by
          have : 2 ^ w - (val A b').toNat + (val A a).toNat =
              ((val A a).toNat - (val A b').toNat) + 2 ^ w := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
    have hsub_lt := (val A a - val A b').isLt
    let fs := [LExpr.le (LExpr.ofInt 0) (LExpr.atom b.atoms.length),
      LExpr.le (LExpr.atom b.atoms.length) (LExpr.ofInt 1),
      LExpr.le (LExpr.ofInt 0) res,
      LExpr.le res (LExpr.ofInt (((2 ^ w : Nat) : Int) - 1))]
    have hhyps := Branch.addHyps_spec { atoms := b.atoms ++ [AtomDef.subBorrow w a b'], hyps := b.hyps } fs A hw1 hs1
      (by
        intro f hf; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl
        · exact LExpr.bounded_le (LExpr.bounded_ofInt _ _) hebw_b
        · exact LExpr.bounded_le hebw_b (LExpr.bounded_ofInt _ _)
        · exact LExpr.bounded_le (LExpr.bounded_ofInt _ _) hres_b
        · exact LExpr.bounded_le hres_b (LExpr.bounded_ofInt _ _))
      (by
        intro f hf; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl
        · rw [LExpr.le_holds, LExpr.eval_ofInt, hebw_v]; split <;> omega
        · rw [LExpr.le_holds, LExpr.eval_ofInt, hebw_v]; split <;> omega
        · rw [LExpr.le_holds, LExpr.eval_ofInt, hres_v]; exact Int.natCast_nonneg _
        · rw [LExpr.le_holds, LExpr.eval_ofInt, hres_v]; omega)
    exact ⟨⟨[AtomDef.subBorrow w a b'], rfl⟩, hhyps.1, hhyps.2, hres_b, hres_v⟩

end Clever.Kernel
