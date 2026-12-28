import Clever.Kernel.Term
import Std.Data.HashSet.Lemmas
import Std.Data.TreeMap.Lemmas

/-!
# Clever.Kernel.BV — the `bv` rule: certificate-checked bit-blasting (SPEC-v3 §9.3 K2)

A law `∀ x̄. claim` over machine words is proved by refuting its negation. The kernel
translates the claim into a formula of Lean's verified bit-blaster (`BVLogicalExpr`):

    goal(claim) = (ok(claim) & val(claim) == 0)

where `ok` says "evaluation does not trap" and `val` is the Boolean value (`Term.lean`). An
untrusted SAT solver (`Clever/Proof/Tactic/BV.lean`) refutes the CNF of `goal(claim)` and
returns an LRAT certificate; the kernel checks it with `Reflect.verifyBVExpr`, which bit-blasts
the formula again and runs Lean's verified LRAT checker. `checkBV_sound` proves that an
accepted certificate makes the law valid. Its proof uses only:

* Lean's own soundness theorem for bit-blasting plus LRAT checking
  (`Std.Tactic.BVDecide.Reflect.unsat_of_verifyBVExpr_eq_true`), and
* the meaning every expression of the translation carries in its type (`Meaning`): an
  expression built for a term denotes the term's value in every assignment.

## Sharing

A claim is a small graph: a value is used twice, a function is unfolded for every call. Its
circuit has the size of the graph only if equal subterms become one expression, so:

* **Everything is a word expression** (`BVExpr`); a Boolean is a 1-bit word. The bit-blaster
  caches word expressions and only those: it walks a `BVLogicalExpr` and a word-valued `if`
  lifted to the Boolean level once per use. A word-valued `if` is `(c̄ & a) | (~c̄ & b)`, `c̄` the
  condition's bit repeated (`iteE`), a comparison the carry of an addition (`ultE`) or a
  conjunction of bits (`eqE`).
* **Equal expressions are one object** (`share`). The bit-blaster's cache compares a key with
  its stored copy; two copies of a graph would be compared as trees, which is exponential in
  their depth, and one object is a pointer comparison.
* The value and the trap condition are built in one pass over the term (`trans`), so a value
  that a trap condition mentions is not built again.

* The right-hand side of a `letE` is translated once and its expression looked up at every read
  of the variable (`Binds`), so a term that names what it shares is never expanded.

So the work is linear in the size of the term as a tree, which `fromCore` bounds
(`FromCore.maxSize`), and the circuit is linear in its size as a graph.
-/

namespace Clever.Kernel

namespace Blast

open Std.Tactic.BVDecide

/-! ## Facts about words -/

theorem sub_eq_not (x y : BitVec w) : ~~~(~~~x + y) = x - y := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.toNat_not, BitVec.toNat_add, BitVec.toNat_sub]
  by_cases h : y.toNat ≤ x.toNat
  · rw [Nat.mod_eq_of_lt (a := _ + y.toNat) (by omega), Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (a := _ + y.toNat) (by omega),
      Nat.mod_eq_of_lt (a := _ - 2 ^ w) (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- The carry out of `~x + y` is `x < y`. -/
theorem carry_ult (x y : BitVec w) :
    ((0#1 ++ ~~~x) + (0#1 ++ y)).extractLsb' w 1 = BitVec.ofBool (x.ult y) := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hy := y.isLt
  have h2 : 2 ^ (1 + w) = 2 * 2 ^ w := by rw [Nat.pow_add]
  have e1 : (0#1 ++ ~~~x).toNat = 2 ^ w - 1 - x.toNat := by simp
  have e2 : (0#1 ++ y).toNat = y.toNat := by simp
  have e3 : (BitVec.ofBool (x.ult y)).toNat = if x.toNat < y.toNat then 1 else 0 := by
    simp only [BitVec.ult, BitVec.toNat_ofBool]
    by_cases h : x.toNat < y.toNat <;> simp [h]
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, e1, e2, e3, Nat.shiftRight_eq_div_pow,
    Nat.pow_one]
  rw [Nat.mod_eq_of_lt (a := _ + y.toNat) (by omega)]
  split
  · rw [show 2 ^ w - 1 - x.toNat + y.toNat = (y.toNat - x.toNat - 1) + 2 ^ w from by omega,
      Nat.add_div_right _ (by omega), Nat.div_eq_of_lt (by omega)]
  · rw [Nat.div_eq_of_lt (by omega)]

/-- A word is all ones iff two halves that cover it are. -/
theorem halves (x : BitVec w) (h : Nat) (h1 : w ≤ 2 * h) (h2 : h ≤ w) :
    x.extractLsb' 0 h &&& x.extractLsb' (w - h) h = BitVec.allOnes h ↔ x = BitVec.allOnes w := by
  constructor
  · intro H
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := fun j => congrArg (fun (y : BitVec h) => y.getLsbD j) H
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', BitVec.getLsbD_allOnes] at this
    simp only [BitVec.getLsbD_allOnes, hi, decide_true]
    by_cases hh : i < h
    · have := this i
      simp [hh] at this
      exact this.1
    · have := this (i - (w - h))
      have hlt : i - (w - h) < h := by omega
      simp [hlt] at this
      rw [show w - h + (i - (w - h)) = i by omega] at this
      exact this.2
  · intro H
    subst H
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
    omega

theorem not_xor_all (x y : BitVec w) : ~~~(x ^^^ y) = BitVec.allOnes w ↔ x = y := by
  constructor
  · intro H
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := congrArg (fun z => z.getLsbD i) H
    simp [hi] at this
    simpa [hi] using this
  · intro H; subst H; simp

/-- The bit-blaster casts along an equation of widths with `▸`. -/
theorem rec_eq_cast {a b : Nat} (h : a = b) (x : BitVec b) :
    (h ▸ x : BitVec a) = x.cast h.symm := by subst h; rfl

theorem append_eq_setWidth (x : BitVec w) (v : Nat) (h : w ≤ v) (hv : v - w + w = v) :
    (0#(v - w) ++ x).cast hv = x.setWidth v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_cast, BitVec.toNat_append, BitVec.toNat_setWidth]
  have hx := x.isLt
  have : 2 ^ w ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) h
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
  rw [Nat.mod_eq_of_lt (by omega)]

/-- The word whose every bit is `b`. -/
def rep (w : Nat) (b : Bool) : BitVec w := (BitVec.replicate w (BitVec.ofBool b)).cast (Nat.one_mul w)

theorem rep_getLsbD (b : Bool) (w i : Nat) : (rep w b).getLsbD i = (b && decide (i < w)) := by
  rw [rep, BitVec.getLsbD_cast, BitVec.getLsbD_replicate, Nat.one_mul]
  cases b <;> simp [Nat.mod_one]

/-! ## Word expressions that carry their meaning, shared in memory -/

/-- A word expression of the bit-blaster that denotes `f`. -/
def Meaning (f : Env → BitVec w) : Type := { e : BVExpr w // ∀ A, e.eval A = f A }

/-- The same expression, under another description of its meaning. -/
@[inline] def Meaning.as {f g : Env → BitVec w} (e : Meaning f) (h : ∀ A, f A = g A) : Meaning g :=
  ⟨e.1, fun A => (e.2 A).trans (h A)⟩

/-- The expressions built so far. -/
abbrev Seen := Std.HashSet BVExpr.Cache.Key

abbrev Build := StateM Seen

/-- The expression built earlier that equals `e`, if there is one. -/
def share {f : Env → BitVec w} (e : Meaning f) : Build (Meaning f) := fun s =>
  match h : s.get? ⟨w, e.1⟩ with
  | some ⟨v, e'⟩ =>
    have hk : (⟨v, e'⟩ : BVExpr.Cache.Key) = ⟨w, e.1⟩ := by
      have := Std.HashSet.get?_beq (m := s) (k := (⟨w, e.1⟩ : BVExpr.Cache.Key))
      rw [h] at this
      simpa using this
    have hv : v = w := congrArg BVExpr.Cache.Key.w hk
    (⟨hv ▸ e', by subst hv; cases hk; exact e.2⟩, s)
  | none => (e, s.insert ⟨w, e.1⟩)

/-! ### Words -/

def varE (i w : Nat) : Build (Meaning fun A => (A.get i).bv.truncate w) :=
  share ⟨.var i, fun _ => by simp⟩

def constE (x : BitVec w) : Build (Meaning fun _ => x) := share ⟨.const x, fun _ => rfl⟩

def notE {f : Env → BitVec w} (a : Meaning f) : Build (Meaning fun A => ~~~(f A)) :=
  share ⟨.un .not a.1, fun A => by simp [BVUnOp.eval, a.2]⟩

def binE (op : BVBinOp) {f g : Env → BitVec w} (a : Meaning f) (b : Meaning g) :
    Build (Meaning fun A => op.eval (f A) (g A)) :=
  share ⟨.bin a.1 op b.1, fun A => by simp [a.2, b.2]⟩

/-- The operands of a commutative operator in one order (by hash), so that `a * b` and `b * a`
become one circuit: a SAT solver cannot see that they are equal (multiplier commutativity is a
classic hard instance). -/
def commE (op : BVBinOp) (hop : ∀ x y : BitVec w, op.eval x y = op.eval y x)
    {f g : Env → BitVec w} (a : Meaning f) (b : Meaning g) :
    Build (Meaning fun A => op.eval (f A) (g A)) :=
  if hash b.1 < hash a.1 then do return (← binE op b a).as fun _ => hop _ _ else binE op a b

def andE {f g : Env → BitVec w} (a : Meaning f) (b : Meaning g) :
    Build (Meaning fun A => f A &&& g A) :=
  commE .and (BitVec.and_comm · ·) a b

def orE {f g : Env → BitVec w} (a : Meaning f) (b : Meaning g) :
    Build (Meaning fun A => f A ||| g A) :=
  commE .or (BitVec.or_comm · ·) a b

def xorE {f g : Env → BitVec w} (a : Meaning f) (b : Meaning g) :
    Build (Meaning fun A => f A ^^^ g A) :=
  commE .xor (BitVec.xor_comm · ·) a b

def addE {f g : Env → BitVec w} (a : Meaning f) (b : Meaning g) :
    Build (Meaning fun A => f A + g A) :=
  commE .add (BitVec.add_comm · ·) a b

/-- `a - b`, as `~(~a + b)`. -/
def subE {f g : Env → BitVec w} (a : Meaning f) (b : Meaning g) :
    Build (Meaning fun A => f A - g A) := do
  return (← notE (← addE (← notE a) b)).as fun _ => sub_eq_not _ _

def extractE (lo len : Nat) {f : Env → BitVec w} (a : Meaning f) :
    Build (Meaning fun A => (f A).extractLsb' lo len) :=
  share ⟨.extract lo len a.1, fun A => by simp [a.2]⟩

def opE (op : BOp) {f g : Env → BitVec w} (a : Meaning f) (b : Meaning g) :
    Build (Meaning fun A => op.eval (f A) (g A)) :=
  match op with
  | .and => andE a b
  | .or => orE a b
  | .xor => xorE a b
  | .add => addE a b
  | .sub => subE a b
  | .mul => commE .mul (BitVec.mul_comm · ·) a b
  | .udiv => binE .udiv a b
  | .urem => binE .umod a b
  | .shl => share ⟨.shiftLeft a.1 b.1, fun A => by simp [BOp.eval, a.2, b.2]⟩
  | .lshr => share ⟨.shiftRight a.1 b.1, fun A => by simp [BOp.eval, a.2, b.2]⟩

/-- Zero-extend or truncate to `v` bits. -/
def castE (v : Nat) {f : Env → BitVec w} (a : Meaning f) :
    Build (Meaning fun A => (f A).setWidth v) :=
  if hw : w = v then pure ⟨hw ▸ a.1, fun A => by subst hw; simp [a.2]⟩
  else if h : w ≤ v then do
    let z ← constE (0#(v - w))
    have hv : v = v - w + w := by omega
    share ⟨.append z.1 a.1 hv, fun A => by
      simp only [BVExpr.eval, z.2, a.2]
      exact (rec_eq_cast hv _).trans (append_eq_setWidth _ _ h hv.symm)⟩
  else do
    return (← extractE 0 v a).as fun A => by rw [BitVec.setWidth_eq_extractLsb' (by omega)]

/-! ### Booleans: 1-bit words -/

/-- A 1-bit expression that denotes the Boolean `p`. -/
abbrev Bit (p : Env → Bool) : Type := Meaning fun A => BitVec.ofBool (p A)

def bitE (b : Bool) : Build (Bit fun _ => b) := constE (BitVec.ofBool b)

/-- The constant 1 (most subterms cannot trap). -/
def isTrue (e : BVExpr 1) : Bool :=
  match e with
  | .const x => x == 1#1
  | _ => false

theorem isTrue_bit {p : Env → Bool} (a : Bit p) (h : isTrue a.1 = true) : p A = true := by
  have h1 : a.1.eval A = 1#1 := by
    generalize a.1 = e at h
    unfold isTrue at h
    split at h <;> simp_all
  have h2 := h1.symm.trans (a.2 A)
  cases hp : p A
  · simp [hp] at h2
  · rfl

def bandE {p q : Env → Bool} (a : Bit p) (b : Bit q) : Build (Bit fun A => p A && q A) :=
  if ha : isTrue a.1 then pure (b.as fun A => by simp [isTrue_bit a ha])
  else if hb : isTrue b.1 then pure (a.as fun A => by simp [isTrue_bit b hb])
  else do return (← andE a b).as fun A => by cases h : p A <;> cases h' : q A <;> simp [h, h']

def borE {p q : Env → Bool} (a : Bit p) (b : Bit q) : Build (Bit fun A => p A || q A) :=
  if hb : isTrue b.1 then pure (b.as fun A => by simp [isTrue_bit b hb])
  else do return (← orE a b).as fun A => by cases h : p A <;> cases h' : q A <;> simp [h, h']

def bnotE {p : Env → Bool} (a : Bit p) : Build (Bit fun A => !p A) := do
  return (← notE a).as fun A => by cases h : p A <;> simp [h]

def beqE {p q : Env → Bool} (a : Bit p) (b : Bit q) : Build (Bit fun A => p A == q A) := do
  return (← notE (← xorE a b)).as fun A => by
    cases h : p A <;> cases h' : q A <;> simp only [h, h'] <;> rfl

/-- Are all bits set? Both halves are (they overlap when the width is odd). -/
def allE : {w : Nat} → {f : Env → BitVec w} → Meaning f →
    Build (Bit fun A => f A == BitVec.allOnes w)
  | 0, f, _ => do
    return (← bitE true).as fun A => by
      have : f A = BitVec.allOnes 0 := BitVec.eq_of_zero_length rfl
      simp [this]
  | 1, f, a => pure (a.as fun A =>
      (by decide : ∀ x : BitVec 1, x = BitVec.ofBool (x == BitVec.allOnes 1)) (f A))
  | w + 2, f, a => do
    let lo ← extractE 0 ((w + 3) / 2) a
    let hi ← extractE (w + 2 - (w + 3) / 2) ((w + 3) / 2) a
    return (← allE (← andE lo hi)).as fun A => by
      have := halves (f A) ((w + 3) / 2) (by omega) (by omega)
      congr 1
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact this
termination_by w => w

def eqE {f g : Env → BitVec w} (a : Meaning f) (b : Meaning g) :
    Build (Bit fun A => f A == g A) := do
  return (← allE (← notE (← xorE a b))).as fun A => by
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact not_xor_all _ _

/-- `a < b`: the carry out of `~a + b`. -/
def ultE {f g : Env → BitVec w} (a : Meaning f) (b : Meaning g) :
    Build (Bit fun A => (f A).ult (g A)) := do
  let z ← constE 0#1
  let na ← notE a
  let x : Meaning fun A => 0#1 ++ ~~~(f A) ←
    share ⟨.append z.1 na.1 rfl, fun A => by simp [z.2, na.2]⟩
  let y : Meaning fun A => 0#1 ++ g A ←
    share ⟨.append z.1 b.1 rfl, fun A => by simp [z.2, b.2]⟩
  return (← extractE w 1 (← addE x y)).as fun _ => carry_ult _ _

def cmpE (op : COp) {f g : Env → BitVec w} (a : Meaning f) (b : Meaning g) :
    Build (Bit fun A => op.eval (f A) (g A)) :=
  match op with
  | .eq => eqE a b
  | .ult => ultE a b
  | .ule => do
    return (← bnotE (← ultE b a)).as fun A => by simp [COp.eval, BitVec.ule_eq_not_ult]

/-- `if c then a else b`, bit by bit: `(c̄ & a) | (~c̄ & b)`, `c̄` the bit `c` repeated. -/
def iteE {p : Env → Bool} {f g : Env → BitVec w} (c : Bit p) (a : Meaning f) (b : Meaning g) :
    Build (Meaning fun A => if p A then f A else g A) :=
  if h : a.1 = b.1 then pure (a.as fun A => by
    have := (a.2 A).symm.trans ((congrArg (·.eval A) h).trans (b.2 A))
    cases p A <;> simp [this])
  else do
  let m : Meaning fun A => rep w (p A) ←
    share ⟨.replicate w c.1 (Nat.one_mul w).symm, fun A => by
      simp only [BVExpr.eval, c.2]
      exact rec_eq_cast (Nat.one_mul w).symm _⟩
  let x ← andE m a
  let y ← andE (← notE m) b
  return (← orE x y).as fun A => by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, rep_getLsbD, hi]
    cases p A <;> simp

/-! ## The translation -/

/-- The width of the word a value of the type is translated to. -/
abbrev width : Ty → Nat
  | .bool => 1
  | .bv w => w

/-- The word a value is translated to. -/
abbrev enc : (t : Ty) → t.den → BitVec (width t)
  | .bool, b => BitVec.ofBool b
  | .bv _, x => x

theorem enc_ite (t : Ty) (c : Bool) (x y : t.den) :
    enc t (if c then x else y) = if c then enc t x else enc t y := by cases c <;> rfl

/-- What the enclosing `letE`s bind: the expression each bound variable was translated to, and
the assignment under the binders as a function of the one outside them. -/
structure Binds where
  map : Std.TreeMap Nat BVExpr.Cache.Key
  env : Env → Env
  spec : ∀ A i, (env A).get i = match map[i]? with
    | some k => ⟨k.expr.eval A⟩
    | none => A.get i

def Binds.empty : Binds := ⟨{}, id, fun A i => by simp⟩

/-- Bind variable `i` to an expression already built. -/
def Binds.push (σ : Binds) (i : Nat) {f : Env → BitVec w} (e : Meaning f) : Binds where
  map := σ.map.insert i ⟨w, e.1⟩
  env A := (σ.env A).set i (f A)
  spec A j := by
    rw [Env.set_get, Std.TreeMap.getElem?_insert]
    by_cases h : i = j
    · subst h; simp [e.2 A]
    · have h' : ¬ j = i := fun e => h e.symm
      simp only [h', ite_false, Nat.compare_eq_eq, h]
      exact σ.spec A j

/-- Read variable `i` at width `w`: the expression it is bound to, or an input. -/
def readE (σ : Binds) (i w : Nat) : Build (Meaning fun A => ((σ.env A).get i).bv.truncate w) :=
  match h : σ.map[i]? with
  | some ⟨_, e⟩ => do
    let m : Meaning fun A => e.eval A := ⟨e, fun _ => rfl⟩
    return (← castE w m).as fun A => by rw [σ.spec A i, h]
  | none => do return (← varE i w).as fun A => by rw [σ.spec A i, h]

/-- The value of a term, and whether its evaluation does not trap, as word expressions. The
right-hand side of a `letE` is translated once, however often its variable is read. -/
def trans (σ : Binds) : {t : Ty} → (x : Tm t) →
    Build (Meaning (fun A => enc t (val (σ.env A) x)) × Bit (fun A => ok (σ.env A) x))
  | _, .var i w => return (← readE σ i w, ← bitE true)
  | _, .lit w n => return (← constE (BitVec.ofNat w n), ← bitE true)
  | _, .blit b => return (← bitE b, ← bitE true)
  | _, .bin op a b => do
    let (va, oa) ← trans σ a
    let (vb, ob) ← trans σ b
    return (← opE op va vb, ← bandE oa ob)
  | _, .not a => do
    let (va, oa) ← trans σ a
    return (← notE va, oa)
  | _, .cast v a => do
    let (va, oa) ← trans σ a
    return (← castE v va, oa)
  | _, .extract lo len a => do
    let (va, oa) ← trans σ a
    return (← extractE lo len va, oa)
  | _, .cmp op a b => do
    let (va, oa) ← trans σ a
    let (vb, ob) ← trans σ b
    return (← cmpE op va vb, ← bandE oa ob)
  | _, .bnot a => do
    let (va, oa) ← trans σ a
    return (← bnotE va, oa)
  | _, .band a b => do
    let (va, oa) ← trans σ a
    let (vb, ob) ← trans σ b
    return (← bandE va vb, ← bandE oa (← borE (← bnotE va) ob))
  | _, .bor a b => do
    let (va, oa) ← trans σ a
    let (vb, ob) ← trans σ b
    return (← borE va vb, ← bandE oa (← borE va ob))
  | _, .beq a b => do
    let (va, oa) ← trans σ a
    let (vb, ob) ← trans σ b
    return (← beqE va vb, ← bandE oa ob)
  | t, .ite c a b => do
    let (vc, oc) ← trans σ c
    let (va, oa) ← trans σ a
    let (vb, ob) ← trans σ b
    return ((← iteE vc va vb).as fun _ => (enc_ite t _ _ _).symm,
      ← bandE oc ((← iteE vc oa ob).as fun _ => (apply_ite BitVec.ofBool _ _ _).symm))
  | _, .assert c a => do
    let (vc, oc) ← trans σ c
    let (va, oa) ← trans σ a
    return (va, ← bandE (← bandE oc vc) oa)
  | _, .seq a b => do
    let (_, oa) ← trans σ a
    let (vb, ob) ← trans σ b
    return (vb, ← bandE oa ob)
  | _, .letE i a b => do
    let (va, oa) ← trans σ a
    let (vb, ob) ← trans (σ.push i va) b
    return (vb, ← bandE oa ob)

/-- One bit: the claim evaluates, without trapping, to `true`. -/
def claimBit (claim : Tm .bool) : Build (Bit fun A => ok A claim && val A claim) := do
  let (v, o) ← trans .empty claim
  bandE o v

end Blast

/-! ## The rule -/

open Std.Tactic.BVDecide Blast

/-- The formula whose unsatisfiability proves `claim` valid. -/
def goal (claim : Tm .bool) : BVLogicalExpr :=
  .literal (.bin (claimBit claim {}).1.1 .eq (.const 0#1))

theorem goal_eval (A : Env) (claim : Tm .bool) :
    (goal claim).eval A = !(ok A claim && val A claim) := by
  simp only [goal, BVLogicalExpr.eval_literal, BVPred.eval_bin, BVExpr.eval_const,
    (claimBit claim {}).1.2 A, BVBinPred.eval_eq]
  cases ok A claim && val A claim <;> rfl

/-- The kernel's check of a `bv` proof: the certificate refutes `goal claim`. -/
def checkBV (claim : Tm .bool) (cert : String) : Bool :=
  Reflect.verifyBVExpr (goal claim) cert

theorem checkBV_sound (claim : Tm .bool) (cert : String) (h : checkBV claim cert = true) :
    Valid claim := by
  have hu := Reflect.unsat_of_verifyBVExpr_eq_true _ _ h
  rw [valid_iff]
  intro A
  have := hu A
  rw [goal_eval] at this
  simpa using this

/-- The kernel's check of a binary (or textual) LRAT `bv` proof directly from raw bytes. -/
def checkBVBin (claim : Tm .bool) (cert : ByteArray) : Bool :=
  match Std.Tactic.BVDecide.LRAT.parseLRATProof cert with
  | .ok lratProof =>
    Std.Tactic.BVDecide.LRAT.check lratProof (Std.Sat.AIG.toCNF (goal claim).bitblast.relabelNat)
  | .error _ => false

theorem checkBVBin_sound (claim : Tm .bool) (cert : ByteArray)
    (h : checkBVBin claim cert = true) : Valid claim := by
  have hu : (goal claim).Unsat := by
    apply BVLogicalExpr.unsat_of_bitblast
    rw [← Std.Sat.AIG.Entrypoint.relabelNat_unsat_iff]
    rw [← Std.Sat.AIG.toCNF_equisat]
    unfold checkBVBin at h
    split at h
    · exact Std.Tactic.BVDecide.LRAT.check_sound _ _ h
    · contradiction
  rw [valid_iff]
  intro A
  have := hu A
  rw [goal_eval] at this
  simpa using this

end Clever.Kernel
