import Clever.Kernel.Term
import Clever.Kernel.Rules
import Clever.Kernel.Linear
import Clever.Kernel.Ring
import Clever.Flow.Linear.Cert
import Clever.Flow.Linear.CertProofs
import Clever.Flow.Linear.Fact
import Clever.Flow.Linear.Search

/-!
# Clever.Kernel.ModP — verified modular / quotient-witness arithmetic over `BitVec` / `Tm`

Extends Clever's verified linear arithmetic engine (`Clever/Kernel/Linear.lean`) with:
1. **Exact bitmask modulo** (`a & (2^k - 1) = a % 2^k`), **disjoint-bit OR** (`(x << s) | y = (x << s) + y`
   when `y < 2^s`), **bit-slice extraction** (`extract lo len a = (a / 2^lo) % 2^len`), and
   **widening-cast stripping** (`unwiden`), with interned `divQuot`/`remAtom` atoms so `hi >> 32`
   and `hi & 0xFFFF_FFFF` share the exact same quotient/remainder relation;
2. **Exact integer products** (`mulExact`) connecting `a *% b`, `mulHi(a, b)`, and widened
   `cast(2w) a * cast(2w) b` to a single exact product atom `N = a * b`;
3. **Verified degree-2 bilinear cuts** (`BilinearCut`): from two linear certificates deriving
   `f₁ : l₁ ≤ b₁` (so `b₁ - l₁ ≥ 0`) and `f₂ : l₂ ≤ b₂` (so `b₂ - l₂ ≥ 0`), verifies a linear
   consequence `target : l ≤ d` by checking the exact `Int` multivariate polynomial identity
   `(b₁ - l₁) * (b₂ - l₂) = d - l` over `mulExact` product definitions (`ZPoly`);
4. **Refutation via `Clever.Flow.Linear.check`** (Farkas combinations + integer GCD tightening),
   which discharges modular congruences `lhs ≡ rhs (mod p)` via exact quotient witnesses.

This enables native, Lean-verified kernel proofs (in milliseconds, without starting Lean) of
128-bit Goldilocks `reduce128_spec` and `mul_spec`, ML-KEM `fqMontRed_spec` and `fqShoup_spec`,
and general modular field reductions.

Zero `sorry`; standard Lean axioms only (`checkModP_sound`).
-/

namespace Clever.Kernel

open Clever.Flow.Linear (Atom Fact evalRow addRow scaleRow Cert)

/-! ## Exact sparse multivariate polynomials over `Int` (`ZPoly`) -/

/-- A sparse multivariate polynomial over `ℤ`: sorted list of `(monomial, coeff)` pairs. -/
abbrev ZPoly := List (Mono × Int)

/-- Natural-number power over `Int`. -/
def zPow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => x * zPow x n

theorem zPow_add (x : Int) (a b : Nat) : zPow x (a + b) = zPow x a * zPow x b := by
  induction a with
  | zero => simp [zPow]
  | succ a ih =>
    rw [Nat.succ_add, zPow, zPow, ih, Int.mul_assoc]

def evalZMono (ν : Atom → Int) : Mono → Int
  | [] => 1
  | (x, e) :: rest => zPow (ν x) e * evalZMono ν rest

theorem evalZMono_mul (ν : Atom → Int) :
    ∀ (m₁ m₂ : Mono), evalZMono ν (mulMono m₁ m₂) = evalZMono ν m₁ * evalZMono ν m₂
  | [], ys => by simp [mulMono, evalZMono]
  | _ :: _, [] => by simp [mulMono, evalZMono]
  | (x, e) :: xs, (y, f) :: ys => by
    simp only [mulMono]
    split
    · simp only [evalZMono, evalZMono_mul ν xs ((y, f) :: ys), Int.mul_assoc]
    · split
      · simp only [evalZMono, evalZMono_mul ν ((x, e) :: xs) ys]
        rw [← Int.mul_assoc (zPow (ν y) f),
          Int.mul_comm (zPow (ν y) f) (zPow (ν x) e * evalZMono ν xs),
          Int.mul_assoc (zPow (ν x) e * evalZMono ν xs)]
      · have hxy : x = y := by omega
        subst hxy
        simp only [evalZMono, evalZMono_mul ν xs ys, zPow_add]
        rw [Int.mul_assoc, ← Int.mul_assoc (zPow (ν x) f),
          Int.mul_comm (zPow (ν x) f) (evalZMono ν xs), Int.mul_assoc, Int.mul_assoc]

def evalZPoly (ν : Atom → Int) : ZPoly → Int
  | [] => 0
  | (m, c) :: rest => c * evalZMono ν m + evalZPoly ν rest

def consZTerm (m : Mono) (c : Int) (rest : ZPoly) : ZPoly :=
  if c == 0 then rest else (m, c) :: rest

theorem evalZPoly_consZTerm (ν : Atom → Int) (m : Mono) (c : Int) (rest : ZPoly) :
    evalZPoly ν (consZTerm m c rest) = c * evalZMono ν m + evalZPoly ν rest := by
  unfold consZTerm
  split
  · rename_i h0
    simp only [beq_iff_eq] at h0
    subst h0; simp
  · rfl

def addZPoly : ZPoly → ZPoly → ZPoly
  | [], ys => ys
  | xs, [] => xs
  | (m₁, c₁) :: xs, (m₂, c₂) :: ys =>
    match cmpMono m₁ m₂ with
    | .lt => (m₁, c₁) :: addZPoly xs ((m₂, c₂) :: ys)
    | .gt => (m₂, c₂) :: addZPoly ((m₁, c₁) :: xs) ys
    | .eq => consZTerm m₁ (c₁ + c₂) (addZPoly xs ys)

theorem evalZPoly_add (ν : Atom → Int) :
    ∀ (p q : ZPoly), evalZPoly ν (addZPoly p q) = evalZPoly ν p + evalZPoly ν q
  | [], ys => by simp [addZPoly, evalZPoly]
  | _ :: _, [] => by simp [addZPoly, evalZPoly]
  | (m₁, c₁) :: xs, (m₂, c₂) :: ys => by
    simp only [addZPoly]
    cases hc : cmpMono m₁ m₂ with
    | lt =>
      simp only [evalZPoly, evalZPoly_add ν xs ((m₂, c₂) :: ys)]; omega
    | gt =>
      simp only [evalZPoly, evalZPoly_add ν ((m₁, c₁) :: xs) ys]; omega
    | eq =>
      have hm := cmpMono_eq m₁ m₂ hc
      subst hm
      rw [evalZPoly_consZTerm, evalZPoly_add ν xs ys]
      simp only [evalZPoly, Int.add_mul]; omega

def negZPoly : ZPoly → ZPoly
  | [] => []
  | (m, c) :: rest => consZTerm m (-c) (negZPoly rest)

theorem evalZPoly_neg (ν : Atom → Int) :
    ∀ (p : ZPoly), evalZPoly ν (negZPoly p) = -(evalZPoly ν p)
  | [] => by simp [negZPoly, evalZPoly]
  | (m, c) :: rest => by
    simp only [negZPoly, evalZPoly_consZTerm, evalZPoly_neg ν rest, evalZPoly, Int.neg_mul]
    omega

def subZPoly (p q : ZPoly) : ZPoly := addZPoly p (negZPoly q)

theorem evalZPoly_sub (ν : Atom → Int) (p q : ZPoly) :
    evalZPoly ν (subZPoly p q) = evalZPoly ν p - evalZPoly ν q := by
  simp only [subZPoly, evalZPoly_add, evalZPoly_neg]; omega

def scaleZPoly (m : Mono) (c : Int) : ZPoly → ZPoly
  | [] => []
  | (m', c') :: rest =>
    addZPoly (consZTerm (mulMono m m') (c * c') []) (scaleZPoly m c rest)

theorem evalZPoly_scale (ν : Atom → Int) (m : Mono) (c : Int) :
    ∀ (p : ZPoly), evalZPoly ν (scaleZPoly m c p) = c * evalZMono ν m * evalZPoly ν p
  | [] => by simp [scaleZPoly, evalZPoly]
  | (m', c') :: rest => by
    simp only [scaleZPoly, evalZPoly_add, evalZPoly_consZTerm, evalZPoly_scale ν m c rest,
      evalZPoly, Int.add_zero, evalZMono_mul, Int.mul_add]
    congr 1
    rw [Int.mul_assoc c (evalZMono ν m),
      ← Int.mul_assoc (evalZMono ν m) c',
      Int.mul_comm (evalZMono ν m) c',
      Int.mul_assoc c',
      ← Int.mul_assoc c,
      ← Int.mul_assoc (c * c')]

def mulZPoly : ZPoly → ZPoly → ZPoly
  | [], _ => []
  | (m, c) :: xs, q => addZPoly (scaleZPoly m c q) (mulZPoly xs q)

theorem evalZPoly_mul (ν : Atom → Int) :
    ∀ (p q : ZPoly), evalZPoly ν (mulZPoly p q) = evalZPoly ν p * evalZPoly ν q
  | [], _ => by simp [mulZPoly, evalZPoly]
  | (m, c) :: xs, q => by
    simp only [mulZPoly, evalZPoly_add, evalZPoly_scale, evalZPoly_mul ν xs q, evalZPoly,
      Int.add_mul]

def constZPoly (c : Int) : ZPoly := consZTerm [] c []

theorem evalZPoly_const (ν : Atom → Int) (c : Int) :
    evalZPoly ν (constZPoly c) = c := by
  simp [constZPoly, evalZPoly_consZTerm, evalZMono, evalZPoly]

def varZPoly (k : Nat) : ZPoly := [([(k, 1)], 1)]

theorem evalZPoly_var (ν : Atom → Int) (k : Nat) :
    evalZPoly ν (varZPoly k) = ν k := by
  simp [varZPoly, evalZPoly, evalZMono, zPow]

/-! ## Arithmetic helper lemmas -/

/-- Check if `n = 2^k - 1` for some `k ≤ fuel`. -/
def pow2MaskLoop (n : Nat) : Nat → Option Nat
  | 0 => if n == 0 then some 0 else none
  | k + 1 => if n == 2 ^ (k + 1) - 1 then some (k + 1) else pow2MaskLoop n k

def pow2Mask? (w n : Nat) : Option Nat := pow2MaskLoop n w

theorem pow2MaskLoop_sound (n : Nat) :
    ∀ (fuel k : Nat), pow2MaskLoop n fuel = some k → n = 2 ^ k - 1
  | 0, k, h => by
    simp only [pow2MaskLoop] at h
    split at h
    · rename_i heq; simp only [Option.some.injEq] at h; subst h; simpa [beq_iff_eq] using heq
    · cases h
  | fuel + 1, k, h => by
    simp only [pow2MaskLoop] at h
    split at h
    · rename_i heq; simp only [Option.some.injEq] at h; subst h; simpa [beq_iff_eq] using heq
    · exact pow2MaskLoop_sound n fuel k h

theorem pow2Mask?_sound {w n k : Nat} (h : pow2Mask? w n = some k) : n = 2 ^ k - 1 :=
  pow2MaskLoop_sound n w k h

private theorem nat_shl_mod_eq {w sm A : Nat} (hsm : sm < w) :
    (A <<< sm) % 2 ^ w = (A % 2 ^ (w - sm)) <<< sm := by
  have hpow : 2 ^ w = 2 ^ (w - sm) * 2 ^ sm := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hsm)]
  have hdm := Nat.div_add_mod A (2 ^ (w - sm))
  have hlt := Nat.mod_lt A (Nat.two_pow_pos (w - sm))
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have h1 : A * 2 ^ sm = (A % 2 ^ (w - sm)) * 2 ^ sm + 2 ^ w * (A / 2 ^ (w - sm)) := by
    calc A * 2 ^ sm
        = (2 ^ (w - sm) * (A / 2 ^ (w - sm)) + A % 2 ^ (w - sm)) * 2 ^ sm := by rw [hdm]
      _ = (A % 2 ^ (w - sm)) * 2 ^ sm + (2 ^ (w - sm) * 2 ^ sm) * (A / 2 ^ (w - sm)) := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (A / 2 ^ (w - sm)) (2 ^ sm),
            ← Nat.mul_assoc, Nat.add_comm]
      _ = (A % 2 ^ (w - sm)) * 2 ^ sm + 2 ^ w * (A / 2 ^ (w - sm)) := by rw [← hpow]
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  rw [hpow]
  exact Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos sm)

private theorem nat_shl_mod_or_eq_add {w sm A B : Nat} (hsm : sm < w) (hB : B < 2 ^ sm) :
    ((A <<< sm) % 2 ^ w) ||| B = ((A <<< sm) % 2 ^ w) + B := by
  rw [nat_shl_mod_eq hsm]
  exact (Nat.shiftLeft_add_eq_or_of_lt hB (A % 2 ^ (w - sm))).symm

/-- Strip one outer widening cast, `assert`, or `seq`. -/
def unwidenStep {w : Nat} (t : Tm (.bv w)) : Option ((u : Nat) × Tm (.bv u)) :=
  match t with
  | .cast (w := u) v a => if u ≤ v then some ⟨u, a⟩ else none
  | .assert _ a => some ⟨w, a⟩
  | .seq _ a => some ⟨w, a⟩
  | _ => none

theorem unwidenStep_spec (A : Env) {w : Nat} (t : Tm (.bv w)) {u : Nat} {t' : Tm (.bv u)}
    (h : unwidenStep t = some ⟨u, t'⟩) :
    t'.size ≤ t.size ∧ u ≤ w ∧ (val A t').toNat = (val A t).toNat := by
  cases t with
  | cast v a =>
    rename_i u0
    simp only [unwidenStep] at h
    split at h
    · rename_i huv
      simp only [Option.some.injEq, Sigma.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      cases eq_of_heq h2
      refine ⟨by simp [Tm.size], huv, ?_⟩
      simp only [val, BitVec.toNat_setWidth]
      have hlt : (val A a).toNat < 2 ^ u0 := (val A a).isLt
      have hpow : 2 ^ u0 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) huv
      exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow)).symm
    · cases h
  | assert c a =>
    simp only [unwidenStep, Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    cases eq_of_heq h2
    exact ⟨by simp [Tm.size]; omega, Nat.le_refl _, rfl⟩
  | seq s a =>
    simp only [unwidenStep, Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    cases eq_of_heq h2
    exact ⟨by simp [Tm.size]; omega, Nat.le_refl _, rfl⟩
  | _ => simp [unwidenStep] at h

/-- Strip up to `k` outer widening casts, `assert`s, and `seq`s to find a narrow equivalent term. -/
def unwidenAux : Nat → {w : Nat} → Tm (.bv w) → (u : Nat) × Tm (.bv u)
  | 0, w, t => ⟨w, t⟩
  | k + 1, w, t =>
    match unwidenStep t with
    | some ⟨_, t'⟩ => unwidenAux k t'
    | none => ⟨w, t⟩

/-- Strip outer widening casts, `assert`s, and `seq`s to find a narrow equivalent term. -/
def unwiden {w : Nat} (t : Tm (.bv w)) : (u : Nat) × Tm (.bv u) := unwidenAux 8 t

theorem unwidenAux_size_le :
    ∀ (k : Nat) {w : Nat} (t : Tm (.bv w)), (unwidenAux k t).2.size ≤ t.size
  | 0, _, _ => Nat.le_refl _
  | k + 1, _, t => by
    simp only [unwidenAux]
    cases hs : unwidenStep t with
    | none => exact Nat.le_refl _
    | some p =>
      rcases p with ⟨u, t'⟩
      have h1 := (unwidenStep_spec (.leaf ⟨0#0⟩) t hs).1
      have h2 := unwidenAux_size_le k t'
      exact Nat.le_trans h2 h1

theorem unwiden_size_le {w : Nat} (t : Tm (.bv w)) : (unwiden t).2.size ≤ t.size :=
  unwidenAux_size_le 8 t

theorem unwidenAux_spec (A : Env) :
    ∀ (k : Nat) {w : Nat} (t : Tm (.bv w)),
      (unwidenAux k t).1 ≤ w ∧ (val A (unwidenAux k t).2).toNat = (val A t).toNat
  | 0, w, _ => ⟨Nat.le_refl w, rfl⟩
  | k + 1, w, t => by
    simp only [unwidenAux]
    cases hs : unwidenStep t with
    | none => exact ⟨Nat.le_refl w, rfl⟩
    | some p =>
      rcases p with ⟨u, t'⟩
      have ⟨_, huw, hval⟩ := unwidenStep_spec A t hs
      have ⟨h1, h2⟩ := unwidenAux_spec A k t'
      exact ⟨Nat.le_trans h1 huw, h2.trans hval⟩

theorem unwiden_spec (A : Env) {w : Nat} (t : Tm (.bv w)) :
    (unwiden t).1 ≤ w ∧ (val A (unwiden t).2).toNat = (val A t).toNat :=
  unwidenAux_spec A 8 t

/-- Evaluate constant word expressions (e.g. `cast32(3329:16)`, `3329:32 << 16:32`). -/
def constVal? : {w : Nat} → Tm (.bv w) → Option Nat
  | w, .lit _ n => some (n % 2 ^ w)
  | v, .cast _ a => (constVal? a).map (· % 2 ^ v)
  | len, .extract lo _ a => (constVal? a).map fun x => (x / 2 ^ lo) % 2 ^ len
  | _, .assert _ a => constVal? a
  | _, .seq _ a => constVal? a
  | w, .not a => (constVal? a).map fun x => (~~~(BitVec.ofNat w x)).toNat
  | w, .bin op a b =>
    match constVal? a, constVal? b with
    | some x, some y => some (op.eval (BitVec.ofNat w x) (BitVec.ofNat w y)).toNat
    | _, _ => none
  | _, .var .. => none
  | _, .ite .. => none
  | _, .letE .. => none

theorem constVal?_spec (A : Env) :
    ∀ {w : Nat} (t : Tm (.bv w)) {n : Nat}, constVal? t = some n →
      (val A t).toNat = n ∧ n < 2 ^ w
  | w, .lit _ m, n, h => by
    simp only [constVal?, Option.some.injEq] at h; subst h
    exact ⟨by simp [val, BitVec.toNat_ofNat], Nat.mod_lt _ (Nat.two_pow_pos w)⟩
  | v, .cast _ a, n, h => by
    simp only [constVal?] at h
    cases ha : constVal? a with
    | none => simp [ha] at h
    | some x =>
      simp only [ha, Option.map_some, Option.some.injEq] at h; subst h
      have ih := constVal?_spec A a ha
      exact ⟨by simp [val, BitVec.toNat_setWidth, ih.1], Nat.mod_lt _ (Nat.two_pow_pos v)⟩
  | len, .extract lo _ a, n, h => by
    simp only [constVal?] at h
    cases ha : constVal? a with
    | none => simp [ha] at h
    | some x =>
      simp only [ha, Option.map_some, Option.some.injEq] at h; subst h
      have ih := constVal?_spec A a ha
      exact ⟨by simp [val, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, ih.1],
        Nat.mod_lt _ (Nat.two_pow_pos len)⟩
  | _, .assert _ a, n, h => by
    have ih := constVal?_spec A a (by simpa [constVal?] using h)
    simpa [val] using ih
  | _, .seq _ a, n, h => by
    have ih := constVal?_spec A a (by simpa [constVal?] using h)
    simpa [val] using ih
  | w, .not a, n, h => by
    simp only [constVal?] at h
    cases ha : constVal? a with
    | none => simp [ha] at h
    | some x =>
      simp only [ha, Option.map_some, Option.some.injEq] at h; subst h
      have ih := constVal?_spec A a ha
      have hbv : val A a = BitVec.ofNat w x :=
        BitVec.eq_of_toNat_eq (by rw [ih.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ih.2])
      exact ⟨by simp [val, hbv], (~~~BitVec.ofNat w x).isLt⟩
  | w, .bin op a b, n, h => by
    simp only [constVal?] at h
    cases ha : constVal? a with
    | none => simp [ha] at h
    | some x =>
      cases hb : constVal? b with
      | none => simp [ha, hb] at h
      | some y =>
        simp only [ha, hb, Option.some.injEq] at h; subst h
        have iha := constVal?_spec A a ha
        have ihb := constVal?_spec A b hb
        have hbva : val A a = BitVec.ofNat w x :=
          BitVec.eq_of_toNat_eq (by rw [iha.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt iha.2])
        have hbvb : val A b = BitVec.ofNat w y :=
          BitVec.eq_of_toNat_eq (by rw [ihb.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ihb.2])
        exact ⟨by simp [val, hbva, hbvb], (op.eval (BitVec.ofNat w x) (BitVec.ofNat w y)).isLt⟩
  | _, .var .., _, h => by simp [constVal?] at h
  | _, .ite .., _, h => by simp [constVal?] at h
  | _, .letE .., _, h => by simp [constVal?] at h

/-- Recognize a constant left shift `x << s` (looking through `assert`/`seq` and folding `s`). -/
def asShlConst? : {w : Nat} → Tm (.bv w) → Option (Tm (.bv w) × Nat)
  | _, .assert _ a => asShlConst? a
  | _, .seq _ a => asShlConst? a
  | _, .bin op x y =>
    match op with
    | .shl => (constVal? y).map fun s => (x, s)
    | _ => none
  | _, _ => none

theorem asShlConst?_spec (A : Env) :
    ∀ {w : Nat} (t : Tm (.bv w)) {x : Tm (.bv w)} {s : Nat},
      asShlConst? t = some (x, s) →
      (val A t).toNat = ((val A x).toNat <<< s) % 2 ^ w
  | _, .assert _ a, x, s, h => by
    have ih := asShlConst?_spec A a (by simpa [asShlConst?] using h)
    simpa [val] using ih
  | _, .seq _ a, x, s, h => by
    have ih := asShlConst?_spec A a (by simpa [asShlConst?] using h)
    simpa [val] using ih
  | w, .bin op a b, x, s, h => by
    cases op with
    | shl =>
      simp only [asShlConst?] at h
      cases hb : constVal? b with
      | none => simp [hb] at h
      | some m =>
        simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have ihb := constVal?_spec A b hb
        simp [val, BOp.eval, BitVec.toNat_shiftLeft, ihb.1]
    | _ => simp [asShlConst?] at h
  | _, .var .., _, _, h | _, .lit .., _, _, h | _, .not .., _, _, h
  | _, .cast .., _, _, h | _, .extract .., _, _, h | _, .ite .., _, _, h
  | _, .letE .., _, _, h => by
    simp [asShlConst?] at h

/-! ## Extended atoms and branches (`MBranch`) -/

/-- Exact integer meaning of each modular-arithmetic atom under `A : Env`. -/
inductive MAtomDef where
  | tm (w : Nat) (t : Tm (.bv w))
  | addCarry (w : Nat) (a b : Tm (.bv w))
  | subBorrow (w : Nat) (a b : Tm (.bv w))
  | mulQuot (w k : Nat) (a : Tm (.bv w))
  | divQuot (w : Nat) (a : Tm (.bv w)) (d : Nat)
  | remAtom (w : Nat) (a : Tm (.bv w)) (d : Nat)
  | truncQuot (w v : Nat) (a : Tm (.bv w))
  | truncRem (w v : Nat) (a : Tm (.bv w))
  /-- Exact integer product `(val A a).toNat * (val A b).toNat`. -/
  | mulExact (w1 : Nat) (a : Tm (.bv w1)) (w2 : Nat) (b : Tm (.bv w2))
  /-- Quotient `((val A a).toNat * (val A b).toNat) / d`. -/
  | mulExactQuot (w1 : Nat) (a : Tm (.bv w1)) (w2 : Nat) (b : Tm (.bv w2)) (d : Nat)
  /-- Remainder `((val A a).toNat * (val A b).toNat) % d`. -/
  | mulExactRem (w1 : Nat) (a : Tm (.bv w1)) (w2 : Nat) (b : Tm (.bv w2)) (d : Nat)
  /-- Extract outer quotient `((val A a).toNat / 2^lo) / 2^len`. -/
  | extHiQuot (w lo len : Nat) (a : Tm (.bv w))
  /-- Extract outer remainder `((val A a).toNat / 2^lo) % 2^len`. -/
  | extHiRem (w lo len : Nat) (a : Tm (.bv w))
  deriving Repr

def MAtomDef.eval (A : Env) : MAtomDef → Int
  | .tm _ t => ((val A t).toNat : Int)
  | .addCarry w a b => ((((val A a).toNat + (val A b).toNat) / 2 ^ w : Nat) : Int)
  | .subBorrow _ a b => if (val A a).toNat < (val A b).toNat then 1 else 0
  | .mulQuot w k a => (((k * (val A a).toNat) / 2 ^ w : Nat) : Int)
  | .divQuot _ a d => (((val A a).toNat / d : Nat) : Int)
  | .remAtom _ a d => (((val A a).toNat % d : Nat) : Int)
  | .truncQuot _ v a => (((val A a).toNat / 2 ^ v : Nat) : Int)
  | .truncRem _ v a => (((val A a).toNat % 2 ^ v : Nat) : Int)
  | .mulExact _ a _ b => (((val A a).toNat * (val A b).toNat : Nat) : Int)
  | .mulExactQuot _ a _ b d => ((((val A a).toNat * (val A b).toNat) / d : Nat) : Int)
  | .mulExactRem _ a _ b d => ((((val A a).toNat * (val A b).toNat) % d : Nat) : Int)
  | .extHiQuot _ lo len a => ((((val A a).toNat / 2 ^ lo) / 2 ^ len : Nat) : Int)
  | .extHiRem _ lo len a => ((((val A a).toNat / 2 ^ lo) % 2 ^ len : Nat) : Int)

def MAtomDef.beq : MAtomDef → MAtomDef → Bool
  | .tm w1 t1, .tm w2 t2 => if h : w1 = w2 then (h ▸ t1) == t2 else false
  | .addCarry w1 a1 b1, .addCarry w2 a2 b2 =>
    if h : w1 = w2 then (h ▸ a1) == a2 && (h ▸ b1) == b2 else false
  | .subBorrow w1 a1 b1, .subBorrow w2 a2 b2 =>
    if h : w1 = w2 then (h ▸ a1) == a2 && (h ▸ b1) == b2 else false
  | .mulQuot w1 k1 a1, .mulQuot w2 k2 a2 =>
    if h : w1 = w2 then k1 == k2 && (h ▸ a1) == a2 else false
  | .divQuot w1 a1 d1, .divQuot w2 a2 d2 =>
    if h : w1 = w2 then (h ▸ a1) == a2 && d1 == d2 else false
  | .remAtom w1 a1 d1, .remAtom w2 a2 d2 =>
    if h : w1 = w2 then (h ▸ a1) == a2 && d1 == d2 else false
  | .truncQuot w1 v1 a1, .truncQuot w2 v2 a2 =>
    if h : w1 = w2 then v1 == v2 && (h ▸ a1) == a2 else false
  | .truncRem w1 v1 a1, .truncRem w2 v2 a2 =>
    if h : w1 = w2 then v1 == v2 && (h ▸ a1) == a2 else false
  | .mulExact w1 a1 w2 b1, .mulExact w1' a2 w2' b2 =>
    (if h1 : w1 = w1' then if h2 : w2 = w2' then (h1 ▸ a1) == a2 && (h2 ▸ b1) == b2 else false else false) ||
    (if h1 : w1 = w2' then if h2 : w2 = w1' then (h1 ▸ a1) == b2 && (h2 ▸ b1) == a2 else false else false)
  | .mulExactQuot w1 a1 w2 b1 d1, .mulExactQuot w1' a2 w2' b2 d2 =>
    d1 == d2 &&
    ((if h1 : w1 = w1' then if h2 : w2 = w2' then (h1 ▸ a1) == a2 && (h2 ▸ b1) == b2 else false else false) ||
     (if h1 : w1 = w2' then if h2 : w2 = w1' then (h1 ▸ a1) == b2 && (h2 ▸ b1) == a2 else false else false))
  | .mulExactRem w1 a1 w2 b1 d1, .mulExactRem w1' a2 w2' b2 d2 =>
    d1 == d2 &&
    ((if h1 : w1 = w1' then if h2 : w2 = w2' then (h1 ▸ a1) == a2 && (h2 ▸ b1) == b2 else false else false) ||
     (if h1 : w1 = w2' then if h2 : w2 = w1' then (h1 ▸ a1) == b2 && (h2 ▸ b1) == a2 else false else false))
  | .extHiQuot w1 lo1 len1 a1, .extHiQuot w2 lo2 len2 a2 =>
    if h : w1 = w2 then lo1 == lo2 && len1 == len2 && (h ▸ a1) == a2 else false
  | .extHiRem w1 lo1 len1 a1, .extHiRem w2 lo2 len2 a2 =>
    if h : w1 = w2 then lo1 == lo2 && len1 == len2 && (h ▸ a1) == a2 else false
  | _, _ => false

theorem MAtomDef.beq_eval_eq (A : Env) :
    ∀ {d1 d2 : MAtomDef}, d1.beq d2 = true → d1.eval A = d2.eval A := by
  intro d1 d2 h
  cases d1 <;> cases d2 <;> simp only [MAtomDef.beq] at h
  all_goals try cases h
  · split at h
    · rename_i hw; subst hw; simp only [beq_iff_eq] at h; subst h; rfl
    · cases h
  · split at h
    · rename_i hw; subst hw; simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
    · cases h
  · split at h
    · rename_i hw; subst hw; simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
    · cases h
  · split at h
    · rename_i hw; subst hw; simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
    · cases h
  · split at h
    · rename_i hw; subst hw; simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
    · cases h
  · split at h
    · rename_i hw; subst hw; simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
    · cases h
  · split at h
    · rename_i hw; subst hw; simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
    · cases h
  · split at h
    · rename_i hw; subst hw; simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
    · cases h
  · simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rename_i hw1; subst hw1
        split at h
        · rename_i hw2; subst hw2; simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, rfl⟩ := h; rfl
        · cases h
      · cases h
    · split at h
      · rename_i hw1; subst hw1
        split at h
        · rename_i hw2; subst hw2; simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, rfl⟩ := h; simp [MAtomDef.eval, Nat.mul_comm]
        · cases h
      · cases h
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h | h⟩ := h
    · split at h
      · rename_i hw1; subst hw1
        split at h
        · rename_i hw2; subst hw2; simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, rfl⟩ := h; rfl
        · cases h
      · cases h
    · split at h
      · rename_i hw1; subst hw1
        split at h
        · rename_i hw2; subst hw2; simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, rfl⟩ := h; simp [MAtomDef.eval, Nat.mul_comm]
        · cases h
      · cases h
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h | h⟩ := h
    · split at h
      · rename_i hw1; subst hw1
        split at h
        · rename_i hw2; subst hw2; simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, rfl⟩ := h; rfl
        · cases h
      · cases h
    · split at h
      · rename_i hw1; subst hw1
        split at h
        · rename_i hw2; subst hw2; simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, rfl⟩ := h; simp [MAtomDef.eval, Nat.mul_comm]
        · cases h
      · cases h
  · split at h
    · rename_i hw; subst hw; simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; rfl
    · cases h
  · split at h
    · rename_i hw; subst hw; simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; rfl
    · cases h

def evalMAtoms (atoms : List MAtomDef) (A : Env) (k : Atom) : Int :=
  match atoms[k]? with
  | some d => d.eval A
  | none => 0

theorem evalRow_mPrefix (atoms extra : List MAtomDef) (A : Env) :
    ∀ (k : Nat) (cs : List Int), k + cs.length ≤ atoms.length →
      evalRow (evalMAtoms (atoms ++ extra) A) k cs = evalRow (evalMAtoms atoms A) k cs
  | _, [], _ => rfl
  | k, c :: cs, h => by
    have hk : k < atoms.length := by simp at h; omega
    have hcs : (k + 1) + cs.length ≤ atoms.length := by simp at h; omega
    simp only [evalRow, evalRow_mPrefix atoms extra A (k + 1) cs hcs]
    simp only [evalMAtoms, List.getElem?_append_left hk]

theorem LExpr.eval_mPrefix (atoms extra : List MAtomDef) (A : Env) (e : LExpr)
    (hb : e.bounded atoms.length) :
    e.eval (evalMAtoms (atoms ++ extra) A) = e.eval (evalMAtoms atoms A) := by
  simp only [LExpr.eval]
  rw [evalRow_mPrefix atoms extra A 0 e.coeffs (by simpa [LExpr.bounded, rowBounded] using hb)]

theorem fact_holds_mPrefix (atoms extra : List MAtomDef) (A : Env) (f : Fact)
    (hb : factBounded atoms.length f) :
    f.holds (evalMAtoms (atoms ++ extra) A) ↔ f.holds (evalMAtoms atoms A) := by
  simp only [Fact.holds]
  rw [evalRow_mPrefix atoms extra A 0 f.coeffs (by simpa [factBounded, rowBounded] using hb)]

/-- A conjunctive modular-arithmetic branch: atoms, linear facts, exact product definitions
`(k, ea, eb)` recording `x_k = ea * eb`, and cached boolean condition values `conds` so
shared `if` conditions are split at most once per branch. -/
structure MBranch where
  atoms : List MAtomDef := []
  hyps  : List Fact := []
  prods : List (Nat × LExpr × LExpr) := []
  conds : List (Tm .bool × Bool) := []
  deriving Repr, Inhabited

def MBranch.wf (b : MBranch) : Prop :=
  (∀ f ∈ b.hyps, factBounded b.atoms.length f) ∧
  (∀ p ∈ b.prods, p.1 < b.atoms.length ∧ p.2.1.bounded b.atoms.length ∧ p.2.2.bounded b.atoms.length)

def MBranch.sat (b : MBranch) (A : Env) : Prop :=
  (∀ f ∈ b.hyps, f.holds (evalMAtoms b.atoms A)) ∧
  (∀ p ∈ b.prods, evalMAtoms b.atoms A p.1 =
    p.2.1.eval (evalMAtoms b.atoms A) * p.2.2.eval (evalMAtoms b.atoms A)) ∧
  (∀ c ∈ b.conds, val A c.1 = c.2)

def MBranch.addAtom (b : MBranch) (d : MAtomDef) : Nat × MBranch :=
  (b.atoms.length, { b with atoms := b.atoms ++ [d] })

def MBranch.addHyp (b : MBranch) (f : Fact) : MBranch :=
  { b with hyps := b.hyps ++ [f] }

def MBranch.addHyps (b : MBranch) (fs : List Fact) : MBranch :=
  { b with hyps := b.hyps ++ fs }

def MBranch.addProd (b : MBranch) (k : Nat) (ea eb : LExpr) : MBranch :=
  { b with prods := b.prods ++ [(k, ea, eb)] }

def MBranch.addCond (b : MBranch) (c : Tm .bool) (v : Bool) : MBranch :=
  { b with conds := (c, v) :: b.conds }

theorem MBranch.addAtom_wf_sat (b : MBranch) (d : MAtomDef) (A : Env)
    (hwf : b.wf) (hsat : b.sat A) :
    ({ b with atoms := b.atoms ++ [d] } : MBranch).wf ∧
    ({ b with atoms := b.atoms ++ [d] } : MBranch).sat A := by
  have hle : b.atoms.length ≤ (b.atoms ++ [d]).length := by simp
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, hsat.2.2⟩⟩
  · intro f hf; exact rowBounded_mono hle (hwf.1 f hf)
  · intro p hp
    have ⟨h1, h2, h3⟩ := hwf.2 p hp
    exact ⟨Nat.lt_of_lt_of_le h1 hle, rowBounded_mono hle h2, rowBounded_mono hle h3⟩
  · intro f hf; exact (fact_holds_mPrefix b.atoms [d] A f (hwf.1 f hf)).2 (hsat.1 f hf)
  · intro p hp
    have ⟨h1, h2, h3⟩ := hwf.2 p hp
    rw [evalMAtoms, List.getElem?_append_left h1,
      LExpr.eval_mPrefix b.atoms [d] A p.2.1 h2,
      LExpr.eval_mPrefix b.atoms [d] A p.2.2 h3]
    exact hsat.2.1 p hp

theorem MBranch.addHyps_spec (b : MBranch) (fs : List Fact) (A : Env)
    (hwf : b.wf) (hsat : b.sat A)
    (hf_wf : ∀ f ∈ fs, factBounded b.atoms.length f)
    (hf_sat : ∀ f ∈ fs, f.holds (evalMAtoms b.atoms A)) :
    (b.addHyps fs).wf ∧ (b.addHyps fs).sat A := by
  refine ⟨⟨?_, hwf.2⟩, ⟨?_, hsat.2.1, hsat.2.2⟩⟩
  · intro f hf; simp only [MBranch.addHyps, List.mem_append] at hf
    rcases hf with hf | hf
    · exact hwf.1 f hf
    · exact hf_wf f hf
  · intro f hf; simp only [MBranch.addHyps, List.mem_append] at hf
    rcases hf with hf | hf
    · exact hsat.1 f hf
    · exact hf_sat f hf

theorem MBranch.addProd_spec (b : MBranch) (k : Nat) (ea eb : LExpr) (A : Env)
    (hwf : b.wf) (hsat : b.sat A)
    (hk : k < b.atoms.length) (hea : ea.bounded b.atoms.length) (heb : eb.bounded b.atoms.length)
    (heq : evalMAtoms b.atoms A k = ea.eval (evalMAtoms b.atoms A) * eb.eval (evalMAtoms b.atoms A)) :
    (b.addProd k ea eb).wf ∧ (b.addProd k ea eb).sat A := by
  refine ⟨⟨hwf.1, ?_⟩, ⟨hsat.1, ?_, hsat.2.2⟩⟩
  · intro p hp; simp only [MBranch.addProd, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact hwf.2 p hp
    · exact ⟨hk, hea, heb⟩
  · intro p hp; simp only [MBranch.addProd, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact hsat.2.1 p hp
    · exact heq

theorem MBranch.addCond_spec (b : MBranch) (c : Tm .bool) (v : Bool) (A : Env)
    (hwf : b.wf) (hsat : b.sat A) (hv : val A c = v) :
    (b.addCond c v).wf ∧ (b.addCond c v).sat A := by
  refine ⟨hwf, ⟨hsat.1, hsat.2.1, ?_⟩⟩
  intro p hp
  simp only [MBranch.addCond, List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact hv
  · exact hsat.2.2 p hp

/-- Intern an opaque `w`-bit term atom `t`, adding range `[0, 2^w - 1]` if new. -/
def MBranch.addTmAtom (b : MBranch) (w : Nat) (t : Tm (.bv w)) : LExpr × MBranch :=
  match b.atoms.findIdx? (fun d => d.beq (.tm w t)) with
  | some k => (LExpr.atom k, b)
  | none =>
    let (k, b1) := b.addAtom (.tm w t)
    let e := LExpr.atom k
    let b2 := b1.addHyps [LExpr.le (LExpr.ofInt 0) e, LExpr.le e (LExpr.ofInt ((2 ^ w : Nat) - 1))]
    (e, b2)

theorem MBranch.addTmAtom_spec (b : MBranch) (w : Nat) (t : Tm (.bv w)) (A : Env)
    (hwf : b.wf) (hsat : b.sat A) :
    let (e, b') := b.addTmAtom w t
    (∃ extra, b'.atoms = b.atoms ++ extra) ∧
    b'.wf ∧
    b'.sat A ∧
    e.bounded b'.atoms.length ∧
    e.eval (evalMAtoms b'.atoms A) = ((val A t).toNat : Int) := by
  unfold MBranch.addTmAtom
  cases hk : b.atoms.findIdx? (fun d => d.beq (.tm w t)) with
  | some k =>
    have hlt : k < b.atoms.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hk).1
    have hpred := (List.findIdx?_eq_some_iff_getElem.mp hk).2.1
    have hval := MAtomDef.beq_eval_eq A hpred
    refine ⟨⟨[], by simp⟩, hwf, hsat, LExpr.bounded_atom hlt, ?_⟩
    simp only [LExpr.eval_atom, evalMAtoms, List.getElem?_eq_getElem hlt]
    simpa [MAtomDef.eval] using hval
  | none =>
    simp only [MBranch.addAtom]
    have ⟨hw1, hs1⟩ := MBranch.addAtom_wf_sat b (.tm w t) A hwf hsat
    have hk_lt : b.atoms.length < (b.atoms ++ [MAtomDef.tm w t]).length := by simp
    have hb_e : (LExpr.atom b.atoms.length).bounded (b.atoms ++ [MAtomDef.tm w t]).length :=
      LExpr.bounded_atom hk_lt
    have hv : (LExpr.atom b.atoms.length).eval (evalMAtoms (b.atoms ++ [MAtomDef.tm w t]) A) =
        ((val A t).toNat : Int) := by
      simp [LExpr.eval_atom, evalMAtoms, MAtomDef.eval]
    have hlt := (val A t).isLt
    let fs := [LExpr.le (LExpr.ofInt 0) (LExpr.atom b.atoms.length),
      LExpr.le (LExpr.atom b.atoms.length) (LExpr.ofInt ((2 ^ w : Nat) - 1))]
    have hhyps := MBranch.addHyps_spec { b with atoms := b.atoms ++ [MAtomDef.tm w t] } fs A hw1 hs1 (by
      intro f hf; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact LExpr.bounded_le (LExpr.bounded_ofInt _ _) hb_e
      · exact LExpr.bounded_le hb_e (LExpr.bounded_ofInt _ _)) (by
      intro f hf; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · rw [LExpr.le_holds, LExpr.eval_ofInt, hv]; omega
      · rw [LExpr.le_holds, LExpr.eval_ofInt, hv]; omega)
    exact ⟨⟨[MAtomDef.tm w t], rfl⟩, hhyps.1, hhyps.2, hb_e, hv⟩

/-- Add (or reuse if already interned!) a division-with-remainder relation
`ea = d * eq + er, 0 ≤ eq, 0 ≤ er ≤ d - 1`. -/
def mAddDivRem (b : MBranch) (ea : LExpr) (d : Nat) (qDef rDef : MAtomDef) : LExpr × LExpr × MBranch :=
  match b.atoms.findIdx? (fun x => x.beq qDef), b.atoms.findIdx? (fun x => x.beq rDef) with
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

private theorem mAddDivRem_fresh_spec (A : Env) (b : MBranch) (ea : LExpr) (n d : Nat) (hd : 0 < d)
    (qDef rDef : MAtomDef)
    (hwf : b.wf) (hsat : b.sat A)
    (hea_b : ea.bounded b.atoms.length)
    (hea_v : ea.eval (evalMAtoms b.atoms A) = (n : Int))
    (hq_def : qDef.eval A = ((n / d : Nat) : Int))
    (hr_def : rDef.eval A = ((n % d : Nat) : Int)) :
    let (kq, b1) := b.addAtom qDef
    let (kr, b2) := b1.addAtom rDef
    let eq := LExpr.atom kq
    let er := LExpr.atom kr
    let b3 := b2.addHyps (
      LExpr.eqFacts ea ((eq.scale (d : Int)).add er) ++
      [LExpr.le (LExpr.ofInt 0) eq,
       LExpr.le (LExpr.ofInt 0) er,
       LExpr.le er (LExpr.ofInt ((d : Int) - 1))])
    (∃ extra, b3.atoms = b.atoms ++ extra) ∧
    b3.wf ∧ b3.sat A ∧
    eq.bounded b3.atoms.length ∧ er.bounded b3.atoms.length ∧
    eq.eval (evalMAtoms b3.atoms A) = ((n / d : Nat) : Int) ∧
    er.eval (evalMAtoms b3.atoms A) = ((n % d : Nat) : Int) := by
  simp only [MBranch.addAtom, MBranch.addHyps]
  have ⟨hw1, hs1⟩ := MBranch.addAtom_wf_sat b qDef A hwf hsat
  have ⟨hw2, hs2⟩ := MBranch.addAtom_wf_sat { b with atoms := b.atoms ++ [qDef] } rDef A hw1 hs1
  have hcat : b.atoms ++ [qDef] ++ [rDef] = b.atoms ++ [qDef, rDef] := by simp [List.append_assoc]
  have hlen : (b.atoms ++ [qDef] ++ [rDef]).length = b.atoms.length + 2 := by simp
  have hea_b' : ea.bounded (b.atoms ++ [qDef] ++ [rDef]).length := rowBounded_mono (by omega) hea_b
  have heq_b : (LExpr.atom b.atoms.length).bounded (b.atoms ++ [qDef] ++ [rDef]).length :=
    LExpr.bounded_atom (by omega)
  have her_b : (LExpr.atom (b.atoms ++ [qDef]).length).bounded (b.atoms ++ [qDef] ++ [rDef]).length :=
    LExpr.bounded_atom (by simp)
  have hea_v' : ea.eval (evalMAtoms (b.atoms ++ [qDef] ++ [rDef]) A) = (n : Int) := by
    rw [hcat, LExpr.eval_mPrefix b.atoms [qDef, rDef] A ea hea_b, hea_v]
  have hq_v : (LExpr.atom b.atoms.length).eval (evalMAtoms (b.atoms ++ [qDef] ++ [rDef]) A) =
      ((n / d : Nat) : Int) := by
    rw [LExpr.eval_atom, hcat, evalMAtoms, List.getElem?_append_right (Nat.le_refl _)]; simp [hq_def]
  have hr_v : (LExpr.atom (b.atoms ++ [qDef]).length).eval (evalMAtoms (b.atoms ++ [qDef] ++ [rDef]) A) =
      ((n % d : Nat) : Int) := by
    rw [LExpr.eval_atom, evalMAtoms, List.getElem?_append_right (Nat.le_refl _)]; simp [hr_def]
  have hdiv := Nat.div_add_mod n d
  have hmod_lt := Nat.mod_lt n hd
  have hmul : (d : Int) * ((n / d : Nat) : Int) = ((d * (n / d) : Nat) : Int) := by simp [Int.natCast_mul]
  let fs := LExpr.eqFacts ea (((LExpr.atom b.atoms.length).scale (d : Int)).add (LExpr.atom (b.atoms ++ [qDef]).length)) ++
    [LExpr.le (LExpr.ofInt 0) (LExpr.atom b.atoms.length),
     LExpr.le (LExpr.ofInt 0) (LExpr.atom (b.atoms ++ [qDef]).length),
     LExpr.le (LExpr.atom (b.atoms ++ [qDef]).length) (LExpr.ofInt ((d : Int) - 1))]
  have hhyps := MBranch.addHyps_spec { b with atoms := b.atoms ++ [qDef] ++ [rDef] } fs A hw2 hs2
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

theorem mAddDivRem_spec (A : Env) (b : MBranch) (ea : LExpr) (n d : Nat) (hd : 0 < d)
    (qDef rDef : MAtomDef)
    (hwf : b.wf) (hsat : b.sat A)
    (hea_b : ea.bounded b.atoms.length)
    (hea_v : ea.eval (evalMAtoms b.atoms A) = (n : Int))
    (hq_def : qDef.eval A = ((n / d : Nat) : Int))
    (hr_def : rDef.eval A = ((n % d : Nat) : Int)) :
    let res := mAddDivRem b ea d qDef rDef
    (∃ extra, res.2.2.atoms = b.atoms ++ extra) ∧
    res.2.2.wf ∧
    res.2.2.sat A ∧
    res.1.bounded res.2.2.atoms.length ∧
    res.2.1.bounded res.2.2.atoms.length ∧
    res.1.eval (evalMAtoms res.2.2.atoms A) = ((n / d : Nat) : Int) ∧
    res.2.1.eval (evalMAtoms res.2.2.atoms A) = ((n % d : Nat) : Int) := by
  unfold mAddDivRem
  cases hkq : b.atoms.findIdx? (fun x => x.beq qDef) with
  | some kq =>
    cases hkr : b.atoms.findIdx? (fun x => x.beq rDef) with
    | some kr =>
      have hltq : kq < b.atoms.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hkq).1
      have hltr : kr < b.atoms.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hkr).1
      have hqv := MAtomDef.beq_eval_eq A (List.findIdx?_eq_some_iff_getElem.mp hkq).2.1
      have hrv := MAtomDef.beq_eval_eq A (List.findIdx?_eq_some_iff_getElem.mp hkr).2.1
      refine ⟨⟨[], by simp⟩, hwf, hsat, LExpr.bounded_atom hltq, LExpr.bounded_atom hltr, ?_, ?_⟩
      · simp only [LExpr.eval_atom, evalMAtoms, List.getElem?_eq_getElem hltq]; rw [hqv, hq_def]
      · simp only [LExpr.eval_atom, evalMAtoms, List.getElem?_eq_getElem hltr]; rw [hrv, hr_def]
    | none => exact mAddDivRem_fresh_spec A b ea n d hd qDef rDef hwf hsat hea_b hea_v hq_def hr_def
  | none => exact mAddDivRem_fresh_spec A b ea n d hd qDef rDef hwf hsat hea_b hea_v hq_def hr_def

/-- Intern an exact product atom `mulExact w1 a w2 b` with range `[0, (2^w1 - 1) * (2^w2 - 1)]`
and product definition `(k, ea, eb)` recorded in `b.prods`. -/
def mAddMulExact (b : MBranch) (ea eb : LExpr) (w1 : Nat) (a : Tm (.bv w1))
    (w2 : Nat) (b' : Tm (.bv w2)) : LExpr × MBranch :=
  let defn := MAtomDef.mulExact w1 a w2 b'
  match b.atoms.findIdx? (fun d => d.beq defn) with
  | some k => (LExpr.atom k, b)
  | none =>
    let (k, b1) := b.addAtom defn
    let e := LExpr.atom k
    let maxP : Int := (((2 ^ w1 - 1) * (2 ^ w2 - 1) : Nat) : Int)
    let b2 := b1.addHyps [LExpr.le (LExpr.ofInt 0) e, LExpr.le e (LExpr.ofInt maxP)]
    let b3 := b2.addProd k ea eb
    (e, b3)

theorem mAddMulExact_spec (A : Env) (b : MBranch) (ea eb : LExpr)
    (w1 : Nat) (a : Tm (.bv w1)) (w2 : Nat) (b' : Tm (.bv w2))
    (hwf : b.wf) (hsat : b.sat A)
    (hea_b : ea.bounded b.atoms.length) (heb_b : eb.bounded b.atoms.length)
    (hea_v : ea.eval (evalMAtoms b.atoms A) = ((val A a).toNat : Int))
    (heb_v : eb.eval (evalMAtoms b.atoms A) = ((val A b').toNat : Int)) :
    let res := mAddMulExact b ea eb w1 a w2 b'
    (∃ extra, res.2.atoms = b.atoms ++ extra) ∧
    res.2.wf ∧
    res.2.sat A ∧
    res.1.bounded res.2.atoms.length ∧
    res.1.eval (evalMAtoms res.2.atoms A) = (((val A a).toNat * (val A b').toNat : Nat) : Int) := by
  dsimp only
  unfold mAddMulExact
  cases hk : b.atoms.findIdx? (fun d => d.beq (MAtomDef.mulExact w1 a w2 b')) with
  | some k =>
    simp only [hk]
    have hlt : k < b.atoms.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hk).1
    have hval := MAtomDef.beq_eval_eq A (List.findIdx?_eq_some_iff_getElem.mp hk).2.1
    refine ⟨⟨[], by simp⟩, hwf, hsat, LExpr.bounded_atom hlt, ?_⟩
    simp only [LExpr.eval_atom, evalMAtoms, List.getElem?_eq_getElem hlt]
    simpa [MAtomDef.eval] using hval
  | none =>
    simp only [hk, MBranch.addAtom]
    have ⟨hw1, hs1⟩ := MBranch.addAtom_wf_sat b (.mulExact w1 a w2 b') A hwf hsat
    have hk_lt : b.atoms.length < (b.atoms ++ [MAtomDef.mulExact w1 a w2 b']).length := by simp
    have hle : b.atoms.length ≤ (b.atoms ++ [MAtomDef.mulExact w1 a w2 b']).length := by simp
    have hb_e : (LExpr.atom b.atoms.length).bounded (b.atoms ++ [MAtomDef.mulExact w1 a w2 b']).length :=
      LExpr.bounded_atom hk_lt
    have hv : (LExpr.atom b.atoms.length).eval (evalMAtoms (b.atoms ++ [MAtomDef.mulExact w1 a w2 b']) A) =
        (((val A a).toNat * (val A b').toNat : Nat) : Int) := by
      simp [LExpr.eval_atom, evalMAtoms, MAtomDef.eval]
    have hlt1 : (val A a).toNat ≤ 2 ^ w1 - 1 := Nat.le_sub_one_of_lt (val A a).isLt
    have hlt2 : (val A b').toNat ≤ 2 ^ w2 - 1 := Nat.le_sub_one_of_lt (val A b').isLt
    have hmul_le : (val A a).toNat * (val A b').toNat ≤ (2 ^ w1 - 1) * (2 ^ w2 - 1) :=
      Nat.mul_le_mul hlt1 hlt2
    let fs := [LExpr.le (LExpr.ofInt 0) (LExpr.atom b.atoms.length),
      LExpr.le (LExpr.atom b.atoms.length) (LExpr.ofInt ((((2 ^ w1 - 1) * (2 ^ w2 - 1) : Nat) : Int)))]
    have hhyps := MBranch.addHyps_spec { b with atoms := b.atoms ++ [MAtomDef.mulExact w1 a w2 b'] } fs A hw1 hs1
      (by
        intro f hf; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact LExpr.bounded_le (LExpr.bounded_ofInt _ _) hb_e
        · exact LExpr.bounded_le hb_e (LExpr.bounded_ofInt _ _))
      (by
        intro f hf; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · rw [LExpr.le_holds, LExpr.eval_ofInt, hv]; exact Int.natCast_nonneg _
        · rw [LExpr.le_holds, LExpr.eval_ofInt, hv]; exact Int.ofNat_le.mpr hmul_le)
    have hprod := MBranch.addProd_spec
      (MBranch.addHyps { b with atoms := b.atoms ++ [MAtomDef.mulExact w1 a w2 b'] } fs)
      b.atoms.length ea eb A hhyps.1 hhyps.2 hk_lt
      (rowBounded_mono hle hea_b) (rowBounded_mono hle heb_b) (by
        dsimp only [MBranch.addHyps]
        rw [LExpr.eval_mPrefix b.atoms [MAtomDef.mulExact w1 a w2 b'] A ea hea_b,
          LExpr.eval_mPrefix b.atoms [MAtomDef.mulExact w1 a w2 b'] A eb heb_b,
          hea_v, heb_v]
        simp only [evalMAtoms, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, MAtomDef.eval, Int.natCast_mul])
    exact ⟨⟨[MAtomDef.mulExact w1 a w2 b'], rfl⟩, hprod.1, hprod.2, hb_e, hv⟩

/-- Add (or reuse!) constant multiplication modulo `2^w`: `res = km * ea - 2^w * eq`. -/
def mAddMulConst (b : MBranch) (ea : LExpr) (w km : Nat) (x : Tm (.bv w)) : LExpr × MBranch :=
  let M : Int := (2 ^ w : Nat)
  match b.atoms.findIdx? (fun d => d.beq (.mulQuot w km x)) with
  | some kq =>
    let eq := LExpr.atom kq
    ((ea.scale (km : Int)).sub (eq.scale M), b)
  | none =>
    let (kq, b1) := b.addAtom (.mulQuot w km x)
    let eq := LExpr.atom kq
    let res := (ea.scale (km : Int)).sub (eq.scale M)
    let b2 := b1.addHyps [
      LExpr.le (LExpr.ofInt 0) eq,
      LExpr.le (LExpr.ofInt 0) res,
      LExpr.le res (LExpr.ofInt (M - 1))]
    (res, b2)

theorem mAddMulConst_spec (A : Env) (b : MBranch) (ea : LExpr) (w km : Nat) (x : Tm (.bv w))
    (hwf : b.wf) (hsat : b.sat A)
    (hea_b : ea.bounded b.atoms.length)
    (hea_v : ea.eval (evalMAtoms b.atoms A) = ((val A x).toNat : Int)) :
    (∃ extra, (mAddMulConst b ea w km x).2.atoms = b.atoms ++ extra) ∧
    (mAddMulConst b ea w km x).2.wf ∧
    (mAddMulConst b ea w km x).2.sat A ∧
    (mAddMulConst b ea w km x).1.bounded (mAddMulConst b ea w km x).2.atoms.length ∧
    (mAddMulConst b ea w km x).1.eval (evalMAtoms (mAddMulConst b ea w km x).2.atoms A) =
      ((km * (val A x).toNat % 2 ^ w : Nat) : Int) := by
  unfold mAddMulConst
  cases hk : b.atoms.findIdx? (fun d => d.beq (.mulQuot w km x)) with
  | some kq =>
    have hlt : kq < b.atoms.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hk).1
    have hval := MAtomDef.beq_eval_eq A (List.findIdx?_eq_some_iff_getElem.mp hk).2.1
    have heq_b : (LExpr.atom kq).bounded b.atoms.length := LExpr.bounded_atom hlt
    have heq_v : (LExpr.atom kq).eval (evalMAtoms b.atoms A) = ((km * (val A x).toNat / 2 ^ w : Nat) : Int) := by
      simp only [LExpr.eval_atom, evalMAtoms, List.getElem?_eq_getElem hlt]
      simpa [MAtomDef.eval] using hval
    have hdiv := Nat.div_add_mod (km * (val A x).toNat) (2 ^ w)
    refine ⟨⟨[], by simp⟩, hwf, hsat,
      LExpr.bounded_sub (LExpr.bounded_scale hea_b) (LExpr.bounded_scale heq_b), ?_⟩
    simp only [LExpr.eval_sub, LExpr.eval_scale, hea_v, heq_v]
    have h1 : (km : Int) * ((val A x).toNat : Int) = ((km * (val A x).toNat : Nat) : Int) := by simp [Int.natCast_mul]
    have h2 : ((2 ^ w : Nat) : Int) * ((km * (val A x).toNat / 2 ^ w : Nat) : Int) =
        (((2 ^ w) * (km * (val A x).toNat / 2 ^ w) : Nat) : Int) := by simp [Int.natCast_mul]
    rw [h1, h2]; omega
  | none =>
    simp only [MBranch.addAtom, MBranch.addHyps]
    have ⟨hw1, hs1⟩ := MBranch.addAtom_wf_sat b (.mulQuot w km x) A hwf hsat
    have hlen : (b.atoms ++ [MAtomDef.mulQuot w km x]).length = b.atoms.length + 1 := by simp
    have hea_b' : ea.bounded (b.atoms ++ [MAtomDef.mulQuot w km x]).length := rowBounded_mono (by omega) hea_b
    have heq_b : (LExpr.atom b.atoms.length).bounded (b.atoms ++ [MAtomDef.mulQuot w km x]).length :=
      LExpr.bounded_atom (by omega)
    let res := (ea.scale (km : Int)).sub ((LExpr.atom b.atoms.length).scale ((2 ^ w : Nat) : Int))
    have hres_b : res.bounded (b.atoms ++ [MAtomDef.mulQuot w km x]).length :=
      LExpr.bounded_sub (LExpr.bounded_scale hea_b') (LExpr.bounded_scale heq_b)
    have hea_v' : ea.eval (evalMAtoms (b.atoms ++ [MAtomDef.mulQuot w km x]) A) = ((val A x).toNat : Int) := by
      rw [LExpr.eval_mPrefix b.atoms [MAtomDef.mulQuot w km x] A ea hea_b, hea_v]
    have heq_v : (LExpr.atom b.atoms.length).eval (evalMAtoms (b.atoms ++ [MAtomDef.mulQuot w km x]) A) =
        ((km * (val A x).toNat / 2 ^ w : Nat) : Int) := by
      rw [LExpr.eval_atom, evalMAtoms, List.getElem?_append_right (Nat.le_refl _)]; simp [MAtomDef.eval]
    have hdiv := Nat.div_add_mod (km * (val A x).toNat) (2 ^ w)
    have hmod_lt := Nat.mod_lt (km * (val A x).toNat) (Nat.two_pow_pos w)
    have hres_v : res.eval (evalMAtoms (b.atoms ++ [MAtomDef.mulQuot w km x]) A) =
        ((km * (val A x).toNat % 2 ^ w : Nat) : Int) := by
      simp only [res, LExpr.eval_sub, LExpr.eval_scale, hea_v', heq_v]
      have h1 : (km : Int) * ((val A x).toNat : Int) = ((km * (val A x).toNat : Nat) : Int) := by simp [Int.natCast_mul]
      have h2 : ((2 ^ w : Nat) : Int) * ((km * (val A x).toNat / 2 ^ w : Nat) : Int) =
          (((2 ^ w) * (km * (val A x).toNat / 2 ^ w) : Nat) : Int) := by simp [Int.natCast_mul]
      rw [h1, h2]; omega
    let fs := [LExpr.le (LExpr.ofInt 0) (LExpr.atom b.atoms.length),
      LExpr.le (LExpr.ofInt 0) res,
      LExpr.le res (LExpr.ofInt (((2 ^ w : Nat) : Int) - 1))]
    have hhyps := MBranch.addHyps_spec { b with atoms := b.atoms ++ [MAtomDef.mulQuot w km x] } fs A hw1 hs1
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
    exact ⟨⟨[MAtomDef.mulQuot w km x], rfl⟩, hhyps.1, hhyps.2, hres_b, hres_v⟩

/-- Add (or reuse!) wrapping addition `res = ea + eb - 2^w * carry`. -/
def mAddWrapAdd (b : MBranch) (ea eb : LExpr) (w : Nat) (a b' : Tm (.bv w)) : LExpr × MBranch :=
  let M : Int := (2 ^ w : Nat)
  match b.atoms.findIdx? (fun d => d.beq (.addCarry w a b')) with
  | some kc =>
    let ec := LExpr.atom kc
    ((ea.add eb).sub (ec.scale M), b)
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

theorem mAddWrapAdd_spec (A : Env) (b : MBranch) (ea eb : LExpr) (w : Nat) (a b' : Tm (.bv w))
    (hwf : b.wf) (hsat : b.sat A)
    (hea_b : ea.bounded b.atoms.length) (heb_b : eb.bounded b.atoms.length)
    (hea_v : ea.eval (evalMAtoms b.atoms A) = ((val A a).toNat : Int))
    (heb_v : eb.eval (evalMAtoms b.atoms A) = ((val A b').toNat : Int)) :
    (∃ extra, (mAddWrapAdd b ea eb w a b').2.atoms = b.atoms ++ extra) ∧
    (mAddWrapAdd b ea eb w a b').2.wf ∧
    (mAddWrapAdd b ea eb w a b').2.sat A ∧
    (mAddWrapAdd b ea eb w a b').1.bounded (mAddWrapAdd b ea eb w a b').2.atoms.length ∧
    (mAddWrapAdd b ea eb w a b').1.eval (evalMAtoms (mAddWrapAdd b ea eb w a b').2.atoms A) =
      (((val A a + val A b').toNat : Nat) : Int) := by
  unfold mAddWrapAdd
  cases hk : b.atoms.findIdx? (fun d => d.beq (.addCarry w a b')) with
  | some kc =>
    have hlt : kc < b.atoms.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hk).1
    have hval := MAtomDef.beq_eval_eq A (List.findIdx?_eq_some_iff_getElem.mp hk).2.1
    have hec_b : (LExpr.atom kc).bounded b.atoms.length := LExpr.bounded_atom hlt
    have hec_v : (LExpr.atom kc).eval (evalMAtoms b.atoms A) =
        ((((val A a).toNat + (val A b').toNat) / 2 ^ w : Nat) : Int) := by
      simp only [LExpr.eval_atom, evalMAtoms, List.getElem?_eq_getElem hlt]
      simpa [MAtomDef.eval] using hval
    have hdiv := Nat.div_add_mod ((val A a).toNat + (val A b').toNat) (2 ^ w)
    have hmul : ((2 ^ w : Nat) : Int) * ((((val A a).toNat + (val A b').toNat) / 2 ^ w : Nat) : Int) =
        (((2 ^ w) * (((val A a).toNat + (val A b').toNat) / 2 ^ w) : Nat) : Int) := by simp [Int.natCast_mul]
    refine ⟨⟨[], by simp⟩, hwf, hsat,
      LExpr.bounded_sub (LExpr.bounded_add hea_b heb_b) (LExpr.bounded_scale hec_b), ?_⟩
    simp only [LExpr.eval_sub, LExpr.eval_add, LExpr.eval_scale, hea_v, heb_v, hec_v, hmul, BitVec.toNat_add]
    omega
  | none =>
    simp only [MBranch.addAtom, MBranch.addHyps]
    have ⟨hw1, hs1⟩ := MBranch.addAtom_wf_sat b (.addCarry w a b') A hwf hsat
    have hlen : (b.atoms ++ [MAtomDef.addCarry w a b']).length = b.atoms.length + 1 := by simp
    have hea_b' : ea.bounded (b.atoms ++ [MAtomDef.addCarry w a b']).length := rowBounded_mono (by omega) hea_b
    have heb_b' : eb.bounded (b.atoms ++ [MAtomDef.addCarry w a b']).length := rowBounded_mono (by omega) heb_b
    have hec_b : (LExpr.atom b.atoms.length).bounded (b.atoms ++ [MAtomDef.addCarry w a b']).length :=
      LExpr.bounded_atom (by omega)
    let res := (ea.add eb).sub ((LExpr.atom b.atoms.length).scale ((2 ^ w : Nat) : Int))
    have hres_b : res.bounded (b.atoms ++ [MAtomDef.addCarry w a b']).length :=
      LExpr.bounded_sub (LExpr.bounded_add hea_b' heb_b') (LExpr.bounded_scale hec_b)
    have hea_v' : ea.eval (evalMAtoms (b.atoms ++ [MAtomDef.addCarry w a b']) A) = ((val A a).toNat : Int) := by
      rw [LExpr.eval_mPrefix b.atoms [MAtomDef.addCarry w a b'] A ea hea_b, hea_v]
    have heb_v' : eb.eval (evalMAtoms (b.atoms ++ [MAtomDef.addCarry w a b']) A) = ((val A b').toNat : Int) := by
      rw [LExpr.eval_mPrefix b.atoms [MAtomDef.addCarry w a b'] A eb heb_b, heb_v]
    have hec_v : (LExpr.atom b.atoms.length).eval (evalMAtoms (b.atoms ++ [MAtomDef.addCarry w a b']) A) =
        ((((val A a).toNat + (val A b').toNat) / 2 ^ w : Nat) : Int) := by
      rw [LExpr.eval_atom, evalMAtoms, List.getElem?_append_right (Nat.le_refl _)]; simp [MAtomDef.eval]
    have hlt_a := (val A a).isLt
    have hlt_b := (val A b').isLt
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    have hdiv := Nat.div_add_mod ((val A a).toNat + (val A b').toNat) (2 ^ w)
    have hmul : ((2 ^ w : Nat) : Int) * ((((val A a).toNat + (val A b').toNat) / 2 ^ w : Nat) : Int) =
        (((2 ^ w) * (((val A a).toNat + (val A b').toNat) / 2 ^ w) : Nat) : Int) := by simp [Int.natCast_mul]
    have hres_v : res.eval (evalMAtoms (b.atoms ++ [MAtomDef.addCarry w a b']) A) =
        (((val A a + val A b').toNat : Nat) : Int) := by
      simp only [res, LExpr.eval_sub, LExpr.eval_add, LExpr.eval_scale, hea_v', heb_v', hec_v, hmul, BitVec.toNat_add]
      omega
    have hsum_lt := (val A a + val A b').isLt
    let fs := [LExpr.le (LExpr.ofInt 0) (LExpr.atom b.atoms.length),
      LExpr.le (LExpr.atom b.atoms.length) (LExpr.ofInt 1),
      LExpr.le (LExpr.ofInt 0) res,
      LExpr.le res (LExpr.ofInt (((2 ^ w : Nat) : Int) - 1))]
    have hhyps := MBranch.addHyps_spec { b with atoms := b.atoms ++ [MAtomDef.addCarry w a b'] } fs A hw1 hs1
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
    exact ⟨⟨[MAtomDef.addCarry w a b'], rfl⟩, hhyps.1, hhyps.2, hres_b, hres_v⟩

/-- Add (or reuse!) wrapping subtraction `res = ea - eb + 2^w * borrow`. -/
def mAddWrapSub (b : MBranch) (ea eb : LExpr) (w : Nat) (a b' : Tm (.bv w)) : LExpr × MBranch :=
  let M : Int := (2 ^ w : Nat)
  match b.atoms.findIdx? (fun d => d.beq (.subBorrow w a b')) with
  | some kb =>
    let ebw := LExpr.atom kb
    ((ea.sub eb).add (ebw.scale M), b)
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

theorem mAddWrapSub_spec (A : Env) (b : MBranch) (ea eb : LExpr) (w : Nat) (a b' : Tm (.bv w))
    (hwf : b.wf) (hsat : b.sat A)
    (hea_b : ea.bounded b.atoms.length) (heb_b : eb.bounded b.atoms.length)
    (hea_v : ea.eval (evalMAtoms b.atoms A) = ((val A a).toNat : Int))
    (heb_v : eb.eval (evalMAtoms b.atoms A) = ((val A b').toNat : Int)) :
    (∃ extra, (mAddWrapSub b ea eb w a b').2.atoms = b.atoms ++ extra) ∧
    (mAddWrapSub b ea eb w a b').2.wf ∧
    (mAddWrapSub b ea eb w a b').2.sat A ∧
    (mAddWrapSub b ea eb w a b').1.bounded (mAddWrapSub b ea eb w a b').2.atoms.length ∧
    (mAddWrapSub b ea eb w a b').1.eval (evalMAtoms (mAddWrapSub b ea eb w a b').2.atoms A) =
      (((val A a - val A b').toNat : Nat) : Int) := by
  unfold mAddWrapSub
  cases hk : b.atoms.findIdx? (fun d => d.beq (.subBorrow w a b')) with
  | some kb =>
    have hlt : kb < b.atoms.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hk).1
    have hval := MAtomDef.beq_eval_eq A (List.findIdx?_eq_some_iff_getElem.mp hk).2.1
    have hebw_b : (LExpr.atom kb).bounded b.atoms.length := LExpr.bounded_atom hlt
    have hebw_v : (LExpr.atom kb).eval (evalMAtoms b.atoms A) =
        (if (val A a).toNat < (val A b').toNat then 1 else 0) := by
      simp only [LExpr.eval_atom, evalMAtoms, List.getElem?_eq_getElem hlt]
      simpa [MAtomDef.eval] using hval
    have hlt_a := (val A a).isLt
    have hlt_b := (val A b').isLt
    refine ⟨⟨[], by simp⟩, hwf, hsat,
      LExpr.bounded_add (LExpr.bounded_sub hea_b heb_b) (LExpr.bounded_scale hebw_b), ?_⟩
    simp only [LExpr.eval_add, LExpr.eval_sub, LExpr.eval_scale, hea_v, heb_v, hebw_v, BitVec.toNat_sub]
    split
    · rename_i hlt'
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
    simp only [MBranch.addAtom, MBranch.addHyps]
    have ⟨hw1, hs1⟩ := MBranch.addAtom_wf_sat b (.subBorrow w a b') A hwf hsat
    have hlen : (b.atoms ++ [MAtomDef.subBorrow w a b']).length = b.atoms.length + 1 := by simp
    have hea_b' : ea.bounded (b.atoms ++ [MAtomDef.subBorrow w a b']).length := rowBounded_mono (by omega) hea_b
    have heb_b' : eb.bounded (b.atoms ++ [MAtomDef.subBorrow w a b']).length := rowBounded_mono (by omega) heb_b
    have hebw_b : (LExpr.atom b.atoms.length).bounded (b.atoms ++ [MAtomDef.subBorrow w a b']).length :=
      LExpr.bounded_atom (by omega)
    let res := (ea.sub eb).add ((LExpr.atom b.atoms.length).scale ((2 ^ w : Nat) : Int))
    have hres_b : res.bounded (b.atoms ++ [MAtomDef.subBorrow w a b']).length :=
      LExpr.bounded_add (LExpr.bounded_sub hea_b' heb_b') (LExpr.bounded_scale hebw_b)
    have hea_v' : ea.eval (evalMAtoms (b.atoms ++ [MAtomDef.subBorrow w a b']) A) = ((val A a).toNat : Int) := by
      rw [LExpr.eval_mPrefix b.atoms [MAtomDef.subBorrow w a b'] A ea hea_b, hea_v]
    have heb_v' : eb.eval (evalMAtoms (b.atoms ++ [MAtomDef.subBorrow w a b']) A) = ((val A b').toNat : Int) := by
      rw [LExpr.eval_mPrefix b.atoms [MAtomDef.subBorrow w a b'] A eb heb_b, heb_v]
    have hebw_v : (LExpr.atom b.atoms.length).eval (evalMAtoms (b.atoms ++ [MAtomDef.subBorrow w a b']) A) =
        (if (val A a).toNat < (val A b').toNat then 1 else 0) := by
      rw [LExpr.eval_atom, evalMAtoms, List.getElem?_append_right (Nat.le_refl _)]; simp [MAtomDef.eval]
    have hlt_a := (val A a).isLt
    have hlt_b := (val A b').isLt
    have hres_v : res.eval (evalMAtoms (b.atoms ++ [MAtomDef.subBorrow w a b']) A) =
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
    have hhyps := MBranch.addHyps_spec { b with atoms := b.atoms ++ [MAtomDef.subBorrow w a b'] } fs A hw1 hs1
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
    exact ⟨⟨[MAtomDef.subBorrow w a b'], rfl⟩, hhyps.1, hhyps.2, hres_b, hres_v⟩

/-! ## Extracting exact integer expressions from `Tm (.bv w)` -/

/-- Helper to handle variable × variable multiplication `(u1, x) * (u2, y)` mod `2^w`. -/
def mAddVarMul (b : MBranch) (w : Nat) (ea eb : LExpr)
    (u1 : Nat) (x : Tm (.bv u1)) (u2 : Nat) (y : Tm (.bv u2)) : LExpr × MBranch :=
  let (ep, b1) := mAddMulExact b ea eb u1 x u2 y
  if u1 + u2 ≤ w then
    (ep, b1)
  else
    let (_, er, b2) := mAddDivRem b1 ep (2 ^ w) (.mulExactQuot u1 x u2 y (2 ^ w)) (.mulExactRem u1 x u2 y (2 ^ w))
    (er, b2)

theorem mAddVarMul_spec (A : Env) (b : MBranch) (w : Nat) (ea eb : LExpr)
    (u1 : Nat) (x : Tm (.bv u1)) (u2 : Nat) (y : Tm (.bv u2))
    (hwf : b.wf) (hsat : b.sat A)
    (hea_b : ea.bounded b.atoms.length) (heb_b : eb.bounded b.atoms.length)
    (hea_v : ea.eval (evalMAtoms b.atoms A) = ((val A x).toNat : Int))
    (heb_v : eb.eval (evalMAtoms b.atoms A) = ((val A y).toNat : Int)) :
    let res := mAddVarMul b w ea eb u1 x u2 y
    (∃ extra, res.2.atoms = b.atoms ++ extra) ∧
    res.2.wf ∧
    res.2.sat A ∧
    res.1.bounded res.2.atoms.length ∧
    res.1.eval (evalMAtoms res.2.atoms A) = ((((val A x).toNat * (val A y).toNat) % 2 ^ w : Nat) : Int) := by
  dsimp only
  unfold mAddVarMul
  have hm := mAddMulExact_spec A b ea eb u1 x u2 y hwf hsat hea_b heb_b hea_v heb_v
  cases hme : mAddMulExact b ea eb u1 x u2 y with
  | mk em b1 =>
    simp only [hme] at hm ⊢
    rcases hm with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
    split
    · rename_i hfit
      refine ⟨⟨e1, he1⟩, hw1, hs1, hb1, ?_⟩
      rw [hv1]
      have hlt : (val A x).toNat * (val A y).toNat < 2 ^ w := by
        have h1 := (val A x).isLt
        have h2 := (val A y).isLt
        have hprod := Nat.mul_lt_mul'' h1 h2
        rw [← Nat.pow_add] at hprod
        exact Nat.lt_of_lt_of_le hprod (Nat.pow_le_pow_right (by omega) hfit)
      rw [Nat.mod_eq_of_lt hlt]
    · have hd := mAddDivRem_spec A b1 em
        ((val A x).toNat * (val A y).toNat) (2 ^ w) (Nat.two_pow_pos w)
        (.mulExactQuot u1 x u2 y (2 ^ w)) (.mulExactRem u1 x u2 y (2 ^ w))
        hw1 hs1 hb1 hv1 rfl rfl
      rcases hd with ⟨⟨e2, he2⟩, hw2, hs2, _, hrb, _, hrv⟩
      exact ⟨⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hrb, hrv⟩

mutual
/-- Extract exact `Int` linear expressions for `t : Tm (.bv w)` across all `ite`-branches,
recognizing constant folding, bitmasks, disjoint shifted ORs, bit extractions, widening casts,
and exact integer products. -/
def modWord (b : MBranch) : {w : Nat} → Tm (.bv w) → List (LExpr × MBranch)
  | w, t =>
    match constVal? t with
    | some n => [(LExpr.ofInt (n : Int), b)]
    | none =>
      match t with
      | .lit _ n => [(LExpr.ofInt ((n % 2 ^ w : Nat) : Int), b)]
      | .cast (w := u) _ a =>
        if u ≤ w then modWord b a
        else
          (modWord b a).map fun (ea, b1) =>
            let (_, er, b2) := mAddDivRem b1 ea (2 ^ w) (.truncQuot u w a) (.truncRem u w a)
            (er, b2)
      | .extract (w := u) lo _ a =>
        if lo == 0 then
          if u ≤ w then modWord b a
          else
            (modWord b a).map fun (ea, b1) =>
              let (_, er, b2) := mAddDivRem b1 ea (2 ^ w) (.truncQuot u w a) (.truncRem u w a)
              (er, b2)
        else
          (modWord b a).map fun (ea, b1) =>
            let d1 := 2 ^ lo
            let (eq1, _, b2) := mAddDivRem b1 ea d1 (.divQuot u a d1) (.remAtom u a d1)
            if u ≤ lo + w then (eq1, b2)
            else
              let (_, er2, b3) := mAddDivRem b2 eq1 (2 ^ w) (.extHiQuot u lo w a) (.extHiRem u lo w a)
              (er2, b3)
      | .bin op a b' =>
        match op with
        | .add =>
          (modWord b a).flatMap fun (ea, b1) =>
            (modWord b1 b').map fun (eb, b2) => mAddWrapAdd b2 ea eb w a b'
        | .sub =>
          (modWord b a).flatMap fun (ea, b1) =>
            (modWord b1 b').map fun (eb, b2) => mAddWrapSub b2 ea eb w a b'
        | .mul =>
          match constVal? a with
          | some k =>
            let uy := unwiden b'
            if k * (2 ^ uy.1 - 1) < 2 ^ w then
              (modWord b uy.2).map fun (ea, b1) => (ea.scale (k : Int), b1)
            else
              (modWord b b').map fun (ea, b1) => mAddMulConst b1 ea w k b'
          | none =>
            match constVal? b' with
            | some k =>
              let ux := unwiden a
              if k * (2 ^ ux.1 - 1) < 2 ^ w then
                (modWord b ux.2).map fun (ea, b1) => (ea.scale (k : Int), b1)
              else
                (modWord b a).map fun (ea, b1) => mAddMulConst b1 ea w k a
            | none =>
              let ux := unwiden a
              let uy := unwiden b'
              (modWord b ux.2).flatMap fun (ex, b1) =>
                (modWord b1 uy.2).map fun (ey, b2) => mAddVarMul b2 w ex ey ux.1 ux.2 uy.1 uy.2
        | .udiv =>
          match constVal? b' with
          | some km =>
            if km == 0 then [(LExpr.ofInt 0, b)]
            else
              (modWord b a).map fun (ea, b1) =>
                let (eq, _, b2) := mAddDivRem b1 ea km (.divQuot w a km) (.remAtom w a km)
                (eq, b2)
          | none => [b.addTmAtom w (.bin .udiv a b')]
        | .urem =>
          match constVal? b' with
          | some km =>
            if km == 0 then modWord b a
            else
              (modWord b a).map fun (ea, b1) =>
                let (_, er, b2) := mAddDivRem b1 ea km (.divQuot w a km) (.remAtom w a km)
                (er, b2)
          | none => [b.addTmAtom w (.bin .urem a b')]
        | .lshr =>
          match constVal? b' with
          | some sm =>
            if sm < w then
              (modWord b a).map fun (ea, b1) =>
                let d := 2 ^ sm
                let (eq, _, b2) := mAddDivRem b1 ea d (.divQuot w a d) (.remAtom w a d)
                (eq, b2)
            else [(LExpr.ofInt 0, b)]
          | none => [b.addTmAtom w (.bin .lshr a b')]
        | .shl =>
          match constVal? b' with
          | some sm =>
            if sm < w then
              let ux := unwiden a
              if ux.1 + sm ≤ w then
                (modWord b ux.2).map fun (ea, b1) => (ea.scale ((2 ^ sm : Nat) : Int), b1)
              else
                (modWord b a).map fun (ea, b1) => mAddMulConst b1 ea w (2 ^ sm) a
            else [(LExpr.ofInt 0, b)]
          | none => [b.addTmAtom w (.bin .shl a b')]
        | .and =>
          match constVal? b' with
          | some n =>
            match pow2Mask? w n with
            | some k =>
              if k == 0 then [(LExpr.ofInt 0, b)]
              else
                (modWord b a).map fun (ex, b1) =>
                  let d := 2 ^ k
                  let (_, er, b2) := mAddDivRem b1 ex d (.divQuot w a d) (.remAtom w a d)
                  (er, b2)
            | none => [b.addTmAtom w (.bin .and a b')]
          | none =>
            match constVal? a with
            | some n =>
              match pow2Mask? w n with
              | some k =>
                if k == 0 then [(LExpr.ofInt 0, b)]
                else
                  (modWord b b').map fun (ex, b1) =>
                    let d := 2 ^ k
                    let (_, er, b2) := mAddDivRem b1 ex d (.divQuot w b' d) (.remAtom w b' d)
                    (er, b2)
              | none => [b.addTmAtom w (.bin .and a b')]
            | none => [b.addTmAtom w (.bin .and a b')]
        | .or =>
          match asShlConst? a with
          | some (_, sm) =>
            let uy := unwiden b'
            if sm < w && uy.1 ≤ sm then
              (modWord b a).flatMap fun (ea, b1) =>
                (modWord b1 uy.2).map fun (ey, b2) => (ea.add ey, b2)
            else [b.addTmAtom w (.bin .or a b')]
          | none =>
            match asShlConst? b' with
            | some (_, sm) =>
              let uy := unwiden a
              if sm < w && uy.1 ≤ sm then
                (modWord b b').flatMap fun (ea, b1) =>
                  (modWord b1 uy.2).map fun (ey, b2) => (ea.add ey, b2)
              else [b.addTmAtom w (.bin .or a b')]
            | none => [b.addTmAtom w (.bin .or a b')]
        | .xor => [b.addTmAtom w (.bin .xor a b')]
      | .assert _ a => modWord b a
      | .seq _ a => modWord b a
      | .var i _ => [b.addTmAtom w (.var i w)]
      | .not a => [b.addTmAtom w (.not a)]
      | .letE i a d => [b.addTmAtom w (.letE i a d)]
      | .ite c a d =>
        (mValBranches b true c).flatMap (fun b1 => modWord b1 a) ++
        (mValBranches b false c).flatMap (fun b1 => modWord b1 d)
termination_by _ t => t.size
decreasing_by
  all_goals simp_wf
  all_goals first
    | (simp only [Tm.size]; omega)
    | (have := unwiden_size_le a; simp only [Tm.size] at *; omega)
    | (have := unwiden_size_le b'; simp only [Tm.size] at *; omega)

def mValBranches (b : MBranch) (want : Bool) (t : Tm .bool) : List MBranch :=
  match b.conds.find? (fun p => p.1 == t) with
  | some (_, v) => if v == want then [b] else []
  | none =>
    let bs := match t with
      | .blit v => if v == want then [b] else []
      | .bnot a => mValBranches b (!want) a
      | .band a c =>
        if want then
          (mValBranches b true a).flatMap fun b' => mValBranches b' true c
        else
          mValBranches b false a ++ mValBranches b false c
      | .bor a c =>
        if want then
          mValBranches b true a ++ mValBranches b true c
        else
          (mValBranches b false a).flatMap fun b' => mValBranches b' false c
      | .beq a c =>
        if want then
          (mValBranches b true a).flatMap (fun b' => mValBranches b' true c) ++
          (mValBranches b false a).flatMap (fun b' => mValBranches b' false c)
        else
          (mValBranches b true a).flatMap (fun b' => mValBranches b' false c) ++
          (mValBranches b false a).flatMap (fun b' => mValBranches b' true c)
      | .ite c a d =>
        (mValBranches b true c).flatMap (fun b' => mValBranches b' want a) ++
        (mValBranches b false c).flatMap (fun b' => mValBranches b' want d)
      | .assert _ a => mValBranches b want a
      | .seq _ a => mValBranches b want a
      -- opaque: no fact, which covers every assignment
      | .letE .. => [b]
      | .cmp op a c =>
        (modWord b a).flatMap fun (ea, b1) =>
          (modWord b1 c).flatMap fun (ec, (b2 : MBranch)) =>
            match op, want with
            | .ult, true => [b2.addHyp (LExpr.lt ea ec)]
            | .ult, false => [b2.addHyp (LExpr.le ec ea)]
            | .ule, true => [b2.addHyp (LExpr.le ea ec)]
            | .ule, false => [b2.addHyp (LExpr.lt ec ea)]
            | .eq, true => [b2.addHyps (LExpr.eqFacts ea ec)]
            | .eq, false => [b2.addHyp (LExpr.lt ea ec), b2.addHyp (LExpr.lt ec ea)]
    bs.map fun (b' : MBranch) => b'.addCond t want
termination_by t.size
decreasing_by
  all_goals simp_wf
  all_goals simp only [Tm.size]; omega
end

private theorem mValBranches_wrap (A : Env) (b : MBranch) (want : Bool) (t : Tm .bool)
    (hv : val A t = want) {bs : List MBranch}
    (h : ∃ b' ∈ bs, (∃ extra, b'.atoms = b.atoms ++ extra) ∧ b'.wf ∧ b'.sat A) :
    ∃ b'' ∈ bs.map (fun x => x.addCond t want),
      (∃ extra, b''.atoms = b.atoms ++ extra) ∧ b''.wf ∧ b''.sat A := by
  obtain ⟨b', hmem, hext, hwf, hsat⟩ := h
  have hc := MBranch.addCond_spec b' t want A hwf hsat hv
  exact ⟨b'.addCond t want, List.mem_map.mpr ⟨b', hmem, rfl⟩, hext, hc.1, hc.2⟩

mutual
theorem modWord_spec (A : Env) :
    ∀ {w : Nat} (t : Tm (.bv w)) (b : MBranch), b.wf → b.sat A →
      ∃ p ∈ modWord b t,
        (∃ extra, p.2.atoms = b.atoms ++ extra) ∧
        p.2.wf ∧ p.2.sat A ∧
        p.1.bounded p.2.atoms.length ∧
        p.1.eval (evalMAtoms p.2.atoms A) = ((val A t).toNat : Int)
  | w, t, b, hwf, hsat => by
    rw [modWord.eq_def]
    dsimp only
    cases hcv : constVal? t with
    | some n =>
      simp only [hcv]
      have hspec := constVal?_spec A t hcv
      refine ⟨(LExpr.ofInt (n : Int), b), by simp, ⟨[], by simp⟩, hwf, hsat,
        LExpr.bounded_ofInt _ _, ?_⟩
      simp [LExpr.eval_ofInt, hspec.1]
    | none =>
      simp only [hcv]
      cases t with
      | lit _ n =>
        refine ⟨(LExpr.ofInt ((n % 2 ^ w : Nat) : Int), b), by simp, ⟨[], by simp⟩, hwf, hsat,
          LExpr.bounded_ofInt _ _, ?_⟩
        simp [LExpr.eval_ofInt, val, BitVec.toNat_ofNat]
      | assert _ a =>
        have ih := modWord_spec A a b hwf hsat
        simpa [val] using ih
      | seq _ a =>
        have ih := modWord_spec A a b hwf hsat
        simpa [val] using ih
      | cast _ a =>
        rename_i u
        by_cases huv : u ≤ w
        · simp only [huv, ite_true]
          obtain ⟨⟨ea, b1⟩, h1, hp, hw1, hs1, hb1, hv1⟩ := modWord_spec A a b hwf hsat
          refine ⟨(ea, b1), h1, hp, hw1, hs1, hb1, ?_⟩
          rw [hv1]; simp only [val, BitVec.toNat_setWidth]
          have hlt : (val A a).toNat < 2 ^ u := (val A a).isLt
          have hpow : 2 ^ u ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) huv
          rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow)]
        · simp only [huv, ite_false]
          obtain ⟨⟨ea, b1⟩, h1, ⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩ := modWord_spec A a b hwf hsat
          have hd := mAddDivRem_spec A b1 ea (val A a).toNat (2 ^ w)
            (Nat.two_pow_pos w) (.truncQuot u w a) (.truncRem u w a) hw1 hs1 hb1 hv1 rfl rfl
          rcases hd with ⟨⟨e2, he2⟩, hw2, hs2, _, hrb, _, hrv⟩
          let r := mAddDivRem b1 ea (2 ^ w) (.truncQuot u w a) (.truncRem u w a)
          refine ⟨(r.2.1, r.2.2), List.mem_map.mpr ⟨(ea, b1), h1, rfl⟩,
            ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hrb, ?_⟩
          simpa [val, BitVec.toNat_setWidth] using hrv
      | extract lo _ a =>
        rename_i u
        by_cases hlo : (lo == 0) = true
        · simp only [hlo, ite_true]
          simp only [beq_iff_eq] at hlo; subst hlo
          by_cases hule : u ≤ w
          · simp only [hule, ite_true]
            obtain ⟨⟨ea, b1⟩, h1, hp, hw1, hs1, hb1, hv1⟩ := modWord_spec A a b hwf hsat
            refine ⟨(ea, b1), h1, hp, hw1, hs1, hb1, ?_⟩
            rw [hv1]; simp only [val, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
            have hlt : (val A a).toNat < 2 ^ u := (val A a).isLt
            have hpow : 2 ^ u ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hule
            rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow)]
          · simp only [hule, ite_false]
            obtain ⟨⟨ea, b1⟩, h1, ⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩ := modWord_spec A a b hwf hsat
            have hd := mAddDivRem_spec A b1 ea (val A a).toNat (2 ^ w)
              (Nat.two_pow_pos w) (.truncQuot u w a) (.truncRem u w a) hw1 hs1 hb1 hv1 rfl rfl
            rcases hd with ⟨⟨e2, he2⟩, hw2, hs2, _, hrb, _, hrv⟩
            let r := mAddDivRem b1 ea (2 ^ w) (.truncQuot u w a) (.truncRem u w a)
            refine ⟨(r.2.1, r.2.2), List.mem_map.mpr ⟨(ea, b1), h1, rfl⟩,
              ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hrb, ?_⟩
            simpa [val, BitVec.extractLsb'_toNat, Nat.shiftRight_zero] using hrv
        · simp only [hlo, ite_false]
          obtain ⟨⟨ea, b1⟩, h1, ⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩ := modWord_spec A a b hwf hsat
          let d1 := 2 ^ lo
          have hd1 := mAddDivRem_spec A b1 ea (val A a).toNat d1
            (Nat.two_pow_pos lo) (.divQuot u a d1) (.remAtom u a d1) hw1 hs1 hb1 hv1 rfl rfl
          rcases hd1 with ⟨⟨e2, he2⟩, hw2, hs2, hqb1, _, hqv1, _⟩
          let r1 := mAddDivRem b1 ea d1 (.divQuot u a d1) (.remAtom u a d1)
          by_cases hfit : u ≤ lo + w
          · refine ⟨(r1.1, r1.2.2), List.mem_map.mpr ⟨(ea, b1), h1, by simp [r1, d1, hfit]⟩,
              ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hqb1, ?_⟩
            rw [hqv1]
            simp only [val, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, d1]
            have hlt : (val A a).toNat / 2 ^ lo < 2 ^ w := by
              rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos lo), ← Nat.pow_add, Nat.add_comm w lo]
              exact Nat.lt_of_lt_of_le (val A a).isLt (Nat.pow_le_pow_right (by omega) hfit)
            rw [Nat.mod_eq_of_lt hlt]
          · have hd2 := mAddDivRem_spec A r1.2.2 r1.1 ((val A a).toNat / 2 ^ lo) (2 ^ w)
              (Nat.two_pow_pos w) (.extHiQuot u lo w a) (.extHiRem u lo w a)
              hw2 hs2 hqb1 hqv1 rfl rfl
            rcases hd2 with ⟨⟨e3, he3⟩, hw3, hs3, _, hrb2, _, hrv2⟩
            let r2 := mAddDivRem r1.2.2 r1.1 (2 ^ w) (.extHiQuot u lo w a) (.extHiRem u lo w a)
            refine ⟨(r2.2.1, r2.2.2), List.mem_map.mpr ⟨(ea, b1), h1, by simp [r1, r2, d1, hfit]⟩,
              ⟨e1 ++ e2 ++ e3, by rw [he3, he2, he1]; simp [List.append_assoc]⟩, hw3, hs3, hrb2, ?_⟩
            simpa [val, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] using hrv2
      | bin op a b' =>
        cases op with
        | add =>
          obtain ⟨⟨ea, b1⟩, h1, ⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩ := modWord_spec A a b hwf hsat
          obtain ⟨⟨eb, b2⟩, h2, ⟨e2, he2⟩, hw2, hs2, hb2, hv2⟩ := modWord_spec A b' b1 hw1 hs1
          have hlen : b1.atoms.length ≤ b2.atoms.length := by rw [he2, List.length_append]; omega
          have hea_b : ea.bounded b2.atoms.length := rowBounded_mono hlen hb1
          have hea_v : ea.eval (evalMAtoms b2.atoms A) = ((val A a).toNat : Int) := by
            rw [he2, LExpr.eval_mPrefix b1.atoms e2 A ea hb1, hv1]
          have ha := mAddWrapAdd_spec A b2 ea eb w a b' hw2 hs2 hea_b hb2 hea_v hv2
          rcases ha with ⟨⟨e3, he3⟩, hw3, hs3, hrb, hrv⟩
          exact ⟨mAddWrapAdd b2 ea eb w a b',
            List.mem_flatMap.mpr ⟨(ea, b1), h1, List.mem_map.mpr ⟨(eb, b2), h2, rfl⟩⟩,
            ⟨e1 ++ e2 ++ e3, by rw [he3, he2, he1]; simp [List.append_assoc]⟩,
            hw3, hs3, hrb, by simpa [val, BOp.eval] using hrv⟩
        | sub =>
          obtain ⟨⟨ea, b1⟩, h1, ⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩ := modWord_spec A a b hwf hsat
          obtain ⟨⟨eb, b2⟩, h2, ⟨e2, he2⟩, hw2, hs2, hb2, hv2⟩ := modWord_spec A b' b1 hw1 hs1
          have hlen : b1.atoms.length ≤ b2.atoms.length := by rw [he2, List.length_append]; omega
          have hea_b : ea.bounded b2.atoms.length := rowBounded_mono hlen hb1
          have hea_v : ea.eval (evalMAtoms b2.atoms A) = ((val A a).toNat : Int) := by
            rw [he2, LExpr.eval_mPrefix b1.atoms e2 A ea hb1, hv1]
          have ha := mAddWrapSub_spec A b2 ea eb w a b' hw2 hs2 hea_b hb2 hea_v hv2
          rcases ha with ⟨⟨e3, he3⟩, hw3, hs3, hrb, hrv⟩
          exact ⟨mAddWrapSub b2 ea eb w a b',
            List.mem_flatMap.mpr ⟨(ea, b1), h1, List.mem_map.mpr ⟨(eb, b2), h2, rfl⟩⟩,
            ⟨e1 ++ e2 ++ e3, by rw [he3, he2, he1]; simp [List.append_assoc]⟩,
            hw3, hs3, hrb, by simpa [val, BOp.eval] using hrv⟩
        | mul =>
            cases hl : constVal? a with
          | some k =>
            simp only [hl]
            have hka := constVal?_spec A a hl
            split
            · rename_i hfit
              have hu := unwiden_spec A b'
              have hsz2 : (unwiden b').2.size < (Tm.bin .mul a b').size := by
                have := unwiden_size_le b'; simp [Tm.size]; omega
              obtain ⟨⟨eb, b1⟩, h1, hp, hw1, hs1, hb1, hv1⟩ := modWord_spec A (unwiden b').2 b hwf hsat
              refine ⟨(eb.scale (k : Int), b1), List.mem_map.mpr ⟨(eb, b1), h1, rfl⟩,
                hp, hw1, hs1, LExpr.bounded_scale hb1, ?_⟩
              rw [LExpr.eval_scale, hv1, hu.2]
              have hle : (val A (unwiden b').2).toNat ≤ 2 ^ (unwiden b').1 - 1 :=
                Nat.le_sub_one_of_lt (val A (unwiden b').2).isLt
              have hlt : k * (val A b').toNat < 2 ^ w := by
                rw [← hu.2]
                exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k hle) hfit
              simp only [val, BOp.eval, BitVec.toNat_mul, hka.1, Nat.mod_eq_of_lt hlt, Int.natCast_mul]
            · obtain ⟨⟨eb, b1⟩, h1, ⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩ := modWord_spec A b' b hwf hsat
              have hm := mAddMulConst_spec A b1 eb w k b' hw1 hs1 hb1 hv1
              rcases hm with ⟨⟨e2, he2⟩, hw2, hs2, hrb, hrv⟩
              refine ⟨mAddMulConst b1 eb w k b', List.mem_map.mpr ⟨(eb, b1), h1, rfl⟩,
                ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hrb, ?_⟩
              simpa [val, BOp.eval, BitVec.toNat_mul, hka.1] using hrv
          | none =>
            simp only [hl]
            cases hr : constVal? b' with
            | some k =>
              simp only [hr]
              have hkb := constVal?_spec A b' hr
              split
              · rename_i hfit
                have hu := unwiden_spec A a
                have hsz1 : (unwiden a).2.size < (Tm.bin .mul a b').size := by
                  have := unwiden_size_le a; simp [Tm.size]; omega
                obtain ⟨⟨ea, b1⟩, h1, hp, hw1, hs1, hb1, hv1⟩ := modWord_spec A (unwiden a).2 b hwf hsat
                refine ⟨(ea.scale (k : Int), b1), List.mem_map.mpr ⟨(ea, b1), h1, rfl⟩,
                  hp, hw1, hs1, LExpr.bounded_scale hb1, ?_⟩
                rw [LExpr.eval_scale, hv1, hu.2]
                have hle : (val A (unwiden a).2).toNat ≤ 2 ^ (unwiden a).1 - 1 :=
                  Nat.le_sub_one_of_lt (val A (unwiden a).2).isLt
                have hlt : (val A a).toNat * k < 2 ^ w := by
                  rw [Nat.mul_comm, ← hu.2]
                  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k hle) hfit
                simp only [val, BOp.eval, BitVec.toNat_mul, hkb.1, Nat.mod_eq_of_lt hlt, Int.natCast_mul, Int.mul_comm]
              · obtain ⟨⟨ea, b1⟩, h1, ⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩ := modWord_spec A a b hwf hsat
                have hm := mAddMulConst_spec A b1 ea w k a hw1 hs1 hb1 hv1
                rcases hm with ⟨⟨e2, he2⟩, hw2, hs2, hrb, hrv⟩
                refine ⟨mAddMulConst b1 ea w k a, List.mem_map.mpr ⟨(ea, b1), h1, rfl⟩,
                  ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hrb, ?_⟩
                simpa [val, BOp.eval, BitVec.toNat_mul, hkb.1, Nat.mul_comm] using hrv
            | none =>
              simp only [hr]
              have hu1 := unwiden_spec A a
              have hu2 := unwiden_spec A b'
              have hsz1 : (unwiden a).2.size < (Tm.bin .mul a b').size := by
                have := unwiden_size_le a; simp [Tm.size]; omega
              have hsz2 : (unwiden b').2.size < (Tm.bin .mul a b').size := by
                have := unwiden_size_le b'; simp [Tm.size]; omega
              obtain ⟨⟨ex, b1⟩, h1, ⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩ := modWord_spec A (unwiden a).2 b hwf hsat
              obtain ⟨⟨ey, b2⟩, h2, ⟨e2, he2⟩, hw2, hs2, hb2, hv2⟩ := modWord_spec A (unwiden b').2 b1 hw1 hs1
              have hlen : b1.atoms.length ≤ b2.atoms.length := by rw [he2, List.length_append]; omega
              have hex_b : ex.bounded b2.atoms.length := rowBounded_mono hlen hb1
              have hex_v : ex.eval (evalMAtoms b2.atoms A) = ((val A (unwiden a).2).toNat : Int) := by
                rw [he2, LExpr.eval_mPrefix b1.atoms e2 A ex hb1, hv1]
              have hm := mAddVarMul_spec A b2 w ex ey (unwiden a).1 (unwiden a).2 (unwiden b').1 (unwiden b').2
                hw2 hs2 hex_b hb2 hex_v hv2
              rcases hm with ⟨⟨e3, he3⟩, hw3, hs3, hrb, hrv⟩
              refine ⟨mAddVarMul b2 w ex ey (unwiden a).1 (unwiden a).2 (unwiden b').1 (unwiden b').2,
                List.mem_flatMap.mpr ⟨(ex, b1), h1, List.mem_map.mpr ⟨(ey, b2), h2, rfl⟩⟩,
                ⟨e1 ++ e2 ++ e3, by rw [he3, he2, he1]; simp [List.append_assoc]⟩, hw3, hs3, hrb, ?_⟩
              rw [hrv, hu1.2, hu2.2]
              simp [val, BOp.eval, BitVec.toNat_mul]
        | udiv =>
            cases hr : constVal? b' with
          | some km =>
            simp only [hr]
            have hkb := constVal?_spec A b' hr
            split
            · rename_i h0; simp only [beq_iff_eq] at h0
              refine ⟨(LExpr.ofInt 0, b), by simp, ⟨[], by simp⟩, hwf, hsat, LExpr.bounded_ofInt _ _, ?_⟩
              simp [LExpr.eval_ofInt, val, BOp.eval, BitVec.toNat_udiv, hkb.1, h0]
            · rename_i hne; simp only [beq_iff_eq] at hne
              obtain ⟨⟨ea, b1⟩, h1, ⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩ := modWord_spec A a b hwf hsat
              have hd := mAddDivRem_spec A b1 ea (val A a).toNat km
                (Nat.pos_of_ne_zero hne) (.divQuot w a km) (.remAtom w a km) hw1 hs1 hb1 hv1 rfl rfl
              rcases hd with ⟨⟨e2, he2⟩, hw2, hs2, hqb, _, hqv, _⟩
              let r := mAddDivRem b1 ea km (.divQuot w a km) (.remAtom w a km)
              refine ⟨(r.1, r.2.2), List.mem_map.mpr ⟨(ea, b1), h1, rfl⟩,
                ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hqb, ?_⟩
              simpa [val, BOp.eval, BitVec.toNat_udiv, hkb.1] using hqv
          | none =>
            simp only [hr]
            have h := MBranch.addTmAtom_spec b w (.bin .udiv a b') A hwf hsat
            exact ⟨b.addTmAtom w (.bin .udiv a b'), by simp, h⟩
        | urem =>
            cases hr : constVal? b' with
          | some km =>
            simp only [hr]
            have hkb := constVal?_spec A b' hr
            split
            · rename_i h0; simp only [beq_iff_eq] at h0
              obtain ⟨⟨ea, b1⟩, h1, hp, hw1, hs1, hb1, hv1⟩ := modWord_spec A a b hwf hsat
              refine ⟨(ea, b1), h1, hp, hw1, hs1, hb1, ?_⟩
              simp [hv1, val, BOp.eval, BitVec.toNat_umod, hkb.1, h0]
            · rename_i hne; simp only [beq_iff_eq] at hne
              obtain ⟨⟨ea, b1⟩, h1, ⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩ := modWord_spec A a b hwf hsat
              have hd := mAddDivRem_spec A b1 ea (val A a).toNat km
                (Nat.pos_of_ne_zero hne) (.divQuot w a km) (.remAtom w a km) hw1 hs1 hb1 hv1 rfl rfl
              rcases hd with ⟨⟨e2, he2⟩, hw2, hs2, _, hrb, _, hrv⟩
              let r := mAddDivRem b1 ea km (.divQuot w a km) (.remAtom w a km)
              refine ⟨(r.2.1, r.2.2), List.mem_map.mpr ⟨(ea, b1), h1, rfl⟩,
                ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hrb, ?_⟩
              simpa [val, BOp.eval, BitVec.toNat_umod, hkb.1] using hrv
          | none =>
            simp only [hr]
            have h := MBranch.addTmAtom_spec b w (.bin .urem a b') A hwf hsat
            exact ⟨b.addTmAtom w (.bin .urem a b'), by simp, h⟩
        | lshr =>
            cases hr : constVal? b' with
          | some sm =>
            simp only [hr]
            have hkb := constVal?_spec A b' hr
            split
            · obtain ⟨⟨ea, b1⟩, h1, ⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩ := modWord_spec A a b hwf hsat
              let d := 2 ^ sm
              have hd := mAddDivRem_spec A b1 ea (val A a).toNat d
                (Nat.two_pow_pos _) (.divQuot w a d) (.remAtom w a d) hw1 hs1 hb1 hv1 rfl rfl
              rcases hd with ⟨⟨e2, he2⟩, hw2, hs2, hqb, _, hqv, _⟩
              let r := mAddDivRem b1 ea d (.divQuot w a d) (.remAtom w a d)
              refine ⟨(r.1, r.2.2), List.mem_map.mpr ⟨(ea, b1), h1, rfl⟩,
                ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hqb, ?_⟩
              simpa [val, BOp.eval, BitVec.toNat_ushiftRight, hkb.1, Nat.shiftRight_eq_div_pow, d] using hqv
            · rename_i hge
              refine ⟨(LExpr.ofInt 0, b), by simp, ⟨[], by simp⟩, hwf, hsat, LExpr.bounded_ofInt _ _, ?_⟩
              have hlt := (val A a).isLt
              have hpow : 2 ^ w ≤ 2 ^ sm := Nat.pow_le_pow_right (by omega) (by omega)
              have hzero : (val A a).toNat >>> sm = 0 := by
                rw [Nat.shiftRight_eq_div_pow]
                exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow)
              simp [LExpr.eval_ofInt, val, BOp.eval, hkb.1, hzero]
          | none =>
            simp only [hr]
            have h := MBranch.addTmAtom_spec b w (.bin .lshr a b') A hwf hsat
            exact ⟨b.addTmAtom w (.bin .lshr a b'), by simp, h⟩
        | shl =>
            cases hr : constVal? b' with
          | some sm =>
            simp only [hr]
            have hkb := constVal?_spec A b' hr
            split
            · split
              · rename_i hfit
                have hu := unwiden_spec A a
                have hsz1 : (unwiden a).2.size < (Tm.bin .shl a b').size := by
                  have := unwiden_size_le a; simp [Tm.size]; omega
                obtain ⟨⟨ea, b1⟩, h1, hp, hw1, hs1, hb1, hv1⟩ := modWord_spec A (unwiden a).2 b hwf hsat
                refine ⟨(ea.scale ((2 ^ sm : Nat) : Int), b1), List.mem_map.mpr ⟨(ea, b1), h1, rfl⟩,
                  hp, hw1, hs1, LExpr.bounded_scale hb1, ?_⟩
                rw [LExpr.eval_scale, hv1, hu.2]
                have hlt : (val A a).toNat * 2 ^ sm < 2 ^ w := by
                  rw [← hu.2]
                  have h1 : (val A (unwiden a).2).toNat < 2 ^ (unwiden a).1 := (val A (unwiden a).2).isLt
                  have h2 : (val A (unwiden a).2).toNat * 2 ^ sm < 2 ^ (unwiden a).1 * 2 ^ sm :=
                    Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos sm)
                  rw [← Nat.pow_add] at h2
                  exact Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) hfit)
                rw [← Int.natCast_mul, Nat.mul_comm]
                simp [val, BOp.eval, hkb.1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]
              · obtain ⟨⟨ea, b1⟩, h1, ⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩ := modWord_spec A a b hwf hsat
                have hm := mAddMulConst_spec A b1 ea w (2 ^ sm) a hw1 hs1 hb1 hv1
                rcases hm with ⟨⟨e2, he2⟩, hw2, hs2, hrb, hrv⟩
                refine ⟨mAddMulConst b1 ea w (2 ^ sm) a, List.mem_map.mpr ⟨(ea, b1), h1, rfl⟩,
                  ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hrb, ?_⟩
                simpa [val, BOp.eval, BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, hkb.1,
                  Nat.shiftLeft_eq, Nat.mul_comm] using hrv
            · rename_i hge
              refine ⟨(LExpr.ofInt 0, b), by simp, ⟨[], by simp⟩, hwf, hsat, LExpr.bounded_ofInt _ _, ?_⟩
              have hpow : 2 ^ w ∣ 2 ^ sm := Nat.pow_dvd_pow 2 (by omega)
              obtain ⟨q, hq⟩ := hpow
              have hzero : (val A a).toNat <<< sm % 2 ^ w = 0 := by
                rw [Nat.shiftLeft_eq, hq, ← Nat.mul_assoc, Nat.mul_comm (val A a).toNat (2 ^ w),
                  Nat.mul_assoc, Nat.mul_mod_right]
              simp [LExpr.eval_ofInt, val, BOp.eval, hkb.1, hzero]
          | none =>
            simp only [hr]
            have h := MBranch.addTmAtom_spec b w (.bin .shl a b') A hwf hsat
            exact ⟨b.addTmAtom w (.bin .shl a b'), by simp, h⟩
        | and =>
            cases hr : constVal? b' with
          | some n =>
            simp only [hr]
            have hkb := constVal?_spec A b' hr
            cases hmask : pow2Mask? w n with
            | none =>
              simp only [hmask]
              have h := MBranch.addTmAtom_spec b w (.bin .and a b') A hwf hsat
              exact ⟨b.addTmAtom w (.bin .and a b'), by simp, h⟩
            | some k =>
              simp only [hmask]
              have hmaskEq := pow2Mask?_sound hmask
              split
              · rename_i hk0; simp only [beq_iff_eq] at hk0; subst hk0
                refine ⟨(LExpr.ofInt 0, b), by simp, ⟨[], by simp⟩, hwf, hsat, LExpr.bounded_ofInt _ _, ?_⟩
                simp [LExpr.eval_ofInt, val, BOp.eval, BitVec.toNat_and, hkb.1, hmaskEq]
              · obtain ⟨⟨ea, b1⟩, h1, ⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩ := modWord_spec A a b hwf hsat
                let d := 2 ^ k
                have hd := mAddDivRem_spec A b1 ea (val A a).toNat d
                  (Nat.two_pow_pos k) (.divQuot w a d) (.remAtom w a d) hw1 hs1 hb1 hv1 rfl rfl
                rcases hd with ⟨⟨e2, he2⟩, hw2, hs2, _, hrb, _, hrv⟩
                let r := mAddDivRem b1 ea d (.divQuot w a d) (.remAtom w a d)
                refine ⟨(r.2.1, r.2.2), List.mem_map.mpr ⟨(ea, b1), h1, rfl⟩,
                  ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hrb, ?_⟩
                rw [hrv]
                simp only [val, BOp.eval, BitVec.toNat_and, hkb.1, hmaskEq,
                  Nat.and_two_pow_sub_one_eq_mod, d]
          | none =>
            simp only [hr]
            cases hl : constVal? a with
            | some n =>
              simp only [hl]
              have hka := constVal?_spec A a hl
              cases hmask : pow2Mask? w n with
              | none =>
                simp only [hmask]
                have h := MBranch.addTmAtom_spec b w (.bin .and a b') A hwf hsat
                exact ⟨b.addTmAtom w (.bin .and a b'), by simp, h⟩
              | some k =>
                simp only [hmask]
                have hmaskEq := pow2Mask?_sound hmask
                split
                · rename_i hk0; simp only [beq_iff_eq] at hk0; subst hk0
                  refine ⟨(LExpr.ofInt 0, b), by simp, ⟨[], by simp⟩, hwf, hsat, LExpr.bounded_ofInt _ _, ?_⟩
                  simp [LExpr.eval_ofInt, val, BOp.eval, BitVec.toNat_and, hka.1, hmaskEq]
                · obtain ⟨⟨eb, b1⟩, h1, ⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩ := modWord_spec A b' b hwf hsat
                  let d := 2 ^ k
                  have hd := mAddDivRem_spec A b1 eb (val A b').toNat d
                    (Nat.two_pow_pos k) (.divQuot w b' d) (.remAtom w b' d) hw1 hs1 hb1 hv1 rfl rfl
                  rcases hd with ⟨⟨e2, he2⟩, hw2, hs2, _, hrb, _, hrv⟩
                  let r := mAddDivRem b1 eb d (.divQuot w b' d) (.remAtom w b' d)
                  refine ⟨(r.2.1, r.2.2), List.mem_map.mpr ⟨(eb, b1), h1, rfl⟩,
                    ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hrb, ?_⟩
                  rw [hrv]
                  simp only [val, BOp.eval, BitVec.toNat_and, hka.1, hmaskEq, d]
                  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
            | none =>
              simp only [hl]
              have h := MBranch.addTmAtom_spec b w (.bin .and a b') A hwf hsat
              exact ⟨b.addTmAtom w (.bin .and a b'), by simp, h⟩
        | or =>
            cases hl : asShlConst? a with
          | some p =>
            simp only [hl]
            rcases p with ⟨x, sm⟩
            have hshl := asShlConst?_spec A a hl
            split
            · rename_i hcond
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              obtain ⟨hsm, husm⟩ := hcond
              have hsz2 : (unwiden b').2.size < (Tm.bin .or a b').size := by
                have := unwiden_size_le b'; simp [Tm.size]; omega
              obtain ⟨⟨ea, b1⟩, h1, ⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩ := modWord_spec A a b hwf hsat
              obtain ⟨⟨ey, b2⟩, h2, ⟨e2, he2⟩, hw2, hs2, hb2, hv2⟩ := modWord_spec A (unwiden b').2 b1 hw1 hs1
              have hu := unwiden_spec A b'
              have hlen : b1.atoms.length ≤ b2.atoms.length := by rw [he2, List.length_append]; omega
              have hea_b : ea.bounded b2.atoms.length := rowBounded_mono hlen hb1
              have hea_v : ea.eval (evalMAtoms b2.atoms A) = ((val A a).toNat : Int) := by
                rw [he2, LExpr.eval_mPrefix b1.atoms e2 A ea hb1, hv1]
              refine ⟨(ea.add ey, b2),
                List.mem_flatMap.mpr ⟨(ea, b1), h1, List.mem_map.mpr ⟨(ey, b2), h2, rfl⟩⟩,
                ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw2, hs2,
                LExpr.bounded_add hea_b hb2, ?_⟩
              rw [LExpr.eval_add, hea_v, hv2, hu.2]
              have hBlt : (val A b').toNat < 2 ^ sm := by
                rw [← hu.2]
                exact Nat.lt_of_lt_of_le (val A (unwiden b').2).isLt (Nat.pow_le_pow_right (by omega) husm)
              simp only [val, BOp.eval, BitVec.toNat_or, hshl]
              rw [nat_shl_mod_or_eq_add hsm hBlt]
              omega
            · have h := MBranch.addTmAtom_spec b w (.bin .or a b') A hwf hsat
              exact ⟨b.addTmAtom w (.bin .or a b'), by simp, h⟩
          | none =>
            simp only [hl]
            cases hr : asShlConst? b' with
            | some p =>
              simp only [hr]
              rcases p with ⟨x, sm⟩
              have hshl := asShlConst?_spec A b' hr
              split
              · rename_i hcond
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                obtain ⟨hsm, husm⟩ := hcond
                have hsz2 : (unwiden a).2.size < (Tm.bin .or a b').size := by
                  have := unwiden_size_le a; simp [Tm.size]; omega
                obtain ⟨⟨ea, b1⟩, h1, ⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩ := modWord_spec A b' b hwf hsat
                obtain ⟨⟨ey, b2⟩, h2, ⟨e2, he2⟩, hw2, hs2, hb2, hv2⟩ := modWord_spec A (unwiden a).2 b1 hw1 hs1
                have hu := unwiden_spec A a
                have hlen : b1.atoms.length ≤ b2.atoms.length := by rw [he2, List.length_append]; omega
                have hea_b : ea.bounded b2.atoms.length := rowBounded_mono hlen hb1
                have hea_v : ea.eval (evalMAtoms b2.atoms A) = ((val A b').toNat : Int) := by
                  rw [he2, LExpr.eval_mPrefix b1.atoms e2 A ea hb1, hv1]
                refine ⟨(ea.add ey, b2),
                  List.mem_flatMap.mpr ⟨(ea, b1), h1, List.mem_map.mpr ⟨(ey, b2), h2, rfl⟩⟩,
                  ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw2, hs2,
                  LExpr.bounded_add hea_b hb2, ?_⟩
                rw [LExpr.eval_add, hea_v, hv2, hu.2]
                have hAlt : (val A a).toNat < 2 ^ sm := by
                  rw [← hu.2]
                  exact Nat.lt_of_lt_of_le (val A (unwiden a).2).isLt (Nat.pow_le_pow_right (by omega) husm)
                simp only [val, BOp.eval, BitVec.toNat_or, hshl]
                rw [Nat.or_comm, nat_shl_mod_or_eq_add hsm hAlt]
                omega
              · have h := MBranch.addTmAtom_spec b w (.bin .or a b') A hwf hsat
                exact ⟨b.addTmAtom w (.bin .or a b'), by simp, h⟩
            | none =>
              simp only [hr]
              have h := MBranch.addTmAtom_spec b w (.bin .or a b') A hwf hsat
              exact ⟨b.addTmAtom w (.bin .or a b'), by simp, h⟩
        | xor =>
          have h := MBranch.addTmAtom_spec b w (.bin .xor a b') A hwf hsat
          exact ⟨b.addTmAtom w (.bin .xor a b'), by simp, h⟩
      | var i _ =>
        have h := MBranch.addTmAtom_spec b w (.var i w) A hwf hsat
        exact ⟨b.addTmAtom w (.var i w), by simp, h⟩
      | letE i a d =>
        have h := MBranch.addTmAtom_spec b w (.letE i a d) A hwf hsat
        exact ⟨b.addTmAtom w (.letE i a d), by simp, h⟩
      | not a =>
        have h := MBranch.addTmAtom_spec b w (.not a) A hwf hsat
        exact ⟨b.addTmAtom w (.not a), by simp, h⟩
      | ite c a d =>
        cases hc : val A c with
        | true =>
          obtain ⟨b1, h1, ⟨e1, he1⟩, hw1, hs1⟩ := mValBranches_complete A c b true hwf hsat hc
          obtain ⟨⟨ea, b2⟩, h2, ⟨e2, he2⟩, hw2, hs2, hb2, hv2⟩ := modWord_spec A a b1 hw1 hs1
          refine ⟨(ea, b2), List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨b1, h1, h2⟩)),
            ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hb2, ?_⟩
          simpa [val, hc] using hv2
        | false =>
          obtain ⟨b1, h1, ⟨e1, he1⟩, hw1, hs1⟩ := mValBranches_complete A c b false hwf hsat hc
          obtain ⟨⟨ed, b2⟩, h2, ⟨e2, he2⟩, hw2, hs2, hb2, hv2⟩ := modWord_spec A d b1 hw1 hs1
          refine ⟨(ed, b2), List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨b1, h1, h2⟩)),
            ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hb2, ?_⟩
          simpa [val, hc] using hv2
termination_by _ t => t.size
decreasing_by
  all_goals simp_wf
  all_goals try (cases eq_of_heq ‹t ≍ _›)
  all_goals first
    | exact hsz1
    | exact hsz2
    | (try simp only [Tm.size]; omega)

theorem mValBranches_complete (A : Env) :
    ∀ (t : Tm .bool) (b : MBranch) (want : Bool),
      b.wf → b.sat A → val A t = want →
      ∃ b' ∈ mValBranches b want t,
        (∃ extra, b'.atoms = b.atoms ++ extra) ∧ b'.wf ∧ b'.sat A
  | t, b, want, hwf, hsat, hv => by
    rw [mValBranches.eq_def]
    dsimp only
    cases hfind : b.conds.find? (fun p => p.1 == t) with
    | some p =>
      simp only [hfind]
      rcases p with ⟨c0, v0⟩
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      simp only [beq_iff_eq] at hpred; subst hpred
      have hval0 : val A c0 = v0 := hsat.2.2 (c0, v0) hmem
      have heqv : v0 = want := hval0.symm.trans hv
      subst heqv
      exact ⟨b, by simp, ⟨[], by simp⟩, hwf, hsat⟩
    | none =>
      simp only [hfind]
      apply mValBranches_wrap A b want t hv
      cases t with
      | blit v =>
        simp only [val] at hv; subst hv
        exact ⟨b, by simp, ⟨[], by simp⟩, hwf, hsat⟩
      | bnot a =>
        simp only [val] at hv
        obtain ⟨b', hb', he, hw', hs'⟩ := mValBranches_complete A a b (!want) hwf hsat
          (by cases h : val A a <;> cases want <;> simp_all)
        exact ⟨b', hb', he, hw', hs'⟩
      | band a c =>
        simp only [val] at hv
        cases want with
        | true =>
          simp only [Bool.and_eq_true] at hv
          obtain ⟨b1, hb1, ⟨e1, he1⟩, hw1, hs1⟩ := mValBranches_complete A a b true hwf hsat hv.1
          obtain ⟨b2, hb2, ⟨e2, he2⟩, hw2, hs2⟩ := mValBranches_complete A c b1 true hw1 hs1 hv.2
          exact ⟨b2, by simp only [ite_true, List.mem_flatMap]; exact ⟨b1, hb1, hb2⟩,
            ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw2, hs2⟩
        | false =>
          simp only [Bool.and_eq_false_iff] at hv
          rcases hv with ha | hc
          · obtain ⟨b1, hb1, he1, hw1, hs1⟩ := mValBranches_complete A a b false hwf hsat ha
            exact ⟨b1, by simp [hb1], he1, hw1, hs1⟩
          · obtain ⟨b1, hb1, he1, hw1, hs1⟩ := mValBranches_complete A c b false hwf hsat hc
            exact ⟨b1, by simp [hb1], he1, hw1, hs1⟩
      | bor a c =>
        simp only [val] at hv
        cases want with
        | true =>
          simp only [Bool.or_eq_true] at hv
          rcases hv with ha | hc
          · obtain ⟨b1, hb1, he1, hw1, hs1⟩ := mValBranches_complete A a b true hwf hsat ha
            exact ⟨b1, by simp [hb1], he1, hw1, hs1⟩
          · obtain ⟨b1, hb1, he1, hw1, hs1⟩ := mValBranches_complete A c b true hwf hsat hc
            exact ⟨b1, by simp [hb1], he1, hw1, hs1⟩
        | false =>
          simp only [Bool.or_eq_false_iff] at hv
          obtain ⟨b1, hb1, ⟨e1, he1⟩, hw1, hs1⟩ := mValBranches_complete A a b false hwf hsat hv.1
          obtain ⟨b2, hb2, ⟨e2, he2⟩, hw2, hs2⟩ := mValBranches_complete A c b1 false hw1 hs1 hv.2
          exact ⟨b2, by simp only [Bool.false_eq_true, ite_false, List.mem_flatMap]; exact ⟨b1, hb1, hb2⟩,
            ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw2, hs2⟩
      | beq a c =>
        simp only [val] at hv
        cases want with
        | true =>
          simp only [beq_iff_eq] at hv
          cases hval : val A a with
          | true =>
            obtain ⟨b1, hb1, ⟨e1, he1⟩, hw1, hs1⟩ := mValBranches_complete A a b true hwf hsat hval
            obtain ⟨b2, hb2, ⟨e2, he2⟩, hw2, hs2⟩ := mValBranches_complete A c b1 true hw1 hs1 (by rw [← hv, hval])
            exact ⟨b2, by simp only [ite_true, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨b1, hb1, hb2⟩,
              ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw2, hs2⟩
          | false =>
            obtain ⟨b1, hb1, ⟨e1, he1⟩, hw1, hs1⟩ := mValBranches_complete A a b false hwf hsat hval
            obtain ⟨b2, hb2, ⟨e2, he2⟩, hw2, hs2⟩ := mValBranches_complete A c b1 false hw1 hs1 (by rw [← hv, hval])
            exact ⟨b2, by simp only [ite_true, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨b1, hb1, hb2⟩,
              ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw2, hs2⟩
        | false =>
          cases hval : val A a with
          | true =>
            have hvc : val A c = false := by cases h : val A c <;> simp_all
            obtain ⟨b1, hb1, ⟨e1, he1⟩, hw1, hs1⟩ := mValBranches_complete A a b true hwf hsat hval
            obtain ⟨b2, hb2, ⟨e2, he2⟩, hw2, hs2⟩ := mValBranches_complete A c b1 false hw1 hs1 hvc
            exact ⟨b2, by simp only [Bool.false_eq_true, ite_false, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨b1, hb1, hb2⟩,
              ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw2, hs2⟩
          | false =>
            have hvc : val A c = true := by cases h : val A c <;> simp_all
            obtain ⟨b1, hb1, ⟨e1, he1⟩, hw1, hs1⟩ := mValBranches_complete A a b false hwf hsat hval
            obtain ⟨b2, hb2, ⟨e2, he2⟩, hw2, hs2⟩ := mValBranches_complete A c b1 true hw1 hs1 hvc
            exact ⟨b2, by simp only [Bool.false_eq_true, ite_false, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨b1, hb1, hb2⟩,
              ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw2, hs2⟩
      | ite c a d =>
        simp only [val] at hv
        cases hc : val A c with
        | true =>
          simp only [hc, ite_true] at hv
          obtain ⟨b1, hb1, ⟨e1, he1⟩, hw1, hs1⟩ := mValBranches_complete A c b true hwf hsat hc
          obtain ⟨b2, hb2, ⟨e2, he2⟩, hw2, hs2⟩ := mValBranches_complete A a b1 want hw1 hs1 hv
          exact ⟨b2, by simp only [List.mem_append, List.mem_flatMap]; exact Or.inl ⟨b1, hb1, hb2⟩,
            ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw2, hs2⟩
        | false =>
          simp only [hc, Bool.false_eq_true, ite_false] at hv
          obtain ⟨b1, hb1, ⟨e1, he1⟩, hw1, hs1⟩ := mValBranches_complete A c b false hwf hsat hc
          obtain ⟨b2, hb2, ⟨e2, he2⟩, hw2, hs2⟩ := mValBranches_complete A d b1 want hw1 hs1 hv
          exact ⟨b2, by simp only [List.mem_append, List.mem_flatMap]; exact Or.inr ⟨b1, hb1, hb2⟩,
            ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hw2, hs2⟩
      | assert _ a =>
        simp only [val] at hv
        obtain ⟨b', hb', he, hw', hs'⟩ := mValBranches_complete A a b want hwf hsat hv
        exact ⟨b', hb', he, hw', hs'⟩
      | letE => exact ⟨b, by simp, ⟨[], by simp⟩, hwf, hsat⟩
      | seq _ a =>
        simp only [val] at hv
        obtain ⟨b', hb', he, hw', hs'⟩ := mValBranches_complete A a b want hwf hsat hv
        exact ⟨b', hb', he, hw', hs'⟩
      | cmp op a c =>
        obtain ⟨⟨ea, b1⟩, h1, ⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩ := modWord_spec A a b hwf hsat
        obtain ⟨⟨ec, b2⟩, h2, ⟨e2, he2⟩, hw2, hs2, hb2, hv2⟩ := modWord_spec A c b1 hw1 hs1
        have hlen : b1.atoms.length ≤ b2.atoms.length := by rw [he2, List.length_append]; omega
        have hea_b : ea.bounded b2.atoms.length := rowBounded_mono hlen hb1
        have hea_v : ea.eval (evalMAtoms b2.atoms A) = ((val A a).toNat : Int) := by
          rw [he2, LExpr.eval_mPrefix b1.atoms e2 A ea hb1, hv1]
        have hext : ∃ extra, b2.atoms = b.atoms ++ extra :=
          ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩
        simp only [val, COp.eval] at hv
        cases op with
        | ult =>
          cases want with
          | true =>
            have hlt : (val A a).toNat < (val A c).toNat := by simpa [BitVec.ult] using hv
            have hh := MBranch.addHyps_spec b2 [LExpr.lt ea ec] A hw2 hs2
              (fun f hf => by simp at hf; subst hf; exact LExpr.bounded_lt hea_b hb2)
              (fun f hf => by simp at hf; subst hf; rw [LExpr.lt_holds, hea_v, hv2]; omega)
            exact ⟨b2.addHyp (LExpr.lt ea ec),
              List.mem_flatMap.mpr ⟨(ea, b1), h1, List.mem_flatMap.mpr ⟨(ec, b2), h2, by simp⟩⟩,
              hext, hh.1, hh.2⟩
          | false =>
            have hge : (val A c).toNat ≤ (val A a).toNat := by simp [BitVec.ult] at hv; omega
            have hh := MBranch.addHyps_spec b2 [LExpr.le ec ea] A hw2 hs2
              (fun f hf => by simp at hf; subst hf; exact LExpr.bounded_le hb2 hea_b)
              (fun f hf => by simp at hf; subst hf; rw [LExpr.le_holds, hea_v, hv2]; omega)
            exact ⟨b2.addHyp (LExpr.le ec ea),
              List.mem_flatMap.mpr ⟨(ea, b1), h1, List.mem_flatMap.mpr ⟨(ec, b2), h2, by simp⟩⟩,
              hext, hh.1, hh.2⟩
        | ule =>
          cases want with
          | true =>
            have hle : (val A a).toNat ≤ (val A c).toNat := by simpa [BitVec.ule] using hv
            have hh := MBranch.addHyps_spec b2 [LExpr.le ea ec] A hw2 hs2
              (fun f hf => by simp at hf; subst hf; exact LExpr.bounded_le hea_b hb2)
              (fun f hf => by simp at hf; subst hf; rw [LExpr.le_holds, hea_v, hv2]; omega)
            exact ⟨b2.addHyp (LExpr.le ea ec),
              List.mem_flatMap.mpr ⟨(ea, b1), h1, List.mem_flatMap.mpr ⟨(ec, b2), h2, by simp⟩⟩,
              hext, hh.1, hh.2⟩
          | false =>
            have hgt : (val A c).toNat < (val A a).toNat := by simp [BitVec.ule] at hv; omega
            have hh := MBranch.addHyps_spec b2 [LExpr.lt ec ea] A hw2 hs2
              (fun f hf => by simp at hf; subst hf; exact LExpr.bounded_lt hb2 hea_b)
              (fun f hf => by simp at hf; subst hf; rw [LExpr.lt_holds, hea_v, hv2]; omega)
            exact ⟨b2.addHyp (LExpr.lt ec ea),
              List.mem_flatMap.mpr ⟨(ea, b1), h1, List.mem_flatMap.mpr ⟨(ec, b2), h2, by simp⟩⟩,
              hext, hh.1, hh.2⟩
        | eq =>
          cases want with
          | true =>
            have heq : (val A a).toNat = (val A c).toNat := by
              simp only [beq_iff_eq] at hv; exact congrArg BitVec.toNat hv
            have hh := MBranch.addHyps_spec b2 (LExpr.eqFacts ea ec) A hw2 hs2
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
            exact ⟨b2.addHyps (LExpr.eqFacts ea ec),
              List.mem_flatMap.mpr ⟨(ea, b1), h1, List.mem_flatMap.mpr ⟨(ec, b2), h2, by simp⟩⟩,
              hext, hh.1, hh.2⟩
          | false =>
            have hne : (val A a).toNat ≠ (val A c).toNat := by
              intro heq
              have : val A a = val A c := BitVec.eq_of_toNat_eq heq
              simp [this] at hv
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · have hh := MBranch.addHyps_spec b2 [LExpr.lt ea ec] A hw2 hs2
                (fun f hf => by simp at hf; subst hf; exact LExpr.bounded_lt hea_b hb2)
                (fun f hf => by simp at hf; subst hf; rw [LExpr.lt_holds, hea_v, hv2]; omega)
              exact ⟨b2.addHyp (LExpr.lt ea ec),
                List.mem_flatMap.mpr ⟨(ea, b1), h1, List.mem_flatMap.mpr ⟨(ec, b2), h2, by simp⟩⟩,
                hext, hh.1, hh.2⟩
            · have hh := MBranch.addHyps_spec b2 [LExpr.lt ec ea] A hw2 hs2
                (fun f hf => by simp at hf; subst hf; exact LExpr.bounded_lt hb2 hea_b)
                (fun f hf => by simp at hf; subst hf; rw [LExpr.lt_holds, hea_v, hv2]; omega)
              exact ⟨b2.addHyp (LExpr.lt ec ea),
                List.mem_flatMap.mpr ⟨(ea, b1), h1, List.mem_flatMap.mpr ⟨(ec, b2), h2, by simp⟩⟩,
                hext, hh.1, hh.2⟩
termination_by t _ _ => t.size
decreasing_by
  all_goals simp_wf
  all_goals try (cases eq_of_heq ‹t ≍ _›)
  all_goals try simp only [Tm.size]; omega
end

def mTrapBranches (b : MBranch) : Tm ty → List MBranch
  | .var .. | .lit .. | .blit _ => []
  | .bin _ a c | .cmp _ a c | .beq a c | .seq a c =>
    mTrapBranches b a ++ mTrapBranches b c
  | .not a | .cast _ a | .extract _ _ a | .bnot a =>
    mTrapBranches b a
  | .band a c =>
    mTrapBranches b a ++ (mValBranches b true a).flatMap fun b' => mTrapBranches b' c
  | .bor a c =>
    mTrapBranches b a ++ (mValBranches b false a).flatMap fun b' => mTrapBranches b' c
  | .ite c a d =>
    mTrapBranches b c ++
    (mValBranches b true c).flatMap (fun b' => mTrapBranches b' a) ++
    (mValBranches b false c).flatMap (fun b' => mTrapBranches b' d)
  | .assert c a =>
    mTrapBranches b c ++ mValBranches b false c ++
    (mValBranches b true c).flatMap fun b' => mTrapBranches b' a
  | .letE _ a c => if a.total && c.total then [] else [b]

theorem mTrapBranches_complete (A : Env) :
    ∀ {ty : Ty} (t : Tm ty) (b : MBranch),
      b.wf → b.sat A → ok A t = false →
      ∃ b' ∈ mTrapBranches b t, b'.wf ∧ b'.sat A := by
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
      exact ⟨b', by simp [mTrapBranches, hb'], hw', hs'⟩
    · obtain ⟨b', hb', hw', hs'⟩ := ihc b hwf hsat hc
      exact ⟨b', by simp [mTrapBranches, hb'], hw', hs'⟩
  | band a c iha ihc =>
    intro b hwf hsat h
    simp only [ok, Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    rcases h with ha | ⟨hva, hc⟩
    · obtain ⟨b', hb', hw', hs'⟩ := iha b hwf hsat ha
      exact ⟨b', by simp [mTrapBranches, hb'], hw', hs'⟩
    · obtain ⟨b1, hb1, _, hw1, hs1⟩ := mValBranches_complete A a b true hwf hsat hva
      obtain ⟨b2, hb2, hw2, hs2⟩ := ihc b1 hw1 hs1 hc
      exact ⟨b2, by simp only [mTrapBranches, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨b1, hb1, hb2⟩, hw2, hs2⟩
  | bor a c iha ihc =>
    intro b hwf hsat h
    simp only [ok, Bool.and_eq_false_iff, Bool.or_eq_false_iff] at h
    rcases h with ha | ⟨hva, hc⟩
    · obtain ⟨b', hb', hw', hs'⟩ := iha b hwf hsat ha
      exact ⟨b', by simp [mTrapBranches, hb'], hw', hs'⟩
    · obtain ⟨b1, hb1, _, hw1, hs1⟩ := mValBranches_complete A a b false hwf hsat hva
      obtain ⟨b2, hb2, hw2, hs2⟩ := ihc b1 hw1 hs1 hc
      exact ⟨b2, by simp only [mTrapBranches, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨b1, hb1, hb2⟩, hw2, hs2⟩
  | ite c a d ihc iha ihd =>
    intro b hwf hsat h
    simp only [ok, Bool.and_eq_false_iff] at h
    rcases h with hc | hbr
    · obtain ⟨b', hb', hw', hs'⟩ := ihc b hwf hsat hc
      exact ⟨b', by simp [mTrapBranches, hb'], hw', hs'⟩
    · cases hvc : val A c with
      | true =>
        simp only [hvc, ite_true] at hbr
        obtain ⟨b1, hb1, _, hw1, hs1⟩ := mValBranches_complete A c b true hwf hsat hvc
        obtain ⟨b2, hb2, hw2, hs2⟩ := iha b1 hw1 hs1 hbr
        exact ⟨b2, by simp only [mTrapBranches, List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inr ⟨b1, hb1, hb2⟩), hw2, hs2⟩
      | false =>
        simp only [hvc, Bool.false_eq_true, ite_false] at hbr
        obtain ⟨b1, hb1, _, hw1, hs1⟩ := mValBranches_complete A c b false hwf hsat hvc
        obtain ⟨b2, hb2, hw2, hs2⟩ := ihd b1 hw1 hs1 hbr
        exact ⟨b2, by simp only [mTrapBranches, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨b1, hb1, hb2⟩, hw2, hs2⟩
  | letE i a c =>
    intro b hwf hsat h
    by_cases ht : (a.total && c.total) = true
    · rw [ok_total A (.letE i a c) ht] at h; cases h
    · exact ⟨b, by simp only [mTrapBranches, ht]; simp, hwf, hsat⟩
  | assert c a ihc iha =>
    intro b hwf hsat h
    simp only [ok, Bool.and_eq_false_iff] at h
    rcases h with (hc | hvc) | ha
    · obtain ⟨b', hb', hw', hs'⟩ := ihc b hwf hsat hc
      exact ⟨b', by simp [mTrapBranches, hb'], hw', hs'⟩
    · obtain ⟨b', hb', _, hw', hs'⟩ := mValBranches_complete A c b false hwf hsat hvc
      exact ⟨b', by simp [mTrapBranches, hb'], hw', hs'⟩
    · cases hvc : val A c with
      | false =>
        obtain ⟨b', hb', _, hw', hs'⟩ := mValBranches_complete A c b false hwf hsat hvc
        exact ⟨b', by simp [mTrapBranches, hb'], hw', hs'⟩
      | true =>
        obtain ⟨b1, hb1, _, hw1, hs1⟩ := mValBranches_complete A c b true hwf hsat hvc
        obtain ⟨b2, hb2, hw2, hs2⟩ := iha b1 hw1 hs1 ha
        exact ⟨b2, by simp only [mTrapBranches, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨b1, hb1, hb2⟩, hw2, hs2⟩

def mNegBranches (claim : Tm .bool) : List MBranch :=
  mTrapBranches {} claim ++ mValBranches {} false claim

theorem mNegBranches_complete (claim : Tm .bool) (A : Env)
    (hne : den A claim ≠ some true) :
    ∃ b ∈ mNegBranches claim, b.sat A := by
  have hwf0 : ({} : MBranch).wf := ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hsat0 : ({} : MBranch).sat A := ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
  rw [den_eq] at hne
  cases hok : ok A claim with
  | false =>
    obtain ⟨b, hb, _, hs⟩ := mTrapBranches_complete A claim {} hwf0 hsat0 hok
    exact ⟨b, by simp [mNegBranches, hb], hs⟩
  | true =>
    cases hval : val A claim with
    | true => simp [hok, hval] at hne
    | false =>
      obtain ⟨b, hb, _, _, hs⟩ := mValBranches_complete A claim {} false hwf0 hsat0 hval
      exact ⟨b, by simp [mNegBranches, hb], hs⟩

/-! ## Verified bilinear cuts and `checkModP` -/

/-- Convert a linear row `Σ cs[i] · x_{k+i}` directly to a `ZPoly` without expanding products. -/
def rowRawZPoly : Nat → List Int → ZPoly
  | _, [] => []
  | k, c :: cs =>
    let term := if c == 0 then [] else consZTerm [(k, 1)] c []
    addZPoly term (rowRawZPoly (k + 1) cs)

theorem evalZPoly_rowRawZPoly (ν : Atom → Int) :
    ∀ (k : Nat) (cs : List Int), evalZPoly ν (rowRawZPoly k cs) = evalRow ν k cs
  | _, [] => by simp [rowRawZPoly, evalZPoly, evalRow]
  | k, c :: cs => by
    simp only [rowRawZPoly, evalZPoly_add, evalZPoly_rowRawZPoly ν (k + 1) cs, evalRow]
    split
    · rename_i hc; simp only [beq_iff_eq] at hc; subst hc; simp [evalZPoly]
    · simp [evalZPoly_consZTerm, evalZPoly, evalZMono, zPow]

def lexprToZPoly (e : LExpr) : ZPoly :=
  addZPoly (rowRawZPoly 0 e.coeffs) (constZPoly e.const)

theorem evalZPoly_lexprToZPoly (ν : Atom → Int) (e : LExpr) :
    evalZPoly ν (lexprToZPoly e) = e.eval ν := by
  simp [lexprToZPoly, evalZPoly_add, evalZPoly_rowRawZPoly, evalZPoly_const, LExpr.eval]

/-- Expand atom `k` to its `ZPoly` using exact product definitions `prods`. -/
def atomZPoly (prods : List (Nat × LExpr × LExpr)) (k : Nat) : ZPoly :=
  match prods.find? (·.1 == k) with
  | some (_, ea, eb) => mulZPoly (lexprToZPoly ea) (lexprToZPoly eb)
  | none => varZPoly k

theorem evalZPoly_atomZPoly (ν : Atom → Int) (prods : List (Nat × LExpr × LExpr))
    (hprods : ∀ p ∈ prods, ν p.1 = p.2.1.eval ν * p.2.2.eval ν) (k : Nat) :
    evalZPoly ν (atomZPoly prods k) = ν k := by
  unfold atomZPoly
  cases hf : prods.find? (·.1 == k) with
  | none => exact evalZPoly_var ν k
  | some p =>
    have hmem : p ∈ prods := List.mem_of_find?_eq_some hf
    have hpk : p.1 = k := by simpa [beq_iff_eq] using List.find?_some hf
    simp only [evalZPoly_mul, evalZPoly_lexprToZPoly, ← hprods p hmem, hpk]

def rowToZPoly (prods : List (Nat × LExpr × LExpr)) : Nat → List Int → ZPoly
  | _, [] => []
  | k, c :: cs =>
    let term := if c == 0 then [] else scaleZPoly [] c (atomZPoly prods k)
    addZPoly term (rowToZPoly prods (k + 1) cs)

theorem evalZPoly_rowToZPoly (ν : Atom → Int) (prods : List (Nat × LExpr × LExpr))
    (hprods : ∀ p ∈ prods, ν p.1 = p.2.1.eval ν * p.2.2.eval ν) :
    ∀ (k : Nat) (cs : List Int), evalZPoly ν (rowToZPoly prods k cs) = evalRow ν k cs
  | _, [] => by simp [rowToZPoly, evalZPoly, evalRow]
  | k, c :: cs => by
    simp only [rowToZPoly, evalZPoly_add, evalZPoly_rowToZPoly ν prods hprods (k + 1) cs, evalRow]
    split
    · rename_i hc; simp only [beq_iff_eq] at hc; subst hc; simp [evalZPoly]
    · simp [evalZPoly_scale, evalZMono, evalZPoly_atomZPoly ν prods hprods k]

/-- The `ZPoly` for `f.bound - evalRow ν 0 f.coeffs` (which is `≥ 0` iff `f.holds ν`). -/
def factNonnegZPoly (prods : List (Nat × LExpr × LExpr)) (f : Fact) : ZPoly :=
  subZPoly (constZPoly f.bound) (rowToZPoly prods 0 f.coeffs)

theorem evalZPoly_factNonnegZPoly (ν : Atom → Int) (prods : List (Nat × LExpr × LExpr))
    (hprods : ∀ p ∈ prods, ν p.1 = p.2.1.eval ν * p.2.2.eval ν) (f : Fact) :
    evalZPoly ν (factNonnegZPoly prods f) = f.bound - evalRow ν 0 f.coeffs := by
  simp [factNonnegZPoly, evalZPoly_sub, evalZPoly_const, evalZPoly_rowToZPoly ν prods hprods]

/-- A verified degree-2 bilinear cut: derives `f₁` (`b₁ - l₁ ≥ 0`) via `c1`, derives `f₂`
(`b₂ - l₂ ≥ 0`) via `c2`, and proves `target` (`d - l ≥ 0`) by checking exact `Int` polynomial
identity `(b₁ - l₁) * (b₂ - l₂) = d - l` modulo `prods`. -/
structure BilinearCut where
  c1 : Cert
  c2 : Cert
  target : Fact
  deriving Repr, BEq, Inhabited

def checkBilinearCut (prods : List (Nat × LExpr × LExpr)) (hyps : List Fact)
    (cut : BilinearCut) : Bool :=
  match Clever.Flow.Linear.run hyps [] cut.c1, Clever.Flow.Linear.run hyps [] cut.c2 with
  | some r1, some r2 =>
    match r1.getLast?, r2.getLast? with
    | some f1, some f2 =>
      let p1 := factNonnegZPoly prods f1
      let p2 := factNonnegZPoly prods f2
      let pt := factNonnegZPoly prods cut.target
      (subZPoly (mulZPoly p1 p2) pt).isEmpty
    | _, _ => false
  | _, _ => false

theorem checkBilinearCut_sound (ν : Atom → Int) (prods : List (Nat × LExpr × LExpr))
    (hyps : List Fact) (cut : BilinearCut)
    (hH : ∀ f ∈ hyps, f.holds ν)
    (hprods : ∀ p ∈ prods, ν p.1 = p.2.1.eval ν * p.2.2.eval ν)
    (hc : checkBilinearCut prods hyps cut = true) :
    cut.target.holds ν := by
  unfold checkBilinearCut at hc
  cases hr1 : Clever.Flow.Linear.run hyps [] cut.c1 with
  | none => rw [hr1] at hc; cases hc
  | some r1 =>
    rw [hr1] at hc
    cases hr2 : Clever.Flow.Linear.run hyps [] cut.c2 with
    | none => rw [hr2] at hc; cases hc
    | some r2 =>
      rw [hr2] at hc
      dsimp only at hc
      cases hl1 : r1.getLast? with
      | none => rw [hl1] at hc; cases hc
      | some f1 =>
        rw [hl1] at hc
        cases hl2 : r2.getLast? with
        | none => rw [hl2] at hc; cases hc
        | some f2 =>
          rw [hl2] at hc
          have hf1 := Clever.Flow.Linear.run_holds ν hyps hH [] cut.c1 r1 (by simp) hr1 f1
            (List.mem_of_getLast? hl1)
          have hf2 := Clever.Flow.Linear.run_holds ν hyps hH [] cut.c2 r2 (by simp) hr2 f2
            (List.mem_of_getLast? hl2)
          have hnn1 : 0 ≤ f1.bound - evalRow ν 0 f1.coeffs := by unfold Fact.holds at hf1; omega
          have hnn2 : 0 ≤ f2.bound - evalRow ν 0 f2.coeffs := by unfold Fact.holds at hf2; omega
          have hmul_nn : 0 ≤ (f1.bound - evalRow ν 0 f1.coeffs) * (f2.bound - evalRow ν 0 f2.coeffs) :=
            Int.mul_nonneg hnn1 hnn2
          have hempty : subZPoly (mulZPoly (factNonnegZPoly prods f1) (factNonnegZPoly prods f2))
              (factNonnegZPoly prods cut.target) = [] := List.isEmpty_iff.mp hc
          have hzero : evalZPoly ν (subZPoly (mulZPoly (factNonnegZPoly prods f1) (factNonnegZPoly prods f2))
              (factNonnegZPoly prods cut.target)) = 0 := by rw [hempty]; rfl
          rw [evalZPoly_sub, evalZPoly_mul,
            evalZPoly_factNonnegZPoly ν prods hprods f1,
            evalZPoly_factNonnegZPoly ν prods hprods f2,
            evalZPoly_factNonnegZPoly ν prods hprods cut.target] at hzero
          unfold Fact.holds
          omega

def applyBilinearCuts (prods : List (Nat × LExpr × LExpr)) :
    List Fact → List BilinearCut → Option (List Fact)
  | hyps, [] => some hyps
  | hyps, cut :: rest =>
    if checkBilinearCut prods hyps cut then
      applyBilinearCuts prods (hyps ++ [cut.target]) rest
    else none

theorem applyBilinearCuts_sound (ν : Atom → Int) (prods : List (Nat × LExpr × LExpr))
    (hprods : ∀ p ∈ prods, ν p.1 = p.2.1.eval ν * p.2.2.eval ν) :
    ∀ (cuts : List BilinearCut) (hyps hyps' : List Fact),
      (∀ f ∈ hyps, f.holds ν) →
      applyBilinearCuts prods hyps cuts = some hyps' →
      ∀ f ∈ hyps', f.holds ν
  | [], hyps, hyps', hH, heq => by
    simp only [applyBilinearCuts, Option.some.injEq] at heq
    subst heq; exact hH
  | cut :: rest, hyps, hyps', hH, heq => by
    simp only [applyBilinearCuts] at heq
    split at heq
    · rename_i hcut
      have ht := checkBilinearCut_sound ν prods hyps cut hH hprods hcut
      apply applyBilinearCuts_sound ν prods hprods rest (hyps ++ [cut.target]) hyps' _ heq
      intro f hf
      simp only [List.mem_append, List.mem_singleton] at hf
      rcases hf with hf | rfl
      · exact hH f hf
      · exact ht
    · cases heq

/-- Per-branch certificate for `ModP`: optional bilinear cuts followed by a linear refutation. -/
structure ModPBranchCert where
  cuts : List BilinearCut := []
  lin  : Cert
  deriving Repr, BEq, Inhabited

/-- A `ModP` proof certificate: one `ModPBranchCert` per negated/trapping branch. -/
abbrev ModPCert := List ModPBranchCert

def checkModPBranch (b : MBranch) (cert : ModPBranchCert) : Bool :=
  match applyBilinearCuts b.prods b.hyps cert.cuts with
  | some hyps' => Clever.Flow.Linear.check hyps' cert.lin
  | none => false

theorem checkModPBranch_sound (b : MBranch) (cert : ModPBranchCert) (A : Env)
    (hc : checkModPBranch b cert = true) (hsat : b.sat A) : False := by
  unfold checkModPBranch at hc
  cases ha : applyBilinearCuts b.prods b.hyps cert.cuts with
  | none => rw [ha] at hc; cases hc
  | some hyps' =>
    rw [ha] at hc
    have hH' := applyBilinearCuts_sound (evalMAtoms b.atoms A) b.prods hsat.2.1 cert.cuts b.hyps hyps' hsat.1 ha
    exact Clever.Flow.Linear.check_sound hyps' cert.lin (evalMAtoms b.atoms A) hc hH'

def checkMBranches : List MBranch → List ModPBranchCert → Bool
  | [], [] => true
  | b :: bs, c :: cs => checkModPBranch b c && checkMBranches bs cs
  | _, _ => false

theorem checkMBranches_sound :
    ∀ (bs : List MBranch) (cs : List ModPBranchCert),
      checkMBranches bs cs = true →
      ∀ b ∈ bs, ∃ c, checkModPBranch b c = true
  | [], [], _, _, h => by cases h
  | b :: bs, c :: cs, hc, b', hb' => by
    simp only [checkMBranches, Bool.and_eq_true] at hc
    simp only [List.mem_cons] at hb'
    rcases hb' with rfl | hb'
    · exact ⟨c, hc.1⟩
    · exact checkMBranches_sound bs cs hc.2 b' hb'
  | [], _ :: _, hc, _, _ => by cases hc
  | _ :: _, [], hc, _, _ => by cases hc

/-- Check a modular / quotient-witness refutation certificate for `claim`. -/
def checkModP (claim : Tm .bool) (cert : ModPCert) : Bool :=
  checkMBranches (mNegBranches claim) cert

/-- Soundness of `checkModP`: an accepted certificate proves `Valid claim`. -/
theorem checkModP_sound (claim : Tm .bool) (cert : ModPCert)
    (h : checkModP claim cert = true) : Valid claim := by
  intro A
  exact Classical.byContradiction fun hne => by
    obtain ⟨b, hb, hsat⟩ := mNegBranches_complete claim A hne
    obtain ⟨c, hc⟩ := checkMBranches_sound (mNegBranches claim) cert h b hb
    exact checkModPBranch_sound b c A hc hsat

/-! ## Untrusted certificate producer (`proveModP?`) -/

private def mFactToLFact (f : Fact) : Clever.Flow.Linear.LFact :=
  let rec go (k : Nat) : List Int → List (Nat × Int)
    | [] => []
    | c :: cs => if c == 0 then go (k + 1) cs else (k, c) :: go (k + 1) cs
  ⟨{ terms := go 0 f.coeffs, const := -f.bound }⟩

private def isPow2Nat (n : Nat) : Bool := n > 0 && (n &&& (n - 1)) == 0

private def MAtomDef.elimTier : MAtomDef → Nat
  | .tm .. | .remAtom .. | .truncRem .. | .mulExact .. | .mulExactRem .. | .extHiRem .. => 0
  | .mulQuot .. => 1
  | .truncQuot .. | .extHiQuot .. => 2
  | .divQuot _ _ d | .mulExactQuot _ _ _ _ d => if isPow2Nat d then 2 else 4
  | .addCarry .. | .subBorrow .. => 3

private def linToFact (l : Clever.Flow.Linear.Lin) : Fact :=
  let maxV := l.terms.foldl (fun m (x, _) => max m (x + 1)) 0
  let arr := l.terms.foldl (fun (a : Array Int) (x, c) => a.set! x c) (Array.replicate maxV 0)
  { coeffs := arr.toList, bound := -l.const }

/-- Equality-substitution + interval bound propagation + GCD-tightening Fourier–Motzkin solver.
When `keep` is non-empty, variables in `keep` are never eliminated, and the search
returns all final rows (used to project linear constraints onto bilinear partners). -/
private partial def searchModPCore (atoms : List MAtomDef) (hyps : Array Clever.Flow.Linear.LFact)
    (keep : List Nat := []) (lim : Clever.Flow.Linear.Limits := { elim := 128, rows := 16384 }) :
    Clever.Flow.Linear.Outcome × Array Clever.Flow.Linear.Row × Array Nat := Id.run do
  let mut rows : Array Clever.Flow.Linear.Row := #[]
  let mut active : Array Nat := #[]
  let mut seen : Std.HashSet Clever.Flow.Linear.Lin := {}
  let nVars := max atoms.length 1
  let mut lb : Array (Option (Int × Nat)) := Array.replicate nVars none -- -x + L ≤ 0
  let mut ub : Array (Option (Int × Nat)) := Array.replicate nVars none --  x - U ≤ 0
  for h : k in [0:hyps.size] do
    let (rs, i) := Clever.Flow.Linear.pushRow rows { lin := hyps[k].lin, d := .hyp k }
    rows := rs
    let l := rows[i]!.lin
    if Clever.Flow.Linear.isContra l then return (.refuted rows i, rows, active)
    if Clever.Flow.Linear.isTrivial l || seen.contains l then continue
    seen := seen.insert l
    active := active.push i
  for _ in [0:lim.elim] do
    -- Step 0: Iterative interval bound propagation with integer GCD tightening.
    -- Derives single-variable bounds `x_v ≤ U` and `-x_v ≤ -L` via verified `comb` + `tighten`.
    -- Forces overflow carries/borrows to `0` or `1`, turning them into unit equalities for Step 1!
    for i in active do
      let l := rows[i]!.lin
      match l.terms with
      | [(v, 1)] =>
        if v < ub.size then
          let u := -l.const
          match ub[v]! with
          | none => ub := ub.set! v (some (u, i))
          | some (u0, _) => if u < u0 then ub := ub.set! v (some (u, i))
      | [(v, -1)] =>
        if v < lb.size then
          let lo := l.const
          match lb[v]! with
          | none => lb := lb.set! v (some (lo, i))
          | some (lo0, _) => if lo > lo0 then lb := lb.set! v (some (lo, i))
      | _ => pure ()
    for v in [0:nVars] do
      match lb[v]!, ub[v]! with
      | some (lo, li), some (hi, ui) =>
        if lo > hi then
          let lin := rows[li]!.lin + rows[ui]!.lin
          let (rs, idx) := Clever.Flow.Linear.pushRow rows { lin, d := .comb 1 li 1 ui }
          rows := rs
          return (.refuted rows idx, rows, active)
      | _, _ => pure ()
    let mut propRounds := 0
    let mut changed := true
    while changed && propRounds < 8 do
      changed := false
      propRounds := propRounds + 1
      let snap := active
      for i in snap do
        let l := rows[i]!.lin
        if l.terms.length < 2 || l.terms.length > 12 then continue
        for (v, cv) in l.terms do
          if v >= nVars then continue
          -- Check if every other variable u ≠ v has a bound of the needed sign
          let mut allOk := true
          let mut k' : Int := l.const
          for (u, cu) in l.terms do
            if u == v then continue
            if u >= nVars then allOk := false; break
            if cu > 0 then
              match lb[u]! with
              | some (lo, _) => k' := k' + cu * lo
              | none => allOk := false; break
            else
              match ub[u]! with
              | some (hi, _) => k' := k' + cu * hi
              | none => allOk := false; break
          if !allOk then continue
          if cv > 0 then
            let newU := (-k') / cv
            let better := match ub[v]! with
              | none => true
              | some (u0, _) => newU < u0
            if better then
              let mut curIdx := i
              for (u, cu) in l.terms do
                if u == v then continue
                let (bIdx, mult) := if cu > 0 then (lb[u]!.get!.2, cu) else (ub[u]!.get!.2, -cu)
                let lin := rows[curIdx]!.lin + rows[bIdx]!.lin.scale mult
                rows := rows.push { lin, d := .comb 1 curIdx mult bIdx }
                curIdx := rows.size - 1
              -- Final tightening step via `pushRow`
              let finalRow := rows[curIdx]!
              let (rs, finalIdx) :=
                let g := finalRow.lin.gcdCoeffs
                if g > 1 then
                  let rs := rows.push { lin := Clever.Flow.Linear.tightenLin finalRow.lin g, d := .tighten curIdx g }
                  (rs, rs.size - 1)
                else (rows, curIdx)
              rows := rs
              let fl := rows[finalIdx]!.lin
              if Clever.Flow.Linear.isContra fl then return (.refuted rows finalIdx, rows, active)
              if rows.size > lim.rows then return (.unknown true, rows, active)
              ub := ub.set! v (some (newU, finalIdx))
              if !Clever.Flow.Linear.isTrivial fl && !seen.contains fl then
                seen := seen.insert fl
                active := active.push finalIdx
              changed := true
              if let some (lo, li) := lb[v]! then
                if lo > newU then
                  let lin := rows[li]!.lin + rows[finalIdx]!.lin
                  let (rs2, idx2) := Clever.Flow.Linear.pushRow rows { lin, d := .comb 1 li 1 finalIdx }
                  rows := rs2
                  return (.refuted rows idx2, rows, active)
          else if cv < 0 then
            let newL := -((-k') / (-cv))
            let better := match lb[v]! with
              | none => true
              | some (lo0, _) => newL > lo0
            if better then
              let mut curIdx := i
              for (u, cu) in l.terms do
                if u == v then continue
                let (bIdx, mult) := if cu > 0 then (lb[u]!.get!.2, cu) else (ub[u]!.get!.2, -cu)
                let lin := rows[curIdx]!.lin + rows[bIdx]!.lin.scale mult
                rows := rows.push { lin, d := .comb 1 curIdx mult bIdx }
                curIdx := rows.size - 1
              let finalRow := rows[curIdx]!
              let (rs, finalIdx) :=
                let g := finalRow.lin.gcdCoeffs
                if g > 1 then
                  let rs := rows.push { lin := Clever.Flow.Linear.tightenLin finalRow.lin g, d := .tighten curIdx g }
                  (rs, rs.size - 1)
                else (rows, curIdx)
              rows := rs
              let fl := rows[finalIdx]!.lin
              if Clever.Flow.Linear.isContra fl then return (.refuted rows finalIdx, rows, active)
              if rows.size > lim.rows then return (.unknown true, rows, active)
              lb := lb.set! v (some (newL, finalIdx))
              if !Clever.Flow.Linear.isTrivial fl && !seen.contains fl then
                seen := seen.insert fl
                active := active.push finalIdx
              changed := true
              if let some (hi, ui) := ub[v]! then
                if newL > hi then
                  let lin := rows[finalIdx]!.lin + rows[ui]!.lin
                  let (rs2, idx2) := Clever.Flow.Linear.pushRow rows { lin, d := .comb 1 finalIdx 1 ui }
                  rows := rs2
                  return (.refuted rows idx2, rows, active)
    -- Step 0b: Divisibility projection onto large-modulus terms.
    -- If a row has terms divisible by its largest coefficient `G > 1` plus bounded small terms,
    -- eliminate the small terms using `lb`/`ub` so `pushRow` tightens the remaining row by `G`
    -- (e.g. `2^64*(x3 - x5) + x4 ≤ 2^64 - 1` with `x4 ≥ 0` ⇒ `x3 - x5 ≤ 0`).
    let snapDiv := active
    for i in snapDiv do
      let l := rows[i]!.lin
      if l.terms.length < 2 || l.terms.length > 8 then continue
      let maxC := l.terms.foldl (fun m (_, c) => max m c.natAbs) 0
      if maxC ≤ 1 then continue
      let small := l.terms.filter fun (_, c) => c.natAbs % maxC != 0
      if small.isEmpty || small.length == l.terms.length then continue
      let mut allOk := true
      for (u, cu) in small do
        if u >= nVars then allOk := false; break
        if cu > 0 then
          if lb[u]!.isNone then allOk := false; break
        else
          if ub[u]!.isNone then allOk := false; break
      if !allOk then continue
      let mut curIdx := i
      for (u, cu) in small do
        let (bIdx, mult) := if cu > 0 then (lb[u]!.get!.2, cu) else (ub[u]!.get!.2, -cu)
        let lin := rows[curIdx]!.lin + rows[bIdx]!.lin.scale mult
        rows := rows.push { lin, d := .comb 1 curIdx mult bIdx }
        curIdx := rows.size - 1
      let finalRow := rows[curIdx]!
      let (rs, finalIdx) :=
        let g := finalRow.lin.gcdCoeffs
        if g > 1 then
          let rs := rows.push { lin := Clever.Flow.Linear.tightenLin finalRow.lin g, d := .tighten curIdx g }
          (rs, rs.size - 1)
        else (rows, curIdx)
      rows := rs
      let fl := rows[finalIdx]!.lin
      if Clever.Flow.Linear.isContra fl then return (.refuted rows finalIdx, rows, active)
      if rows.size > lim.rows then return (.unknown true, rows, active)
      if !Clever.Flow.Linear.isTrivial fl && !seen.contains fl then
        seen := seen.insert fl
        active := active.push finalIdx
    -- Step 1: Detect unit equalities `l = 0` (both `l ≤ 0` and `-l ≤ 0` active) and substitute!
    let mut byLin : Std.HashMap Clever.Flow.Linear.Lin Nat := {}
    for i in active do
      byLin := byLin.insert rows[i]!.lin i
    let mut eqPick : Option (Nat × Nat × Nat × Nat) := none -- (x, posEq, negEq, prio)
    for i in active do
      let l := rows[i]!.lin
      let negL := l.scale (-1)
      if let some j := byLin.get? negL then
        if i < j then
          for (x, c) in l.terms do
            if keep.contains x then continue
            if c == 1 || c == -1 then
              let (posEq, negEq) := if c == 1 then (i, j) else (j, i)
              let tier := match atoms[x]? with | some d => d.elimTier | none => 0
              let prio :=
                if l.terms.length == 1 then 0
                else tier + 1
              match eqPick with
              | none => eqPick := some (x, posEq, negEq, prio)
              | some (x0, _, _, p0) =>
                if prio < p0 || (prio == p0 && x > x0) then
                  eqPick := some (x, posEq, negEq, prio)
    if let some (x, posEq, negEq, _) := eqPick then
      let mut next : Array Nat := #[]
      for i in active do
        if i == posEq || i == negEq then continue
        let c := rows[i]!.lin.coeff x
        if c == 0 then
          next := next.push i
        else
          let (eqRow, k) := if c > 0 then (negEq, c) else (posEq, -c)
          let lin := rows[i]!.lin + rows[eqRow]!.lin.scale k
          let (rs, idx) := Clever.Flow.Linear.pushRow rows { lin, d := .comb 1 i k eqRow }
          rows := rs
          let l := rows[idx]!.lin
          if Clever.Flow.Linear.isContra l then return (.refuted rows idx, rows, next)
          if rows.size > lim.rows then return (.unknown true, rows, next)
          if Clever.Flow.Linear.isTrivial l || seen.contains l then continue
          seen := seen.insert l
          next := next.push idx
      active := next
      if active.isEmpty then return (.unknown false, rows, active)
      continue
    -- Step 2: Standard ordered Fourier–Motzkin elimination (non-divisors, then quotients, then carries/borrows)
    let mut counts : Std.HashMap Nat (Nat × Nat) := {}
    for i in active do
      for (x, c) in rows[i]!.lin.terms do
        if keep.contains x then continue
        let (p, n) := counts.getD x (0, 0)
        counts := counts.insert x (if c > 0 then (p + 1, n) else (p, n + 1))
    if counts.isEmpty then return (.unknown false, rows, active)
    let best := counts.fold (fun (acc : Option (Nat × Nat × Nat)) x (p, n) =>
      let tier := match atoms[x]? with
        | some d => d.elimTier
        | none => 0
      let cost := p * n
      match acc with
      | none => some (x, tier, cost)
      | some (y, yt, cy) =>
        if tier < yt || (tier == yt && (cost < cy || (cost == cy && x < y))) then
          some (x, tier, cost)
        else acc) none
    let some (x, _, _) := best | return (.unknown false, rows, active)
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
        if Clever.Flow.Linear.isContra l then return (.refuted rows i, rows, next)
        if rows.size > lim.rows then return (.unknown true, rows, next)
        if Clever.Flow.Linear.isTrivial l || seen.contains l then continue
        seen := seen.insert l
        next := next.push i
    active := next
    if active.isEmpty then return (.unknown false, rows, active)
  return (.unknown true, rows, active)

/-- Check if `e` is a single unit atom `1 * x_i + 0`. -/
private def singleAtom? (e : LExpr) : Option Nat :=
  if e.const != 0 then none
  else
    let nz := e.coeffs.zipIdx.filter fun (c, _) => c != 0
    match nz with
    | [(1, i)] => some i
    | _ => none

/-- Synthesize verified `BilinearCut`s from `b.prods` by projecting linear constraints onto
the partners of each common factor `x_i` and multiplying `(β - α x_i) * (δ - Σ γ_j x_j) ≥ 0`.
When `relationalOnly` is true, only multi-variable partner relations (`l2.terms.length ≥ 2`)
and lower-bound factor inequalities (`α < 0`) are combined, keeping the cut set minimal. -/
private def synthesizeBilinearCuts (b : MBranch) (relationalOnly : Bool := false) : List BilinearCut := Id.run do
  let pairs : List (Nat × Nat × Nat) := b.prods.filterMap fun (k, ea, eb) =>
    match singleAtom? ea, singleAtom? eb with
    | some i, some j => some (k, i, j)
    | _, _ => none
  if pairs.isEmpty then return []
  let factors := (pairs.flatMap fun (_, i, j) => [i, j]).eraseDups
  let baseLFacts := (b.hyps.map mFactToLFact).toArray
  let mut curHyps := b.hyps
  let mut cuts : List BilinearCut := []
  let mut seenTargets : Std.HashSet (List Int × Int) := {}
  for f in b.hyps do seenTargets := seenTargets.insert (f.coeffs, f.bound)
  for i in factors do
    let partners : List (Nat × Nat) := pairs.filterMap fun (k, a, c) =>
      if a == i then some (c, k) else if c == i then some (a, k) else none
    if partners.isEmpty then continue
    let keepVars := (partners.map (·.1)).eraseDups
    -- Bounds on x_i itself (from projecting onto [i], scanning all derived rows)
    let (_, rowsI, _) := searchModPCore b.atoms baseLFacts [i] { elim := 48, rows := 2048 }
    let mut boundsI : List (Cert × Int × Int) := [] -- (cert, α, β) for α*x_i ≤ β
    let mut seenI : Std.HashSet Clever.Flow.Linear.Lin := {}
    for h : idx in [0:rowsI.size] do
      let l := rowsI[idx].lin
      if !l.terms.isEmpty && l.terms.all (fun (v, _) => v == i) && !seenI.contains l then
        seenI := seenI.insert l
        let α := l.coeff i
        let β := -l.const
        if α != 0 && (!relationalOnly || (α < 0 && β == 0)) then
          let cert := Clever.Flow.Linear.extractCert rowsI idx
          boundsI := boundsI ++ [(cert, α, β)]
    -- Project linear constraints onto `keepVars` (scanning all derived rows so early projections
    -- are never lost even if later unrelated variables hit `lim.rows`)
    let (_, rowsP, _) := searchModPCore b.atoms baseLFacts keepVars { elim := 48, rows := 2048 }
    let mut factsP : List (Cert × Clever.Flow.Linear.Lin) := []
    let mut seenP : Std.HashSet Clever.Flow.Linear.Lin := {}
    for h : idx in [0:rowsP.size] do
      let l := rowsP[idx].lin
      if !l.terms.isEmpty && (!relationalOnly || l.terms.length ≥ 2) &&
          l.terms.all (fun (v, _) => keepVars.contains v) && !seenP.contains l then
        seenP := seenP.insert l
        let cert := Clever.Flow.Linear.extractCert rowsP idx
        factsP := factsP ++ [(cert, l)]
    for (c1, α, β) in boundsI do
      for (c2, l2) in factsP do
        let δ := -l2.const
        -- (β - α x_i) * (δ - Σ γ_j x_j) ≥ 0
        -- ⟺ α*δ*x_i + Σ (β*γ_j)*x_j - Σ (α*γ_j)*x_{k_j} ≤ β*δ
        let mut coeffsArr : Array Int := Array.replicate b.atoms.length 0
        if i < coeffsArr.size then
          coeffsArr := coeffsArr.set! i (coeffsArr[i]! + α * δ)
        let mut ok := true
        for (j, γ) in l2.terms do
          match partners.lookup j with
          | some kj =>
            if j < coeffsArr.size then
              coeffsArr := coeffsArr.set! j (coeffsArr[j]! + β * γ)
            if kj < coeffsArr.size then
              coeffsArr := coeffsArr.set! kj (coeffsArr[kj]! - α * γ)
            else ok := false
          | none => ok := false
        if !ok then continue
        let target : Fact := { coeffs := coeffsArr.toList, bound := β * δ }
        if seenTargets.contains (target.coeffs, target.bound) then continue
        let cut : BilinearCut := { c1, c2, target }
        if checkBilinearCut b.prods curHyps cut then
          seenTargets := seenTargets.insert (target.coeffs, target.bound)
          cuts := cuts ++ [cut]
          curHyps := curHyps ++ [target]
  return cuts

/-- Probe single-variable bounds on carries, borrows, and truncation quotients by projecting
the system onto each such variable and replaying any tightened bound into `hyps` via a
valid `Linear.Cert` derivation (used as fallback when direct search leaves a branch open). -/
private def probeCarryZeroFacts (atoms : List MAtomDef) (hyps : Array Clever.Flow.Linear.LFact) :
    Array Clever.Flow.Linear.Row × Array Nat := Id.run do
  let mut rows : Array Clever.Flow.Linear.Row := #[]
  let mut active : Array Nat := #[]
  for h : k in [0:hyps.size] do
    rows := rows.push { lin := hyps[k].lin, d := .hyp k }
    active := active.push k
  let baseN := hyps.size
  for (a, v) in atoms.zipIdx do
    let isProbeTarget := match a with
      | .addCarry .. | .subBorrow .. | .truncQuot .. => true
      | _ => false
    if !isProbeTarget then continue
    let (out, pRows, pAct) := searchModPCore atoms hyps [v] { elim := 48, rows := 2048 }
    match out with
    | .refuted r last =>
      let cert := Clever.Flow.Linear.extractCert r last
      let mut idxMap : Array Nat := #[]
      for st in cert do
        match st with
        | .hyp k =>
          if k < baseN then idxMap := idxMap.push k
          else idxMap := idxMap.push 0
        | .comb a s b t =>
          let s' := idxMap[s]!; let t' := idxMap[t]!
          let lin := rows[s']!.lin.scale a + rows[t']!.lin.scale b
          rows := rows.push { lin, d := .comb a s' b t' }
          idxMap := idxMap.push (rows.size - 1)
        | .tighten s g =>
          let s' := idxMap[s]!
          let lin := Clever.Flow.Linear.tightenLin rows[s']!.lin g.natAbs
          rows := rows.push { lin, d := .tighten s' g }
          idxMap := idxMap.push (rows.size - 1)
      if let some lastIdx := idxMap.back? then
        active := active.push lastIdx
      return (rows, active)
    | .unknown _ =>
      for idx in pAct do
        let l := pRows[idx]!.lin
        if l.terms.length == 1 && l.terms.all (·.1 == v) then
          let cert := Clever.Flow.Linear.extractCert pRows idx
          let mut idxMap : Array Nat := #[]
          for st in cert do
            match st with
            | .hyp k =>
              if k < baseN then idxMap := idxMap.push k
              else idxMap := idxMap.push 0
            | .comb a s b t =>
              let s' := idxMap[s]!; let t' := idxMap[t]!
              let lin := rows[s']!.lin.scale a + rows[t']!.lin.scale b
              rows := rows.push { lin, d := .comb a s' b t' }
              idxMap := idxMap.push (rows.size - 1)
            | .tighten s g =>
              let s' := idxMap[s]!
              let lin := Clever.Flow.Linear.tightenLin rows[s']!.lin g.natAbs
              rows := rows.push { lin, d := .tighten s' g }
              idxMap := idxMap.push (rows.size - 1)
          if let some lastIdx := idxMap.back? then
            active := active.push lastIdx
  return (rows, active)

/-- Continue `searchModPCore` starting from pre-populated `rows` and `active` indices. -/
private partial def searchFromRows (atoms : List MAtomDef) (initRows : Array Clever.Flow.Linear.Row)
    (initActive : Array Nat) (lim : Clever.Flow.Linear.Limits := { elim := 128, rows := 16384 }) :
    Clever.Flow.Linear.Outcome := Id.run do
  let mut rows := initRows
  let mut active : Array Nat := #[]
  let mut seen : Std.HashSet Clever.Flow.Linear.Lin := {}
  for i in initActive do
    let l := rows[i]!.lin
    if Clever.Flow.Linear.isContra l then return .refuted rows i
    if Clever.Flow.Linear.isTrivial l || seen.contains l then continue
    seen := seen.insert l
    active := active.push i
  -- Reuse searchModPCore by running it on the current active rows, then replaying its cert into `rows`
  let activeLFacts := active.map fun i => (⟨rows[i]!.lin⟩ : Clever.Flow.Linear.LFact)
  match (searchModPCore atoms activeLFacts [] lim).1 with
  | .unknown b => return .unknown b
  | .refuted r last =>
    let cert := Clever.Flow.Linear.extractCert r last
    let mut idxMap : Array Nat := #[]
    for st in cert do
      match st with
      | .hyp k => idxMap := idxMap.push active[k]!
      | .comb a s b t =>
        let s' := idxMap[s]!; let t' := idxMap[t]!
        let lin := rows[s']!.lin.scale a + rows[t']!.lin.scale b
        rows := rows.push { lin, d := .comb a s' b t' }
        idxMap := idxMap.push (rows.size - 1)
      | .tighten s g =>
        let s' := idxMap[s]!
        let lin := Clever.Flow.Linear.tightenLin rows[s']!.lin g.natAbs
        rows := rows.push { lin, d := .tighten s' g }
        idxMap := idxMap.push (rows.size - 1)
    match idxMap.back? with
    | some finalIdx => return .refuted rows finalIdx
    | none => return .unknown false

/-- Search for a verified `ModPBranchCert` refuting branch `b`. -/
private def proveModPBranch? (b : MBranch)
    (lim : Clever.Flow.Linear.Limits := { elim := 128, rows := 16384 }) : Option ModPBranchCert :=
  let tryLin (hyps : List Fact) (cuts : List BilinearCut) : Option ModPBranchCert :=
    let lfacts := (hyps.map mFactToLFact).toArray
    let checkOut (out : Clever.Flow.Linear.Outcome) : Option ModPBranchCert :=
      match out with
      | .refuted rows last =>
        let cert := Clever.Flow.Linear.extractCert rows last
        let bc : ModPBranchCert := { cuts, lin := cert }
        if checkModPBranch b bc then some bc else none
      | .unknown _ => none
    match checkOut (searchModPCore b.atoms lfacts [] lim).1 with
    | some bc => some bc
    | none =>
      let (pRows, pAct) := probeCarryZeroFacts b.atoms lfacts
      match checkOut (searchFromRows b.atoms pRows pAct lim) with
      | some bc => some bc
      | none => checkOut (Clever.Flow.Linear.search lfacts lim)
  match tryLin b.hyps [] with
  | some bc => some bc
  | none =>
    if b.prods.isEmpty then none
    else
      let tryCuts (cuts : List BilinearCut) : Option ModPBranchCert :=
        if cuts.isEmpty then none
        else
          match applyBilinearCuts b.prods b.hyps cuts with
          | some hyps' => tryLin hyps' cuts
          | none => none
      match tryCuts (synthesizeBilinearCuts b true) with
      | some bc => some bc
      | none => tryCuts (synthesizeBilinearCuts b false)

/-- Search for a verified `ModPCert` refuting `claim`, or `none` if any branch is not refuted. -/
def proveModP? (claim : Tm .bool)
    (lim : Clever.Flow.Linear.Limits := { elim := 128, rows := 16384 }) : Option ModPCert := do
  let bs := mNegBranches claim
  let certs ← bs.mapM fun b => proveModPBranch? b lim
  if checkModP claim certs then some certs else none

end Clever.Kernel
