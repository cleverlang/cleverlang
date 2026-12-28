import Clever.Kernel.Rules

/-!
# Clever.Kernel.Simp — the built-in rewrite rules of `simp`

`simpNorm` rewrites a claim with a fixed library of algebraic, bitwise and Boolean laws,
bottom-up, until nothing changes (at most `simpRounds` passes). Every rule preserves the
**meaning** of the term, traps included (`den_simpNorm`): a rule that drops an operand
(`x & 0 → 0`, `x ^ x → 0`, `b || true → true`) fires only when that operand cannot trap, and
the lazy connectives keep their order (`false && b → false` needs nothing of `b`, `b && false`
needs `b` total). So a proof of `simpNorm c` is a proof of `c` (`simp_valid`).

The rules, for words (`w` bits): constant folding of every operator on two literals,
`x ^ x = 0`, `x ^ 0 = 0 ^ x = x`, `x & 0 = 0 & x = 0`, `x & ~0 = ~0 & x = x`, `x & x = x`,
`x | 0 = 0 | x = x`, `x | ~0 = ~0 | x = ~0`, `x | x = x`, `x +% 0 = 0 +% x = x`, `x -% 0 = x`,
`x -% x = 0`, `x *% 1 = 1 *% x = x`, `x *% 0 = 0 *% x = 0`, `x << 0 = x >> 0 = x`, `~~x = x`,
`~lit`; comparisons: `x == x`, `x <= x`, `0 <= x` are true, `x < x`, `x < 0` false, two
literals compared; Booleans: `!!b = b`, `!true`, `!false`, De Morgan (`!(a && b) = !a || !b`,
`!(a || b) = !a && !b`), the units and zeros of `&&`/`||`, `b && b = b || b = b`,
`b == true = true == b = b`, `b == false = !b`, `b == b = true`; and `if true`, `if false`,
`if c then x else x = x`.
-/

namespace Clever.Kernel

set_option linter.unusedSimpArgs false

/-- `x` is the literal `v`. -/
def isLitV (x : Tm (.bv w)) (v : BitVec w) : Bool :=
  match x with
  | .lit _ n => decide (BitVec.ofNat w n = v)
  | _ => false

theorem den_isLitV (A : Env) {x : Tm (.bv w)} {v : BitVec w} (h : isLitV x v = true) :
    den A x = some v := by
  match x, h with
  | .lit _ n, h => simp only [isLitV, decide_eq_true_eq] at h; simp [den, h]

/-- The literal of `x`, if it is one. -/
def litOf? (x : Tm (.bv w)) : Option (BitVec w) :=
  match x with
  | .lit _ n => some (BitVec.ofNat w n)
  | _ => none

theorem den_litOf (A : Env) {x : Tm (.bv w)} {v : BitVec w} (h : litOf? x = some v) :
    den A x = some v := by
  match x, h with
  | .lit _ n, h => simp only [litOf?, Option.some.injEq] at h; simp [den, h]

theorem den_litNat (A : Env) (v : BitVec w) : den A (Tm.lit w v.toNat) = some v := by
  simp [den]

/-! ### Generic facts: units, zeros, idempotence -/

theorem den_runit (A : Env) (op : BOp) {a b : Tm (.bv w)} (v : BitVec w)
    (hu : ∀ x : BitVec w, op.eval x v = x) (h : isLitV b v = true) :
    den A (.bin op a b) = den A a := by
  simp only [den, den_isLitV A h]; cases den A a <;> simp [hu]

theorem den_lunit (A : Env) (op : BOp) {a b : Tm (.bv w)} (v : BitVec w)
    (hu : ∀ x : BitVec w, op.eval v x = x) (h : isLitV a v = true) :
    den A (.bin op a b) = den A b := by
  simp only [den, den_isLitV A h]; cases den A b <;> simp [hu]

theorem den_rzero (A : Env) (op : BOp) {a b : Tm (.bv w)} (v : BitVec w)
    (hz : ∀ x : BitVec w, op.eval x v = v) (h : isLitV b v = true) (ht : a.total = true) :
    den A (.bin op a b) = den A (.lit w v.toNat) := by
  simp [den, den_isLitV A h, den_total A a ht, hz]

theorem den_lzero (A : Env) (op : BOp) {a b : Tm (.bv w)} (v : BitVec w)
    (hz : ∀ x : BitVec w, op.eval v x = v) (h : isLitV a v = true) (ht : b.total = true) :
    den A (.bin op a b) = den A (.lit w v.toNat) := by
  simp [den, den_isLitV A h, den_total A b ht, hz]

theorem den_idem (A : Env) (op : BOp) {a : Tm (.bv w)} (hi : ∀ x : BitVec w, op.eval x x = x) :
    den A (.bin op a a) = den A a := by
  simp only [den]; cases den A a <;> simp [hi]

theorem den_selfz (A : Env) (op : BOp) {a : Tm (.bv w)} (v : BitVec w)
    (hi : ∀ x : BitVec w, op.eval x x = v) (ht : a.total = true) :
    den A (.bin op a a) = den A (.lit w v.toNat) := by
  simp [den, den_total A a ht, hi]

/-- The literal `v`. -/
def litT (v : BitVec w) : Tm (.bv w) := .lit w v.toNat

/-! ### The rules of each operator -/

private def xorCancelL (a b : Tm (.bv w)) : Option (Tm (.bv w)) :=
  match a with
  | .bin op x y =>
    match op with
    | .xor =>
      if decide (y = b) && y.total then some x
      else if decide (x = b) && x.total then some y
      else none
    | _ => none
  | _ => none

private def xorCancelR (a b : Tm (.bv w)) : Option (Tm (.bv w)) :=
  match b with
  | .bin op y z =>
    match op with
    | .xor =>
      if decide (a = y) && a.total then some z
      else if decide (a = z) && a.total then some y
      else none
    | _ => none
  | _ => none

private theorem den_xorCancelL (A : Env) (a b r : Tm (.bv w)) (h : xorCancelL a b = some r) :
    den A r = den A (.bin .xor a b) := by
  cases a with
  | bin op x y =>
    cases op <;> simp only [xorCancelL] at h
    · cases h
    · cases h
    · by_cases h1 : (decide (y = b) && y.total) = true
      · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; obtain ⟨rfl, ht⟩ := h1
        simp only [den, den_total A y ht, Option.bind_some, BOp.eval]
        cases den A x with | none => rfl | some vx => simp [BitVec.xor_assoc]
      · simp only [h1, ↓reduceIte, Bool.false_eq_true] at h
        by_cases h2 : (decide (x = b) && x.total) = true
        · simp only [h2, ↓reduceIte, Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; obtain ⟨rfl, ht⟩ := h2
          simp only [den, den_total A x ht, Option.bind_some, BOp.eval]
          cases den A y with | none => rfl | some vy => simp [BitVec.xor_comm (val A x) vy, BitVec.xor_assoc]
        · simp [h2] at h
    all_goals cases h
  | _ => simp [xorCancelL] at h

private theorem den_xorCancelR (A : Env) (a b r : Tm (.bv w)) (h : xorCancelR a b = some r) :
    den A r = den A (.bin .xor a b) := by
  cases b with
  | bin op y z =>
    cases op <;> simp only [xorCancelR] at h
    · cases h
    · cases h
    · by_cases h1 : (decide (a = y) && a.total) = true
      · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; obtain ⟨rfl, ht⟩ := h1
        simp only [den, den_total A a ht, Option.bind_some, BOp.eval]
        cases den A z with | none => rfl | some vz => simp [← BitVec.xor_assoc]
      · simp only [h1, ↓reduceIte, Bool.false_eq_true] at h
        by_cases h2 : (decide (a = z) && a.total) = true
        · simp only [h2, ↓reduceIte, Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; obtain ⟨rfl, ht⟩ := h2
          simp only [den, den_total A a ht, Option.bind_some, BOp.eval]
          cases den A y with | none => rfl | some vy => simp [BitVec.xor_comm vy (val A a), ← BitVec.xor_assoc]
        · simp [h2] at h
    all_goals cases h
  | _ => simp [xorCancelR] at h

def simpXor (a b : Tm (.bv w)) : Tm (.bv w) :=
  if isLitV b 0 then a else if isLitV a 0 then b
  else if decide (a = b) && a.total then litT 0
  else match xorCancelL a b with
  | some r => r
  | none => match xorCancelR a b with
    | some r => r
    | none => .bin .xor a b

theorem den_simpXor (A : Env) (a b : Tm (.bv w)) : den A (simpXor a b) = den A (.bin .xor a b) := by
  unfold simpXor
  by_cases h1 : isLitV b 0 = true
  · simp only [h1, ↓reduceIte, Bool.false_eq_true]; rw [den_runit A .xor 0 (by simp [BOp.eval]) h1]
  simp only [h1, ↓reduceIte, Bool.false_eq_true]
  by_cases h2 : isLitV a 0 = true
  · simp only [h2, ↓reduceIte, Bool.false_eq_true]; rw [den_lunit A .xor 0 (by simp [BOp.eval]) h2]
  simp only [h2, ↓reduceIte, Bool.false_eq_true]
  by_cases h3 : (decide (a = b) && a.total) = true
  · simp only [h3, ↓reduceIte, Bool.false_eq_true]; simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    obtain ⟨he, ht⟩ := h3; subst he
    rw [den_selfz A .xor 0 (by simp [BOp.eval]) ht]; rfl
  simp only [h3, ↓reduceIte, Bool.false_eq_true]
  cases hL : xorCancelL a b with
  | some r => exact den_xorCancelL A a b r hL
  | none =>
    cases hR : xorCancelR a b with
    | some r => exact den_xorCancelR A a b r hR
    | none => rfl

private def isNotOf (x y : Tm (.bv w)) : Bool :=
  match x with
  | .not z => decide (z = y)
  | _ => false

private theorem den_and_not_r (A : Env) (a b : Tm (.bv w)) (h : isNotOf b a = true)
    (ht : a.total = true) : den A (litT (w := w) 0) = den A (.bin .and a b) := by
  cases b with
  | not z =>
    simp only [isNotOf, decide_eq_true_eq] at h; subst h
    simp [litT, den, den_total A z ht, BOp.eval]
  | _ => simp [isNotOf] at h

private theorem den_and_not_l (A : Env) (a b : Tm (.bv w)) (h : isNotOf a b = true)
    (ht : b.total = true) : den A (litT (w := w) 0) = den A (.bin .and a b) := by
  cases a with
  | not z =>
    simp only [isNotOf, decide_eq_true_eq] at h; subst h
    simp [litT, den, den_total A z ht, BOp.eval]
  | _ => simp [isNotOf] at h

def simpAnd (a b : Tm (.bv w)) : Tm (.bv w) :=
  if isLitV b 0 && a.total then litT 0 else if isLitV a 0 && b.total then litT 0
  else if isLitV b (BitVec.allOnes w) then a else if isLitV a (BitVec.allOnes w) then b
  else if isNotOf b a && a.total then litT 0 else if isNotOf a b && b.total then litT 0
  else if decide (a = b) then a else .bin .and a b

theorem den_simpAnd (A : Env) (a b : Tm (.bv w)) : den A (simpAnd a b) = den A (.bin .and a b) := by
  unfold simpAnd
  by_cases h1 : (isLitV b 0 && a.total) = true
  · simp only [h1, ↓reduceIte, Bool.false_eq_true]; simp only [Bool.and_eq_true] at h1
    rw [den_rzero A .and 0 (by simp [BOp.eval]) h1.1 h1.2]; rfl
  simp only [h1, ↓reduceIte, Bool.false_eq_true]
  by_cases h2 : (isLitV a 0 && b.total) = true
  · simp only [h2, ↓reduceIte, Bool.false_eq_true]; simp only [Bool.and_eq_true] at h2
    rw [den_lzero A .and 0 (by simp [BOp.eval]) h2.1 h2.2]; rfl
  simp only [h2, ↓reduceIte, Bool.false_eq_true]
  by_cases h3 : isLitV b (BitVec.allOnes w) = true
  · simp only [h3, ↓reduceIte, Bool.false_eq_true]; rw [den_runit A .and _ (by simp [BOp.eval]) h3]
  simp only [h3, ↓reduceIte, Bool.false_eq_true]
  by_cases h4 : isLitV a (BitVec.allOnes w) = true
  · simp only [h4, ↓reduceIte, Bool.false_eq_true]; rw [den_lunit A .and _ (by simp [BOp.eval]) h4]
  simp only [h4, ↓reduceIte, Bool.false_eq_true]
  by_cases h4a : (isNotOf b a && a.total) = true
  · simp only [h4a, ↓reduceIte, Bool.false_eq_true]; simp only [Bool.and_eq_true] at h4a
    exact den_and_not_r A a b h4a.1 h4a.2
  simp only [h4a, ↓reduceIte, Bool.false_eq_true]
  by_cases h4b : (isNotOf a b && b.total) = true
  · simp only [h4b, ↓reduceIte, Bool.false_eq_true]; simp only [Bool.and_eq_true] at h4b
    exact den_and_not_l A a b h4b.1 h4b.2
  simp only [h4b, ↓reduceIte, Bool.false_eq_true]
  by_cases h5 : decide (a = b) = true
  · simp only [h5, ↓reduceIte, Bool.false_eq_true]; simp only [decide_eq_true_eq] at h5; subst h5
    rw [den_idem A .and (by simp [BOp.eval])]
  simp only [h5, ↓reduceIte, Bool.false_eq_true]

def simpOr (a b : Tm (.bv w)) : Tm (.bv w) :=
  if isLitV b 0 then a else if isLitV a 0 then b
  else if isLitV b (BitVec.allOnes w) && a.total then litT (BitVec.allOnes w)
  else if isLitV a (BitVec.allOnes w) && b.total then litT (BitVec.allOnes w)
  else if decide (a = b) then a else .bin .or a b

theorem den_simpOr (A : Env) (a b : Tm (.bv w)) : den A (simpOr a b) = den A (.bin .or a b) := by
  unfold simpOr
  by_cases h1 : isLitV b 0 = true
  · simp only [h1, ↓reduceIte, Bool.false_eq_true]; rw [den_runit A .or 0 (by simp [BOp.eval]) h1]
  simp only [h1, ↓reduceIte, Bool.false_eq_true]
  by_cases h2 : isLitV a 0 = true
  · simp only [h2, ↓reduceIte, Bool.false_eq_true]; rw [den_lunit A .or 0 (by simp [BOp.eval]) h2]
  simp only [h2, ↓reduceIte, Bool.false_eq_true]
  by_cases h3 : (isLitV b (BitVec.allOnes w) && a.total) = true
  · simp only [h3, ↓reduceIte, Bool.false_eq_true]; simp only [Bool.and_eq_true] at h3
    rw [den_rzero A .or _ (by simp [BOp.eval]) h3.1 h3.2]; rfl
  simp only [h3, ↓reduceIte, Bool.false_eq_true]
  by_cases h4 : (isLitV a (BitVec.allOnes w) && b.total) = true
  · simp only [h4, ↓reduceIte, Bool.false_eq_true]; simp only [Bool.and_eq_true] at h4
    rw [den_lzero A .or _ (by simp [BOp.eval]) h4.1 h4.2]; rfl
  simp only [h4, ↓reduceIte, Bool.false_eq_true]
  by_cases h5 : decide (a = b) = true
  · simp only [h5, ↓reduceIte, Bool.false_eq_true]; simp only [decide_eq_true_eq] at h5; subst h5
    rw [den_idem A .or (by simp [BOp.eval])]
  simp only [h5, ↓reduceIte, Bool.false_eq_true]

def simpAdd (a b : Tm (.bv w)) : Tm (.bv w) :=
  if isLitV b 0 then a else if isLitV a 0 then b else .bin .add a b

theorem den_simpAdd (A : Env) (a b : Tm (.bv w)) : den A (simpAdd a b) = den A (.bin .add a b) := by
  unfold simpAdd
  by_cases h1 : isLitV b 0 = true
  · simp only [h1, ↓reduceIte, Bool.false_eq_true]; rw [den_runit A .add 0 (by simp [BOp.eval]) h1]
  simp only [h1, ↓reduceIte, Bool.false_eq_true]
  by_cases h2 : isLitV a 0 = true
  · simp only [h2, ↓reduceIte, Bool.false_eq_true]; rw [den_lunit A .add 0 (by simp [BOp.eval]) h2]
  simp only [h2, ↓reduceIte, Bool.false_eq_true]

def simpSub (a b : Tm (.bv w)) : Tm (.bv w) :=
  if isLitV b 0 then a else if decide (a = b) && a.total then litT 0 else .bin .sub a b

theorem den_simpSub (A : Env) (a b : Tm (.bv w)) : den A (simpSub a b) = den A (.bin .sub a b) := by
  unfold simpSub
  by_cases h1 : isLitV b 0 = true
  · simp only [h1, ↓reduceIte, Bool.false_eq_true]; rw [den_runit A .sub 0 (by simp [BOp.eval]) h1]
  simp only [h1, ↓reduceIte, Bool.false_eq_true]
  by_cases h3 : (decide (a = b) && a.total) = true
  · simp only [h3, ↓reduceIte, Bool.false_eq_true]; simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    obtain ⟨he, ht⟩ := h3; subst he
    rw [den_selfz A .sub 0 (by simp [BOp.eval]) ht]; rfl
  simp only [h3, ↓reduceIte, Bool.false_eq_true]

def simpMul (a b : Tm (.bv w)) : Tm (.bv w) :=
  if isLitV b 1 then a else if isLitV a 1 then b
  else if isLitV b 0 && a.total then litT 0 else if isLitV a 0 && b.total then litT 0
  else .bin .mul a b

theorem den_simpMul (A : Env) (a b : Tm (.bv w)) : den A (simpMul a b) = den A (.bin .mul a b) := by
  unfold simpMul
  by_cases h1 : isLitV b 1 = true
  · simp only [h1, ↓reduceIte, Bool.false_eq_true]; rw [den_runit A .mul 1 (by simp [BOp.eval]) h1]
  simp only [h1, ↓reduceIte, Bool.false_eq_true]
  by_cases h2 : isLitV a 1 = true
  · simp only [h2, ↓reduceIte, Bool.false_eq_true]; rw [den_lunit A .mul 1 (by simp [BOp.eval]) h2]
  simp only [h2, ↓reduceIte, Bool.false_eq_true]
  by_cases h3 : (isLitV b 0 && a.total) = true
  · simp only [h3, ↓reduceIte, Bool.false_eq_true]; simp only [Bool.and_eq_true] at h3
    rw [den_rzero A .mul 0 (by simp [BOp.eval]) h3.1 h3.2]; rfl
  simp only [h3, ↓reduceIte, Bool.false_eq_true]
  by_cases h4 : (isLitV a 0 && b.total) = true
  · simp only [h4, ↓reduceIte, Bool.false_eq_true]; simp only [Bool.and_eq_true] at h4
    rw [den_lzero A .mul 0 (by simp [BOp.eval]) h4.1 h4.2]; rfl
  simp only [h4, ↓reduceIte, Bool.false_eq_true]

def simpShift (op : BOp) (a b : Tm (.bv w)) : Tm (.bv w) :=
  if (op == .shl || op == .lshr) && isLitV b 0 then a else .bin op a b

theorem den_simpShift (A : Env) (op : BOp) (a b : Tm (.bv w)) :
    den A (simpShift op a b) = den A (.bin op a b) := by
  unfold simpShift
  by_cases h1 : ((op == .shl || op == .lshr) && isLitV b 0) = true
  · simp only [h1, ↓reduceIte, Bool.false_eq_true]; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1
    obtain ⟨ho, hb⟩ := h1
    rcases ho with ho | ho <;> subst ho <;>
      rw [den_runit A _ 0 (by intro x; simp [BOp.eval]) hb]
  simp only [h1, ↓reduceIte, Bool.false_eq_true]

/-- Root rules for a word operator, on simplified operands. -/
def simpBin (op : BOp) (a b : Tm (.bv w)) : Tm (.bv w) :=
  match litOf? a, litOf? b with
  | some x, some y => litT (op.eval x y)
  | _, _ =>
    match op with
    | .xor => simpXor a b
    | .and => simpAnd a b
    | .or => simpOr a b
    | .add => simpAdd a b
    | .sub => simpSub a b
    | .mul => simpMul a b
    | op => simpShift op a b

theorem den_simpBin (A : Env) (op : BOp) (a b : Tm (.bv w)) :
    den A (simpBin op a b) = den A (.bin op a b) := by
  unfold simpBin
  split
  · rename_i x y hx hy
    simp [litT, den, den_litOf A hx, den_litOf A hy]
  · split
    · exact den_simpXor A a b
    · exact den_simpAnd A a b
    · exact den_simpOr A a b
    · exact den_simpAdd A a b
    · exact den_simpSub A a b
    · exact den_simpMul A a b
    · exact den_simpShift A _ a b

/-- Root rules for `~`. -/
def simpNot (a : Tm (.bv w)) : Tm (.bv w) :=
  match a with
  | .not b => b
  | .lit _ n => .lit w (~~~(BitVec.ofNat w n)).toNat
  | a => .not a

theorem den_simpNot (A : Env) (a : Tm (.bv w)) : den A (simpNot a) = den A (.not a) := by
  unfold simpNot
  split
  · simp only [den]; cases den A _ <;> simp
  · simp only [den, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_not]
    have := Nat.two_pow_pos w
    exact Nat.mod_eq_of_lt (by omega)
  · rfl

/-- Root rules for a comparison. -/
def simpCmpV (op : COp) (a b : Tm (.bv w)) : Tm .bool :=
  if decide (a = b) && a.total then .blit (op != .ult)
  else if op == .ule && isLitV a 0 && b.total then .blit true
  else if op == .ult && isLitV b 0 && a.total then .blit false
  else .cmp op a b

theorem den_simpCmpV (A : Env) (op : COp) (a b : Tm (.bv w)) :
    den A (simpCmpV op a b) = den A (.cmp op a b) := by
  unfold simpCmpV
  by_cases h1 : (decide (a = b) && a.total) = true
  · simp only [h1, ↓reduceIte, Bool.false_eq_true]; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨he, ht⟩ := h1; subst he
    cases op <;> simp [den, den_total A a ht, COp.eval, BitVec.ule, BitVec.ult]
  simp only [h1, ↓reduceIte, Bool.false_eq_true]
  by_cases h2 : (op == .ule && isLitV a 0 && b.total) = true
  · simp only [h2, ↓reduceIte, Bool.false_eq_true]; simp only [Bool.and_eq_true, beq_iff_eq] at h2
    obtain ⟨⟨ho, ha⟩, hb⟩ := h2; subst ho
    simp [den, den_isLitV A ha, den_total A b hb, COp.eval, BitVec.ule]
  simp only [h2, ↓reduceIte, Bool.false_eq_true]
  by_cases h3 : (op == .ult && isLitV b 0 && a.total) = true
  · simp only [h3, ↓reduceIte, Bool.false_eq_true]; simp only [Bool.and_eq_true, beq_iff_eq] at h3
    obtain ⟨⟨ho, hb⟩, ha⟩ := h3; subst ho
    simp [den, den_isLitV A hb, den_total A a ha, COp.eval, BitVec.ult]
  simp only [h3, ↓reduceIte, Bool.false_eq_true]

def simpCmp (op : COp) (a b : Tm (.bv w)) : Tm .bool :=
  match litOf? a, litOf? b with
  | some x, some y => .blit (op.eval x y)
  | _, _ => simpCmpV op a b

theorem den_simpCmp (A : Env) (op : COp) (a b : Tm (.bv w)) :
    den A (simpCmp op a b) = den A (.cmp op a b) := by
  unfold simpCmp
  split
  · rename_i x y hx hy
    simp [den, den_litOf A hx, den_litOf A hy]
  · exact den_simpCmpV A op a b

/-- Root rules for `!`. -/
def simpBnot (a : Tm .bool) : Tm .bool :=
  match a with
  | .bnot b => b
  | .blit b => .blit (!b)
  | .band x y => .bor (.bnot x) (.bnot y)
  | .bor x y => .band (.bnot x) (.bnot y)
  | a => .bnot a

theorem den_simpBnot (A : Env) (a : Tm .bool) : den A (simpBnot a) = den A (.bnot a) := by
  unfold simpBnot
  split
  · simp only [den]; cases den A _ <;> simp
  · simp [den]
  · rename_i x y
    simp only [den]
    cases hx : den A x with
    | none => simp
    | some u => cases u <;> simp
  · rename_i x y
    simp only [den]
    cases hx : den A x with
    | none => simp
    | some u => cases u <;> simp
  · rfl

def isBLit (x : Tm .bool) (b : Bool) : Bool :=
  match x with
  | .blit c => c == b
  | _ => false

theorem isBLit_eq {x : Tm .bool} {b : Bool} (h : isBLit x b = true) : x = .blit b := by
  match x, h with
  | .blit c, h => simp only [isBLit, beq_iff_eq] at h; rw [h]

/-- Root rules for `&&`. -/
def simpBand (a b : Tm .bool) : Tm .bool :=
  if isBLit a true then b else if isBLit a false then .blit false
  else if isBLit b true then a else if isBLit b false && a.total then .blit false
  else if decide (a = b) then a else .band a b

theorem den_simpBand (A : Env) (a b : Tm .bool) : den A (simpBand a b) = den A (.band a b) := by
  unfold simpBand
  (repeat' split) <;> (try rfl)
  · rename_i h; rw [isBLit_eq h]; simp [den]
  · rename_i h; rw [isBLit_eq h]; simp [den]
  · rename_i h; rw [isBLit_eq h]; simp only [den]; cases den A a with
    | none => rfl
    | some u => cases u <;> rfl
  · rename_i h; simp only [Bool.and_eq_true] at h; rw [isBLit_eq h.1]
    simp only [den, den_total A a h.2]; cases val A a <;> rfl
  · rename_i h; simp only [decide_eq_true_eq] at h; subst h; simp only [den]
    cases den A a with
    | none => rfl
    | some u => cases u <;> rfl

/-- Root rules for `||`. -/
def simpBor (a b : Tm .bool) : Tm .bool :=
  if isBLit a false then b else if isBLit a true then .blit true
  else if isBLit b false then a else if isBLit b true && a.total then .blit true
  else if decide (a = b) then a else .bor a b

theorem den_simpBor (A : Env) (a b : Tm .bool) : den A (simpBor a b) = den A (.bor a b) := by
  unfold simpBor
  (repeat' split) <;> (try rfl)
  · rename_i h; rw [isBLit_eq h]; simp [den]
  · rename_i h; rw [isBLit_eq h]; simp [den]
  · rename_i h; rw [isBLit_eq h]; simp only [den]; cases den A a with
    | none => rfl
    | some u => cases u <;> rfl
  · rename_i h; simp only [Bool.and_eq_true] at h; rw [isBLit_eq h.1]
    simp only [den, den_total A a h.2]; cases val A a <;> rfl
  · rename_i h; simp only [decide_eq_true_eq] at h; subst h; simp only [den]
    cases den A a with
    | none => rfl
    | some u => cases u <;> rfl

/-- Root rules for Boolean `==`. -/
def simpBeq (a b : Tm .bool) : Tm .bool :=
  if isBLit b true then a else if isBLit a true then b
  else if isBLit b false then .bnot a else if isBLit a false then .bnot b
  else if decide (a = b) && a.total then .blit true else .beq a b

theorem den_simpBeq (A : Env) (a b : Tm .bool) : den A (simpBeq a b) = den A (.beq a b) := by
  unfold simpBeq
  (repeat' split) <;> (try rfl)
  · rename_i h; rw [isBLit_eq h]; simp only [den]; cases den A a with
    | none => rfl
    | some u => cases u <;> rfl
  · rename_i h; rw [isBLit_eq h]; simp only [den]; cases den A b with
    | none => rfl
    | some u => cases u <;> rfl
  · rename_i h; rw [isBLit_eq h]; simp only [den]; cases den A a with
    | none => rfl
    | some u => cases u <;> rfl
  · rename_i h; rw [isBLit_eq h]; simp only [den]; cases den A b with
    | none => rfl
    | some u => cases u <;> rfl
  · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; obtain ⟨h1, h2⟩ := h
    subst h1; simp [den, den_total A a h2]

/-- Root rules for `if`. -/
def simpIte (c : Tm .bool) (a b : Tm t) : Tm t :=
  if isBLit c true then a else if isBLit c false then b
  else if decide (a = b) && c.total then a else .ite c a b

theorem den_simpIte (A : Env) (c : Tm .bool) (a b : Tm t) :
    den A (simpIte c a b) = den A (.ite c a b) := by
  unfold simpIte
  (repeat' split) <;> (try rfl)
  · rename_i h; rw [isBLit_eq h]; simp [den]
  · rename_i h; rw [isBLit_eq h]; simp [den]
  · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; obtain ⟨h1, h2⟩ := h
    subst h1; simp only [den, den_total A c h2]; cases val A c <;> rfl

/-- The root rules. -/
def simpRoot : Tm t → Tm t
  | .bin op a b => simpBin op a b
  | .not a => simpNot a
  | .cmp op a b => simpCmp op a b
  | .bnot a => simpBnot a
  | .band a b => simpBand a b
  | .bor a b => simpBor a b
  | .beq a b => simpBeq a b
  | .ite c a b => simpIte c a b
  | x => x

theorem den_simpRoot (A : Env) {t : Ty} (x : Tm t) : den A (simpRoot x) = den A x := by
  cases x with
  | bin op a b => exact den_simpBin A op a b
  | not a => exact den_simpNot A a
  | cmp op a b => exact den_simpCmp A op a b
  | bnot a => exact den_simpBnot A a
  | band a b => exact den_simpBand A a b
  | bor a b => exact den_simpBor A a b
  | beq a b => exact den_simpBeq A a b
  | ite c a b => exact den_simpIte A c a b
  | _ => rfl

/-- One bottom-up pass. -/
def simpPass : Tm t → Tm t
  | .bin op a b => simpRoot (.bin op (simpPass a) (simpPass b))
  | .not a => simpRoot (.not (simpPass a))
  | .cast v a => .cast v (simpPass a)
  | .extract lo len a => .extract lo len (simpPass a)
  | .cmp op a b => simpRoot (.cmp op (simpPass a) (simpPass b))
  | .bnot a => simpRoot (.bnot (simpPass a))
  | .band a b => simpRoot (.band (simpPass a) (simpPass b))
  | .bor a b => simpRoot (.bor (simpPass a) (simpPass b))
  | .beq a b => simpRoot (.beq (simpPass a) (simpPass b))
  | .ite c a b => simpRoot (.ite (simpPass c) (simpPass a) (simpPass b))
  | .assert c a => .assert (simpPass c) (simpPass a)
  | .seq a b => .seq (simpPass a) (simpPass b)
  | .letE i a b => .letE i (simpPass a) (simpPass b)
  | x => x

theorem den_simpPass (A : Env) {t : Ty} (x : Tm t) : den A (simpPass x) = den A x := by
  induction x generalizing A with
  | var | lit | blit => rfl
  | bin op a b iha ihb =>
    simp only [simpPass]; rw [den_simpRoot]; simp only [den, iha, ihb]
  | not a ih => simp only [simpPass]; rw [den_simpRoot]; simp only [den, ih]
  | cast _ a ih | extract _ _ a ih => simp only [simpPass, den, ih]
  | cmp op a b iha ihb => simp only [simpPass]; rw [den_simpRoot]; simp only [den, iha, ihb]
  | bnot a ih => simp only [simpPass]; rw [den_simpRoot]; simp only [den, ih]
  | band a b iha ihb | bor a b iha ihb | beq a b iha ihb =>
    simp only [simpPass]; rw [den_simpRoot]; simp only [den, iha, ihb]
  | ite c a b ihc iha ihb =>
    simp only [simpPass]; rw [den_simpRoot]; simp only [den, ihc, iha, ihb]
  | assert c a ihc iha => simp only [simpPass, den, ihc, iha]
  | seq a b iha ihb => simp only [simpPass, den, iha, ihb]
  | letE i a b iha ihb => simp only [simpPass, den, iha, ihb]

/-- Passes until nothing changes, at most `n`. -/
def simpIter : Nat → Tm t → Tm t
  | 0, x => x
  | n + 1, x => let y := simpPass x; if y = x then x else simpIter n y

theorem den_simpIter (A : Env) : ∀ (n : Nat) {t : Ty} (x : Tm t), den A (simpIter n x) = den A x
  | 0, _, _ => rfl
  | n + 1, _, x => by
    simp only [simpIter]
    split
    · rfl
    · rw [den_simpIter A n, den_simpPass]

def simpRounds : Nat := 16

/-- The built-in simplifier. -/
def simpNorm (c : Tm .bool) : Tm .bool := simpIter simpRounds c

theorem den_simpNorm (A : Env) (c : Tm .bool) : den A (simpNorm c) = den A c :=
  den_simpIter A simpRounds c

/-- The `simp` rule: a proof of `simpNorm c` proves `c`. -/
theorem simp_valid (c : Tm .bool) (h : Valid (simpNorm c)) : Valid c := by
  intro A; rw [← den_simpNorm A c]; exact h A

end Clever.Kernel
