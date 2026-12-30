import Clever.Kernel.Rules

/-!
# Clever.Kernel.AC — `ac_rfl`: equality up to associativity and commutativity

`canon` rewrites a term into a canonical form: every maximal chain of one associative and
commutative operator (`&`, `|`, `^`, `+%`, `*%` on words; `&&`, `||` on Booleans) is flattened
into its list of operands, the operands are sorted (by their rendering), and the chain is
rebuilt right-nested. The two sides of a comparison `a == b` are put in order too, and
`a <= b` becomes `!(b < a)` (so `tauto` sees `x < 5` and `x >= 5` as one atom).

`canon` preserves the value of every term (`val_canon`), so an equation whose two sides
cannot trap and have the same canonical form holds for every assignment (`checkAC_sound`).
No solver, no certificate: the check is a normalization and a syntactic comparison.

Only total sides are accepted: a checked `+` traps on overflow, and the trap conditions of
`(a + b) + c` and `a + (b + c)` are different terms, so the rule speaks only about the wrapping
operators (`+%`, `*%`) and the bitwise ones.
-/

namespace Clever.Kernel

/-! ## Associative-commutative word operators -/

def BOp.isAC : BOp → Bool
  | .and | .or | .xor | .add | .mul => true
  | _ => false

/-- The unit of an AC operator. -/
def BOp.unit (w : Nat) : BOp → BitVec w
  | .and => BitVec.allOnes w
  | .mul => 1#w
  | _ => 0#w

theorem BOp.eval_comm (op : BOp) (h : op.isAC = true) (x y : BitVec w) :
    op.eval x y = op.eval y x := by
  cases op <;> simp [BOp.isAC] at h <;> simp only [BOp.eval]
  · exact BitVec.and_comm x y
  · exact BitVec.or_comm x y
  · exact BitVec.xor_comm x y
  · exact BitVec.add_comm x y
  · exact BitVec.mul_comm x y

theorem BOp.eval_assoc (op : BOp) (h : op.isAC = true) (x y z : BitVec w) :
    op.eval (op.eval x y) z = op.eval x (op.eval y z) := by
  cases op <;> simp [BOp.isAC] at h <;> simp only [BOp.eval]
  · exact BitVec.and_assoc x y z
  · exact BitVec.or_assoc x y z
  · exact BitVec.xor_assoc x y z
  · exact BitVec.add_assoc x y z
  · exact BitVec.mul_assoc x y z

theorem BOp.eval_unit (op : BOp) (h : op.isAC = true) (x : BitVec w) :
    op.eval x (op.unit w) = x := by
  cases op <;> simp [BOp.isAC] at h <;> simp [BOp.eval, BOp.unit]

theorem BOp.eval_unit_left (op : BOp) (h : op.isAC = true) (x : BitVec w) :
    op.eval (op.unit w) x = x := by
  rw [op.eval_comm h]; exact op.eval_unit h x

/-! ## Folding a list of operands, and permuting it -/

theorem foldr_perm {α β : Type} (f : α → β → β) (hc : ∀ x y b, f x (f y b) = f y (f x b))
    {l₁ l₂ : List α} (p : l₁.Perm l₂) (b : β) : l₁.foldr f b = l₂.foldr f b := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [List.foldr_cons, ih]
  | swap x y l => simp only [List.foldr_cons]; exact hc _ _ _
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

/-- Sort terms by their rendering (any order would do: only the permutation matters). -/
def sortT (l : List (Tm t)) : List (Tm t) :=
  ((l.map fun x => (x.render, x)).mergeSort (fun a b => !decide (b.1 < a.1))).map (·.2)

theorem sortT_perm (l : List (Tm t)) : (sortT l).Perm l := by
  unfold sortT
  have h := (List.mergeSort_perm (l.map fun x => (x.render, x))
    (fun a b => !decide (b.1 < a.1))).map (·.2)
  rw [List.map_map] at h
  have hm : List.map ((fun x : String × Tm t => x.snd) ∘ fun x => (x.render, x)) l = l := by
    simp [Function.comp_def]
  rwa [hm] at h

/-! ## Word chains -/

/-- The value of a chain with operands `l`. -/
def evalW (A : Env) (op : BOp) (l : List (Tm (.bv w))) : BitVec w :=
  l.foldr (fun x acc => op.eval (val A x) acc) (op.unit w)

theorem evalW_append (A : Env) (op : BOp) (h : op.isAC = true) (l₁ l₂ : List (Tm (.bv w))) :
    evalW A op (l₁ ++ l₂) = op.eval (evalW A op l₁) (evalW A op l₂) := by
  induction l₁ with
  | nil => simp [evalW, op.eval_unit_left h]
  | cons x xs ih =>
    simp only [evalW, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, op.eval_assoc h]

theorem evalW_perm (A : Env) (op : BOp) (h : op.isAC = true) {l₁ l₂ : List (Tm (.bv w))}
    (p : l₁.Perm l₂) : evalW A op l₁ = evalW A op l₂ := by
  unfold evalW
  apply foldr_perm _ _ p
  intro x y b
  rw [← op.eval_assoc h, op.eval_comm h (val A x), op.eval_assoc h]

/-- The operands of the maximal `op` chain at the root. -/
def flatW (op : BOp) : Tm (.bv w) → List (Tm (.bv w))
  | .bin op' a b => if op' = op then flatW op a ++ flatW op b else [.bin op' a b]
  | x@(.var ..) | x@(.lit ..) | x@(.not ..) | x@(.cast ..) | x@(.extract ..) | x@(.ite ..)
  | x@(.assert ..) | x@(.seq ..) | x@(.letE ..) => [x]

theorem evalW_single (A : Env) (op : BOp) (h : op.isAC = true) (x : Tm (.bv w)) :
    evalW A op [x] = val A x := by
  simp [evalW, op.eval_unit h]

theorem evalW_flatW (A : Env) (op : BOp) (h : op.isAC = true) :
    (x : Tm (.bv w)) → evalW A op (flatW op x) = val A x
  | .bin op' a b => by
    simp only [flatW]
    split
    · rename_i he; subst he
      rw [evalW_append A _ h, evalW_flatW A _ h a, evalW_flatW A _ h b]; rfl
    · exact evalW_single A op h _
  | .var .. | .lit .. | .not .. | .cast .. | .extract .. | .ite .. | .assert .. | .seq ..
  | .letE .. => by
    simp only [flatW]; exact evalW_single A op h _

/-- A chain rebuilt right-nested. -/
def buildW (op : BOp) : List (Tm (.bv w)) → Tm (.bv w)
  | [] => .lit w (op.unit w).toNat
  | [x] => x
  | x :: y :: ys => .bin op x (buildW op (y :: ys))

theorem val_buildW (A : Env) (op : BOp) (h : op.isAC = true) :
    (l : List (Tm (.bv w))) → val A (buildW op l) = evalW A op l
  | [] => by simp [buildW, val, evalW]
  | [x] => by simp [buildW, evalW, op.eval_unit h]
  | x :: y :: ys => by
    have ih := val_buildW A op h (y :: ys)
    simp only [buildW, val] at ih ⊢
    rw [ih]; rfl

/-! ## Boolean chains (`&&` when `conj`, `||` otherwise) -/

def bop (conj : Bool) (x y : Bool) : Bool := if conj then x && y else x || y

def evalB (A : Env) (conj : Bool) (l : List (Tm .bool)) : Bool :=
  l.foldr (fun x acc => bop conj (val A x) acc) conj

theorem evalB_append (A : Env) (conj : Bool) (l₁ l₂ : List (Tm .bool)) :
    evalB A conj (l₁ ++ l₂) = bop conj (evalB A conj l₁) (evalB A conj l₂) := by
  induction l₁ with
  | nil => cases conj <;> simp [evalB, bop]
  | cons x xs ih =>
    simp only [evalB, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih]; cases conj <;> simp [bop, Bool.and_assoc, Bool.or_assoc]

theorem evalB_perm (A : Env) (conj : Bool) {l₁ l₂ : List (Tm .bool)} (p : l₁.Perm l₂) :
    evalB A conj l₁ = evalB A conj l₂ := by
  unfold evalB
  apply foldr_perm _ _ p
  intro x y b
  cases conj <;> simp only [bop] <;> simp [Bool.and_left_comm, Bool.or_left_comm]

def flatB (conj : Bool) : Tm .bool → List (Tm .bool)
  | .band a b => if conj then flatB conj a ++ flatB conj b else [.band a b]
  | .bor a b => if conj then [.bor a b] else flatB conj a ++ flatB conj b
  | x@(.blit _) | x@(.cmp ..) | x@(.bnot _) | x@(.beq ..) | x@(.ite ..) | x@(.assert ..)
  | x@(.seq ..) | x@(.letE ..) => [x]

theorem evalB_single (A : Env) (conj : Bool) (x : Tm .bool) : evalB A conj [x] = val A x := by
  cases conj <;> simp [evalB, bop]

theorem evalB_flatB (A : Env) (conj : Bool) : (x : Tm .bool) → evalB A conj (flatB conj x) = val A x
  | .band a b => by
    simp only [flatB]
    split
    · rename_i hc; subst hc
      rw [evalB_append, evalB_flatB A _ a, evalB_flatB A _ b]; simp [bop, val]
    · exact evalB_single A _ _
  | .bor a b => by
    simp only [flatB]
    split
    · exact evalB_single A _ _
    · rename_i hc; simp only [Bool.not_eq_true] at hc; subst hc
      rw [evalB_append, evalB_flatB A _ a, evalB_flatB A _ b]; simp [bop, val]
  | .blit _ | .cmp .. | .bnot _ | .beq .. | .ite .. | .assert .. | .seq ..
  | .letE .. => by
    simp only [flatB]; exact evalB_single A _ _

def buildB (conj : Bool) : List (Tm .bool) → Tm .bool
  | [] => .blit conj
  | [x] => x
  | x :: y :: ys => if conj then .band x (buildB conj (y :: ys)) else .bor x (buildB conj (y :: ys))

theorem val_buildB (A : Env) (conj : Bool) : (l : List (Tm .bool)) → val A (buildB conj l) = evalB A conj l
  | [] => by simp [buildB, val, evalB]
  | [x] => by rw [evalB_single]; rfl
  | x :: y :: ys => by
    have ih := val_buildB A conj (y :: ys)
    cases conj <;> simp only [buildB, val, ite_true, ite_false, Bool.false_eq_true] at ih ⊢ <;>
      rw [ih] <;> rfl

/-! ## The canonical form -/

/-- `a == b` with its sides in order. -/
def orderEq (a b : Tm (.bv w)) : Tm .bool :=
  if decide (b.render < a.render) then .cmp .eq b a else .cmp .eq a b

theorem val_orderEq (A : Env) (a b : Tm (.bv w)) : val A (orderEq a b) = (val A a == val A b) := by
  unfold orderEq
  split
  · simp only [val, COp.eval]; exact Bool.beq_comm
  · rfl

def canon : Tm t → Tm t
  | .var i w => .var i w
  | .lit w n => .lit w n
  | .blit b => .blit b
  | .bin op a b =>
    if op.isAC then buildW op (sortT (flatW op (canon a) ++ flatW op (canon b)))
    else .bin op (canon a) (canon b)
  | .not a => .not (canon a)
  | .cast v a => .cast v (canon a)
  | .extract lo len a => .extract lo len (canon a)
  | .cmp op a b =>
    if op = .eq then orderEq (canon a) (canon b)
    else if op = .ule then .bnot (.cmp .ult (canon b) (canon a))
    else .cmp op (canon a) (canon b)
  | .bnot a => .bnot (canon a)
  | .band a b => buildB true (sortT (flatB true (canon a) ++ flatB true (canon b)))
  | .bor a b => buildB false (sortT (flatB false (canon a) ++ flatB false (canon b)))
  | .beq a b => .beq (canon a) (canon b)
  | .ite c a b => .ite (canon c) (canon a) (canon b)
  | .assert c a => .assert (canon c) (canon a)
  | .seq a b => .seq (canon a) (canon b)
  | .letE i a b => .letE i (canon a) (canon b)

theorem val_canon (A : Env) : ∀ {t : Ty} (x : Tm t), val A (canon x) = val A x := by
  intro t x
  induction x generalizing A with
  | var | lit | blit => rfl
  | bin op a b iha ihb =>
    simp only [canon]
    split
    · rename_i h
      rw [val_buildW A op h, evalW_perm A op h (sortT_perm _), evalW_append A op h,
        evalW_flatW A op h, evalW_flatW A op h, iha, ihb]; rfl
    · simp only [val, iha, ihb]
  | not a ih | cast _ a ih | extract _ _ a ih | bnot a ih => simp only [canon, val, ih]
  | cmp op a b iha ihb =>
    simp only [canon]
    split
    · rename_i h; subst h; rw [val_orderEq, iha, ihb]; rfl
    · split
      · rename_i h; subst h
        simp only [val, iha, ihb, COp.eval]
        rw [BitVec.ule_eq_not_ult]
      · simp only [val, iha, ihb]
  | band a b iha ihb =>
    simp only [canon]
    rw [val_buildB, evalB_perm A true (sortT_perm _), evalB_append, evalB_flatB, evalB_flatB,
      iha, ihb]; simp [bop, val]
  | bor a b iha ihb =>
    simp only [canon]
    rw [val_buildB, evalB_perm A false (sortT_perm _), evalB_append, evalB_flatB, evalB_flatB,
      iha, ihb]; simp [bop, val]
  | beq a b iha ihb | seq a b iha ihb => simp only [canon, val, iha, ihb]
  | ite c a b ihc iha ihb => simp only [canon, val, ihc, iha, ihb]
  | assert c a ihc iha => simp only [canon, val, iha]
  | letE i a b iha ihb => simp only [canon, val, iha, ihb]

/-! ## The rule -/

/-- `a == b` (words or Booleans) whose sides cannot trap and have the same canonical form. -/
def checkAC : Tm .bool → Bool
  | .cmp .eq a b => a.total && b.total && decide (canon a = canon b)
  | .beq a b => a.total && b.total && decide (canon a = canon b)
  | _ => false

theorem checkAC_sound (c : Tm .bool) (h : checkAC c = true) : Valid c := by
  intro A
  match c, h with
  | .cmp .eq a b, h =>
    simp only [checkAC, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha, hb⟩, he⟩ := h
    have : val A a = val A b := by rw [← val_canon A a, he, val_canon]
    simp [den, den_total A a ha, den_total A b hb, COp.eval, this]
  | .beq a b, h =>
    simp only [checkAC, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha, hb⟩, he⟩ := h
    have : val A a = val A b := by rw [← val_canon A a, he, val_canon]
    simp [den, den_total A a ha, den_total A b hb, this]

end Clever.Kernel
