import Std.Tactic.BVDecide

/-!
# Clever.Kernel.Term — the kernel's terms and their meaning (SPEC-v3 §9)

The Clever kernel checks laws about machine-word code. Its logic is first-order and its
meaning is a set model, the shape Gate 0 proved consistent (`docs/spec/GATE0.md`, "The model"):
a term denotes a value, a law is valid when its claim denotes `true` for every assignment
of its variables, and every proof rule is proved sound against that meaning
(`Clever/Kernel/BV.lean`, `Clever/Kernel/Kernel.lean`).

Terms are intrinsically typed (`Tm : Ty → Type`): a term of type `.bv w` is a `w`-bit word,
a term of type `.bool` a Boolean. Machine words are primitive values of the model
(`BitVec w`), so the evaluator needs no agreement lemma for them: the definition *is* the
fast representation (GATE0.md "Accelerate": `AVal` decodes to the value it stands for; here
the two coincide).

A term may **trap** (checked arithmetic, `requires`, a failed `!!`). `den` returns `none`
then, exactly as the Lean model's `Except Trap` returns an error and the interpreter stops:
a law holds only when its claim evaluates, without trapping, to `true`. Traps are expressed
by one construct, `assert c a` (trap unless `c`), so every checked operation of Core is an
`assert` around its wrapping form (`Clever/Kernel/FromCore.lean`).

**Sharing** is explicit: `letE i a b` binds variable `i` to the value of `a` in `b`. The binder
is strict, like Clever's `val`. Variables are named, not de Bruijn indices, so binding is an update
of the assignment (`Env.set`) and every rule about variables is a rule about assignments;
capture is never an issue because nothing substitutes under a binder (`Tm.replace`).

Variables are read from an `Assignment` of Lean's `bv_decide` (`var i w` means
`(A.get i).bv.truncate w`, the same reading as `BVExpr.var`), so that a law quantifies over
exactly the assignments the bit-blaster's soundness theorem quantifies over.
-/

namespace Clever.Kernel

open Std.Tactic.BVDecide

/-- Types of kernel terms: Booleans and `w`-bit words. Clever's `U8`..`U128` are
`.bv 8`..`.bv 128`; a Clever `Bool` variable is a 1-bit word compared with 1. -/
inductive Ty where
  | bool
  | bv (w : Nat)
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- The value set of a type. -/
abbrev Ty.den : Ty → Type
  | .bool => Bool
  | .bv w => BitVec w

/-- Word operations. All are total: `udiv`/`urem` by zero follow `BitVec` (`x / 0 = 0`,
`x % 0 = x`); Clever's trapping division is an `assert` around them. Shifts take the amount
as a word of the same width (Core invariant 3) and shift by its value; Clever's checked
shift is an `assert` that the amount is below the width. -/
inductive BOp where
  | and | or | xor | add | sub | mul | udiv | urem | shl | lshr
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- Word comparisons. -/
inductive COp where
  | eq | ult | ule
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- Kernel terms. `ite` and `band`/`bor` are lazy (only the branch taken can trap); every
other construct evaluates all its operands. -/
inductive Tm : Ty → Type where
  | var (i w : Nat) : Tm (.bv w)
  | lit (w : Nat) (n : Nat) : Tm (.bv w)
  | blit (b : Bool) : Tm .bool
  | bin (op : BOp) (a b : Tm (.bv w)) : Tm (.bv w)
  | not (a : Tm (.bv w)) : Tm (.bv w)
  /-- Zero-extend or truncate to `v` bits (`BitVec.setWidth`). -/
  | cast (v : Nat) (a : Tm (.bv w)) : Tm (.bv v)
  /-- Bits `lo .. lo+len-1` (`BitVec.extractLsb'`). -/
  | extract (lo len : Nat) (a : Tm (.bv w)) : Tm (.bv len)
  | cmp (op : COp) (a b : Tm (.bv w)) : Tm .bool
  | bnot (a : Tm .bool) : Tm .bool
  /-- Short-circuit `&&`: `b` is evaluated only when `a` is true. -/
  | band (a b : Tm .bool) : Tm .bool
  /-- Short-circuit `||`: `b` is evaluated only when `a` is false. -/
  | bor (a b : Tm .bool) : Tm .bool
  | beq (a b : Tm .bool) : Tm .bool
  | ite (c : Tm .bool) (a b : Tm t) : Tm t
  /-- Trap unless `c`; otherwise the value of `a`. -/
  | assert (c : Tm .bool) (a : Tm t) : Tm t
  /-- Evaluate `a` (it may trap) and discard it; then `b`. -/
  | seq (a : Tm s) (b : Tm t) : Tm t
  /-- `let x_i = a in b`: evaluate `a` once (a trap of `a` is a trap of the whole term, whether
  or not `b` reads `x_i`), then `b` with variable `i` bound to its value. A Boolean is bound as
  a 1-bit word, as a law's Boolean parameters are. -/
  | letE (i : Nat) (a : Tm (.bv w)) (b : Tm t) : Tm t
  deriving Repr

deriving instance DecidableEq for Tm

/-- The assignments of variables: the ones `bv_decide`'s soundness theorem ranges over. -/
abbrev Env := BVExpr.Assignment

/-- `A` with variable `i` bound to `x`. -/
def Env.set (A : Env) (i : Nat) (x : BitVec w) : Env :=
  .branch i A (.branch (i + 1) (.leaf ⟨x⟩) A)

theorem Env.set_get (A : Env) (i : Nat) (x : BitVec w) (j : Nat) :
    (A.set i x).get j = if j = i then ⟨x⟩ else A.get j := by
  simp only [Env.set, BVExpr.Assignment.get, Lean.RArray.get_eq_getImpl, Lean.RArray.getImpl]
  by_cases h : j = i
  · subst h; simp
  · by_cases h1 : j < i
    · simp [h, h1]
    · have : ¬ j < i + 1 := by omega
      simp [h, h1, this]

def BOp.eval : BOp → BitVec w → BitVec w → BitVec w
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .udiv, a, b => a / b
  | .urem, a, b => a % b
  | .shl, a, b => a <<< b
  | .lshr, a, b => a >>> b

/-- A shared definition can evaluate a shift even on a path where the source
traps first. Avoid constructing a huge Nat before truncation in the evaluator. -/
private def BOp.evalBounded (op : BOp) (x y : BitVec w) : BitVec w :=
  match op with
  | .shl => if w ≤ y.toNat then 0#w else x <<< y
  | _ => op.eval x y

@[csimp] theorem BOp.eval_eq_evalBounded : @BOp.eval = @BOp.evalBounded := by
  funext w op x y
  cases op <;> try rfl
  simp only [BOp.eval, BOp.evalBounded, BitVec.shiftLeft_eq']
  split
  · exact BitVec.shiftLeft_eq_zero (by assumption)
  · rfl

def COp.eval : COp → BitVec w → BitVec w → Bool
  | .eq, a, b => a == b
  | .ult, a, b => a.ult b
  | .ule, a, b => a.ule b

/-- The meaning of a term: its value, or `none` when it traps. This is the semantics laws
are stated in. -/
def den (A : Env) : Tm t → Option t.den
  | .var i w => some ((A.get i).bv.truncate w)
  | .lit w n => some (BitVec.ofNat w n)
  | .blit b => some b
  | .bin op a b => do let x ← den A a; let y ← den A b; pure (op.eval x y)
  | .not a => do let x ← den A a; pure (~~~x)
  | .cast v a => do let x ← den A a; pure (x.setWidth v)
  | .extract lo len a => do let x ← den A a; pure (x.extractLsb' lo len)
  | .cmp op a b => do let x ← den A a; let y ← den A b; pure (op.eval x y)
  | .bnot a => do let x ← den A a; pure (!x)
  | .band a b => do let x ← den A a; if x then den A b else pure false
  | .bor a b => do let x ← den A a; if x then pure true else den A b
  | .beq a b => do let x ← den A a; let y ← den A b; pure (x == y)
  | .ite c a b => do let x ← den A c; if x then den A a else den A b
  | .assert c a => do let x ← den A c; if x then den A a else none
  | .seq a b => do let _ ← den A a; den A b
  | .letE i a b => do let x ← den A a; den (A.set i x) b

/-! ## The two halves of `den`: the value ignoring traps, and whether it traps -/

/-- The value a term has when it does not trap (total; a trap is ignored). -/
def val (A : Env) : Tm t → t.den
  | .var i w => (A.get i).bv.truncate w
  | .lit w n => BitVec.ofNat w n
  | .blit b => b
  | .bin op a b => op.eval (val A a) (val A b)
  | .not a => ~~~(val A a)
  | .cast v a => (val A a).setWidth v
  | .extract lo len a => (val A a).extractLsb' lo len
  | .cmp op a b => op.eval (val A a) (val A b)
  | .bnot a => !(val A a)
  | .band a b => val A a && val A b
  | .bor a b => val A a || val A b
  | .beq a b => val A a == val A b
  | .ite c a b => if val A c then val A a else val A b
  | .assert _ a => val A a
  | .seq _ b => val A b
  | .letE i a b => val (A.set i (val A a)) b

/-- Whether evaluation succeeds (does not trap). -/
def ok (A : Env) : Tm t → Bool
  | .var .. | .lit .. | .blit _ => true
  | .bin _ a b => ok A a && ok A b
  | .not a => ok A a
  | .cast _ a => ok A a
  | .extract _ _ a => ok A a
  | .cmp _ a b => ok A a && ok A b
  | .bnot a => ok A a
  | .band a b => ok A a && (!val A a || ok A b)
  | .bor a b => ok A a && (val A a || ok A b)
  | .beq a b => ok A a && ok A b
  | .ite c a b => ok A c && (if val A c then ok A a else ok A b)
  | .assert c a => ok A c && val A c && ok A a
  | .seq a b => ok A a && ok A b
  | .letE i a b => ok A a && ok (A.set i (val A a)) b

/-- Split every `if`, then close by simp. -/
macro "bool_cases" : tactic =>
  `(tactic| (repeat' split) <;> simp_all)

theorem den_eq (A : Env) (t : Tm ty) :
    den A t = if ok A t then some (val A t) else none := by
  induction t generalizing A with
  | var => rfl
  | lit => rfl
  | blit => rfl
  | bin op a b iha ihb => simp only [den, ok, val, iha, ihb]; bool_cases
  | not a ih => simp only [den, ok, val, ih]; bool_cases
  | cast v a ih => simp only [den, ok, val, ih]; bool_cases
  | extract lo len a ih => simp only [den, ok, val, ih]; bool_cases
  | cmp op a b iha ihb => simp only [den, ok, val, iha, ihb]; bool_cases
  | bnot a ih => simp only [den, ok, val, ih]; bool_cases
  | band a b iha ihb =>
    simp only [den, ok, val, iha, ihb]; rcases Bool.eq_false_or_eq_true (val A a) with hv | hv <;> simp only [hv] <;> bool_cases
  | bor a b iha ihb =>
    simp only [den, ok, val, iha, ihb]; rcases Bool.eq_false_or_eq_true (val A a) with hv | hv <;> simp only [hv] <;> bool_cases
  | beq a b iha ihb => simp only [den, ok, val, iha, ihb]; bool_cases
  | ite c a b ihc iha ihb =>
    simp only [den, ok, val, ihc, iha, ihb]; rcases Bool.eq_false_or_eq_true (val A c) with hv | hv <;> simp only [hv] <;> bool_cases
  | assert c a ihc iha =>
    simp only [den, ok, val, ihc, iha]; rcases Bool.eq_false_or_eq_true (val A c) with hv | hv <;> simp only [hv] <;> bool_cases
  | seq a b iha ihb => simp only [den, ok, val, iha, ihb]; bool_cases
  | letE i a b iha ihb =>
    simp only [den, ok, val, iha]
    by_cases h : ok A a = true <;> simp [h, ihb]

/-- A law: a Boolean claim over variables `0 .. n-1` (their widths are the widths at which
the claim reads them). It is **valid** when the claim evaluates to `true`, without trapping,
under every assignment. -/
def Valid (claim : Tm .bool) : Prop := ∀ A : Env, den A claim = some true

theorem valid_iff (claim : Tm .bool) : Valid claim ↔ ∀ A, ok A claim && val A claim = true := by
  unfold Valid
  constructor
  · intro h A
    have := h A
    rw [den_eq] at this
    cases hk : ok A claim <;> simp_all
  · intro h A
    have := h A
    rw [den_eq]
    cases hk : ok A claim <;> simp_all

/-! ## Printing (for reports and for syntactic comparison) -/

def BOp.sym : BOp → String
  | .and => "&" | .or => "|" | .xor => "^" | .add => "+%" | .sub => "-%" | .mul => "*%"
  | .udiv => "/" | .urem => "%" | .shl => "<<" | .lshr => ">>"

def COp.sym : COp → String
  | .eq => "==" | .ult => "<" | .ule => "<="

/-- A fully parenthesized rendering; two terms with the same rendering are the same term. -/
def Tm.render : Tm t → String
  | .var i w => s!"x{i}:{w}"
  | .lit w n => s!"{n}:{w}"
  | .blit b => toString b
  | .bin op a b => s!"({a.render} {op.sym} {b.render})"
  | .not a => s!"~{a.render}"
  | .cast v a => s!"cast{v}({a.render})"
  | .extract lo len a => s!"bits[{lo},{len}]({a.render})"
  | .cmp op a b => s!"({a.render} {op.sym} {b.render})"
  | .bnot a => s!"!{a.render}"
  | .band a b => s!"({a.render} && {b.render})"
  | .bor a b => s!"({a.render} || {b.render})"
  | .beq a b => s!"({a.render} == {b.render})"
  | .ite c a b => s!"(if {c.render} then {a.render} else {b.render})"
  | .assert c a => s!"assert({c.render}, {a.render})"
  | .seq a b => s!"seq({a.render}, {b.render})"
  | .letE (w := w) i a b => s!"(let x{i}:{w} = {a.render}; {b.render})"

/-- Number of nodes (a term is a tree: a subterm counts once per occurrence, one bound by
`letE` once). -/
def Tm.size : Tm t → Nat
  | .var .. | .lit .. | .blit _ => 1
  | .bin _ a b | .cmp _ a b | .band a b | .bor a b | .beq a b | .seq a b => a.size + b.size + 1
  | .not a | .cast _ a | .extract _ _ a | .bnot a => a.size + 1
  | .ite c a b => c.size + a.size + b.size + 1
  | .assert c a => c.size + a.size + 1
  | .letE _ a b => a.size + b.size + 1

end Clever.Kernel
