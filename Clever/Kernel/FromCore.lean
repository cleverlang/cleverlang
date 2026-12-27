import Clever.Core.Core
import Clever.Kernel.Term
import Clever.Kernel.Rules
import Clever.Kernel.CoreSem

/-!
# Clever.Kernel.FromCore — elaborated Core to kernel terms (SPEC-v3 §9.2, §9.6)

`fromCore` gives the kernel the code that ships: the claim of a `law` is translated from the
elaborated Core of the program (`Driver.frontend`), calls are unfolded into the bodies of the
functions they call, and every trap of Core becomes an `assert` (`Term.lean`).

This translation is **trusted and tested**, not proven (§9.6): a wrong translation would
prove a law about different code. `clever kernel eval` evaluates a translated function with
`den` and `tests/kernel/run.sh` compares it with the interpreter (`clever run`) on every
function of `lib/` and `examples/` that the fragment covers.

## The fragment

Scalars only: `Bool` and `U8`..`U128` (signed types are not translated yet). Expressions:
literals, constants, variables, every unsigned and Boolean operator of Core with its trap
(checked `+ - *`, `/ %` by zero, shifts by at least the width), casts (`toUN`, `truncUN`,
`checkedUN`, `Bool.toUN`), `mulHi`, `mulWide`, `rotl`, `rotr`, `clz`, `ctz`, `if`, blocks, calls of
non-recursive functions with by-value scalar parameters (their `requires` clauses trap as at
run time). Statements: `val`/`var`, assignment to a local, expression statements, `for` over
literal bounds (unrolled, at most `maxUnroll` iterations), and `return` as the last
statement of a function body. Everything else (arrays, records, slices, enums, heap values,
`while`, early `return`, recursion, externs, `suspend` functions) is refused with
`not in the kernel fragment: <construct>`.

## How effects are kept

Local values are substituted, or named when that makes the term too large (*Sharing* below). An expression that may trap and whose value is discarded or
bound (a `val` initializer, an expression statement, a call argument) is also recorded as an
**effect**, and the result is `seq e₁ (seq e₂ … value)`, so a trap that the value does not
mention still makes the term trap. A branch's effects are guarded by the branch's condition.
-/

namespace Clever.Kernel.FromCore

open Clever.Core

/-- A kernel term of some type. -/
abbrev KT := Σ t : Ty, Tm t

/-- Limits: how deep calls are unfolded and how many iterations a loop may unroll. -/
def maxDepth : Nat := 64
def maxUnroll : Nat := 64

/-- A named value: variable `i` stands for `rhs`, a term that cannot trap (`Tm.letE`). -/
structure Def where
  i : Nat
  {w : Nat}
  rhs : Tm (.bv w)

/-- The values named so far, newest first, and the next free variable. -/
structure Defs where
  next : Nat
  list : List Def := []

structure St where
  /-- Current values of the locals in scope. -/
  env : List (String × KT) := []
  /-- Effects recorded so far, oldest first. -/
  eff : Array KT := #[]
  /-- `none`: locals are substituted. `some`: every value that is not atomic is named. -/
  defs : Option Defs := none

abbrev M := StateT St (Except String)

def refuse {α} (what : String) : M α := throw s!"not in the kernel fragment: {what}"

def tyOf : Core.Ty → M (Option Kernel.Ty)
  | .bool => pure (some .bool)
  | .uint w => pure (some (.bv w.bits))
  | .unit => pure none
  | .sint _ => refuse "signed integers"
  | t => refuse s!"values of type {repr t}"

def asBV (w : Nat) (k : KT) : M (Tm (.bv w)) :=
  if h : k.1 = .bv w then pure (h ▸ k.2) else throw s!"kernel translation: expected a {w}-bit word"

def asBool (k : KT) : M (Tm .bool) :=
  if h : k.1 = .bool then pure (h ▸ k.2) else throw "kernel translation: expected a Bool"

def widthOf (k : KT) : M Nat :=
  match k.1 with
  | .bv w => pure w
  | .bool => throw "kernel translation: expected a word"

/-- `seq e₁ (seq e₂ … t)`. -/
def seqs (effs : List KT) (t : Tm ty) : Tm ty :=
  effs.foldr (fun e acc => .seq e.2 acc) t

/-- The effects as one Boolean term (true when none traps). -/
def effTerm (effs : Array KT) : Tm .bool := seqs effs.toList (.blit true)

def pushEff (k : KT) : M Unit := modify fun s => { s with eff := s.eff.push k }

/-- Does the term contain a trap site? Pure terms need not be recorded as effects. -/
def _root_.Clever.Kernel.Tm.mayTrap : Tm t → Bool
  | .var .. | .lit .. | .blit _ => false
  | .bin _ a b | .cmp _ a b | .band a b | .bor a b | .beq a b | .seq a b => a.mayTrap || b.mayTrap
  | .not a | .cast _ a | .extract _ _ a | .bnot a => a.mayTrap
  | .ite c a b => c.mayTrap || a.mayTrap || b.mayTrap
  | .assert .. => true
  | .letE _ a b => a.mayTrap || b.mayTrap

/-- The size of a term, counting at most `budget + 1` nodes (terms are trees that share
subterms in memory, so an unbounded count can take exponential time). -/
def _root_.Clever.Kernel.Tm.sizeUpTo (budget : Nat) : Tm t → Nat
  | .var .. | .lit .. | .blit _ => 1
  | .bin _ a b | .cmp _ a b | .band a b | .bor a b | .beq a b | .seq a b | .letE _ a b =>
    let x := a.sizeUpTo budget
    if x > budget then x else x + b.sizeUpTo (budget - x) + 1
  | .not a | .cast _ a | .extract _ _ a | .bnot a => a.sizeUpTo budget + 1
  | .ite c a b =>
    let x := c.sizeUpTo budget
    if x > budget then x else
    let y := a.sizeUpTo (budget - x)
    if x + y > budget then x + y else x + y + b.sizeUpTo (budget - x - y) + 1
  | .assert c a =>
    let x := c.sizeUpTo budget
    if x > budget then x else x + a.sizeUpTo (budget - x) + 1

/-- Terms larger than this are refused (the bit-blaster would not finish either). -/
def maxSize : Nat := 100000

def tooLarge : String := s!"a term of more than {maxSize} nodes"

def checkSize (k : KT) : M Unit :=
  if k.2.sizeUpTo maxSize > maxSize then refuse tooLarge else pure ()

def record (k : KT) : M Unit := do
  checkSize k
  if k.2.mayTrap then pushEff k else pure ()

/-- The value of a term with its traps removed (a term that never traps). -/
def strip : Tm t → Tm t
  | .var i w => .var i w
  | .lit w n => .lit w n
  | .blit b => .blit b
  | .bin op a b => .bin op (strip a) (strip b)
  | .not a => .not (strip a)
  | .cast v a => .cast v (strip a)
  | .extract lo len a => .extract lo len (strip a)
  | .cmp op a b => .cmp op (strip a) (strip b)
  | .bnot a => .bnot (strip a)
  | .band a b => .band (strip a) (strip b)
  | .bor a b => .bor (strip a) (strip b)
  | .beq a b => .beq (strip a) (strip b)
  | .ite c a b => .ite (strip c) (strip a) (strip b)
  | .assert _ a => strip a
  | .seq _ b => strip b
  | .letE i a b => .letE i (strip a) (strip b)

/-! ## Sharing

A local that is used twice is substituted twice, so a chain `val s1 = f(s0); val s2 = f(s1); ..`
whose `f` reads its argument `k` times has `k ^ n` nodes. When the plain translation passes
`maxSize`, the program is translated again with **sharing** (`St.defs`): the value of every
expression that is not atomic gets a variable of its own (`shareK`), so each use costs one node
and the term is linear in the code it unfolds.

A named value is kept without its traps (`strip`; they are effects, like those of any bound
value), so the names need no guard and all of them go around the whole claim, one `Tm.letE`
each (`bindDefs`), after `wellScoped` has checked that each is fresh and reads only earlier ones.

The plain form is preferred because the rules that compare terms (`rw`, a law used as a lemma)
and the arithmetic rules see through it, and because the certificates in proof manifests are for it.
-/

/-- The variable `i` as a value of a type: a word, or for a `Bool` a 1-bit word `== 1`. -/
def paramTerm (i : Nat) : Kernel.Ty → KT
  | .bv w => ⟨.bv w, .var i w⟩
  | .bool => ⟨.bool, .cmp .eq (.var i 1) (.lit 1 1)⟩

/-- A variable or a constant: naming it would save nothing. -/
def _root_.Clever.Kernel.Tm.atomic : Tm t → Bool
  | .var .. | .lit .. | .blit _ | .cmp .eq (.var ..) (.lit ..) => true
  | _ => false

/-- With sharing, a variable that stands for the value of `k` (its traps are left out). -/
def nameValue (k : KT) : M KT := fun s =>
  match s with
  | ⟨_, _, none⟩ => .ok (k, s)
  | ⟨env, eff, some ⟨i, ds⟩⟩ =>
    if k.2.atomic then .ok (k, ⟨env, eff, some ⟨i, ds⟩⟩)
    else if i > maxSize then refuse tooLarge ⟨env, eff, some ⟨i, ds⟩⟩
    else match k with
      | ⟨.bv w, t⟩ => .ok (paramTerm i (.bv w), ⟨env, eff, some ⟨i + 1, ⟨i, strip t⟩ :: ds⟩⟩)
      | ⟨.bool, t⟩ =>
        .ok (paramTerm i .bool, ⟨env, eff, some ⟨i + 1, ⟨i, .ite (strip t) (.lit 1 1) (.lit 1 0)⟩ :: ds⟩⟩)

/-- With sharing: `k`'s trap is an effect, and its value gets a name. Without: `k`. -/
def shareK (k : KT) : M KT := do
  if ← (fun s => .ok (s.defs.isSome, s) : M Bool) then
    record k
    nameValue k
  else pure k

/-- Name the value of a term that cannot trap. -/
def shareTotal (k : KT) : M KT := if k.2.mayTrap then pure k else nameValue k

/-- The named values are fresh (`base ≤ i`, increasing), cannot trap and read only what is named
before them. The translation makes no others; checking it here spares proving that. -/
def wellScoped (base : Nat) : Nat → List Def → Bool
  | _, [] => true
  | n, d :: ds => decide (d.i < n) && decide (base ≤ d.i) && d.rhs.total &&
      decide (d.rhs.varBound ≤ d.i) && wellScoped base d.i ds

/-- `let x_i = rhs in ..` for every named value, around `t`. -/
def bindDefs (ds : List Def) (t : Tm ty) : Tm ty :=
  ds.foldl (fun t d => .letE d.i d.rhs t) t

/-- The finished term, `base` variables being the parameters. -/
def finish (base : Nat) (t : Tm ty) : M (Tm ty) := do
  let s ← get
  match s.defs with
  | none => checkSize ⟨ty, t⟩; pure t
  | some d =>
    if !wellScoped base d.next d.list then throw "kernel translation: a named value is out of scope"
    let t := bindDefs d.list t
    checkSize ⟨ty, t⟩
    pure t

/-- The state a translation starts in. -/
def init (share : Bool) (base : Nat) : St := { defs := if share then some { next := base } else none }

/-- The plain translation, or the one with sharing when that is too large. -/
def orShared {α} (f : Bool → Except String α) : Except String α :=
  match f false with
  | .ok a => .ok a
  | .error m => if m = s!"not in the kernel fragment: {tooLarge}" then f true else .error m

def mkIte (c : Tm .bool) (a b : KT) : M KT := do
  if h : a.1 = b.1 then
    let b2 := h ▸ b.2
    if a.2.sizeUpTo 2000 ≤ 2000 && b2.sizeUpTo 2000 ≤ 2000 && decide (a.2 = b2) then
      return a
    return ⟨a.1, .ite c a.2 (h ▸ b.2)⟩
  else throw "kernel translation: branches of different types"

def lit (w n : Nat) : KT := ⟨.bv w, .lit w n⟩

/-- The program, for constants and callees. -/
structure Ctx where
  prog : Program
  depth : Nat := 0

def constValue (v : Value) : M KT :=
  match v with
  | .bool b => pure ⟨.bool, .blit b⟩
  | .uint w n => pure (lit w.bits n)
  | _ => refuse "constants that are not scalars"

def binop (op : BinOp) (a b : KT) : M KT := do
  match a.1 with
  | .bool =>
    let x ← asBool a; let y ← asBool b
    match op with
    | .and => pure ⟨.bool, .band x y⟩
    | .or => pure ⟨.bool, .bor x y⟩
    | .eq => pure ⟨.bool, .beq x y⟩
    | .ne => pure ⟨.bool, .bnot (.beq x y)⟩
    -- non-short-circuit Boolean `&`, `|`, `^`: both operands are evaluated
    | .band => pure ⟨.bool, .seq y (.band x y)⟩
    | .bor => pure ⟨.bool, .seq y (.bor x y)⟩
    | .bxor => pure ⟨.bool, .bnot (.beq x y)⟩
    | _ => refuse s!"Boolean operator {op.toString}"
  | .bv w =>
    let x ← asBV w a; let y ← asBV w b
    let bv (t : Tm (.bv w)) : M KT := pure ⟨.bv w, t⟩
    let bool (t : Tm .bool) : M KT := pure ⟨.bool, t⟩
    let wide (t : Tm (.bv w)) : Tm (.bv (2 * w)) := .cast (2 * w) t
    match op with
    | .addChecked => let s := Tm.bin .add x y; bv (.assert (.bnot (.cmp .ult s x)) s)
    | .subChecked => bv (.assert (.bnot (.cmp .ult x y)) (.bin .sub x y))
    | .mulChecked =>
      let hi : Tm (.bv w) := .extract w w (.bin .mul (wide x) (wide y))
      bv (.assert (.cmp .eq hi (.lit w 0)) (.bin .mul x y))
    | .addWrap => bv (.bin .add x y)
    | .subWrap => bv (.bin .sub x y)
    | .mulWrap => bv (.bin .mul x y)
    | .udivChecked => bv (.assert (.bnot (.cmp .eq y (.lit w 0))) (.bin .udiv x y))
    | .uremChecked => bv (.assert (.bnot (.cmp .eq y (.lit w 0))) (.bin .urem x y))
    | .udivNZ => bv (.bin .udiv x y)
    | .uremNZ => bv (.bin .urem x y)
    | .band => bv (.bin .and x y)
    | .bor => bv (.bin .or x y)
    | .bxor => bv (.bin .xor x y)
    | .shlChecked => bv (.assert (.cmp .ult y (.lit w w)) (.bin .shl x y))
    | .lshrChecked => bv (.assert (.cmp .ult y (.lit w w)) (.bin .lshr x y))
    | .shlInRange => bv (.bin .shl x y)
    | .lshrInRange => bv (.bin .lshr x y)
    | .eq => bool (.cmp .eq x y)
    | .ne => bool (.bnot (.cmp .eq x y))
    | .ult => bool (.cmp .ult x y)
    | .ule => bool (.cmp .ule x y)
    | .ugt => bool (.cmp .ult y x)
    | .uge => bool (.cmp .ule y x)
    | _ => refuse s!"operator {op.toString} on words"

/-- Rotation by `k mod w`: `(x >> m) | (x << (w - m))`, `m = k % w` (a shift by `w` is 0). -/
def rot (left : Bool) (x k : Tm (.bv w)) : Tm (.bv w) :=
  let m := Tm.bin .urem k (.lit w w)
  let r := Tm.bin .sub (.lit w w) m
  if left then .bin .or (.bin .shl x m) (.bin .lshr x r)
  else .bin .or (.bin .lshr x m) (.bin .shl x r)

/-- The first `i` of `is` whose bit `pos i` of `x` is set, or `w` when there is none: `clz`
with `pos i = w - 1 - i`, `ctz` with `pos i = i`. -/
def firstBit (pos : Nat → Nat) (x : Tm (.bv w)) (is : List Nat) : Tm (.bv w) :=
  is.foldr (fun i rest => .ite (.cmp .eq (.extract (pos i) 1 x) (.lit 1 1)) (.lit w i) rest) (.lit w w)

/-- The value of local `n`. -/
def lookupVar (n : String) : M KT := do
  match (← get).env.lookup n with
  | some v => pure v
  | none => throw s!"kernel translation: unbound variable {n}"

def bindVar (n : String) (v : KT) : M Unit := do
  checkSize v
  modify fun s => { s with env := (n, v) :: s.env.filter (·.1 != n) }

/-- Leaving a scope: the locals of `saved` take their values in `env`; the others go out of
scope. -/
def restore (saved env : List (String × KT)) : List (String × KT) :=
  saved.map fun (n, v0) => (n, (env.lookup n).getD v0)

/-- Joining two branches under condition `c`: each local of `saved` takes the value it has in
the branch taken. -/
def mergeEnv (c : Tm .bool) (ea eb : List (String × KT)) :
    List (String × KT) → M (List (String × KT))
  | [] => pure []
  | (n, v0) :: rest => do
    let m ← mkIte c ((ea.lookup n).getD v0) ((eb.lookup n).getD v0)
    let m ← shareTotal m
    let r ← mergeEnv c ea eb rest
    pure ((n, m) :: r)

/-- The bounds of a `for` when both are literals. -/
def litBounds? : Expr → Expr → Option (Nat × Nat)
  | .lit _ a, .lit _ b => some (a, b)
  | _, _ => none

/-- The translation is a structural recursion on a budget that bounds its nesting depth (not
its work); no program of the corpus comes near it. -/
def fuel : Nat := 100000

def tooDeep {α} : M α := throw "kernel translation: nested too deeply"

mutual

/-- Translate an expression, its value named when sharing; `none` for a `Unit` value. -/
def expr : Nat → Ctx → Expr → M (Option KT)
  | 0, _, _ => tooDeep
  | n + 1, cx, e => do
    match ← exprC n cx e with
    | some k => some <$> shareK k
    | none => pure none

/-- The translation of an expression, by its form. -/
def exprC : Nat → Ctx → Expr → M (Option KT)
  | 0, _, _ => tooDeep
  | n + 1, cx, e => do
  match e with
  | .lit t k =>
    match ← tyOf t with
    | some (.bv w) => pure (some (lit w k))
    | _ => refuse "literal"
  | .boolLit _ b => pure (some ⟨.bool, .blit b⟩)
  | .unit _ => pure none
  | .var _ x mode =>
    if mode == .refMut then refuse "`&mut` parameters"
    some <$> lookupVar x
  | .const _ x =>
    match cx.prog.findConst? x with
    | some c => some <$> constValue c.value
    | none => throw s!"kernel translation: unknown constant {x}"
  | .unary _ op a =>
    let some v ← expr n cx a | refuse "unit operand"
    match op, v.1 with
    | .bnot, .bv w => pure (some ⟨.bv w, .not (← asBV w v)⟩)
    | .not, .bool => pure (some ⟨.bool, .bnot (← asBool v)⟩)
    | _, _ => refuse "unary operator"
  | .binary _ _ op l r =>
    let some a ← expr n cx l | refuse "unit operand"
    -- `&&` / `||` evaluate the right operand only when the left one does not decide: its
    -- effects are guarded, and the locals it assigns take their new values only then
    if op == .and || op == .or then
      let x ← asBool a
      let saved ← get
      set { saved with eff := #[] }
      let some b ← expr n cx r | refuse "unit operand"
      let y ← asBool b
      let sr ← get
      let env ← if op == .and then mergeEnv x sr.env saved.env saved.env
        else mergeEnv x saved.env sr.env saved.env
      modify fun s => { s with env, eff := saved.eff }
      let y := seqs sr.eff.toList y
      return some ⟨.bool, if op == .and then .band x y else .bor x y⟩
    let some b ← expr n cx r | refuse "unit operand"
    some <$> binop op a b
  | .cast t k a =>
    let some v ← expr n cx a | refuse "unit operand"
    let some (.bv tw) ← tyOf t | refuse "cast to a non-word type"
    match k, v.1 with
    | .boolToUInt, .bool =>
      pure (some ⟨.bv tw, .ite (← asBool v) (.lit tw 1) (.lit tw 0)⟩)
    | .zext, .bv fw | .trunc, .bv fw => pure (some ⟨.bv tw, .cast tw (← asBV fw v)⟩)
    | .checked, .bv fw =>
      let x ← asBV fw v
      if a.ty.isSInt then refuse "signed casts"
      if tw < fw then
        pure (some ⟨.bv tw, .assert (.cmp .ule x (.lit fw (2 ^ tw - 1))) (.cast tw x)⟩)
      else pure (some ⟨.bv tw, .cast tw x⟩)
    | _, _ => refuse "this cast"
  | .intrinsic t op args =>
    let vs ← exprs n cx args
    let some (.bv tw) ← tyOf t | refuse "intrinsic result"
    match op, vs with
    | .mulHi, [some a, some b] =>
      let x ← asBV tw a; let y ← asBV tw b
      pure (some ⟨.bv tw, .extract tw tw (.bin .mul (.cast (2 * tw) x) (.cast (2 * tw) y))⟩)
    | .mulWide, [some a, some b] =>
      let w ← widthOf a
      let x ← asBV w a; let y ← asBV w b
      pure (some ⟨.bv tw, .bin .mul (.cast tw x) (.cast tw y)⟩)
    | .rotl, [some a, some b] => pure (some ⟨.bv tw, rot true (← asBV tw a) (← asBV tw b)⟩)
    | .rotr, [some a, some b] => pure (some ⟨.bv tw, rot false (← asBV tw a) (← asBV tw b)⟩)
    | _, _ => refuse s!"intrinsic {op.name}"
  | .prim t (.scalar op) [a] =>
    let some v ← expr n cx a | refuse "unit operand"
    let some (.bv tw) ← tyOf t | refuse "primitive result"
    let x ← asBV tw v
    match op with
    | .clz _ => pure (some ⟨.bv tw, firstBit (fun i => tw - 1 - i) x (List.range tw)⟩)
    | .ctz _ => pure (some ⟨.bv tw, firstBit id x (List.range tw)⟩)
    | _ => refuse s!"primitive {op.name}"
  | .call _ _ callee args => call n cx callee args
  | .ite _ c a b =>
    let some cv ← expr n cx c | refuse "unit condition"
    let ct ← asBool cv
    -- the condition is evaluated before either branch: its trap is an effect even when the
    -- branches agree and the `if` is merged away (`mkIte`)
    record cv
    let saved ← get
    set { saved with eff := #[] }
    let va ← expr n cx a
    let sa ← get
    modify fun s => { s with env := saved.env, eff := #[] }
    let vb ← expr n cx b
    let sb ← get
    -- merge: the outer locals take the value of the branch taken
    let env ← mergeEnv ct sa.env sb.env saved.env
    let effs := if sa.eff.isEmpty && sb.eff.isEmpty then saved.eff
      else saved.eff.push ⟨.bool, .ite ct (effTerm sa.eff) (effTerm sb.eff)⟩
    modify fun s => { s with env, eff := effs }
    match va, vb with
    | some x, some y => some <$> mkIte ct x y
    | none, none => pure none
    | _, _ => throw "kernel translation: branches of different types"
  | .block _ ss result =>
    let saved := (← get).env
    stmts n cx ss
    let v ← expr n cx result
    -- locals of the block go out of scope; outer locals keep their new values
    modify fun s => { s with env := restore saved s.env }
    pure v
  | .unreachable t =>
    let ty? ← tyOf t
    pushEff ⟨.bool, .assert (.blit false) (.blit true)⟩
    match ty? with
    | some (.bv w) => pure (some ⟨.bv w, .assert (.blit false) (.lit w 0)⟩)
    | some .bool => pure (some ⟨.bool, .assert (.blit false) (.blit false)⟩)
    | none => pure none
  | _ => refuse "this expression (arrays, records, tuples, slices, enums, heap values and Vec operations are not translated; a law over them is tested by `clever test`, not proven)"

/-- The operands of an intrinsic, left to right. -/
def exprs : Nat → Ctx → List Expr → M (List (Option KT))
  | 0, _, _ => tooDeep
  | _ + 1, _, [] => pure []
  | n + 1, cx, e :: es => do
    let v ← expr n cx e
    let vs ← exprs n cx es
    pure (v :: vs)

/-- The arguments of a call of `callee`, left to right; each trap is an effect. -/
def argVals : Nat → Ctx → String → List CallArg → M (List KT)
  | 0, _, _, _ => tooDeep
  | _ + 1, _, _, [] => pure []
  | n + 1, cx, callee, a :: as => do
    let v ← argVal n cx callee a
    let vs ← argVals n cx callee as
    pure (v :: vs)

/-- One argument: by value (its trap is an effect), or a shared borrow of a scalar local or
constant, which is its value (it cannot change during the call). -/
def argVal : Nat → Ctx → String → CallArg → M KT
  | 0, _, _, _ => tooDeep
  | n + 1, cx, callee, a =>
    match a with
    | .val e | .refTemp e => do
      let some v ← expr n cx e | refuse "unit argument"
      record v
      pure v
    | .ref (.var ty x mode) => do
      if mode == .refMut then refuse s!"`&mut` arguments (call of {callee})"
      let _ ← tyOf ty
      lookupVar x
    | .ref (.const ty x) => do
      let _ ← tyOf ty
      match cx.prog.findConst? x with
      | some c => constValue c.value
      | none => throw s!"kernel translation: unknown constant {x}"
    | _ => refuse s!"borrowed arguments other than scalars (call of {callee})"

/-- Unfold a call: arguments are evaluated in order (their traps are effects), then the
callee's `requires` (each traps when false), then its body. -/
def call : Nat → Ctx → String → List CallArg → M (Option KT)
  | 0, _, _, _ => tooDeep
  | n + 1, cx, callee, args => do
  let some f := cx.prog.findFunc? callee | throw s!"kernel translation: unknown function {callee}"
  if cx.depth ≥ maxDepth then refuse "calls nested deeper than 64"
  if !f.recGroup.isEmpty then refuse s!"recursive function {callee}"
  if f.isExtern then refuse s!"extern function {callee}"
  -- the program fragment (SPEC-v3 §4.2, §10.5): the Lean model leaves it out as well
  if f.isSuspend then refuse s!"suspend function {callee}"
  if f.hw.isSome && f.body.isNone then refuse s!"hardware intrinsic {callee}"
  let some body := f.body | refuse s!"function {callee} without a body"
  let vals ← argVals n cx callee args
  if f.params.any (·.mode == .refMut) then refuse s!"`&mut` parameters ({callee})"
  let outer ← get
  modify fun s => { s with env := f.params.zip vals |>.map (fun (p, v) => (p.name, v)), eff := #[] }
  let cx' : Ctx := { cx with depth := cx.depth + 1 }
  reqs n cx' f.requires
  let v ← fnBody n cx' body
  modify fun s => { s with env := outer.env, eff := outer.eff ++ s.eff }
  pure v

/-- The `requires` clauses of a callee, in order: each traps when false. -/
def reqs : Nat → Ctx → List Requires → M Unit
  | 0, _, _ => tooDeep
  | _ + 1, _, [] => pure ()
  | n + 1, cx, r :: rs => do
    let some c ← expr n cx r.clause | refuse "unit requires"
    pushEff ⟨.bool, .assert (← asBool c) (.blit true)⟩
    reqs n cx rs

/-- A function body: a `return` is accepted only as its last statement. -/
def fnBody : Nat → Ctx → Expr → M (Option KT)
  | 0, _, _ => tooDeep
  | n + 1, cx, body =>
  match body with
  | .block _ ss result =>
    match CoreSem.lastRet? ss with
    | some v => do
      stmts n cx ss.dropLast
      expr n cx v
    | none => do
      stmts n cx ss
      expr n cx result
  | e => expr n cx e

/-- Statements, in order. -/
def stmts : Nat → Ctx → List Stmt → M Unit
  | 0, _, _ => tooDeep
  | _ + 1, _, [] => pure ()
  | n + 1, cx, s :: ss => do
    stmt n cx s
    stmts n cx ss

def stmt : Nat → Ctx → Stmt → M Unit
  | 0, _, _ => tooDeep
  | n + 1, cx, s => do
  match s with
  | .let _ x _ _ init =>
    let some v ← expr n cx init | bindVar x ⟨.bool, .blit true⟩
    record v
    bindVar x v
  | .assign _ (.var _ x _) value =>
    let some v ← expr n cx value | refuse "unit assignment"
    record v
    bindVar x v
  | .assign .. => refuse "assignment to an element or a field"
  | .expr _ e =>
    if let some v ← expr n cx e then record v
  | .forRange _ x w lo hi body =>
    let some (a, b) := litBounds? lo hi | refuse "`for` with bounds that are not literals"
    if b > a + maxUnroll then refuse s!"`for` with more than {maxUnroll} iterations"
    let saved := (← get).env
    unroll n cx x w body (List.range' a (b - a))
    modify fun st => { st with env := restore saved st.env }
  | .ret .. => refuse "`return` before the end of a function"
  | .while .. => refuse "`while`"
  | .brk .. => refuse "`break`"
  | _ => refuse "this statement"

/-- A `for` over literal bounds, unrolled: the body once per value of the loop variable. -/
def unroll : Nat → Ctx → String → Width → List Stmt → List Nat → M Unit
  | 0, _, _, _, _, _ => tooDeep
  | _ + 1, _, _, _, _, [] => pure ()
  | n + 1, cx, x, w, body, k :: ks => do
    bindVar x (lit w.bits k)
    stmts n cx body
    unroll n cx x w body ks

end

/-- A translated law: its parameters (name, kernel type) and its claim. Parameter `i` is
variable `i`: a word of its width, or for a `Bool` a 1-bit word read as `== 1`. -/
structure KLaw where
  name   : String
  params : List (String × Kernel.Ty)
  claim  : Tm .bool

/-- Bind parameters `i, i+1, ..` to their variables. -/
def bindParamsFrom (i : Nat) : List Param → M (List (String × Kernel.Ty))
  | [] => pure []
  | p :: ps => do
    if p.mode == .refMut then refuse "`&mut` parameters"
    let some t ← tyOf p.ty | refuse "Unit parameters"
    bindVar p.name (paramTerm i t)
    let rest ← bindParamsFrom (i + 1) ps
    pure ((p.name, t) :: rest)

def bindParams (ps : List Param) : M (List (String × Kernel.Ty)) := bindParamsFrom 0 ps

/-- Translate a law's claim. -/
def lawWith (p : Program) (l : Law) (share : Bool) : Except String KLaw := do
  let act : M KLaw := do
    let ps ← bindParams l.params
    let some v ← expr fuel { prog := p } l.claim | refuse "a Unit claim"
    let c ← asBool v
    let claim ← finish ps.length (seqs (← get).eff.toList c)
    pure { name := l.name, params := ps, claim }
  (·.1) <$> act.run (init share l.params.length)

/-- Translate a law's claim, with sharing if it is too large without. -/
def law (p : Program) (l : Law) : Except String KLaw := orShared (lawWith p l)

/-- Translate a function to a term over its parameters (variables `0 ..`), for testing the
translation against the interpreter. -/
def funcWith (p : Program) (name : String) (share : Bool) :
    Except String (List (String × Kernel.Ty) × Option KT) := do
  let some f := p.findFunc? name | throw s!"unknown function {name}"
  let act : M (List (String × Kernel.Ty) × Option KT) := do
    let ps ← bindParams f.params
    let args := f.params.map fun q => CallArg.val (.var q.ty q.name .own)
    let v ← call fuel { prog := p } name args
    let effs := (← get).eff.toList
    match v with
    | none => pure (ps, none)
    | some k => pure (ps, some ⟨k.1, ← finish ps.length (seqs effs k.2)⟩)
  (·.1) <$> act.run (init share f.params.length)

/-- `funcWith`, with sharing if the term is too large without. -/
def func (p : Program) (name : String) : Except String (List (String × Kernel.Ty) × Option KT) :=
  orShared (funcWith p name)

/-- A term that never traps and is `true` exactly when `t` does not trap (`Term.ok`). -/
def okTm : Tm t → Tm .bool
  | .var .. | .lit .. | .blit _ => .blit true
  | .bin _ a b | .cmp _ a b | .beq a b | .seq a b => .band (okTm a) (okTm b)
  | .not a | .cast _ a | .extract _ _ a | .bnot a => okTm a
  | .band a b => .band (okTm a) (.bor (.bnot (strip a)) (okTm b))
  | .bor a b => .band (okTm a) (.bor (strip a) (okTm b))
  | .ite c a b => .band (okTm c) (.ite (strip c) (okTm a) (okTm b))
  | .assert c a => .band (.band (okTm c) (strip c)) (okTm a)
  | .letE i a b => .band (okTm a) (.letE i (strip a) (okTm b))

/-- The `k`-th `ensures` clause of `f` as a law over `f`'s parameters (SPEC-v3 §9.3): for
every argument, **if the call does not trap**, the clause holds of the arguments and the
result, `!ok(f(x̄)) || claim[result := f(x̄)]`, as the Lean model states it
(`f x̄ = .ok r → claim`). Only scalar results and by-value parameters translate. -/
def ensuresLawWith (p : Program) (fname : String) (k : Nat) (share : Bool) : Except String KLaw := do
  let some f := p.findFunc? fname | throw s!"unknown function {fname}"
  let some e := f.ensures[k]? | throw s!"{fname} has no ensures clause {k}"
  let act : M KLaw := do
    let ps ← bindParams f.params
    let args := f.params.map fun q => CallArg.val (.var q.ty q.name .own)
    let some r ← call fuel { prog := p } fname args | refuse "a function returning Unit"
    let effs := (← get).eff.toList
    let full : KT := ⟨r.1, seqs effs r.2⟩
    let okc := okTm full.2
    -- the clause, with `result` bound to the value the call returns
    modify fun s => { s with env := [], eff := #[] }
    let _ ← bindParams f.params
    bindVar "result" ⟨full.1, strip full.2⟩
    let some v ← expr fuel { prog := p } e.claim | refuse "a Unit claim"
    let c ← asBool v
    let claim ← finish ps.length (.bor (.bnot okc) (seqs (← get).eff.toList c))
    pure { name := ensuresName fname k, params := ps, claim }
  (·.1) <$> act.run (init share f.params.length)

/-- `ensuresLawWith`, with sharing if the claim is too large without. -/
def ensuresLaw (p : Program) (fname : String) (k : Nat) : Except String KLaw :=
  orShared (ensuresLawWith p fname k)

end Clever.Kernel.FromCore
