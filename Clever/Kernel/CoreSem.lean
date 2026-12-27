import Clever.Core.Core

/-!
# Clever.Kernel.CoreSem — a total reference semantics of Core's word code (SPEC-v3 §9.6)

The meaning `fromCore` (`Clever/Kernel/FromCore.lean`) is proved to preserve
(`Clever/Kernel/FromCoreSound.lean`). It is a big-step evaluator over elaborated Core,
written to be read: values are Core `Value`s (`Bool`, `U8`..`U128` as numbers below
`2^w`), each operator is its arithmetic on `Nat` (as in the Core evaluator of
`Clever/Core/Elab.lean`, `Eval.evalBin`), records, tuples and arrays are lists of values
(elements and fields read, copied and assigned by position), and every outcome is a value, a **trap** (checked
arithmetic, division by zero, a shift amount out of range, a failed checked cast, an index out
of bounds, a false `requires`, or `unreachable`), or `err`.

`err` means "not described here": a construct outside the fragment (signed integers, slices,
enums, heap values, loops other than `for`, `break` anywhere but in an `if` that ends a `for`
body, `return` before the end of a function, externs), ill-typed Core, a failed elided check
(`udivNZ` by zero, an unchecked index out of bounds: a compiler bug, never a trap), or running
out of fuel. The preservation
theorem says nothing about an `err` run.

Why a semantics of its own rather than an existing interpreter: the reference interpreter
(`Clever/Flow/Interp.lean`) runs Flow, the IR after `Lower`, so a theorem against it would
have to prove lowering correct too; the Core evaluator `Eval.evalE` is `partial` (Lean
cannot reason about it) and leaves `requires` unchecked (it evaluates constants). This file
is the scalar fragment of Core's documented semantics (`Clever/Core/Core.lean`, *Evaluation
order*, *Contracts*), made total by fuel. That it agrees with the interpreter is **tested**:
`clever kernel diff` runs every translated function with `CoreSem.run` and with the
interpreter (`tests/kernel/run.sh`).

Scoping: a block, a branch of an `if`, the right operand of `&&`/`||`, a `for` and a call
each keep the locals in scope before them, with their new values; the locals they declare
go out of scope (`restore`). A call sees only its parameters.

**What a law speaks about** (`guarded`): a value class with `requires` has no value that breaks
its invariant (every construction checks it, SPEC-v3 §1.2), so a law over one says nothing of
such a value. The law is stated as `!C$$ok(x.v) || .. || claim`, a Core claim like any other:
the word kernel, the data kernel and the Lean model's axiom of a law proven by a Clever proof
all read that same claim.
-/

namespace Clever.Kernel.CoreSem

open Clever.Core

/-- An outcome: a result, a trap, or not described (`err`). -/
inductive R (α : Type) where
  | ok (a : α)
  | trap
  | err
  deriving Repr, Inhabited

instance : Monad R where
  pure := .ok
  bind x f := match x with
    | .ok a => f a
    | .trap => .trap
    | .err => .err

@[simp] theorem ok_bind {α β} (a : α) (f : α → R β) : (R.ok a >>= f) = f a := rfl
@[simp] theorem trap_bind {α β} (f : α → R β) : ((R.trap : R α) >>= f) = .trap := rfl
@[simp] theorem err_bind {α β} (f : α → R β) : ((R.err : R α) >>= f) = .err := rfl
@[simp] theorem pure_ok {α} (a : α) : (pure a : R α) = .ok a := rfl

/-- The values of the locals in scope. -/
abbrev VEnv := List (String × Value)

def setVar (ρ : VEnv) (x : String) (v : Value) : VEnv := (x, v) :: ρ.filter (·.1 != x)

/-- Leaving a scope (see the module doc). -/
def restore (saved ρ : VEnv) : VEnv := saved.map fun (x, v0) => (x, (ρ.lookup x).getD v0)

/-- A scalar value as Core requires it: a `Bool`, or a word below `2^w`. -/
def scalar : Value → Bool
  | .bool _ => true
  | .uint w n => n < 2 ^ w.bits
  | _ => false

mutual
/-- A value of the fragment: a scalar, or an array, record or tuple of such values. -/
def plain : Value → Bool
  | .bool _ => true
  | .uint w n => n < 2 ^ w.bits
  | .array _ vs | .record _ vs | .tuple vs => plains vs
  | _ => false

def plains : List Value → Bool
  | [] => true
  | v :: vs => plain v && plains vs
end

/-! ## Aggregates -/

/-- The components of an array, a record or a tuple. -/
def kids? : Value → Option (List Value)
  | .array _ vs | .record _ vs | .tuple vs => some vs
  | _ => none

/-- An aggregate with other components. -/
def withKids : Value → List Value → Value
  | .array e _, vs => .array e vs
  | .record n _, vs => .record n vs
  | .tuple _, vs => .tuple vs
  | v, _ => v

/-- The component at a path. -/
def readAt : Value → List Nat → Option Value
  | v, [] => some v
  | v, i :: π => do
    let vs ← kids? v
    let x ← vs[i]?
    readAt x π

/-- The aggregate with the component at a path replaced. -/
def writeAt : Value → List Nat → Value → Option Value
  | _, [], u => some u
  | v, i :: π, u => do
    let vs ← kids? v
    let x ← vs[i]?
    let y ← writeAt x π u
    some (withKids v (vs.set i y))

/-- Bind the named components of a tuple, in order (`none` discards one). -/
def setVars : VEnv → List (Option String × Ty) → List Value → VEnv
  | ρ, (some x, _) :: ns, v :: vs => setVars (setVar ρ x v) ns vs
  | ρ, (none, _) :: ns, _ :: vs => setVars ρ ns vs
  | ρ, _, _ => ρ

/-- `result.0`, `result.1`, .. of an `ensures` clause. -/
def resultNames (n : Nat) : List (Option String × Ty) :=
  (List.range n).map fun k => (some s!"result.{k}", .unit)

/-! ## The invariants of value classes -/

/-- The number of scalars in a type made of integers, `Bool`s, arrays, records and tuples; `none`
for another type, or past the nesting `Nat`. -/
def leaves (p : Program) : Nat → Ty → Option Nat
  | 0, _ => none
  | n + 1, t =>
    match t with
    | .bool | .uint _ | .sint _ => some 1
    | .array e k => (leaves p n e).map (· * k)
    | .tuple ts => (ts.mapM (leaves p n)).map (·.foldl (· + ·) 0)
    | .record r => do
      let d ← p.findData? r
      if d.isEnum || !d.tparams.isEmpty then none
      else (d.fields.mapM fun f => leaves p n f.ty).map (·.foldl (· + ·) 0)
    | _ => none

/-- How deep types are followed, and the most scalars a parameter may hold. -/
def maxNest : Nat := 32
def maxLeaves : Nat := 256

/-- The invariants a value `e` of type `t` satisfies: `C$$ok(x.v)` (made by Elab from the
`requires` of value class `C`) for every value `x` of a class `C` in it, outermost first. -/
def invariants (p : Program) : Nat → Ty → Expr → List Expr
  | 0, _, _ => []
  | n + 1, .record r, e =>
    match p.findData? r with
    | none => []
    | some d =>
      let fs := d.fields.zipIdx.map fun (f, i) => (f.ty, Expr.field f.ty e r f.name i)
      let here := match p.findFunc? (r ++ "$$ok"), fs with
        | some ok, [(_, fe)] => [Expr.call .bool {} ok.name [.val fe]]
        | _, _ => []
      here ++ fs.flatMap fun (t, fe) => invariants p n t fe
  | n + 1, .array t k, e =>
    (List.range k).flatMap fun i => invariants p n t (.index t {} e (.lit .u64 i) false)
  | _, _, _ => []

/-- The invariants of the by-value and `&` parameters of scalars and aggregates of them (at most
`maxLeaves`); a parameter of another type gets none, so a law over it claims more, not less. -/
def paramInvariants (p : Program) (ps : List Param) : List Expr :=
  ps.flatMap fun q =>
    match q.mode, leaves p maxNest q.ty with
    | .refMut, _ | _, none => []
    | _, some k => if k ≤ maxLeaves then invariants p maxNest q.ty (.var q.ty q.name q.mode) else []

/-- The claim about the values the parameters can have (module doc): `!inv || .. || claim`. A
clause that traps makes the claim trap: the law then needs a proof that it does not. -/
def guarded (p : Program) (ps : List Param) (claim : Expr) : Expr :=
  (paramInvariants p ps).foldr (fun i c => .binary .bool {} .or (.unary .bool .not i) c) claim

/-- A binary operator on two scalar values (`Eval.evalBin`, unsigned and Boolean). -/
def evalBin (op : BinOp) : Value → Value → R Value
  | .uint w x, .uint w' y =>
    if w != w' then .err else
    let m := 2 ^ w.bits
    let u (n : Nat) : R Value := .ok (.uint w n)
    let bo (c : Bool) : R Value := .ok (.bool c)
    match op with
    | .addChecked => if x + y < m then u (x + y) else .trap
    | .subChecked => if y ≤ x then u (x - y) else .trap
    | .mulChecked => if x * y < m then u (x * y) else .trap
    | .addWrap => u ((x + y) % m)
    | .subWrap => u ((x + m - y) % m)
    | .mulWrap => u ((x * y) % m)
    | .udivChecked => if y = 0 then .trap else u (x / y)
    | .uremChecked => if y = 0 then .trap else u (x % y)
    | .udivNZ => if y = 0 then .err else u (x / y)
    | .uremNZ => if y = 0 then .err else u (x % y)
    | .band => u (x &&& y)
    | .bor => u (x ||| y)
    | .bxor => u (x ^^^ y)
    | .shlChecked => if y < w.bits then u ((x <<< y) % m) else .trap
    | .lshrChecked => if y < w.bits then u (x >>> y) else .trap
    | .shlInRange => if y < w.bits then u ((x <<< y) % m) else .err
    | .lshrInRange => if y < w.bits then u (x >>> y) else .err
    | .eq => bo (x == y)
    | .ne => bo (x != y)
    | .ult => bo (decide (x < y))
    | .ule => bo (decide (x ≤ y))
    | .ugt => bo (decide (y < x))
    | .uge => bo (decide (y ≤ x))
    | _ => .err
  | .bool x, .bool y =>
    match op with
    | .band | .and => .ok (.bool (x && y))
    | .bor | .or => .ok (.bool (x || y))
    | .bxor | .ne => .ok (.bool (x != y))
    | .eq => .ok (.bool (x == y))
    | _ => .err
  | _, _ => .err

/-- Rotation left by `k mod w` (`Eval.rotl`). -/
def rotl (w : Nat) (x k : Nat) : Nat :=
  let k := k % w
  if k = 0 then x else ((x <<< k) % 2 ^ w) ||| (x >>> (w - k))

/-- An intrinsic on scalar values; `t` is the result type. -/
def evalIntrinsic (t : Ty) (op : Intrinsic) (vs : List Value) : R Value :=
  match op, vs, t with
  | .mulHi, [.uint w x, .uint w' y], .uint wt =>
    if w = w' ∧ w = wt then .ok (.uint w ((x * y) >>> w.bits)) else .err
  | .mulWide, [.uint w x, .uint w' y], .uint wt =>
    if w = w' ∧ x * y < 2 ^ wt.bits then .ok (.uint wt (x * y)) else .err
  | .rotl, [.uint w x, .uint w' k], .uint wt =>
    if w = w' ∧ w = wt then .ok (.uint w (rotl w.bits x k)) else .err
  | .rotr, [.uint w x, .uint w' k], .uint wt =>
    if w = w' ∧ w = wt then .ok (.uint w (rotl w.bits x (w.bits - k % w.bits))) else .err
  | _, _, _ => .err

/-- A primitive of one scalar operand: `clz` and `ctz` (`ScalarPrim.eval`). -/
def evalPrim (t : Ty) (p : ScalarPrim) (v : Value) : R Value :=
  match p, v, t with
  | .clz _, .uint w x, .uint wt =>
    if w = wt then .ok (.uint w (ScalarPrim.leadingZeros w.bits x)) else .err
  | .ctz _, .uint w x, .uint wt =>
    if w = wt then .ok (.uint w (ScalarPrim.trailingZeros w.bits x)) else .err
  | _, _, _ => .err

/-- A conversion of a scalar value to type `t`. -/
def evalCast (t : Ty) (k : CastKind) (v : Value) : R Value :=
  match k, v, t with
  | .boolToUInt, .bool b, .uint w => .ok (.uint w (if b then 1 else 0))
  | .zext, .uint _ n, .uint w => if n < 2 ^ w.bits then .ok (.uint w n) else .err
  | .trunc, .uint _ n, .uint w => .ok (.uint w (n % 2 ^ w.bits))
  | .checked, .uint _ n, .uint w => if n < 2 ^ w.bits then .ok (.uint w n) else .trap
  | _, _, _ => .err

/-- A constant's value, if it is one of the fragment. -/
def constVal (p : Program) (x : String) : R Value :=
  match p.findConst? x with
  | some c => if plain c.value then .ok c.value else .err
  | none => .err

/-- The value of a `return` that ends a statement list. -/
def lastRet? (ss : List Stmt) : Option Expr :=
  match ss.getLast? with
  | some (.ret _ v) => some v
  | _ => none

/-- `ss` as the arm of an `if` that leaves the loop: `{ ..; break }`. -/
def brkArm? : Expr → Option (List Stmt)
  | .block _ ss (.unit _) => match ss.getLast? with
    | some (.brk _) => some ss.dropLast
    | _ => none
  | _ => none

/-- A loop body that ends in `if (c) { ss; break }`: what comes before, `c` and `ss`. -/
def brkTail? (body : List Stmt) : Option (List Stmt × Expr × List Stmt) :=
  match body.getLast? with
  | some (.expr _ (.ite _ c a (.block _ [] (.unit _)))) | some (.expr _ (.ite _ c a (.unit _))) =>
    (brkArm? a).map fun ss => (body.dropLast, c, ss)
  | _ => none

mutual

/-- Evaluate an expression: its value and the locals after it. -/
def eval : Nat → Program → VEnv → Expr → R (Value × VEnv)
  | 0, _, _, _ => .err
  | n + 1, p, ρ, e =>
  match e with
  | .lit (.uint w) k => if k < 2 ^ w.bits then .ok (.uint w k, ρ) else .err
  | .boolLit _ b => .ok (.bool b, ρ)
  | .unit _ => .ok (.unit, ρ)
  | .var _ x _ =>
    match ρ.lookup x with
    | some v => .ok (v, ρ)
    | none => .err
  | .const _ x => do let v ← constVal p x; pure (v, ρ)
  | .unary _ op a => do
    let (v, ρ1) ← eval n p ρ a
    match op, v with
    | .bnot, .uint w x => pure (.uint w (2 ^ w.bits - 1 - x), ρ1)
    | .not, .bool b => pure (.bool !b, ρ1)
    | _, _ => .err
  | .binary _ _ .and a b => do
    let (v, ρ1) ← eval n p ρ a
    match v with
    | .bool true => do
      let (u, ρ2) ← eval n p ρ1 b
      match u with
      | .bool c => pure (.bool c, restore ρ1 ρ2)
      | _ => .err
    | .bool false => pure (.bool false, ρ1)
    | _ => .err
  | .binary _ _ .or a b => do
    let (v, ρ1) ← eval n p ρ a
    match v with
    | .bool false => do
      let (u, ρ2) ← eval n p ρ1 b
      match u with
      | .bool c => pure (.bool c, restore ρ1 ρ2)
      | _ => .err
    | .bool true => pure (.bool true, ρ1)
    | _ => .err
  | .binary _ _ op a b => do
    let (x, ρ1) ← eval n p ρ a
    let (y, ρ2) ← eval n p ρ1 b
    let r ← evalBin op x y
    pure (r, ρ2)
  | .cast t k a => do
    let (v, ρ1) ← eval n p ρ a
    let r ← evalCast t k v
    pure (r, ρ1)
  | .intrinsic t op args => do
    let (vs, ρ1) ← evals n p ρ args
    let r ← evalIntrinsic t op vs
    pure (r, ρ1)
  | .prim t (.scalar op) [a] => do
    let (v, ρ1) ← eval n p ρ a
    let r ← evalPrim t op v
    pure (r, ρ1)
  | .call _ _ f args => do
    let (vs, ρ1) ← evalArgs n p ρ args
    let r ← callFn n p f vs
    pure (r, ρ1)
  | .ite _ c a b => do
    let (v, ρ1) ← eval n p ρ c
    match v with
    | .bool true => do let (r, ρ2) ← eval n p ρ1 a; pure (r, restore ρ1 ρ2)
    | .bool false => do let (r, ρ2) ← eval n p ρ1 b; pure (r, restore ρ1 ρ2)
    | _ => .err
  | .block _ ss r => do
    let ρ1 ← execs n p ρ ss
    let (v, ρ2) ← eval n p ρ1 r
    pure (v, restore ρ ρ2)
  | .unreachable _ => .trap
  | .field _ a _ _ i => do
    let (v, ρ1) ← eval n p ρ a
    match v with
    | .record _ vs => match vs[i]? with
      | some x => pure (x, ρ1)
      | none => .err
    | _ => .err
  | .index _ _ a i checked => do
    let (v, ρ1) ← eval n p ρ a
    let (j, ρ2) ← eval n p ρ1 i
    match v, j with
    | .array _ vs, .uint _ k => match vs[k]? with
      | some x => pure (x, ρ2)
      | none => if checked then .trap else .err
    | _, _ => .err
  | .record _ r es => do let (vs, ρ1) ← evals n p ρ es; pure (.record r vs, ρ1)
  | .tuple _ es => do let (vs, ρ1) ← evals n p ρ es; pure (.tuple vs, ρ1)
  | .arrayLit (.array t _) es => do let (vs, ρ1) ← evals n p ρ es; pure (.array t vs, ρ1)
  | .arrayRepeat (.array t _) a k => do
    let (v, ρ1) ← eval n p ρ a
    pure (.array t (List.replicate k v), ρ1)
  | _ => .err

/-- Expressions left to right. -/
def evals : Nat → Program → VEnv → List Expr → R (List Value × VEnv)
  | 0, _, _, _ => .err
  | _ + 1, _, ρ, [] => .ok ([], ρ)
  | n + 1, p, ρ, e :: es => do
    let (v, ρ1) ← eval n p ρ e
    let (vs, ρ2) ← evals n p ρ1 es
    pure (v :: vs, ρ2)

/-- Call arguments left to right. -/
def evalArgs : Nat → Program → VEnv → List CallArg → R (List Value × VEnv)
  | 0, _, _, _ => .err
  | _ + 1, _, ρ, [] => .ok ([], ρ)
  | n + 1, p, ρ, a :: as => do
    let (v, ρ1) ← evalArg n p ρ a
    let (vs, ρ2) ← evalArgs n p ρ1 as
    pure (v :: vs, ρ2)

/-- One argument: by value, or a shared borrow of a local or a constant (its value: it
cannot change during the call). -/
def evalArg : Nat → Program → VEnv → CallArg → R (Value × VEnv)
  | 0, _, _, _ => .err
  | n + 1, p, ρ, a =>
    match a with
    | .val e | .refTemp e => eval n p ρ e
    | .ref (.var _ x _) =>
      match ρ.lookup x with
      | some v => .ok (v, ρ)
      | none => .err
    | .ref (.const _ x) => do let v ← constVal p x; pure (v, ρ)
    | .ref pl => do
      let (l, ρ1) ← evalPlace n p ρ pl
      match (ρ1.lookup l.1).bind (readAt · l.2) with
      | some v => pure (v, ρ1)
      | none => .err
    | _ => .err

/-- A place in a local: its root and the path to it. Root first, then outward: an index is
evaluated, then checked against the length of the array it is in. -/
def evalPlace : Nat → Program → VEnv → Place → R ((String × List Nat) × VEnv)
  | 0, _, _, _ => .err
  | n + 1, p, ρ, pl =>
    match pl with
    | .var _ x _ => .ok ((x, []), ρ)
    | .field _ b _ _ i => do
      let (l, ρ1) ← evalPlace n p ρ b
      pure ((l.1, l.2 ++ [i]), ρ1)
    | .index _ _ b i checked => do
      let (l, ρ1) ← evalPlace n p ρ b
      let (j, ρ2) ← eval n p ρ1 i
      match (ρ2.lookup l.1).bind (readAt · l.2), j with
      | some (.array _ vs), .uint _ k =>
        if k < vs.length then pure ((l.1, l.2 ++ [k]), ρ2) else if checked then .trap else .err
      | _, _ => .err
    | _ => .err

/-- Call `f` on argument values: its parameters bound, its `requires` checked in order (a
false one traps), then its body. -/
def callFn : Nat → Program → String → List Value → R Value
  | 0, _, _, _ => .err
  | n + 1, p, f, vs =>
    match p.findFunc? f with
    | none => .err
    | some fn =>
      if fn.isExtern || fn.isSuspend || fn.params.any (·.mode == .refMut) ||
          fn.params.length != vs.length then .err
      else match fn.body with
        | none => .err
        | some body => do
          let ρ ← checkReqs n p (fn.params.zip vs |>.map fun (q, v) => (q.name, v)) fn.requires
          let (v, _) ← evalBody n p ρ body
          pure v

def checkReqs : Nat → Program → VEnv → List Requires → R VEnv
  | 0, _, _, _ => .err
  | _ + 1, _, ρ, [] => .ok ρ
  | n + 1, p, ρ, r :: rs => do
    let (v, ρ1) ← eval n p ρ r.clause
    match v with
    | .bool true => checkReqs n p ρ1 rs
    | .bool false => .trap
    | _ => .err

/-- A function body; a `return` as its last statement returns. -/
def evalBody : Nat → Program → VEnv → Expr → R (Value × VEnv)
  | 0, _, _, _ => .err
  | n + 1, p, ρ, body =>
    match body with
    | .block _ ss r =>
      match lastRet? ss with
      | some v => do
        let ρ1 ← execs n p ρ ss.dropLast
        eval n p ρ1 v
      | none => do
        let ρ1 ← execs n p ρ ss
        eval n p ρ1 r
    | e => eval n p ρ e

def execs : Nat → Program → VEnv → List Stmt → R VEnv
  | 0, _, _, _ => .err
  | _ + 1, _, ρ, [] => .ok ρ
  | n + 1, p, ρ, s :: ss => do
    let ρ1 ← exec n p ρ s
    execs n p ρ1 ss

def exec : Nat → Program → VEnv → Stmt → R VEnv
  | 0, _, _, _ => .err
  | n + 1, p, ρ, s =>
  match s with
  | .let _ x _ _ init => do
    let (v, ρ1) ← eval n p ρ init
    pure (setVar ρ1 x v)
  | .assign _ (.var _ x _) value => do
    let (v, ρ1) ← eval n p ρ value
    pure (setVar ρ1 x v)
  | .assign _ pl value => do
    let (l, ρ1) ← evalPlace n p ρ pl
    let (v, ρ2) ← eval n p ρ1 value
    match (ρ2.lookup l.1).bind (writeAt · l.2 v) with
    | some u => pure (setVar ρ2 l.1 u)
    | none => .err
  | .letTuple _ names init => do
    let (v, ρ1) ← eval n p ρ init
    match v with
    | .tuple vs => if names.length = vs.length then pure (setVars ρ1 names vs) else .err
    | _ => .err
  | .expr _ e => do
    let (_, ρ1) ← eval n p ρ e
    pure ρ1
  | .forRange _ x w lo hi body => do
    let (l, ρ1) ← eval n p ρ lo
    let (h, ρ2) ← eval n p ρ1 hi
    match l, h with
    | .uint wl a, .uint wh b =>
      if wl = w ∧ wh = w then do
        let ρ3 ← match brkTail? body with
          | none => loop n p ρ2 x w body a b
          | some (pre, c, ss) => loopBrk n p ρ2 x w pre c ss a b
        pure (restore ρ2 ρ3)
      else .err
    | _, _ => .err
  | _ => .err

/-- `for (x in k until hi) body`. -/
def loop : Nat → Program → VEnv → String → Width → List Stmt → Nat → Nat → R VEnv
  | 0, _, _, _, _, _, _, _ => .err
  | n + 1, p, ρ, x, w, body, k, hi =>
    if k < hi then do
      let ρ1 ← execs n p (setVar ρ x (.uint w k)) body
      loop n p ρ1 x w body (k + 1) hi
    else .ok ρ

/-- `for (x in k until hi) { pre; if (c) { ss; break } }`. -/
def loopBrk : Nat → Program → VEnv → String → Width → List Stmt → Expr → List Stmt → Nat → Nat →
    R VEnv
  | 0, _, _, _, _, _, _, _, _, _ => .err
  | n + 1, p, ρ, x, w, pre, c, ss, k, hi =>
    if k < hi then do
      let ρ1 ← execs n p (setVar ρ x (.uint w k)) pre
      let (v, ρ2) ← eval n p ρ1 c
      match v with
      | .bool true => do let ρ3 ← execs n p ρ2 ss; pure (restore ρ2 ρ3)
      | .bool false => do let ρ3 ← loopBrk n p ρ2 x w pre c ss (k + 1) hi; pure (restore ρ2 ρ3)
      | _ => .err
    else .ok ρ

end

/-- The fuel `run` and `law` use. -/
def fuel : Nat := 100000

/-- Run function `f` on argument values (`clever kernel diff` compares it with the
interpreter). -/
def run (p : Program) (f : String) (args : List Value) : R Value := callFn fuel p f args

/-- Bind a law's parameters to argument values, in order. -/
def bindArgs : List Param → List Value → VEnv → VEnv
  | q :: qs, v :: vs, ρ => bindArgs qs vs (setVar ρ q.name v)
  | _, _, ρ => ρ

/-- Evaluate the claim of a law at argument values; values that break the invariant of a value
class satisfy it (`guarded`). -/
def law (n : Nat) (p : Program) (l : Law) (args : List Value) : R Bool :=
  match eval n p (bindArgs l.params args []) (guarded p l.params l.claim) with
  | .ok (.bool b, _) => .ok b
  | .ok _ => .err
  | .trap => .trap
  | .err => .err

/-- The locals of an `ensures` clause of a function returning `t`: the parameters, `result`, and
`result.k` for a tuple. -/
def setResult (ρ : VEnv) (t : Ty) (r : Value) : VEnv :=
  match t, kids? r with
  | .tuple _, some vs => setVars (setVar ρ "result" r) (resultNames vs.length) vs
  | _, _ => setVar ρ "result" r

/-- Clause `k` of the `ensures` of `f` at argument values: the call `f(x̄)` evaluated with
the parameters bound to the arguments; when it returns `r`, the clause evaluated with the
parameters and `result := r`; a call that traps satisfies the clause. -/
def ensures (n : Nat) (p : Program) (f : String) (k : Nat) (args : List Value) : R Bool :=
  match p.findFunc? f with
  | none => .err
  | some fn =>
    match fn.ensures[k]? with
    | none => .err
    | some e =>
      let ρ0 := bindArgs fn.params args []
      let call : R Value := do
        let (vs, _) ← evalArgs n p ρ0 (fn.params.map fun q => .val (.var q.ty q.name .own))
        callFn n p f vs
      match call with
      | .ok r =>
        match eval n p (setResult ρ0 fn.ret r) (guarded p fn.params e.claim) with
        | .ok (.bool b, _) => .ok b
        | .ok _ => .err
        | .trap => .trap
        | .err => .err
      | .trap => .ok true
      | .err => .err

end Clever.Kernel.CoreSem
