import Clever.Kernel.Rec.FromCore

/-!
Candidates for the data kernel's loop proof. They are ghost expressions, and the same
start, step and exit rules used for a source invariant must check them before use.
-/

namespace Clever.Proof.LoopSynth

open Core
open Kernel.Rec.FromCore (readLocals writeRootsExcept)

private def le (x y : Expr) : Expr := .binary .bool {} .ule x y

private def lt (x y : Expr) : Expr := .binary .bool {} .ult x y

private def and (x y : Expr) : Expr := .binary .bool {} .and x y

private def eq (x y : Expr) : Expr := .binary .bool {} .eq x y

private def sub (x y : Expr) : Expr := .binary x.ty {} .subWrap x y

private def leavesPlace (op : SliceOp) : Bool :=
  match op with
  | .len | .load .. | .vload .. | .disjoint | .rangeEq | .rangesDisjoint | .bufShare | .bufOfSlice => true
  | _ => false

/-- Replacing an element leaves the length of its outer sequence unchanged. -/
private def preservesLength : Place → Bool
  | .index _ _ (.var (.buf _) ..) .. | .index _ _ (.var (.slice _) ..) .. => true
  | _ => false

private def lengthWrites (body : List Stmt) : List String :=
  (body.flatMap assigns ++ body.foldl (foldStmt visit) []).eraseDups
where
  assigns : Stmt → List String
    | .assign _ pl _ => if preservesLength pl then [] else [pl.root]
    | .forRange _ _ _ _ _ body | .while _ _ _ body => body.flatMap assigns
    | .forChunks _ _ _ srcs body => srcs.map (·.src.root) ++ body.flatMap assigns
    | _ => []
  visit (acc : List String) : Expr → List String
    | .block _ body _ => acc ++ body.flatMap assigns
    | .call _ _ _ args => acc ++ args.filterMap (fun | .refMut pl => some pl.root | _ => none)
    | .sliceOp _ _ op ps _ _ => if leavesPlace op then acc else acc ++ ps.map (·.root)
    | _ => acc

/-- The minimum and maximum net change on paths through a pass. A write that is
not a constant increment or decrement rules out this template. -/
private partial def changes (name : String) : List Stmt → Option (Int × Int)
  | [] => some (0, 0)
  | s :: ss => do
    let other : Option (Int × Int) := if (writeRootsExcept leavesPlace [s]).contains name then none else some (0, 0)
    let (lo, hi) ← match s with
      | .assign _ (.var _ dst _) (.binary _ _ op (.var _ src _) (.lit _ k)) =>
        if dst != name || src != name then other
        else match op with
          | .addChecked | .addWrap => some (Int.ofNat k, Int.ofNat k)
          | .subChecked | .subWrap => some (-Int.ofNat k, -Int.ofNat k)
          | _ => none
      | .expr _ (.ite _ test (.block _ yes (.unit _)) (.block _ no (.unit _))) => do
        if (writeRootsExcept leavesPlace [.expr {} test]).contains name then failure
        let (yl, yh) ← changes name yes
        let (nl, nh) ← changes name no
        pure (min yl nl, max yh nh)
      | _ => other
    let (l, h) ← changes name ss
    return (lo + l, hi + h)

private def bound (e : Expr) : Bool :=
  match e with
  | .var (.uint _) .. | .lit (.uint _) _ | .sliceOp (.uint _) _ .len [.var ..] [] _ => true
  | _ => false

/-- Position information is irrelevant when matching a captured length. -/
private def sameBound (x y : Expr) : Bool :=
  match x, y with
  | .sliceOp t _ .len p [] _, .sliceOp u _ .len q [] _ => t == u && p == q
  | _, _ => x == y

private partial def cursorTest : Expr → List (Expr × String × Expr)
  | .binary _ _ .ult (v@(.var _ n _)) hi => [(v, n, hi)]
  | .binary _ _ .and l r => cursorTest l ++ cursorTest r
  | _ => []

private def cursor (initials : List (String × Expr)) (body : List Stmt)
    (test : Expr) : Option (Expr × Expr × Int) :=
  (cursorTest test).findSome? fun (v, n, hi) => do
    let init ← initials.lookup n
    if !bound init then failure
    let (lo, up) ← changes n body
    if lo > 0 && lo == up then some (v, hi, lo) else none

/-- A successful fallthrough from an early bounds return keeps these comparisons. -/
private def boundsAfterReturn (captures : List (String × Expr)) : Stmt → List Expr
  | .expr _ (.ite _ test (.block _ [.ret ..] _) (.block _ [] (.unit _))) => go test
  | _ => []
where
  sizeBound (n size : Expr) : List Expr :=
    if !bound n || !bound size then []
    else match size with
      | .sliceOp _ _ .len .. => [le n size]
      | .var _ name _ => if (captures.lookup name).isSome then [le n size] else []
      | _ => []
  go : Expr → List Expr
    | .binary _ _ .ugt n size => sizeBound n size
    | .binary _ _ .ult size n => sizeBound n size
    | .binary _ _ .or l r => go l ++ go r
    | _ => []

private structure Scope where
  initials : List (String × Expr) := []
  captures : List (String × Expr) := []
  guards : List Expr := []
  enclosing : List Expr := []

private def Scope.across (ctx : Scope) (body : List Stmt) : Scope :=
  let writes := writeRootsExcept leavesPlace body
  let lens := lengthWrites body
  { initials := ctx.initials.filter fun (n, _) => !writes.contains n
    captures := ctx.captures.filter fun (n, len) =>
      !writes.contains n && !(readLocals len).any lens.contains
    guards := ctx.guards.filter fun g => !(readLocals g).any lens.contains
    enclosing := ctx.enclosing.filter fun g => !(readLocals g).any writes.contains }

private def candidate (ctx : Scope) (s : Stmt) : Option LoopInv := do
  let (pos, counter, limit, body, stride, isWhile) ← match s with
    | .forRange pos n w (.lit _ 0) hi body => some (pos, Expr.var (.uint w) n .own, hi, body, 1, false)
    | .while pos test (some m) body => do
      if m.measureComponents.length != 1 then failure
      if let some (v, hi, k) := cursor ctx.initials body test then
        pure (pos, v, hi, body, k, true)
      else (cursorTest test).findSome? fun (v, _, hi) =>
        match hi with
        | .var _ n _ =>
          if (ctx.initials.lookup n).isSome then some (pos, v, hi, body, 0, true) else none
        | _ => none
    | _ => none
  let writes := writeRootsExcept leavesPlace body
  let moving := (readLocals limit).any writes.contains
  if !bound limit then none
  else
    let lengthChanges := lengthWrites body
    let upper ← if !moving then some limit else do
      let .var _ n _ := limit | failure
      let start ← ctx.initials.lookup n
      if bound start && !(readLocals start).any lengthChanges.contains then some start else none
    let claims := ctx.initials.filterMap fun (n, init) => do
      if moving then failure
      let v := Expr.var init.ty n .own
      if v == counter || init.ty != counter.ty then failure
      let (lo, hi) ← changes n body
      if (init matches .lit _ 0) && 0 ≤ lo && 0 < hi && hi ≤ stride then
        if !isWhile && lo == stride && body.all (fun s => s matches .let .. | .assign ..) then
          pure (eq v counter)
        else pure (le v counter)
      else if sameBound init limit && lo == -stride && hi == -stride then
        pure (eq v (sub limit counter))
      else none
    let frames := ctx.captures.filterMap fun (name, len) =>
      let roots := readLocals len
      if roots.any writes.contains && !(roots.any lengthChanges.contains) then
        some (eq len (.var len.ty name .own))
      else none
    let lengths := ctx.guards.filter fun g => match g with
      | .binary _ _ .ule n _ => sameBound n upper && !(readLocals g).any lengthChanges.contains
      | _ => false
    let enclosing := ctx.enclosing.filter fun g => !(readLocals g).any writes.contains
    let claims := frames ++ lengths ++ enclosing ++ claims
    let claims := if moving then le limit upper :: claims else claims
    let claims := if isWhile then le counter limit :: claims else claims
    match claims with
    | [] => none
    | c :: cs => some { pos, claim := cs.foldl and c, text := "automatically synthesized" }

mutual
private partial def inExpr (ctx : Scope) : Expr → List LoopInv
  | .block _ ss r => inStmts ctx ss r
  | .ite _ _ a b => inExpr ctx a ++ inExpr ctx b
  | .cases _ _ arms dflt => arms.flatMap (inExpr ctx ·.body) ++ (dflt.toList.flatMap (inExpr ctx))
  | _ => []

/-- Each nested pass starts with stable facts from the enclosing pass, plus the
enclosing range's bound on its immutable index. Loop-local bindings never escape. -/
private partial def inStmts (ctx : Scope) : List Stmt → Expr → List LoopInv
  | [], r => inExpr ctx r
  | s :: ss, r =>
    let nested := match s with
      | .forRange _ n w _ hi body =>
        let scope := ctx.across body
        let guard := lt (.var (.uint w) n .own) hi
        let scope := if bound hi && !(readLocals hi).any (lengthWrites body).contains then
          { scope with enclosing := guard :: scope.enclosing }
          else scope
        inStmts scope body (.unit .unit)
      | .while _ _ _ body | .forChunks _ _ _ _ body =>
        inStmts (ctx.across [s]) body (.unit .unit)
      | .expr _ e | .ret _ e | .let _ _ _ _ e | .letTuple _ _ e | .assign _ _ e => inExpr ctx e
      | .brk _ => []
    let out := (candidate ctx s).toList ++ nested
    let ctx := ctx.across [s]
    let ctx := { ctx with guards := ctx.guards ++ boundsAfterReturn ctx.captures s }
    let ctx := match s with
      | .let _ n _ mutable e =>
        { ctx with
          initials := if mutable then (n, e) :: ctx.initials else ctx.initials
          captures := if e matches .sliceOp (.uint _) _ .len [.var ..] [] _ then
            (n, e) :: ctx.captures else ctx.captures }
      | _ => ctx
    out ++ inStmts ctx ss r
end

private def forFunc (f : Func) : List LoopInv :=
  f.body.toList.flatMap (inExpr {}) |>.filter fun li =>
    !li.pos.isNone && !f.loopInvs.any (·.pos == li.pos)

def add (p : Program) (roots : List String) : Program :=
  let reached := p.reach (roots ++ (p.funcs.filter (·.noabort)).map (·.name))
  { p with funcs := p.funcs.map fun f =>
    if reached.contains f.name then { f with loopInvs := f.loopInvs ++ forFunc f } else f }

end Clever.Proof.LoopSynth
