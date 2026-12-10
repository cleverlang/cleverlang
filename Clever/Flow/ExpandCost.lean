import Std.Data.HashMap
import Clever.Core.Core
import Clever.Core.Walk

/-!
# Clever.Flow.ExpandCost — when Lower expands a literal loop

Lower expands `for (i in a until b)` with literal bounds into `b - a` copies of the body
(OPTIMIZER.md, "Loop expansion"; `--opt-off expand` turns it off, SPEC-v2 §7.2). Expansion
pays when it turns the loop variable into constants that index arrays (scalar replacement,
fixed offsets, decided branches) or when the body is so small that the loop overhead
matters. It costs compile time (every later phase runs on the copies) and can cost run
time: a fully expanded round loop with a large body gives Clang one huge straight-line
block, where it may hoist and sink work that the source interleaved by hand.

This module estimates the size of a body *before* it is lowered, in units of roughly one
Flow instruction: the Core nodes that become instructions, with each call of an `inline
fun` counted at its callee's size (it is inlined after lowering) and a nested literal loop
counted once per iteration. `decide` applies the rules of OPTIMIZER.md:

* a loop of more than `maxTrips` iterations is never expanded;
* a body of at most `tinyBody` is expanded;
* a larger body is expanded only when constant copies of the loop variable gain something
  (`gainOf`): any use as an index, offset or condition up to `maxBody`, and above it only
  a strong one (an index into a `const` table or an owned array, or a call argument);
* the copies must fit in what is left of the function's budget (`funcBudget`); loops
  nested in an expanded loop were paid for with it.

`@unroll` and `@rolled` on the loop (SPEC-v2 §7.2) override the rules: `@unroll` expands
whenever the bounds are literal (still at most `maxForced` iterations), `@rolled` never
expands.

Owner: optimizer. Only decides *whether* to expand; the expansion itself is in `Lower`
and does not depend on this module (a wrong estimate changes speed, never meaning).
-/

namespace Clever.Flow.ExpandCost

open Clever.Core

/-- At most this many iterations are expanded (the old fixed limit). -/
def maxTrips : Nat := 16
/-- `@unroll` expands loops of at most this many iterations. -/
def maxForced : Nat := 64
/-- A body above this estimate is expanded only for a strong gain. -/
def maxBody : Nat := 300
/-- A body up to this estimate is expanded even when the copies gain no constant. -/
def tinyBody : Nat := 48
/-- The estimated code a function may gain from expansion (its own loops; an `inline fun`
has its own budget and is counted at its size where it is called). -/
def funcBudget : Nat := 12000

/-- What the source says about one loop (SPEC-v2 §7.2). -/
inductive Hint where
  | unroll | rolled
  deriving Repr, BEq, Inhabited

/-- The literal bounds of a range, if both are literals. -/
def litBounds : Expr → Expr → Option (Nat × Nat)
  | .lit _ a, .lit _ b => some (a, b)
  | _, _ => none

mutual
/-- Estimated size of `e`; `callee f` is the size of `inline fun f` (0 for any other). -/
partial def exprCost (callee : String → Nat) : Expr → Nat
  | .lit .. | .boolLit .. | .unit _ | .var .. | .const .. | .unreachable _ | .unwrapFail .. => 0
  | .unary _ _ a | .cast _ _ a | .field _ a .. | .variantField _ a .. => 1 + exprCost callee a
  | .arrayRepeat _ a n => n + exprCost callee a
  | .binary _ _ _ a b => 1 + exprCost callee a + exprCost callee b
  | .index _ _ a i _ => 2 + exprCost callee a + exprCost callee i
  | .intrinsic _ _ as | .prim _ _ as => 1 + sumE callee as
  | .record _ _ as | .arrayLit _ as | .tuple _ as | .construct _ _ as => as.length + sumE callee as
  | .call _ _ f args => 1 + callee f + args.foldl (fun n a => n + argCost callee a) 0
  | .ite _ c t e => 1 + exprCost callee c + exprCost callee t + exprCost callee e
  | .block _ ss r => stmtsCost callee ss + exprCost callee r
  | .ofPlace _ p => 1 + placeCost callee p
  | .sliceOp _ _ _ ps as _ => 2 + ps.foldl (fun n p => n + placeCost callee p) 0 + sumE callee as
  | .cases _ s arms d =>
    1 + exprCost callee s + arms.foldl (fun n a => n + exprCost callee a.body) 0 +
      (d.map (exprCost callee)).getD 0

partial def sumE (callee : String → Nat) (es : List Expr) : Nat :=
  es.foldl (fun n e => n + exprCost callee e) 0

partial def argCost (callee : String → Nat) : CallArg → Nat
  | .val e | .refTemp e => exprCost callee e
  | .ref p | .refMut p => placeCost callee p

partial def placeCost (callee : String → Nat) : Place → Nat
  | .var .. | .const .. => 0
  | .index _ _ b i _ => 2 + placeCost callee b + exprCost callee i
  | .field _ b .. => placeCost callee b
  | .variantField _ b _ _ => placeCost callee b
  | .sub _ _ b o n _ | .records _ _ b o n _ =>
    2 + placeCost callee b + exprCost callee o + exprCost callee n

partial def stmtCost (callee : String → Nat) : Stmt → Nat
  | .let _ _ _ _ e | .ret _ e | .expr _ e | .letTuple _ _ e => exprCost callee e
  | .assign _ p v => 1 + placeCost callee p + exprCost callee v
  | .forRange _ _ _ lo hi body =>
    let trips := match litBounds lo hi with
      | some (a, b) => if b - a ≤ maxTrips then max 1 (b - a) else 1
      | none => 1
    2 + exprCost callee lo + exprCost callee hi + trips * stmtsCost callee body
  | .forChunks _ _ _ _ body => 4 + stmtsCost callee body
  | .while _ c m body =>
    2 + exprCost callee c + ((m.map (exprCost callee)).getD 0) + stmtsCost callee body
  | .brk _ => 1

partial def stmtsCost (callee : String → Nat) (ss : List Stmt) : Nat :=
  ss.foldl (fun n s => n + stmtCost callee s) 0
end

/-- How much the copies gain from a constant loop variable (`Uses.of`). -/
inductive Gain where
  /-- The variable (or a value computed from it) is not used where a constant helps. -/
  | none
  /-- Only as an offset into borrowed memory, a slice bound or a condition: the copies save
  an addition or a branch each, little against a large body. -/
  | weak
  /-- As an index into a `const` table (the element becomes a constant), into an array the
  function owns (scalar replacement), as a plain argument of a call (an `inline fun`
  may index or branch on it), as the length of a view or a bound of a nested loop (the
  loops over it get a known trip count). -/
  | strong
  deriving Repr, BEq, Inhabited

def Gain.rank : Gain → Nat | .none => 0 | .weak => 1 | .strong => 2

def Gain.max (a b : Gain) : Gain := if a.rank ≥ b.rank then a else b

mutual
/-- Does a name of `vs` occur in `e`? -/
partial def mentions (vs : List String) (e : Expr) : Bool := match e with
  | .var _ n .. => vs.contains n
  | .lit .. | .boolLit .. | .unit _ | .const .. | .unreachable _ | .unwrapFail .. => false
  | .unary _ _ a | .cast _ _ a | .field _ a .. | .variantField _ a .. | .arrayRepeat _ a _ =>
    mentions vs a
  | .binary _ _ _ a b | .index _ _ a b _ => mentions vs a || mentions vs b
  | .intrinsic _ _ as | .prim _ _ as | .record _ _ as | .arrayLit _ as | .tuple _ as
  | .construct _ _ as => as.any (mentions vs)
  | .call _ _ _ args => args.any fun
    | .val e | .refTemp e => mentions vs e
    | .ref p | .refMut p => placeMentions vs p
  | .ite _ c t e => mentions vs c || mentions vs t || mentions vs e
  | .block _ ss r => ss.any (stmtMentions vs) || mentions vs r
  | .ofPlace _ p => placeMentions vs p
  | .sliceOp _ _ _ ps as _ => ps.any (placeMentions vs) || as.any (mentions vs)
  | .cases _ s arms d => mentions vs s || arms.any (mentions vs ·.body) || d.any (mentions vs)

partial def placeMentions (vs : List String) : Place → Bool
  | .var .. | .const .. => false
  | .index _ _ b i _ => placeMentions vs b || mentions vs i
  | .field _ b .. => placeMentions vs b
  | .variantField _ b _ _ => placeMentions vs b
  | .sub _ _ b o n _ | .records _ _ b o n _ => placeMentions vs b || mentions vs o || mentions vs n

partial def stmtMentions (vs : List String) : Stmt → Bool
  | .let _ _ _ _ e | .ret _ e | .expr _ e | .letTuple _ _ e => mentions vs e
  | .assign _ p e => placeMentions vs p || mentions vs e
  | .forRange _ _ _ lo hi body => mentions vs lo || mentions vs hi || body.any (stmtMentions vs)
  | .forChunks _ _ _ srcs body => srcs.any (placeMentions vs ·.src) || body.any (stmtMentions vs)
  | .while _ c m body => mentions vs c || m.any (mentions vs) || body.any (stmtMentions vs)
  | .brk _ => false
end

/-- Is `e` a constant once the names `vs` are: arithmetic on them and on literals? -/
partial def constGiven (vs : List String) : Expr → Bool
  | .var _ n .. => vs.contains n
  | .lit .. | .boolLit .. | .const .. => true
  | .unary _ _ a | .cast _ _ a => constGiven vs a
  | .binary _ _ _ a b => constGiven vs a && constGiven vs b
  | .ite _ c t e => constGiven vs c && constGiven vs t && constGiven vs e
  | .block _ [] r => constGiven vs r
  | _ => false

/-- Does `e` become a constant in the copies, and is it one only because of `vs`? -/
def derived (vs : List String) (e : Expr) : Bool := constGiven vs e && mentions vs e

/-- Is the root of the place a `const` or a variable the function owns (not a borrow)? -/
def ownedRoot (p : Place) : Bool := p.isConstRoot || p.rootMode == .own

def ownedArr : Expr → Bool
  | .const .. => true
  | .var _ _ m => m == .own
  | _ => false

mutual
/-- The gain of `vs` (the loop variable and the values computed from it) in `e`.
`isInline f` holds when `f` is an `inline fun` whose body will see the constant copy of
the argument; passing a loop variable to a non-inline function gains nothing from unrolling. -/
partial def exprGain (isInline : String → Bool) (vs : List String) (e : Expr) : Gain := match e with
  | .lit .. | .boolLit .. | .unit _ | .var .. | .const .. | .unreachable _ | .unwrapFail .. => .none
  | .unary _ _ a | .cast _ _ a | .field _ a .. | .variantField _ a .. | .arrayRepeat _ a _ =>
    exprGain isInline vs a
  | .binary _ _ _ a b => (exprGain isInline vs a).max (exprGain isInline vs b)
  | .index _ _ a i _ =>
    let here := if derived vs i && ownedArr a then Gain.strong
      else if mentions vs i then .weak else .none
    here.max ((exprGain isInline vs a).max (exprGain isInline vs i))
  | .intrinsic _ _ as | .prim _ _ as | .record _ _ as | .arrayLit _ as | .tuple _ as
  | .construct _ _ as => gains isInline vs as
  | .call _ _ f args => args.foldl (fun g a => g.max (match a with
    | .val e | .refTemp e =>
      (if derived vs e && isInline f then Gain.strong else .none).max (exprGain isInline vs e)
    | .ref p | .refMut p => placeGain isInline vs p)) .none
  | .ite _ c t e =>
    let here := if mentions vs c then Gain.weak else .none
    here.max ((exprGain isInline vs c).max ((exprGain isInline vs t).max (exprGain isInline vs e)))
  | .block _ ss r => (stmtsGain isInline vs ss).max (exprGain isInline vs r)
  | .ofPlace _ p => placeGain isInline vs p
  | .sliceOp _ _ _ ps as _ =>
    let here := if as.any (mentions vs) then Gain.weak else .none
    ps.foldl (fun g p => g.max (placeGain isInline vs p)) (here.max (gains isInline vs as))
  | .cases _ s arms d =>
    arms.foldl (fun g a => g.max (exprGain isInline vs a.body))
      ((exprGain isInline vs s).max ((d.map (exprGain isInline vs)).getD .none))

partial def gains (isInline : String → Bool) (vs : List String) (es : List Expr) : Gain :=
  es.foldl (fun g e => g.max (exprGain isInline vs e)) .none

partial def placeGain (isInline : String → Bool) (vs : List String) (p : Place) : Gain := match p with
  | .var .. | .const .. => .none
  | .index _ _ b i _ =>
    let here := if derived vs i && ownedRoot b then Gain.strong
      else if mentions vs i then .weak else .none
    here.max ((placeGain isInline vs b).max (exprGain isInline vs i))
  | .field _ b .. => placeGain isInline vs b
  | .variantField _ b _ _ => placeGain isInline vs b
  | .sub _ _ b o n _ | .records _ _ b o n _ =>
    -- a constant length fixes the trip count of the loops over the view
    let here := if derived vs n then Gain.strong
      else if mentions vs o || mentions vs n then .weak else .none
    here.max ((placeGain isInline vs b).max ((exprGain isInline vs o).max (exprGain isInline vs n)))

partial def stmtsGain (isInline : String → Bool) (vs : List String) (ss : List Stmt) : Gain :=
  ss.foldl (fun g s => g.max (match s with
    | .let _ _ _ _ e | .ret _ e | .expr _ e | .letTuple _ _ e => exprGain isInline vs e
    | .assign _ p e => (placeGain isInline vs p).max (exprGain isInline vs e)
    | .forRange _ _ _ lo hi body =>
      -- constant bounds give the nested loop a known trip count
      (if (derived vs lo || derived vs hi) && constGiven vs lo && constGiven vs hi then Gain.strong
       else if mentions vs lo || mentions vs hi then .weak else .none).max (stmtsGain isInline vs body)
    | .forChunks _ _ _ srcs body =>
      srcs.foldl (fun g c => g.max (placeGain isInline vs c.src)) (stmtsGain isInline vs body)
    | .while _ c m body =>
      (if mentions vs c || m.any (mentions vs) then Gain.weak else .none).max (stmtsGain isInline vs body)
    | .brk _ => .none)) .none
end

mutual
/-- `vs` and every name a `val` in `ss` binds to a value `derived` from them (in program
order: a binding only sees the ones before it). A `var` is never added: it may be
assigned a value that is not constant. -/
partial def taintStmts (vs : List String) (ss : List Stmt) : List String :=
  ss.foldl (fun vs s => match s with
    | .let _ n _ m e =>
      let vs := taintExpr vs e
      if !m && derived vs e && !vs.contains n then n :: vs else vs
    | .letTuple _ _ e => taintExpr vs e
    | .assign _ _ e => taintExpr vs e
    | .ret _ e | .expr _ e => taintExpr vs e
    | .forRange _ _ _ _ _ body | .forChunks _ _ _ _ body | .while _ _ _ body =>
      taintStmts vs body
    | .brk _ => vs) vs

partial def taintExpr (vs : List String) : Expr → List String
  | .block _ ss r => taintExpr (taintStmts vs ss) r
  | .ite _ _ t e => taintExpr (taintExpr vs t) e
  | _ => vs
end

/-- The gain of expanding a loop over `v` with body `body`. -/
def gainOf (v : String) (body : List Stmt) (isInline : String → Bool := fun _ => false) : Gain :=
  stmtsGain isInline (taintStmts [v] body) body

/-- Cap on the estimated size of a non-inline callee: small struct/scalar helpers are often
auto-inlined later by `Optimize.inlineBody` (up to 180 instructions), and large non-inlined
calls (ray intersection, heavy helpers) still dominate loop overhead so unrolling around them
for a weak gain only multiplies register pressure and code size. -/
def nonInlineCap : Nat := 48

/-- The size of every `inline fun`, callees first; a cycle (rejected elsewhere) counts as 0.
The functions on the walk's path are a set threaded through it (a path's list, or a set
copied per call, is quadratic on a long chain of calls). -/
partial def inlineCosts (p : Program) : Std.HashMap String Nat :=
  let byName : Std.HashMap String Func := p.funcs.foldl (fun m f => m.insert f.name f) {}
  let rec go (st : Std.HashMap String Nat × Std.HashSet String) (n : String) :
      Std.HashMap String Nat × Std.HashSet String :=
    if st.1.contains n then st else
      match byName.get? n with
      | some f =>
        if !f.isInline || st.2.contains n then st else
        match f.body with
        | none => st
        | some b =>
          -- callees first, so that `exprCost` can read them from the memo
          let (memo, vis) := b.callees.foldl go (st.1, st.2.insert n)
          let c := exprCost (fun g => (memo.get? g).getD 0) b
          (memo.insert n c, vis.erase n)
      | none => st
  (p.funcs.foldl (fun st f => if f.isInline then go st f.name else st) ({}, {})).1

/-- Estimated size of every module function when called from a loop: `inline fun`s get their
full inlined cost, while non-inline functions are capped at `nonInlineCap`. -/
partial def callCosts (p : Program) : Std.HashMap String Nat :=
  let byName : Std.HashMap String Func := p.funcs.foldl (fun m f => m.insert f.name f) {}
  let rec go (st : Std.HashMap String Nat × Std.HashSet String) (n : String) :
      Std.HashMap String Nat × Std.HashSet String :=
    if st.1.contains n then st else
      match byName.get? n with
      | some f =>
        if st.2.contains n then st else
        match f.body with
        | none => st
        | some b =>
          let (memo, vis) := b.callees.foldl go (st.1, st.2.insert n)
          let raw := exprCost (fun g => (memo.get? g).getD 0) b
          let c := if f.isInline then raw else min nonInlineCap raw
          (memo.insert n c, vis.erase n)
      | none => st
  (p.funcs.foldl (fun st f => go st f.name) ({}, {})).1

/-- Expand this loop? `trips` iterations, `body` its estimated size, `gain` what constant
copies of the variable gain (`gainOf`), `left` the function's remaining budget. -/
def decide (hint : Option Hint) (trips body : Nat) (gain : Gain) (left : Nat) : Bool :=
  match hint with
  | some .rolled => false
  | some .unroll => trips ≤ maxForced
  | none =>
    trips ≤ maxTrips && trips * body ≤ left &&
      (body ≤ tinyBody || (body ≤ maxBody && gain != .none) || gain == .strong)

end Clever.Flow.ExpandCost
