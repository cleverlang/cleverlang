import Clever.Flow.IR

/-!
# Clever.Flow.Linear.Invariant — candidate templates for loop invariants (SPEC-v2 §1.5)

Syntactic guesses only: which slot is the counter of a `for` loop as Lower emits it, and
which slots a loop body increments by a constant, how often per iteration. A wrong guess
cannot make a removal unsound: every candidate is kept only if the engine proves its
initiation and consecution (`Query.lean`).
-/

namespace Clever.Flow.Linear

/-- The counter and bound of Lower's `for` and `while` headers, including a
short-circuited conjunction whose first test is `i < hi`.
The fact engine checks the resulting candidates at entry and on every back edge. -/
def counterHead? (b : List Inst) : Option (LocalId × Operand) :=
  match b with
  | .bin c .uge _ (.local i) hi :: .brIf (.local c') _ :: _ => if c == c' then some (i, hi) else none
  | .bin c .ult _ (.local i) hi :: .not stop .w1 (.local c') :: .brIf (.local stop') _ :: _ =>
    if c == c' && stop == stop' then some (i, hi) else none
  | .bin c .ult _ (.local i) hi :: .ite (.local c') _ [.mov dst (.imm .w1 0)] ::
      .not stop .w1 (.local dst') :: .brIf (.local stop') _ :: _ =>
    if c == c' && dst == dst' && stop == stop' then some (i, hi) else none
  | _ => none

/-- The locals `xs` writes, at any depth: the IR's own list (`Flow.writes`), so that an
instruction it knows to write a local (`halloc`, `hrealloc`, `arenaEnter`) is never missed at a
loop head. -/
def writesOf (xs : List Inst) : List LocalId := writes xs

/-- Locals written inside nested loops of `xs`. -/
partial def writesInLoops (xs : List Inst) : List LocalId := xs.flatMap fun i => match i with
  | .loop _ b => writesOf b
  | .block _ b => writesInLoops b
  | .ite _ t e => writesInLoops t ++ writesInLoops e
  | .switch _ _ as d => as.flatMap (writesInLoops ·.2) ++ writesInLoops d
  | _ => []

/-- Moves that can reset a countdown to its value at loop entry. -/
partial def resetsOf (xs : List Inst) : List (LocalId × Operand) := xs.flatMap fun i => match i with
  | .mov d src => [(d, src)]
  | .block _ b => resetsOf b
  | .ite _ t e => resetsOf t ++ resetsOf e
  | .switch _ _ as d => as.flatMap (resetsOf ·.2) ++ resetsOf d
  | _ => []

/-- Temps of `xs` defined by adding or subtracting a literal from a local. -/
partial def deltaDefs (xs : List Inst) : List (LocalId × LocalId × Int) := xs.flatMap fun i => match i with
  | .bin t .add _ (.local x) (.imm _ k) => [(t, x, Int.ofNat k)]
  | .bin t .sub _ (.local x) (.imm _ k) => [(t, x, -Int.ofNat k)]
  | .block _ b | .loop _ b => deltaDefs b
  | .ite _ t e => deltaDefs t ++ deltaDefs e
  | .switch _ _ as d => as.flatMap (deltaDefs ·.2) ++ deltaDefs d
  | _ => []

/-- The signed change on a write of `x`, if it is an add or subtract of a literal. -/
def deltaOf (defs : List (LocalId × LocalId × Int)) (x : LocalId) : Inst → Option (Option Int)
  | .bin d .add _ (.local y) (.imm _ k) => if d == x then some (if y == x then some (Int.ofNat k) else none) else none
  | .bin d .sub _ (.local y) (.imm _ k) => if d == x then some (if y == x then some (-Int.ofNat k) else none) else none
  | .mov d (.local t) =>
    if d != x then none else
    some ((defs.find? fun (t', y, _) => t' == t && y == x).map (·.2.2))
  | i => if (writesOf [i]).contains x then some none else none

/-- `(min, max)` number of updates of `x` by exactly `k` on the paths through `xs` that
fall through, or `none` if some write of `x` is not such an update. Blocks with exits are
counted as straight-line code for the maximum and give a minimum of 0. -/
partial def updateCount (defs : List (LocalId × LocalId × Int)) (x : LocalId) (k : Int) :
    List Inst → Option (Nat × Nat)
  | [] => some (0, 0)
  | i :: rest => do
    let (a, b) ← updateCount defs x k rest
    match i with
    | .ite _ t e =>
      let (ta, tb) ← updateCount defs x k t
      let (ea, eb) ← updateCount defs x k e
      pure (a + min ta ea, b + max tb eb)
    | .switch _ _ as d =>
      -- one of the arms or the default runs
      let (da, db) ← updateCount defs x k d
      let rs ← as.mapM fun arm => updateCount defs x k arm.2
      pure (a + rs.foldl (fun m r => min m r.1) da, b + rs.foldl (fun m r => max m r.2) db)
    | .block _ body =>
      let (_, bb) ← updateCount defs x k body
      pure (a, b + bb)
    | .loop .. => pure (a, b)
    | _ =>
      match deltaOf defs x i with
      | none => pure (a, b)
      | some none => none
      | some (some k') => if k' == k then pure (a + 1, b + 1) else none

/-- The constant every write of `x` in `xs` adds, if all writes add the same signed delta. -/
partial def updateStep? (defs : List (LocalId × LocalId × Int)) (x : LocalId) (xs : List Inst) :
    Option Int :=
  let rec go : List Inst → Option (Option Int)
    | [] => some none
    | i :: rest => do
      let here : Option Int ← match i with
        | .ite _ t e => do
          let a ← go t
          let b ← go e
          match a, b with
          | some p, some q => if p == q then pure (some p) else none
          | some p, none | none, some p => pure (some p)
          | none, none => pure none
        | .switch _ _ as d => do
          let vs ← (d :: as.map (·.2)).mapM go
          match vs.filterMap id with
          | [] => pure none
          | p :: qs => if qs.all (· == p) then pure (some p) else none
        | .block _ b => go b
        | .loop _ b => go b
        | _ => match deltaOf defs x i with
          | none => pure none
          | some none => none
          | some (some k) => pure (some k)
      let there ← go rest
      match here, there with
      | some p, some q => if p == q then pure (some p) else none
      | some p, none | none, some p => pure (some p)
      | none, none => pure none
  (go xs).join

end Clever.Flow.Linear
