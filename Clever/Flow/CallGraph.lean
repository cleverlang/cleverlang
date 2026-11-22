import Clever.Flow.IR
import Std.Data.HashSet
import Std.Data.HashMap

/-!
# Clever.Flow.CallGraph — cycles of a Flow module's call graph

The direct and `par` calls of each function (the call kinds a Flow body has besides host
externs), and which functions lie on a cycle (self or mutual recursion: the members of
recursive strongly connected components, SPEC-v3 §2.5). Used by the `@noabort` obligation
(`Flow/NoAbort.lean`: each is a stack check point) and by the C printer (an `inline fun`
that is not on a cycle is `always_inline`).
-/

namespace Clever.Flow.CallGraph

/-- The direct and `par` callees of a body (the call kinds `scan` follows). -/
partial def callees : List Inst → List String
  | [] => []
  | i :: rest =>
    (match i with
      | .call .direct _ c _ => [c]
      | .par c _ _ => [c]
      | .block _ b | .loop _ b => callees b
      | .ite _ t e => callees t ++ callees e
      | _ => []) ++ callees rest

/-- Does `target` lie on a call path from the functions of `work` (`succ`: callees)? -/
partial def reaches (succ : String → List String) (target : String) :
    List String → Std.HashSet String → Bool
  | [], _ => false
  | n :: more, seen =>
    if n == target then true
    else if seen.contains n then reaches succ target more seen
    else reaches succ target (succ n ++ more) (seen.insert n)

/-- The functions of `names` on a cycle of `m`'s call graph (self or mutual recursion):
the members of recursive strongly connected components among them. One search per name,
over a callee table built once. -/
def recursive (m : Module) (names : List String) : List String :=
  if names.isEmpty then [] else
  let table : Std.HashMap String (List String) :=
    m.funcs.foldl (fun t f => t.insert f.name (callees f.body).eraseDups) {}
  let succ : String → List String := fun n => table.getD n []
  names.filter fun n => reaches succ n (succ n) {}

/-- The `inline fun`s of `m` on a cycle of its call graph. -/
def recursiveInline (m : Module) : List String :=
  recursive m ((m.funcs.filter (·.inline_)).map (·.name))

end Clever.Flow.CallGraph
