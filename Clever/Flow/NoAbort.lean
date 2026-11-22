import Clever.Core.Core
import Clever.Flow.IR
import Clever.Flow.CallGraph

/-!
# Clever.Flow.NoAbort — the `@noabort` obligation (SPEC-v3 §4.3)

`@noabort` on a function is an obligation: after the v2 checks engine has run (with the
proof manifest, when one is given), the function and everything it calls must have **no
remaining trap site**. It is evaluated on the optimized, legalized Flow module of the
target, so it sees exactly the checks the emitted code keeps: every site the linear engine,
the interval pass or a proven `ensures` removed is gone, every other one is counted.

Reachability follows the module's direct calls from the function's Flow entry points (the
function itself and, for a function with `requires`, its body `f$impl`; a callee that was
inlined contributes its sites to the caller's body). The obligation does not cover
resource traps (`out of memory`, `stack overflow`), `boundary` traps, or traps inside host
externs and capability members: those are counted separately (`allocates`, `check points`,
`host calls`), and `@noabort(strict)` requires all three counts to be zero.

`check points` counts the `boundary` traps and the reachable functions of recursive
strongly connected components of the call graph (SPEC-v3 §2.5: each is a stack check point;
`decreases` bounds termination, not depth, so a recursive function's stack is not bounded
at compile time). An export's own entry is not counted. No backend emits stack checks yet
(SPEC-v3 §2.5 is not built), so under plain `@noabort` a deep recursion overflows the real
stack; strict rules it out.

Owner: `effects`.
-/

namespace Clever.Flow.NoAbort

/-- One remaining trap site: the Flow function it is in, its reason and its `Site`. -/
structure SiteRef where
  func   : String
  reason : TrapReason
  info   : Site
  deriving Inhabited

/-- What a function can reach. -/
structure Reach where
  sites      : List SiteRef := []
  /-- resource traps (`out of memory`) and allocation instructions -/
  allocates  : Bool := false
  /-- boundary and stack check points -/
  checkPoints : Nat := 0
  /-- calls of host externs (and capability members in host mode) -/
  hostCalls  : Nat := 0
  /-- the Flow functions reached, in the order they were visited -/
  funcs      : List String := []
  deriving Inhabited

/-- Is this trap reason excluded from the plain `@noabort` obligation (resource and boundary traps)? -/
def excluded : TrapReason → Bool
  | .outOfMemory | .boundary => true
  | _ => false

mutual
partial def scan (m : Module) (fn : String) (acc : Reach × List String) :
    List Inst → Reach × List String × List String
  | [] => (acc.1, acc.2, [])
  | i :: rest =>
    let (r, seen) := acc
    let (r, seen, next) : Reach × List String × List String := match i with
      | .trap .outOfMemory _ => ({ r with allocates := true }, seen, [])
      | .trap .boundary _ => ({ r with checkPoints := r.checkPoints + 1 }, seen, [])
      | .trap reason site =>
        if excluded reason then (r, seen, [])
        else
          let info := (m.sites[site]?).getD {}
          ({ r with sites := r.sites ++ [{ func := fn, reason, info }] }, seen, [])
      | .call .extern _ _ _ => ({ r with hostCalls := r.hostCalls + 1 }, seen, [])
      | .halloc .. | .hrealloc .. => ({ r with allocates := true }, seen, [])
      | .call .direct _ callee _ => (r, seen, [callee])
      | .par callee _ _ => (r, seen, [callee])
      | .block _ b | .loop _ b =>
        let (r, seen, n) := scan m fn (r, seen) b
        (r, seen, n)
      | .ite _ t e =>
        let (r, seen, n1) := scan m fn (r, seen) t
        let (r, seen, n2) := scan m fn (r, seen) e
        (r, seen, n1 ++ n2)
      | _ => (r, seen, [])
    let (r, seen, more) := scan m fn (r, seen) rest
    (r, seen, next ++ more)
end

/-- Everything reachable from the Flow functions `roots`. -/
partial def reach (m : Module) (roots : List String) : Reach :=
  go roots [] {}
where
  go : List String → List String → Reach → Reach
    | [], _, r => r
    | n :: work, seen, r =>
      if seen.contains n then go work seen r
      else match m.funcs.find? (·.name == n) with
        | none => go work (n :: seen) r
        | some f =>
          let (r, _, next) := scan m n (r, []) f.body
          go (work ++ next) (n :: seen) { r with funcs := r.funcs ++ [n] }

/-- The Flow entry points of Core function `f`. -/
def roots (f : Core.Func) : List String := [f.name, Core.implName f.name]

/-- One report line per `@noabort` function, and whether every obligation holds. -/
def report (core : Core.Program) (m : Module) : List String × Bool := Id.run do
  let mut lines : List String := []
  let mut ok := true
  for f in core.funcs.filter (·.noabort) do
    let r := reach m (roots f)
    let recs := CallGraph.recursive m r.funcs
    let r := { r with checkPoints := r.checkPoints + recs.length }
    let recNote := if recs.isEmpty then "" else s!"; recursive: {", ".intercalate recs}"
    let counts := s!"allocates: {if r.allocates then "yes" else "no"}, check points: {r.checkPoints}, host calls: {r.hostCalls}"
    if !r.sites.isEmpty then
      ok := false
      let sites := r.sites.map fun s =>
        let whereAt := if s.info.pos.line == 0 then "" else s!" at {s.info.pos.line}:{s.info.pos.col}"
        s!"{s.func}: {s.reason}{whereAt}"
      lines := lines ++ [s!"noabort     {f.name}: FAILED (sites {"; ".intercalate sites})"]
    else if f.noabortStrict then
      if r.allocates || r.checkPoints > 0 || r.hostCalls > 0 then
        ok := false
        lines := lines ++ [s!"noabort     {f.name}: FAILED (strict: {counts}{recNote})"]
      else
        lines := lines ++ [s!"noabort     {f.name}: noabort: proven"]
    else
      lines := lines ++
        [s!"noabort     {f.name}: noabort (excluding resource, boundary and host traps): proven ({counts})"]
  return (lines, ok)

end Clever.Flow.NoAbort
