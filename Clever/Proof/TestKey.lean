import Clever.Hash.Canon
import Clever.Hash.Fast
import Clever.Core.MapGen
import Clever.Proof.Cache

/-!
# Clever.Proof.TestKey — what a run of a test or law depends on

`clever test` runs a test, a law or an `ensures` clause in the reference interpreter. The run is a
function of the compiler, the seed, the number of inputs, and the declarations the test reaches.
`Index.key` names all of them, so a PASS stored under it (`Build.TestCache`) says what running the
test again would say.

**The closure.** From the functions a test is lowered to: every function called, from bodies,
`requires`, `ensures` and `decreases`; every constant (its value), record and enum of an expression
or type; the `models` and `@native` functions named. Trait calls are calls of the impl's functions
by now, and generic functions are their instances, so an edit of an impl is an edit of a function
of the closure. What the harness and `Flow.Lower` call without Core naming it is added
(`implicit`): the checked constructor of a value class and its invariant, the helpers that build a
generated map, the check of a `String`.

**A declaration's form** (`form`) is `Hash.Canon`'s: no positions, comments or layout, and locals
by their index, so an edit that leaves the elaborated Core of a callee as it was up to the names of
its locals leaves the key. It has every attribute of the declaration by its `Repr` (effects,
`@noabort`, secrecy labels, `@hw`, one added later). Left out is what no run reads: proofs, loop
invariants and layout hints. The tables of the program that hold for all its functions (heap and
stack limits, capabilities) are in every key.

**A proven contract is not a cutoff.** That `f` satisfies its `ensures` does not say what `f`
returns: with `ensures result >= x`, both `x` and `x + 1` are right, and a test of a caller tells
them apart. So the body of a callee is always in the key, whatever is proven of it.

**Inputs.** The edge values of generated inputs are the literals and constants of the closure
(`Index.nats`), not of the whole file: they are then named by the key, and an edit elsewhere
changes no input.

**What is never answered from a record** (`outside`): a closure that reaches the world, or code
whose behaviour is not all in Core. The interpreter has no world and models are deterministic, but
a model stands for something that is not.
-/

namespace Clever.Proof.TestKey

open Clever.Core
open Clever.Hash (W tag nat bool text ref bind list opt ty labels expr param value)

private def repr0 {α : Type} [Repr α] (x : α) : String := (reprPrec x 0).pretty (width := 1000000)

/-- The canonical form of a definition, as a run depends on it (see the module comment). -/
def form : Hash.Def → W Unit
  | .func f | .generic f => do
    tag "R.fun"
    text (repr0 { f with
      pos := {}, name := "", params := [], body := none, requires := [], ensures := [], loopInvs := []
      decreases := [], bindLabels := [], instOf := none, recGroup := [], existsProof := none
      native := none, models := none, hostSig := none })
    ref f.name
    opt f.models ref
    opt f.native ref
    list f.recGroup ref
    list f.bindLabels fun (_, l) => labels l
    list f.params fun p => do param p; labels p.labels; bind p.name
    ty f.ret
    opt f.hostSig fun (ts, r) => do list ts ty; ty r
    list f.requires fun r => do expr r.clause; text r.text; bool r.boundary
    list f.decreases expr
    opt f.body expr
    list f.ensures fun e => expr e.claim
  | .const c => do tag "R.const"; ref c.name; ty c.ty; value c.value
  | .data d => do
    tag "R.data"; text (repr0 { d with fields := [], variants := [] })
    let field (fd : FieldDef) : W Unit := do text fd.name; ty fd.ty; labels fd.labels; bool fd.boxed
    list d.fields field
    list d.variants fun v => do text v.name; nat v.discr; list v.fields field
  | .law l => do
    tag "R.law"
    list l.params fun p => do param p; labels p.labels; bind p.name
    opt l.hostParams (list · ty)
    expr l.claim

/-- The runtime's types (`Prelude/io.clvr`): whoever holds one is given the world. -/
private def worldTypes : List String :=
  ["Io", "Out", "In", "Clock", "Rng", "Fs", "Net", "Env", "Args", "Proc", "Jit", "Threads", "Domain",
    "Ports", "NativeAddon", "NativeModule"]

/-- One declaration. -/
structure Node where
  name : String
  refs : List String
  hash : String
  /-- Why a test that reaches it is always run. -/
  outside : Option String
  /-- It is a constant, and its integer; or the literals of a function. -/
  const : Bool
  nats : Unit → List Nat

structure Index where
  /-- Made when a closure reaches them: a program is mostly what no test names. -/
  nodes : Array (Thunk Node)
  byName : Std.HashMap String (List Nat)
  /-- What every key starts with. -/
  start : List String

private def outsideOf (capUses : Std.HashMap String String) (caps : Std.HashSet String) : Hash.Def → Option String
  | .func f | .generic f =>
    if f.isExtern then some s!"calls extern `{f.name}`"
    else if f.origin != .user then some s!"uses `{f.name}` of the I/O prelude"
    else if f.isSuspend then some s!"runs `suspend fun {f.name}`"
    else if f.usesUnsafe then some s!"runs the `unsafe` code of `{f.name}`"
    else (capUses[f.name]?).map fun c => s!"uses capability `{c}`"
  | .data d => if caps.contains d.name then some s!"uses `{d.name}`, a capability or its model" else none
  | _ => none

/-- The declarations of `p`; `private_`: the prefix of the functions made for one test, which are
numbered in the order of the file: a key has them without that number. `facts`: the compiler. -/
def index (facts : List String) (p : Program) (private_ : String) : Index := Id.run do
  -- `clvtest__12__3` is `clvtest__` + `__3` in its own test's key
  let resolve (n : String) : Option Hash.Ref :=
    if n.startsWith private_ then
      some (.hash (private_ ++ ((n.drop private_.length).toString.dropWhile Char.isDigit).toString))
    else none
  let caps : Std.HashSet String := (worldTypes ++ p.worldCaps ++ p.caps.flatMap (fun (c, m) => [c, m])).foldl
    (·.insert ·) {}
  let capUses : Std.HashMap String String := p.capUses.foldl (fun h u =>
    match u.all with
    | c :: _ => h.insert u.func c
    | [] => h) {}
  let node (d : Hash.Def) : Node :=
    let st := (((form d).run resolve).run {}).2
    { name := d.name, refs := st.seen.eraseDups, hash := Hash.Fast.hexBytes st.out
      outside := outsideOf capUses caps d
      const := d matches .const _
      nats := fun _ => match d with
        | .func f | .generic f => (f.codeExprs ++ f.ensures.map (·.claim)).flatMap Expr.literals
        | .const c => match c.value with
          | .uint _ n | .sint _ n => [n]
          | _ => []
        | .law l => l.claim.literals
        | .data _ => [] }
  -- (generic functions are their instances)
  let defs := (p.datas.map Hash.Def.data ++ p.consts.map Hash.Def.const ++ p.funcs.map Hash.Def.func ++
    p.laws.map Hash.Def.law).toArray
  let nodes := defs.map fun d => Thunk.mk fun _ => node d
  let mut byName : Std.HashMap String (List Nat) := {}
  for h : i in [0:defs.size] do
    byName := byName.alter defs[i].name fun o => some (i :: o.getD [])
  return { nodes, byName
           start := ["clever-test-pass v1"] ++ facts ++
             [repr0 p.heapLimit, repr0 p.stackLimit, repr0 (p.stackPoints.map ({ · with pos := {} })),
              repr0 p.caps, repr0 p.worldCaps, repr0 p.worldModels] }

/-- The map and set types in `t`. -/
private partial def mapsIn (t : Ty) : List Ty := match t with
  | .adt n as => (if n == "std$Map" || n == "std$Set" then [t] else []) ++ as.flatMap mapsIn
  | .array e _ | .slice e | .buf e => mapsIn e
  | .tuple ts => ts.flatMap mapsIn
  | _ => []

/-- The declarations in the closure of `roots`, in program order. `tys`: the types inputs are
generated at. -/
def Index.closure (ix : Index) (roots : List String) (tys : List Ty) : List Nat := Id.run do
  let implicit := "strIsUtf8" :: (tys.flatMap mapsIn).flatMap fun t =>
    match MapGen.info? t with
    | some (pre, _) => [pre ++ "set", pre ++ "add"]
    | none => []
  let typeNames := (((tys.forM ty).run fun _ => none).run {}).2.seen
  let mut seen : Std.HashSet Nat := {}
  let mut todo := (roots ++ implicit ++ typeNames).flatMap (ix.byName.getD · [])
  while !todo.isEmpty do
    let i := todo.head!
    todo := todo.tail
    if seen.contains i then continue
    seen := seen.insert i
    let some n := (ix.nodes[i]?).map (·.get) | continue
    for r in [n.name ++ "$new", n.name ++ "$$ok"] ++ n.refs do
      for j in ix.byName.getD r [] do
        unless seen.contains j do todo := j :: todo
  return seen.toArray.qsort (· < ·) |>.toList

/-- Why a test with the closure `is` is always run, where it is. -/
def Index.outside (ix : Index) (is : List Nat) : Option String :=
  is.findSome? fun i => (ix.nodes[i]?).bind (·.get.outside)

/-- The interesting numbers of the closure `is` (`Program.interestingNats` of it), at most `n`. -/
def Index.nats (ix : Index) (is : List Nat) (n : Nat) : List Nat := Id.run do
  let (consts, others) := (is.filterMap fun i => (ix.nodes[i]?).map (·.get)).partition (·.const)
  let mut seen : Std.HashSet Nat := {}
  let mut out := #[]
  for x in consts ++ others do
    for k in x.nats () do
      if out.size ≥ n then return out.toList
      unless seen.contains k do
        seen := seen.insert k
        out := out.push k
  return out.toList

/-- The key of a run: `what` says how the harness runs it (the kind, its checks, the seed). -/
def Index.key (ix : Index) (what : List String) (tys : List Ty) (is : List Nat) : String :=
  let hs := is.filterMap fun i => (ix.nodes[i]?).map (·.get.hash)
  -- (in the order of their hashes: an edit that moves declarations changes no run)
  let hs := (hs.toArray.qsort (· < ·)).toList
  (((keyOf (ix.start ++ [toString what.length] ++ what ++ [repr0 tys] ++ hs)).drop 7).toString)

end Clever.Proof.TestKey
