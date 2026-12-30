import Clever.Flow.Cache
import Clever.Flow.Lower

/-!
# Clever.Flow.Relower — `Lower` again after an edit

Without the optimizer (`--dev`), `Lower` makes the Flow of a Core function from that function, the
signatures and clauses of the others, the types and constants, and three tables of the whole
program: the heap types (`Lower.heapTables`), the names of the `Bytes` literals
(`Lower.bytesLiterals`) and whether anything uses the heap. `Base` keeps the finished module of
the last build with those tables and where each function went. `again` lowers the functions an
edit changed (`Core.Checked.again`: bodies and effects alone differ) and puts them in the place of
the old ones: trap sites and literals are numbered in program order, so those after an edit may
have to be renumbered.

The module is the one a build of the whole program makes, to the last number. Where a changed
function says anything else to those tables than it did, the answer is `none` and the caller
lowers everything; so it does for an error. `CLEVER_INCR_VERIFY=1` (`Pkg.Build`) lowers the whole
program too and compares.
-/

namespace Clever.Flow.Relower
open Clever.Flow.Lower

/-- A finished module (`Driver.finishStage`, without the optimizer). -/
structure Base where
  module : Module
  /-- Where each Core function is: `placed.funcs` counts its functions in `module` (see `of`). -/
  placed : Array Placed
  /-- The entries of `placed` that hold the functions of several `suspend` functions. -/
  suspended : Std.HashSet Nat
  heapTb : HeapEnum.Tables
  /-- The `Bytes` literals of the functions that have any, by the function's index. -/
  lits : Array (Nat × List (List Nat))
  /-- The settings `Lower` read (`settings`). -/
  key : String
  deriving Inhabited

/-- What of the settings the Flow depends on. -/
def settings (debugLines : Bool) (seed : Nat) : String := s!"{debugLines} {seed}"

private def ofFunc (p : Core.Program) (f : Core.Func) : Core.Program := { p with funcs := [f] }

/-- The types `f` gives `heapTables`, in order: those that add nothing to them are left out. -/
private def heapSeeds (p : Core.Program) (f : Core.Func) : List Core.Ty :=
  (Lower.mentionedTypes (ofFunc p f)).filter fun t =>
    let (heap, cells) := HeapEnum.collectTypes p.recordEnv [t]
    !(heap.isEmpty && cells.isEmpty)

/-- The first occurrences in `all`, in order (as `Lower.bytesLiterals`). -/
private def firstOf (all : List (List Nat)) : List (List Nat) :=
  (all.foldl (fun (seen, out) bs =>
    if seen.contains bs then (seen, out) else (seen.insert bs, out.push bs))
    ((∅ : Std.HashSet (List Nat)), (#[] : Array (List Nat)))).2.toList

/-- `xs` with the data segments named by `sym`. -/
private partial def renameData (sym : String → String) (xs : List Inst) : List Inst :=
  xs.map fun
    | .dataAddr d n => .dataAddr d (sym n)
    | .block l b => .block l (renameData sym b)
    | .loop l b => .loop l (renameData sym b)
    | .ite c t e => .ite c (renameData sym t) (renameData sym e)
    | .switch x w arms d =>
      .switch x w (arms.map fun (ks, b) => (ks, renameData sym b)) (renameData sym d)
    | i => i

/-- What the next build of `p` can start from, `m` being the finished module of the functions
`placed` says. `none`: a program with a pass of `Lower` over every function (locks, a stack
limit, `@musttail`), or whose module is not the functions in their order. -/
def of (p : Core.Program) (m : Module) (placed : Array Placed) (key : String) : Option Base := do
  if p.stackLimit.isSome || m.funcs.any (·.musttail) then none
  if p.funcs.any (·.name.startsWith "clv$locked$") then none
  unless placed.size == p.funcs.length do none
  let mfuncs := m.funcs.toArray
  let start : Std.HashMap String Nat := mfuncs.foldl (fun h g => h.insert g.name h.size) {}
  unless start.size == mfuncs.size do none
  -- The functions of a Core function are next to each other, and in the program's order. What
  -- `Coro.run` made of the `suspend` functions between two others, from their own Flow and the
  -- signatures of the rest, goes to the first of them (and what follows them all to the last).
  let mut out : Array Placed := Array.mkEmpty placed.size
  let mut suspended : Std.HashSet Nat := {}
  let mut at_ := 0
  let mut open_ : Option Nat := none
  for (q, f) in placed.zip p.funcs.toArray do
    unless q.name == f.name do none
    if f.isSuspend && !f.isExtern then
      if open_.isNone then
        open_ := some out.size
        suspended := suspended.insert out.size
      out := out.push { q with funcs := 0 }
      continue
    if q.funcs > 0 then
      let a ← start[callTarget p.recordEnv f]?
      if let some k := open_ then
        unless a ≥ at_ do none
        out := out.modify k ({ · with funcs := a - at_ })
      else unless a == at_ do none
      open_ := none
      at_ := a + q.funcs
    out := out.push q
  unless at_ ≤ mfuncs.size do none
  let lits := (Par.parMap (fun f => bytesLiterals (ofFunc p f)) p.funcs.toArray (minChunk := 64)).zipIdx.filterMap
    fun (l, i) => if l.isEmpty then none else some (i, l)
  pure { module := m, placed := out, suspended, heapTb := heapTables p, lits, key }

/-- The trap sites `sites` of the functions `placed`, with `real` applied to the places of those of
which `moved` holds (of the others, whose lines are a prelude's, they are already right). -/
def place (placed : Array Placed) (sites : Array Site) (moved : String → Bool) (real : Pos → Pos) :
    Array Site := Id.run do
  let mut out := sites
  for q in placed do
    if q.sites > 0 && moved q.name then
      for k in [q.base:q.base + q.sites] do
        out := out.modify k fun s => { s with pos := real s.pos }
  return out

/-- `b` with a place for each function of `p` that `b` was made without: no Flow functions yet, and
no trap sites. -/
def Base.withPlaces (b : Base) (p : Core.Program) : Option Base := do
  if b.placed.size == p.funcs.length then return b
  let had : Std.HashSet String := b.placed.foldl (fun h q => h.insert q.name) {}
  let mut placed : Array Placed := Array.mkEmpty p.funcs.length
  -- where each entry of `b` goes
  let mut at_ : Array Nat := Array.mkEmpty b.placed.size
  let mut site := 0
  for f in p.funcs do
    if had.contains f.name then
      let q ← b.placed[at_.size]?
      unless q.name == f.name do none
      at_ := at_.push placed.size
      placed := placed.push q
      site := max site (q.base + q.sites)
    else placed := placed.push { name := f.name, funcs := 0, base := site, sites := 0 }
  unless at_.size == b.placed.size do none
  pure { b with
    placed
    suspended := b.suspended.fold (fun h i => h.insert (at_[i]?.getD i)) {}
    lits := b.lits.map fun (i, l) => (at_[i]?.getD i, l) }

/-- Does `t` name one of the types `ns`? -/
private partial def names (ns : Std.HashSet String) : Core.Ty → Bool
  | .record n => ns.contains n
  | .adt n as => ns.contains n || as.any (names ns)
  | .array e _ | .slice e | .buf e => names ns e
  | .tuple ts => ts.any (names ns)
  | _ => false

/-- The finished module of `p`, which is the program `b` was made from with the functions
`changed` (each as it was and is; a new one is what it was) and other definitions of the types
`retyped`, and where its trap sites are; see the module comment. -/
def again (b : Base) (p : Core.Program) (changed : List (Core.Func × Core.Func))
    (retyped : Std.HashSet String) (debugLines : Bool) (seed : Nat) : Option (Module × Array Placed) := do
  unless b.key == settings debugLines seed do none
  let env := p.recordEnv
  let had : Std.HashSet String := b.placed.foldl (fun h q => h.insert q.name) {}
  let b ← b.withPlaces p
  -- the functions that drop and share a heap value are made from its type
  if (b.heapTb.heap ++ b.heapTb.cells).any (names retyped) then none
  let (new, changed') := changed.partition fun (_, f) => !had.contains f.name
  for (_, f) in new do
    if f.isSuspend || f.isExtern then none
    unless (secretFuncs (ofFunc p f)).isEmpty do none
    if usesHeap (ofFunc p f) && !usesHeap { p with funcs := p.funcs.filter (had.contains ·.name) } then none
  -- (the order of the types is that of their first uses)
  if new.any fun (_, f) => !(heapSeeds p f).isEmpty then
    let tb := heapTables p
    unless tb.heap == b.heapTb.heap && tb.cells == b.heapTb.cells do none
  -- the same words to the tables of the whole program
  for (f₀, f) in changed' do
    if f.isSuspend || f.isExtern then none
    unless heapSeeds p f₀ == heapSeeds p f do none
    unless usesHeap (ofFunc p f₀) == usesHeap (ofFunc p f) do none
    unless (secretFuncs (ofFunc p f₀)).isEmpty == (secretFuncs (ofFunc p f)).isEmpty do none
  let index : Std.HashMap String Nat := b.placed.foldl (fun h q => h.insert q.name h.size) {}
  unless index.size == b.placed.size do none
  let news ← changed.mapM fun (_, f) => (index[f.name]?).map (·, f)
  let newLits := news.map fun (i, f) => (i, bytesLiterals (ofFunc p f))
  let oldLits : Std.HashMap Nat (List (List Nat)) := Std.HashMap.ofList b.lits.toList
  let name (k : Nat) : String := s!"clv$bytes{k}"
  let all := firstOf (b.lits.toList.flatMap (·.2))
  let oldNames := all.zipIdx.map fun (bs, k) => (bs, name k)
  let sameLits := newLits.all fun (i, l) => oldLits.getD i [] == l
  -- the literals now, with their names, and the new name of each that has another
  let (names, renamed) : List (List Nat × String) × Std.HashMap String String :=
    if sameLits then (oldNames, {}) else Id.run do
      let mut per := oldLits
      for (i, l) in newLits do per := per.insert i l
      let now := (firstOf ((per.toArray.qsort (·.1 < ·.1)).toList.flatMap (·.2))).zipIdx.map
        fun (bs, k) => (bs, name k)
      let was : Std.HashMap (List Nat) String := Std.HashMap.ofList oldNames
      return (now, now.foldl (fun h (bs, n) => match was[bs]? with
        | some n₀ => if n₀ == n then h else h.insert n₀ n
        | none => h) {})
  let ctx : Ctx := {
    env, unroll := false, unrollInnermost := false, assumes := false, proven := [], debugLines
    funcs := p.funcs.foldl (fun m f => m.insert f.name f) {}
    consts := p.consts.foldl (fun m c => m.insert c.name c) {}
    lits := names
    litNames := Std.HashMap.ofList names
    heapTb := { b.heapTb with env } }
  -- the changed functions, their sites numbered from 0
  let mut fresh : Std.HashMap Nat (List Func × Array Site) := {}
  for (i, f) in news do
    let (none, rs) ← (lowerOne ctx f).toOption | none
    let (fs, sites) := rs.foldl (fun (fs, sites) (g, _, thunks, own) =>
      let sh (g : Func) : Func := { g with body := mapSites (sites.size + ·) g.body }
      (fs ++ sh g :: thunks.map sh, sites ++ own)) (([] : List Func), (#[] : Array Site))
    fresh := fresh.insert i (fs, sites)
  let mfuncs := b.module.funcs.toArray
  let hasLits : Std.HashSet Nat := b.lits.foldl (fun h (i, _) => h.insert i) {}
  let atomics (fs : List Func) : List String :=
    fs.flatMap fun g => (Atomic.calledNames g.body).filter (·.startsWith Atomic.prefix_)
  -- the pieces of the module: functions, by how far their sites move and whether their literals
  -- may have other names
  let mut pieces : Array (Nat × Nat × Int × Bool) := #[]
  let mut placedFuncs : Array (Array Func) := #[]
  let mut sites : Array Site := #[]
  let mut placed : Array Placed := Array.mkEmpty b.placed.size
  let mut at_ := 0
  let mut checked : Std.HashSet String := {}
  let mut from_ := 0
  let push (pieces : Array (Nat × Nat × Int × Bool)) (a n : Nat) (d : Int) (l : Bool) :=
    if n == 0 || (d == 0 && !l) then pieces else pieces.push (a, n, d, l)
  let mut moved : Int := 0
  let oldSites := b.module.sites
  let mut out : Array Func := Array.mkEmpty mfuncs.size
  let mut starts : Array Nat := #[]
  for h : i in [:b.placed.size] do
    let q := b.placed[i]
    if let some (fs, own) := fresh[i]? then
      unless atomics (mfuncs.extract at_ (at_ + q.funcs)).toList == atomics fs do none
      sites := sites ++ oldSites.extract from_ q.base
      from_ := q.base + q.sites
      for g in fs do
        checked := checked.insert g.name
        out := out.push { g with body := mapSites (sites.size + ·) g.body }
      placed := placed.push { q with funcs := fs.length, base := sites.size, sites := own.size }
      sites := sites ++ own
      moved := moved + own.size - q.sites
    else
      placed := placed.push { q with base := ((q.base : Int) + moved).toNat }
      let l := !renamed.isEmpty && (hasLits.contains i || b.suspended.contains i)
      pieces := push pieces out.size q.funcs moved l
      for j in [at_:at_ + q.funcs] do
        if let some g := mfuncs[j]? then out := out.push g
    at_ := at_ + q.funcs
  -- the helpers after them
  pieces := push pieces out.size (mfuncs.size - at_) moved !renamed.isEmpty
  out := out ++ mfuncs.extract at_ mfuncs.size
  sites := sites ++ oldSites.extract from_ oldSites.size
  let todo := pieces.flatMap fun (a, n, d, l) => (Array.range n).map fun j => (a + j, d, l)
  let was := out
  let shifted := Par.parMap (fun ((j, d, l) : Nat × Int × Bool) =>
    let g := was[j]?.getD default
    let body := if d == 0 then g.body else mapSites (fun k => ((k : Int) + d).toNat) g.body
    if !l then (j, { g with body }) else
      -- (the local that holds a segment's address has its name: `Lower.dataPtr`)
      let sym := fun n => renamed.getD n n
      (j, { g with body := renameData sym body, locals := g.locals.map fun x => { x with name := sym x.name } }))
    todo (minChunk := 32)
  for (j, g) in shifted do out := out.set! j g
  let datas ← if sameLits then some b.module.datas else do
    let isLit (d : DataSeg) : Bool := d.name.startsWith "clv$bytes"
    let had : Std.HashMap String DataSeg :=
      b.module.datas.foldl (fun h d => if isLit d then h.insert d.name d else h) {}
    let was : Std.HashMap (List Nat) String := Std.HashMap.ofList oldNames
    let segs := names.map fun (bs, n) => match was[bs]?.bind (had[·]?) with
      | some d => { d with name := n }
      | none => Heap.litData n bs
    -- after the block of empty values
    let (before, after) := b.module.datas.span (·.name != Heap.emptySeg)
    let e :: after := after | none
    some (before ++ e :: segs ++ after.dropWhile isLit)
  let m : Module := { b.module with funcs := out.toList, sites, datas }
  pure (← (Cache.legalizeC checked m).toOption, placed)

/-- Where `a` and `b` differ first, for `CLEVER_INCR_VERIFY=1`; `none`: they are the same. -/
def differ? (a b : Module) : Option String := Id.run do
  if a == b then return none
  for (f, g) in a.funcs.zip b.funcs do
    unless f == g do return some s!"function {f.name} / {g.name}"
  if a.funcs.length != b.funcs.length then return some s!"{a.funcs.length} / {b.funcs.length} functions"
  for (d, e) in a.datas.zip b.datas do
    unless d == e do return some s!"data {d.name} / {e.name}"
  if a.datas.length != b.datas.length then return some s!"{a.datas.length} / {b.datas.length} data segments"
  for (s, k) in a.sites.zipIdx do
    unless b.sites[k]? == some s do return some s!"trap site {k} at {s.pos.line}"
  return some "imports, sites or settings"

end Clever.Flow.Relower
