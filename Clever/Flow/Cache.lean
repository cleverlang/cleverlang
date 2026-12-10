import Clever.Flow.Optimize
import Clever.Flow.CallGraph
import Clever.Flow.Serial
import Clever.Hash.Fast
import Clever.Par

/-!
# Clever.Flow.Cache — the per-function cache of the Flow optimizer

Owner: `packages` (build system). On large programs most of `clever c` is
`Optimize.optimizeFunc` (inlining, folding, the linear fact engine, promotion, the
translation validator). `optimizeFunc` is a function of

* the function itself;
* the module's functions it may inline or ask about: everything it reaches through `call` /
  `par` (its *cone*), whole;
* the module-wide parameter analyses (`Optimize.paramSets`, `Validate.paramUse`) of those;
* the trap sites the cone references (inlining clones them), the imports and limits;
* the options and the compiler itself;
* and the length of the module's site table when it runs (new sites are appended there).

So a function's **key** is a hash of all of those except the last: the function and its
cone are hashed as a Merkle DAG over the strongly connected components of the call graph
(each component's hash covers its members' encodings and the hashes of the components it
calls), every function's encoding numbers the sites *it* references locally
(`Serial.encodeFunc`), and the compiler binary's hash and the options prefix every key. An
edit to one function changes the keys of that function and of the functions that reach it,
and nothing else; a function added elsewhere (which renumbers the module's sites) changes no
key.

An **entry** stores the optimized function with its trap sites split into two kinds: sites
of the input function (by local index) and sites the optimizer appended (by index from the
table's length when it ran). Each appended site is stored as a *derivation*: inlining copies
a site and appends the callee to its inlining chain (`Optimize.cloneSites`), so each is "site
S of function G (or appended site j) with callee C appended". Replaying an entry rebuilds the
appended sites from the current module's sites, so positions and texts (which are not in the
key) are always the current ones, and the result is exactly what `optimizeFunc` returns.

Before an entry is written it is decoded again against the same state and compared with the
function and sites `optimizeFunc` produced; an entry that does not reproduce them exactly is
not written. A function whose optimization logged an internal error is never cached.

What a hit skips: the elision log and the linear engine's log of that function (used by the
warnings and the trust report, which the cached build paths do not print).
-/

namespace Clever.Flow.Cache

open Clever.Flow
open Clever.Flow.Serial

/-- Statistics of one cached optimization. -/
structure Stats where
  funcs  : Nat := 0
  hits   : Nat := 0
  misses : Nat := 0
  stored : Nat := 0
  deriving Repr, Inhabited

/-- The trap sites `f` references, ascending: local index `i` is the `i`-th. -/
def localSites (f : Func) : Array Nat :=
  ((siteIds f.body).toArray.qsort (· < ·))

/-- Absolute site ↦ local index. -/
def localIndex (tbl : Array Nat) : Std.HashMap Nat Nat :=
  tbl.zipIdx.foldl (fun h (k, i) => h.insert k i) {}

/-- The items of `xs` in order, each once (`List.eraseDups`, linear: a function can call
thousands of others). -/
def dedupL (xs : List String) : List String :=
  (xs.foldl (fun (out, seen) x =>
    if seen.contains x then (out, seen) else (out.push x, seen.insert x))
    ((#[] : Array String), ({} : Std.HashSet String))).1.toList

/-- Tarjan: the strongly connected components of the call graph, callees before callers. -/
structure TSt where
  next    : Nat := 0
  num     : Std.HashMap String Nat := {}
  low     : Std.HashMap String Nat := {}
  stack   : List String := []
  onStack : Std.HashSet String := {}
  comps   : Array (List String) := #[]

partial def visit (succ : Std.HashMap String (List String)) (v : String) : StateM TSt Unit := do
  let n := (← get).next
  modify fun s => { s with next := n + 1, num := s.num.insert v n, low := s.low.insert v n,
                           stack := v :: s.stack, onStack := s.onStack.insert v }
  for w in succ.getD v [] do
    unless succ.contains w do continue
    match (← get).num.get? w with
    | none =>
      visit succ w
      modify fun s => { s with low := s.low.insert v (min (s.low.getD v n) (s.low.getD w n)) }
    | some k =>
      if (← get).onStack.contains w then
        modify fun s => { s with low := s.low.insert v (min (s.low.getD v n) k) }
  if (← get).low.getD v n == n then
    let s ← get
    let comp := s.stack.takeWhile (· != v)
    set { s with stack := s.stack.drop (comp.length + 1),
                 onStack := (v :: comp).foldl (·.erase ·) s.onStack,
                 comps := s.comps.push (v :: comp) }

def sccs (m : Module) : Array (List String) :=
  let succ : Std.HashMap String (List String) :=
    m.funcs.foldl (fun h f => h.insert f.name (dedupL (CallGraph.callees f))) {}
  let go : StateM TSt Unit := m.funcs.forM fun f => do
    unless (← get).num.contains f.name do visit succ f.name
  (go.run {}).2.comps

/-- Everything an optimized function is keyed by, computed once per module. -/
structure Prep where
  m      : Module
  wasm   : Bool
  opts   : Optimize.Options
  kept   : Optimize.ParamSets
  vkept  : Validate.ParamUse
  /-- Key of each function, in `m.funcs` order. -/
  keys   : Array String
  prims  : Std.HashMap String Prim
  /-- The inliners' view of `m` (`Optimize.ModIx`), built once. -/
  ix     : Optimize.ModIx

def optionsText (o : Optimize.Options) : String :=
  s!"ce={o.checkElisions} lin={o.linear} sched={o.sched} off={o.off} seed={o.seed} cap={o.inlineCap} keep={o.inlineKeep} dbg={o.debugLines} tv={o.validate}/{o.tvStrict}/{o.tvLog}"

/-- The bytes of one function for its key: its encoding with locally numbered sites, the
reason and inlining chain of each of those sites, and its parameter analyses. -/
def selfBytes (p : Optimize.ParamSets) (v : Validate.ParamUse) (sites : Array Site) (f : Func) :
    ByteArray := Id.run do
  let tbl := localSites f
  let ix := localIndex tbl
  let mut b := encodeFunc (fun k => ix.getD k 0) f
  for k in tbl do
    let s := sites[k]?.getD {}
    b := b.push (trapIdx s.reason).toUInt8
    b := pushList b s.inlinedAt pushStr
  b := pushNat b (p.kept.getD f.name 0)
  b := pushNat b (p.written.getD f.name 0)
  b := pushNat b (v.kept.getD f.name 0)
  b := pushNat b (v.written.getD f.name 0)
  return b

/-- Keys for every function of `m` (the module `optimizeFull` optimizes, after
`inlineScalars` for wasm). `compiler` identifies the compiler binary. -/
def prepare (m0 : Module) (wasm : Bool) (opts : Optimize.Options) (compiler : String) : Prep := Id.run do
  let m := if wasm then Optimize.inlineScalars m0 else m0
  let kept : Optimize.ParamSets := if opts.on "shadow" then Optimize.paramSets m else {}
  let vkept : Validate.ParamUse := if opts.validate then Validate.paramUse m else {}
  -- each function's own hash, in parallel tasks
  let fs := m.funcs.toArray
  let hs := Par.parMap (fun f => Hash.Fast.hexBytes (selfBytes kept vkept m.sites f)) fs
  let selfH : Std.HashMap String String := (fs.zip hs).foldl (fun h (f, x) => h.insert f.name x) {}
  let calls : Std.HashMap String (List String) :=
    m.funcs.foldl (fun h f => h.insert f.name (dedupL (CallGraph.callees f))) {}
  -- components come callees first, so each one's callees are hashed already
  let mut compOf : Std.HashMap String Nat := {}
  let mut compH : Array String := #[]
  for (c, i) in (sccs m).zipIdx do
    for n in c do compOf := compOf.insert n i
    let members := (c.toArray.qsort (· < ·)).toList
    let mut ext : Array String := #[]
    for n in c do
      for g in calls.getD n [] do
        if let some j := compOf.get? g then
          if j != i then ext := ext.push compH[j]!
    let extL := (ext.qsort (· < ·)).toList.eraseDups
    let text := "\n".intercalate (members.map fun n => n ++ " " ++ selfH.getD n "") ++ "\n--\n" ++
      "\n".intercalate extL
    compH := compH.push (Hash.Fast.hexStr text)
  let global := Hash.Fast.hexStr (s!"clever-flow-cache v1\n{compiler}\nwasm={wasm}\n{optionsText opts}\n" ++
    s!"limits={m.limits.heap},{m.limits.stack}\n" ++ reprStr m.imports)
  let keys := m.funcs.toArray.map fun f =>
    Hash.Fast.hexStr (global ++ " " ++ f.name ++ " " ++ (compH[(compOf.getD f.name 0)]?.getD ""))
  return { m, wasm, opts, kept, vkept, keys, prims := primTable m.funcs, ix := Optimize.ModIx.of m }

/-! ## Entries -/

/-- Where an appended site comes from. -/
inductive Src where
  | own (k : Nat)
  | cone (fn : String) (k : Nat)
  | new (j : Nat)

def pushSrc (b : ByteArray) : Src → ByteArray
  | .own k => pushNat (b.push 0) k
  | .cone fn k => pushNat (pushStr (b.push 1) fn) k
  | .new j => pushNat (b.push 2) j

/-- The functions `f` reaches through calls (not `f` unless it is recursive). -/
def cone (byName : Std.HashMap String Func) (f : Func) : List Func := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut todo : List String := dedupL (CallGraph.callees f)
  let mut out : Array Func := #[]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail
    if seen.contains n then continue
    seen := seen.insert n
    if let some g := byName.get? n then
      out := out.push g
      todo := dedupL (CallGraph.callees g) ++ todo
  return out.toList

/-- Rebuild appended sites from their derivations and decode the function. -/
def replay (p : Prep) (byName : Std.HashMap String Func) (sites : Array Site) (f : Func)
    (bytes : ByteArray) (base? : Option Nat := none) : Except String (Func × Array Site) := do
  let own := localSites f
  let d : D (Func × Array Site) := do
    let magic ← str bytes
    unless magic == "CFC1" do throw "bad magic"
    let nOwn ← nat bytes
    unless nOwn == own.size do throw "own sites differ"
    let nNew ← nat bytes
    let mut fresh : Array Site := #[]
    for _ in [0:nNew] do
      let tag ← byte bytes
      let src : Site ← match tag with
        | 0 =>
          let k ← nat bytes
          let some a := own[k]? | throw "bad own site"
          pure (sites[a]?.getD {})
        | 1 =>
          let fn ← str bytes
          let k ← nat bytes
          let some g := byName.get? fn | throw "cone function missing"
          let some a := (localSites g)[k]? | throw "bad cone site"
          pure (sites[a]?.getD {})
        | 2 =>
          let j ← nat bytes
          let some s := fresh[j]? | throw "bad new site"
          pure s
        | _ => throw "bad site source"
      let callee ← str bytes
      fresh := fresh.push { src with inlinedAt := src.inlinedAt ++ [callee] }
    -- `base?`: the table's length when the function is placed (`replayAll`), when `sites` is
    -- only the original table (own and cone sites are in it)
    let base := base?.getD sites.size
    let site (k : Nat) : Option Nat :=
      if k % 2 == 0 then own[k / 2]? else
        let j := k / 2
        if j < nNew then some (base + j) else none
    let g ← func bytes site p.prims
    return (g, fresh)
  match d.run 0 with
  | .ok r _ => .ok r
  | .error e _ => .error e

/-- The number of sites an entry appends (its header), without decoding the function. -/
def entryFresh (bytes : ByteArray) : Option Nat :=
  let d : D Nat := do
    let magic ← str bytes
    unless magic == "CFC1" do throw "bad magic"
    let _ ← nat bytes
    nat bytes
  match d.run 0 with
  | .ok n _ => some n
  | .error _ _ => none

/-- What `entryOf` asks of the module, built once per module (`SiteIx.of`): the functions
holding a trap site of each text, and the call graph's components, so "the first function of
`f`'s cone with a site of this text" costs no walk of the cone (in one component every cone
is the whole program). -/
structure SiteIx where
  /-- `reprStr` of a site ↦ the functions with a site of that text, in module order, each
  with the local index (`localSites`) of its first one. -/
  byText   : Std.HashMap String (Array (String × Nat)) := {}
  /-- Function ↦ its component (`sccs`, callees first). -/
  compOf   : Std.HashMap String Nat := {}
  /-- Per component: is it a cycle (two or more members, or one that calls itself)? -/
  cyclic   : Array Bool := #[]
  /-- Per component: the other components its members call. -/
  compSucc : Array (Array Nat) := #[]

def SiteIx.of (m : Module) : SiteIx := Id.run do
  let sites := m.sites
  let mut byText : Std.HashMap String (Array (String × Nat)) := {}
  -- `cone` reads functions through `byName`, the last function of a name
  let byName : Std.HashMap String Func := m.funcs.foldl (fun h f => h.insert f.name f) {}
  for (n, h) in byName.toList do
    let mut seen : Std.HashSet String := {}
    for (a, k) in (localSites h).zipIdx do
      let t := reprStr (sites[a]?.getD {})
      unless seen.contains t do
        seen := seen.insert t
        byText := byText.insert t ((byText.getD t #[]).push (n, k))
  let comps := sccs m
  let mut compOf : Std.HashMap String Nat := {}
  for (c, i) in comps.zipIdx do
    for n in c do compOf := compOf.insert n i
  let mut cyclic : Array Bool := Array.mkEmpty comps.size
  let mut compSucc : Array (Array Nat) := Array.mkEmpty comps.size
  for (c, i) in comps.zipIdx do
    let mut cyc : Bool := c.length > 1
    let mut succ : Array Nat := #[]
    let mut seen : Std.HashSet Nat := {}
    for n in c do
      let cs : List String := match byName.get? n with
        | some f => CallGraph.callees f
        | none => []
      for g in cs do
        if !byName.contains g then continue
        let some j := compOf.get? g | continue
        if j == i then
          if g == n then cyc := true
        else if !seen.contains j then
          seen := seen.insert j
          succ := succ.push j
    cyclic := cyclic.push cyc
    compSucc := compSucc.push succ
  -- the per-function lists of `byText` in module order (the first function of each name)
  let order : Std.HashMap String Nat := m.funcs.zipIdx.foldl (fun h (f, i) =>
    if h.contains f.name then h else h.insert f.name i) {}
  let sorted := byText.map fun _ xs => xs.qsort fun (a, _) (b, _) => order.getD a 0 < order.getD b 0
  return { byText := sorted, compOf, cyclic, compSucc }

/-- The source of a site of text `t` in `f`'s cone, the first one a walk of the cone in
`cone`'s order meets: the exact rule, for the rare text that several functions of the cone
hold. -/
def coneFirst (byName : Std.HashMap String Func) (sites : Array Site) (f : Func) (t : String) :
    Option Src := Id.run do
  for h in cone byName f do
    for (a, k) in (localSites h).zipIdx do
      if reprStr (sites[a]?.getD {}) == t then return some (.cone h.name k)
  return none

/-- The entry of `f` optimized to `g`, with `fresh` the sites appended (from `sites.size`),
or `none` when some appended site has no derivation.

Each appended site is derived from a site of the same text with the last callee dropped: one
of `f`'s own, else one of a function of `f`'s cone (preferably the callee itself, which the
inliner copied it from), else an earlier appended one. `sx` answers "which functions of the
cone hold this text" through the module's components, so an entry costs time in `f` and its
appended sites, not in its cone. -/
def entryOf (sx : SiteIx) (byName : Std.HashMap String Func) (sites : Array Site) (f g : Func)
    (fresh : Array Site) : Option ByteArray := Id.run do
  let own := localSites f
  let ownIx := localIndex own
  let base := sites.size
  let mut ownT : Std.HashMap String Nat := {}
  for (a, k) in own.zipIdx do
    let t := reprStr (sites[a]?.getD {})
    unless ownT.contains t do ownT := ownT.insert t k
  -- is `h` in `f`'s cone: a direct callee, in `f`'s component when that is a cycle, or in
  -- a component `f`'s reaches (computed at most once, and only when asked)
  let fc := sx.compOf.get? f.name
  let direct : Std.HashSet String := (CallGraph.callees f).foldl (·.insert ·) {}
  let reach : Thunk (Std.HashSet Nat) := Thunk.mk fun _ => Id.run do
    let some i := fc | return {}
    let mut seen : Std.HashSet Nat := {}
    let mut todo : Array Nat := sx.compSucc[i]!
    while !todo.isEmpty do
      let j := todo.back!
      todo := todo.pop
      if seen.contains j then continue
      seen := seen.insert j
      todo := todo ++ sx.compSucc[j]!
    return seen
  let inCone (h : String) : Bool :=
    direct.contains h || match fc, sx.compOf.get? h with
      | some i, some j => (i == j && sx.cyclic[i]!) || (i != j && reach.get.contains j)
      | _, _ => false
  let mut newT : Std.HashMap String Nat := {}
  let mut b := pushStr .empty "CFC1"
  b := pushNat b own.size
  b := pushNat b fresh.size
  for (s, j) in fresh.zipIdx do
    let some callee := s.inlinedAt.getLast? | return none
    let t := reprStr { s with inlinedAt := s.inlinedAt.dropLast }
    let cands := (sx.byText.getD t #[]).filter fun (h, _) => inCone h
    let src? : Option Src :=
      match ownT.get? t with
      | some k => some (.own k)
      | none =>
        match cands.find? (·.1 == callee), cands.toList with
        | some (h, k), _ => some (.cone h k)
        | none, [] => (newT.get? t).map .new
        | none, [(h, k)] => some (.cone h k)
        | none, _ => coneFirst byName sites f t
    let some src := src? | return none
    b := pushSrc b src
    b := pushStr b callee
    let t' := reprStr s
    -- a later site may come from this one, unless an own or cone site has its text
    unless ownT.contains t' || newT.contains t' || (sx.byText.getD t' #[]).any (fun (h, _) => inCone h) do
      newT := newT.insert t' j
  -- the function, its sites as 2k (own) or 2j+1 (appended)
  let mut bad := false
  let site (k : Nat) : Nat :=
    if k ≥ base then 2 * (k - base) + 1 else
      match ownIx.get? k with
      | some i => 2 * i
      | none => 0
  -- every site the result references must be its own or appended
  for i in allInsts g.body do
    if let .trap _ k := i then
      if k < base && !ownIx.contains k then bad := true
      if k ≥ base + fresh.size then bad := true
  if bad then return none
  return some (encodeFuncInto site primText b g)

/-- A function optimized against the module's *own* site table (`p.m.sites`), as the parallel
optimizer runs it: its elisions and logs, and the entry that replays it (when an entry
reproduces the result exactly). The optimized function itself is not kept: it is placed by
replaying the entry, so thousands of results waiting to be placed hold only their entries. -/
structure Miss where
  els   : List Elision
  log   : Optimize.LinearLog
  entry : Option ByteArray

/-- The part of a function's log `optimizeCached` returns: everything with `logs`, else only
what it acts on itself (internal errors, the validator's rejections). The linear engine's
`kept` log has an entry with two strings for every guard it saw: on a program of thousands of
functions it is most of the optimizer's memory, and the build paths do not read it. -/
def trimLog (logs : Bool) (l : Optimize.LinearLog) : Optimize.LinearLog :=
  if logs then l else { errors := l.errors, tv := l.tv.filter fun v => !v.ok || !v.inlining }

def optimizeMiss (p : Prep) (sx : SiteIx) (byName : Std.HashMap String Func) (logs : Bool)
    (f : Func) : Miss :=
  let base := p.m.sites
  let (((g, e), l), sites') := Optimize.optimizeFunc p.m p.wasm p.opts base f p.kept p.vkept (some p.ix)
  let fresh := sites'.extract base.size sites'.size
  let entry := if !l.errors.isEmpty then none else
    match entryOf sx byName base f g fresh with
    | some bytes => match replay p byName base f bytes with
      | .ok (g', fresh') => if g' == g && fresh' == fresh then some bytes else none
      | .error _ => none
    | none => none
  { els := if logs then e else [], log := trimLog logs l, entry }

/-- The logs of many functions, gathered in arrays (appending lists, one function after the
other, is quadratic in the module). -/
structure LogAcc where
  els    : Array Elision := #[]
  kept   : Array (String × Nat × Linear.Kept) := #[]
  errors : Array String := #[]
  always : Array (String × Nat) := #[]
  tv     : Array Validate.Verdict := #[]

def LogAcc.add (a : LogAcc) (e : List Elision) (l : Optimize.LinearLog) : LogAcc :=
  { els := a.els ++ e.toArray, kept := a.kept ++ l.kept.toArray, errors := a.errors ++ l.errors.toArray,
    always := a.always ++ l.always.toArray, tv := a.tv ++ l.tv.toArray }

def LogAcc.log (a : LogAcc) : Optimize.LinearLog :=
  { kept := a.kept.toList, errors := a.errors.toList, always := a.always.toList, tv := a.tv.toList }

/-- `Optimize.optimizeFull` with the cache: `hits` holds the entries found for the keys of
`p`. Returns the module, the elisions and linear log of the functions it optimized, the
statistics and the entries to store (key, bytes). With `logs := false` the elisions are
empty and the log holds only internal errors and the validator's rejections (`trimLog`).

With `parallel`, the functions without a hit are optimized concurrently (Lean tasks), each
against the module's own site table, and then placed in module order by replaying their
entries — the same replay as a cache hit, so the module is the one the sequential optimizer
makes (`optimizeFunc` reads only the sites its inputs reference, which are all in the
original table, and appends after whatever table it is given). A function whose result has
no entry is optimized again, in order, exactly as `optimizeFull` does. The linear engine's
`kept` log of a parallel function numbers appended sites from the original table's end (the
log is only read by the trust report, which this path does not make). -/
def optimizeCached (p : Prep) (hits : Std.HashMap String ByteArray) (parallel : Bool := true)
    (logs : Bool := true) :
    Except String (Module × List Elision × Optimize.LinearLog × Stats × Array (String × ByteArray)) := do
  let m := p.m
  let byName : Std.HashMap String Func := m.funcs.foldl (fun h f => h.insert f.name f) {}
  let sx := SiteIx.of m
  -- the misses, in parallel against the original site table
  let tasks : Array (Option (Task Miss)) := if !parallel then #[] else
    m.funcs.toArray.zipIdx.map fun (f, i) =>
      if hits.contains (p.keys[i]?.getD "") then none
      else some (Task.spawn fun _ => optimizeMiss p sx byName logs f)
  -- the usual case: every function has an entry (a hit, or a parallel miss whose entry
  -- reproduces it). The table's length where each function is placed follows from the
  -- entries' headers, so all of them are replayed at once, each with its own base (`replay`
  -- reads the table only at own and cone sites, which are in the original table); this is
  -- the loop below, step for step, whenever every replay succeeds
  let fast : Option (Array Func × Array Site × LogAcc × Stats × Array (String × ByteArray)) := Id.run do
    if !parallel then return none
    let fs := m.funcs.toArray
    let orig := m.sites
    let mut srcs : Array (ByteArray × Option Miss) := Array.mkEmpty fs.size
    for (f, i) in fs.zipIdx do
      if (localSites f).any (· ≥ orig.size) then return none
      let key := p.keys[i]!
      match hits.get? key with
      | some b => srcs := srcs.push (b, none)
      | none =>
        let some t := (tasks[i]?).bind id | return none
        let miss := t.get
        let some b := miss.entry | return none
        srcs := srcs.push (b, some miss)
    let mut bases : Array Nat := Array.mkEmpty fs.size
    let mut n := orig.size
    for (b, _) in srcs do
      let some k := entryFresh b | return none
      bases := bases.push n
      n := n + k
    let rs := Par.parMap (fun ((f, (b, _)), base) => replay p byName orig f b (some base))
      ((fs.zip srcs).zip bases)
    let mut out : Array Func := Array.mkEmpty fs.size
    let mut fresh : Array Site := #[]
    let mut acc : LogAcc := {}
    let mut st : Stats := { funcs := m.funcs.length }
    let mut store : Array (String × ByteArray) := #[]
    for ((r, (b, miss?)), i) in (rs.zip srcs).zipIdx do
      let .ok (g, fr) := r | return none
      out := out.push g
      fresh := fresh ++ fr
      match miss? with
      | none => st := { st with hits := st.hits + 1 }
      | some miss =>
        acc := acc.add miss.els miss.log
        store := store.push (p.keys[i]!, b)
        st := { st with misses := st.misses + 1, stored := st.stored + 1 }
    return some (out, orig ++ fresh, acc, st, store)
  let mut sites := m.sites
  let mut out : Array Func := #[]
  let mut acc : LogAcc := {}
  let mut st : Stats := { funcs := m.funcs.length }
  let mut store : Array (String × ByteArray) := #[]
  if let some (o, si, a, s', sto) := fast then
    out := o; sites := si; acc := a; st := s'; store := sto
  else
    for (f, i) in m.funcs.zipIdx do
      let key := p.keys[i]!
      let replayed : Option (Func × Array Site) := match hits.get? key with
        | some bytes => match replay p byName sites f bytes with
          | .ok r => some r
          | .error _ => none
        | none => none
      match replayed with
      | some (g, fresh) =>
        out := out.push g
        sites := sites ++ fresh
        st := { st with hits := st.hits + 1 }
      | none =>
        st := { st with misses := st.misses + 1 }
        -- the parallel result, placed by its entry
        let placed : Option (Func × Array Site × Miss × ByteArray) :=
          match (tasks[i]?).bind id with
          | some t =>
            let miss := t.get
            match miss.entry with
            | some bytes => match replay p byName sites f bytes with
              | .ok (g, fresh) => some (g, fresh, miss, bytes)
              | .error _ => none
            | none => none
          | none => none
        match placed with
        | some (g, fresh, miss, bytes) =>
          out := out.push g
          sites := sites ++ fresh
          acc := acc.add miss.els miss.log
          store := store.push (key, bytes)
          st := { st with stored := st.stored + 1 }
        | none =>
          -- in order, exactly as `optimizeFull`
          let base := sites
          let (((g, e), l), sites') := Optimize.optimizeFunc m p.wasm p.opts sites f p.kept p.vkept (some p.ix)
          out := out.push g
          acc := acc.add (if logs then e else []) (trimLog logs l)
          sites := sites'
          if l.errors.isEmpty then
            let fresh := sites'.extract base.size sites'.size
            if let some bytes := entryOf sx byName base f g fresh then
              -- the entry must reproduce exactly this result
              match replay p byName base f bytes with
              | .ok (g', fresh') =>
                if g' == g && fresh' == fresh then
                  store := store.push (key, bytes)
                  st := { st with stored := st.stored + 1 }
              | .error _ => pure ()
  let m := { m with funcs := out.toList, sites }
  if let some e := acc.errors[0]? then
    throw s!"internal error: {e}"
  if p.opts.tvStrict then
    if let some v := acc.tv.find? (fun v => !v.ok || !v.inlining) then
      let why := if !v.ok then v.why else s!"inlining: {v.inlWhy}"
      throw s!"translation validation: {v.func}: {why}"
  Legalize.validate none m
  return (m, acc.els.toList, acc.log, st, store)

end Clever.Flow.Cache
