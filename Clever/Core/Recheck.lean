import Clever.Core.Tail
import Clever.Core.Caps
import Clever.Core.Effects
import Clever.Core.Hints
import Clever.Core.Moves
import Clever.Core.Native
import Clever.Core.Ownership
import Clever.Core.ParOutline
import Clever.Core.Secrecy

/-!
# Clever.Core.Recheck — the checks after `Elab`, again after an edit

`Driver.checkAstStaged` takes the elaborated program through `Caps`, `Effects`, `Native`,
`Secrecy`, `ParOutline`, `Ownership`, `Moves` and a few more. All of them work function by
function; what a function's result owes to the rest of the program is

* the **signatures and attributes** of what it calls. `Elab` answers `Changed` functions only
  where those are the same as before;
* facts that **follow the calls**: the effects of a callee (`abort` reaching a `par reduce` or an
  `@native` pair, `partial` or `suspend` reaching logic), whether it allocates or calls the host
  (below a `par for`), whether it may keep a reference to what it borrows, whether it uses
  shared state, whether a call closes a cycle.

`Checked` keeps the checked program and, for every function, the facts of the second kind.
`Checked.again` takes the changed functions alone through the same steps, works out their facts
anew and compares. Effects are followed to the callers, for `Func.eff` says them. Where any other
fact of a changed function differs from what the checks of the others saw, or anything is wrong,
the answer is `none` and the caller checks the whole program. So an error is always found and
reported by the whole check, whichever function it is in.

`CLEVER_INCR_VERIFY=1` (`Driver.checkAstStaged`) checks the whole program too and compares.
-/

namespace Clever.Core

/-- A checked program with what the next one can start from (see the module comment). -/
structure Checked where
  /-- After every check, with the `comptime` functions. -/
  prog : Program
  /-- Where each function is in `prog.funcs`. -/
  index : Std.HashMap String Nat
  /-- What each function does with the counts of what it borrows; `shares.funcs` is `prog`'s
  functions by name. -/
  shares : Moves.Shares
  /-- The functions that work on the heap (`Moves.heapFuncs`). -/
  heap : Std.HashSet String
  /-- The functions a parallel region may run. -/
  underPar : Std.HashSet String
  /-- What runs when a CPU intrinsic does (`Secrecy.checkConstantTime`). -/
  intrinsics : Std.HashSet String
  /-- Each function's own effects, and whether it uses shared state itself; by the names of the
  elaborated program, like `shared`. -/
  own : Std.HashMap String (Eff × Bool)
  /-- The functions that use shared state, themselves or through a call. -/
  shared : Std.HashSet String
  deriving Inhabited

namespace Checked

/-- The runtime's entries: checks and `Caps.worldStep` read their bodies or know their names. -/
def entries : List String := ["main", "domainWorker", "domainIngress"]

/-- The functions that reach one of `from_`, these included, by the calls `calls`. -/
partial def callersOf (calls : CallMap) (from_ : List String) : Std.HashSet String :=
  let callers : Std.HashMap String (List String) := calls.fold (fun h f cs =>
    cs.foldl (fun h c => h.alter c fun o => some (f :: o.getD [])) h) {}
  go callers from_ {}
where
  go (callers : Std.HashMap String (List String)) : List String → Std.HashSet String →
      Std.HashSet String
    | [], seen => seen
    | n :: rest, seen =>
      if seen.contains n then go callers rest seen
      else go callers (callers.getD n [] ++ rest) (seen.insert n)

/-- The facts of `prog`, which is `t.prog` checked. `none`: a program whose parts depend on each
other in more ways than these facts say (GPU kernels, a stack limit, `@musttail` groups, domains,
capabilities with models of their own), which is always checked whole. -/
def of (t : Tail) (prog : Program) : Option Checked := do
  let pre := t.prog
  unless Caps.onlyWorld pre && prog.stackLimit.isNone &&
    !prog.funcs.any (fun f => f.isKernel || f.musttail || f.name == "domainWorker") do none
  let evs := ParOutline.withEvents pre.funcs
  let par := (evs.filter (·.2.any (· matches .par))).map (·.1.name)
  let calls := if par.isEmpty then {} else CallMap.of prog.funcs
  let parBodies := (prog.funcs.filter (ParOutline.isParName ·.name)).map (·.name)
  let own : Std.HashMap String (Eff × Bool) := pre.funcs.foldl (fun h f =>
    let l := Effects.localOf f
    h.insert f.name (Effects.ownEff f l, Effects.ownShared f l)) {}
  let sharing := own.fold (fun xs n (_, s) => if s then n :: xs else xs) []
  let shares := Moves.sharesOf prog
  -- (everything here is by name)
  unless own.size == pre.funcs.length && shares.funcs.size == prog.funcs.length do none
  pure { prog
         index := (prog.funcs.foldl (fun (h, i) f =>
           (if h.contains f.name then h else h.insert f.name i, i + 1))
             (({} : Std.HashMap String Nat), 0)).1
         shares
         heap := (Moves.heapFuncs prog).foldl (·.insert ·) {}
         underPar := if par.isEmpty then {} else
           calls.reach (CallMap.natives prog.funcs) {} (parBodies ++ par)
         intrinsics := (Secrecy.intrinsicClosure prog).foldl (·.insert ·.name) {}
         own
         shared := if sharing.isEmpty then {} else callersOf t.calls sharing }

private def joinEff (a b : Eff × Bool) : Eff × Bool := (a.1.join b.1, a.2 || b.2)

/-- The effects of the functions that change, and whether they use shared state, when the
changed functions have the effects `own` themselves and make the calls `calls` (the whole
graph, with theirs): the least fixpoint `Effects.infer` computes, over the changed functions and
their callers alone. `eff` says it for the others: nothing they call changed. -/
partial def effects (calls : CallMap) (changed : List String) (own eff : String → Eff × Bool) :
    List (String × (Eff × Bool)) := Id.run do
  let todo := (callersOf calls changed).toList
  let inside : Std.HashSet String := todo.foldl (·.insert ·) {}
  let mut cur : Std.HashMap String (Eff × Bool) := {}
  for n in todo do
    cur := cur.insert n ((calls.getD n []).foldl (fun e c =>
      if inside.contains c then e else joinEff e (eff c)) (own n))
  let mut more := true
  while more do
    more := false
    for n in todo do
      let was := cur.getD n ({}, false)
      let now := (calls.getD n []).foldl (fun e c =>
        if inside.contains c then joinEff e (cur.getD c ({}, false)) else e) was
      if now != was then
        cur := cur.insert n now
        more := true
  return cur.toList.filter fun (n, e) => e != eff n

/-- The lowest level at which uses `us` of a borrowed parameter share it (`Moves.sharesOf`). -/
private def levelOf (sh : Moves.Shares) (us : Array Moves.Use) : Option Nat :=
  us.foldl (init := none) fun (m : Option Nat) u =>
    let l := match u with
      | .share _ _ l => some l
      | .lend _ g q d =>
        if sh.funcs.contains g then (sh.shared[(g, q)]?).map (· + d) else some (d + 1)
    match m, l with
    | some a, some b => some (min a b)
    | a, b => a <|> b

/-- `k` with the fields of `g` at the end of its records: the functions that depend on those are
to be checked again. `none` where a record would be a heap value and was not: whether a function
works on the heap, and what it may do to what it borrows, is then another question for more than
those. -/
def grow (k : Checked) (g : Tail.Growth) : Option Checked := do
  if g.isEmpty then return k
  let datas : RecordEnv := Tail.growDatas g k.prog.datas
  for (n, fs) in g do
    unless (RecordEnv.find? k.prog.datas n).isSome && !fs.any (fun f => f.labels != .pub || f.boxed) do none
    unless RecordEnv.isHeapTy k.prog.datas (.record n) == RecordEnv.isHeapTy datas (.record n) do none
  pure { k with prog := { k.prog with datas } }

/-- `k` with the function `f`, new in the program `pre` (`Tail.add`), after the function `after`:
what `of` makes of the whole. Nothing `k` knows calls `f`, so nothing it knows changes. `none`: `f`
may be an error, or asks more than the checks of single functions. -/
def add (k : Checked) (t : Tail) (pre : Program) (f : Func) (after : Option String) :
    Option Checked := do
  let datas : RecordEnv := k.prog.datas
  let calls := CallMap.callsOf f
  if entries.contains f.name || ParOutline.isParName f.name || k.index.contains f.name ||
    calls.any (fun g => entries.contains g || g == "Threads$run") ||
    f.body.any (fun b => (ParOutline.evE b).any (· matches .par)) then none
  -- `SystemIO.checkBoundary`; what `Caps.run` says of a signature
  for g in calls do
    let some i := t.index[g]? | none
    let some g := t.prog.funcs[i]? | none
    if g.origin.isSystem then none
  let own : List String := ["Io", "Threads", "Domain", "Ports", "NativeAddon", "NativeModule", "Jit"]
  if (f.ret :: f.params.map (·.ty)).any fun | .record n => own.contains n | _ => false then none
  let [hinted] := (Hints.eraseClaims { funcs := [f] }).funcs | none
  let ([g], rename) ← (Caps.again pre [hinted]).toOption | none
  let l := Effects.localOf f
  let mine : Eff × Bool := (Effects.ownEff f l, Effects.ownShared f l)
  let (eff, shared) := calls.foldl (fun e c =>
    joinEff e ((((k.shares.funcs[rename c]?).map (·.eff)).getD {}), k.shared.contains c)) mine
  -- (a `fun` is logic: it calls nothing that is not, SPEC-v3 §4.2)
  if eff.partial || eff.suspend then none
  let (g, _) ← (Secrecy.checkFunc k.prog k.shares.funcs { g with eff }).toOption
  (Ownership.checkFunc k.shares.funcs g).toOption
  let callees := CallMap.callsOf g
  unless k.shares.lockers.isEmpty do
    if callees.any k.shares.lockers.contains then none
  let mut shares := { k.shares with funcs := k.shares.funcs.insert g.name g }
  for (j, us) in Moves.paramUses datas shares.funcs g (Moves.countedParams datas g) do
    shares := { shares with uses := shares.uses.insert (g.name, j) us }
    if let some l := levelOf shares us then
      shares := { shares with shared := shares.shared.insert (g.name, j) l }
  (Moves.checkFunc (Moves.envOf datas shares) g).toOption
  let (funcs, index) ← Tail.insertAfter k.prog.funcs k.index (after.map rename) g
  pure { k with
    prog := { k.prog with funcs }, index, shares
    heap := if Moves.heapDirect datas g || callees.any k.heap.contains then k.heap.insert g.name else k.heap
    own := k.own.insert f.name mine
    shared := if shared then k.shared.insert f.name else k.shared }

/-- Check the program `pre`, which is `t.prog` with the functions `cs` changed: the checked
program and what is new in it (its index and the function), or `none` (see the module
comment). -/
def again (k : Checked) (t : Tail) (pre : Program) (cs : List Changed) :
    Option (Program × List (Nat × Func)) := do
  let datas : RecordEnv := k.prog.datas
  let preFunc (n : String) : Option Func := (t.index[n]?).bind fun i => t.prog.funcs[i]?
  let hasPar (f : Func) : Bool := f.body.any fun b => (ParOutline.evE b).any (· matches .par)
  for c in cs do
    let f := c.new
    if entries.contains f.name || ParOutline.isParName f.name || k.intrinsics.contains f.name ||
      c.more.any (fun g => entries.contains g || g == "Threads$run") || hasPar f || hasPar c.old then none
    -- `SystemIO.checkBoundary`
    unless f.origin.isSystem do
      if c.more.any fun g => (preFunc g).all (·.origin.isSystem) then none
    -- a call of a runtime extern below a parallel region, and heap work there (SPEC-v3 §2.3)
    if k.underPar.contains f.name then
      if Moves.heapDirect datas f then none
      unless c.more.isEmpty do
        let new : Std.HashMap String (List String) :=
          cs.foldl (fun h c => h.insert c.new.name (CallMap.callsOf c.new)) {}
        for g in t.calls.reach t.native new c.more do
          if k.heap.contains g || (preFunc g).all (·.isExtern) then none
          -- (what `heap` says of a function is from before this edit)
          if cs.any fun c => c.new.name == g && Moves.heapDirect datas c.new then none
  let hinted := (Hints.eraseClaims { funcs := cs.map (·.new) }).funcs
  let (fs, rename) ← (Caps.again pre hinted).toOption
  -- effects
  let effOf (n : String) : Eff × Bool :=
    (((k.shares.funcs[rename n]?).map (·.eff)).getD {}, k.shared.contains n)
  let ownNew : Std.HashMap String (Eff × Bool) := cs.foldl (fun h c =>
    let l := Effects.localOf c.new
    h.insert c.new.name (Effects.ownEff c.new l, Effects.ownShared c.new l)) {}
  let own (n : String) : Eff × Bool := (ownNew[n]? <|> k.own[n]?).getD ({}, false)
  let still := cs.all fun c =>
    let n := c.new.name
    (c.sameCalls && some (own n) == k.own[n]?) ||
      -- (outside a cycle, what a function's callees say is not its own doing)
      (c.new.recGroup.isEmpty &&
        (CallMap.callsOf c.new).foldl (fun e g => joinEff e (effOf g)) (own n) == effOf n)
  let effNew ← if still then some [] else do
    let calls := cs.foldl (fun h c => h.insert c.new.name (CallMap.callsOf c.new)) t.calls
    let new := effects calls (cs.map (·.new.name)) own effOf
    -- `abort` alone may change: the rules of the others are about calls from logic
    if new.any fun (n, e) => let was := effOf n
        e.2 != was.2 || e.1.partial != was.1.partial || e.1.suspend != was.1.suspend then none
    some (new.map fun (n, e) => (rename n, e.1))
  let effIx : Std.HashMap String Eff := effNew.foldl (fun h (n, e) => h.insert n e) {}
  let eff (n : String) : Eff := (effIx[n]?).getD (((k.shares.funcs[n]?).map (·.eff)).getD {})
  unless effNew.isEmpty do
    if k.prog.reduces.any fun (_, c) => (eff c).abort then none
    for (f, g) in Native.pairs k.prog do
      if (eff g).abort && !(eff f).abort then none
  -- each function on its own
  let env := Moves.envOf datas k.shares
  let mut out : List (Nat × Func) := []
  for (c, f) in cs.zip fs do
    let i ← k.index[f.name]?
    let was ← k.shares.funcs[f.name]?
    unless was.recGroup == c.old.recGroup do none
    let (f, _) ← (Secrecy.checkFunc k.prog k.shares.funcs { f with eff := eff f.name }).toOption
    (Ownership.checkFunc k.shares.funcs f).toOption
    -- what its callers know of its borrows (`Moves.Shares`)
    let borrowed := Moves.countedParams datas f
    let mut sameUses := true
    unless borrowed.isEmpty do
      for (j, us) in Moves.paramUses datas k.shares.funcs f borrowed do
        if some us == k.shares.uses[(f.name, j)]? then continue
        sameUses := false
        unless f.recGroup.isEmpty do none
        let level := levelOf k.shares us
        unless level == k.shares.shared[(f.name, j)]? do none
    unless sameUses do
      -- a task's captures are followed through the uses themselves
      if k.prog.funcs.any (·.name.endsWith "$spawn") then none
    unless c.sameCalls || k.shares.lockers.isEmpty do
      if !f.recGroup.isEmpty ||
        (Expr.callees <$> f.codeExprs).flatten.any k.shares.lockers.contains !=
          k.shares.lockers.contains f.name then none
    (Moves.checkFunc env f).toOption
    out := (i, f) :: out
  -- the callers whose effects changed
  let done : Std.HashSet Nat := out.foldl (·.insert ·.1) {}
  for (n, e) in effNew do
    let i ← k.index[n]?
    unless done.contains i do out := (i, { (← k.shares.funcs[n]?) with eff := e }) :: out
  let at_ : Std.HashMap Nat Func := out.foldl (fun h (i, f) => h.insert i f) {}
  let funcs := (k.prog.funcs.toArray.mapIdx fun i f => (at_[i]?).getD f).toList
  pure ({ k.prog with funcs }, out)

end Checked

end Clever.Core
