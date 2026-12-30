import Clever.Core.Mono
import Clever.Core.Recursion
import Clever.Core.Strings

/-!
# Clever.Core.Tail — the whole-program steps of `Elab`, again after an edit

After the bodies, `Elab` makes the program monomorphic, checks its recursion and erases
`String` (`Mono.run`, `Mono.runData`, `Recursion.check`, `Strings.erase`), over every function.
Each of these does to a function what the rest of the program says through a few facts: the
instances and the generic types used anywhere, in order of first use, and the call graph's
cycles. `Tail` keeps the finished program with those facts, and `Tail.again` finishes only the
functions an edit changed (functions that stand apart, `Elab.Snapshot.apart`: not generic, not
`extern`, their signatures and clauses as before).

It answers `none` whenever a changed function might make another one finish differently, or
might be an error: the caller then takes the steps over the whole program, which say what is
wrong as they always do. So nothing here reports, and nothing here decides alone that an edit is
wrong.
-/

namespace Clever.Core

/-- The calls between the functions of a program: each function's callees, in its body and its
`requires` clauses, each once. -/
abbrev CallMap := Std.HashMap String (List String)

namespace CallMap

def callsOf (f : Func) : List String := (f.codeExprs.flatMap Expr.callees).eraseDups

def of (fs : List Func) : CallMap := fs.foldl (fun h f => h.insert f.name (callsOf f)) {}

/-- The `@native` functions of a program with their alternatives (`Core.Native`). -/
def natives (fs : List Func) : Std.HashMap String String :=
  fs.foldl (fun h f => match f.native with | some g => h.insert f.name g | none => h) {}

/-- `cs` and the alternatives of those that have one. -/
def withNatives (native : Std.HashMap String String) (cs : List String) : List String :=
  if native.isEmpty then cs else cs ++ cs.filterMap native.get?

/-- Every function reached from `roots` (themselves included), where the calls of the functions
of `new` are those it gives. A call of an `@native` function is one of its alternative too: the
optimized C build makes that one (`Native.apply`), so what holds here holds for both. -/
partial def reach (g : CallMap) (native : Std.HashMap String String)
    (new : Std.HashMap String (List String)) (roots : List String) : Std.HashSet String :=
  go (withNatives native roots) {}
where
  go : List String → Std.HashSet String → Std.HashSet String
    | [], seen => seen
    | n :: rest, seen =>
      if seen.contains n then go rest seen else
      let cs := match new[n]? with
        | some cs => cs
        | none => g.getD n []
      go ((withNatives native cs).foldl (fun r c => if seen.contains c then r else c :: r) rest)
        (seen.insert n)

end CallMap

/-- A finished program (see the module comment). -/
structure Tail where
  prog : Program
  /-- The types with their instances, before `Strings.erase`. -/
  datas : List DataDef
  /-- Where each function is in `prog.funcs`. -/
  index : Std.HashMap String Nat
  calls : CallMap
  native : Std.HashMap String String
  /-- The instances made for the generic functions, by name (`Mono.run`'s table). -/
  insts : Std.HashSet String
  deriving Inhabited

/-- A function an edit changed. -/
structure Changed where
  index : Nat
  /-- As the finished program had it, and has it now. -/
  old : Func
  new : Func
  /-- `new` before `Strings.erase`. -/
  mono : Func
  /-- The functions it calls now and did not call, and the reverse (`CallMap`). -/
  more : List String
  less : List String
  deriving Inhabited

/-- Do `c`'s calls reach the functions they reached? -/
def Changed.sameCalls (c : Changed) : Bool := c.more.isEmpty && c.less.isEmpty

namespace Tail

/-- `prog`, finished from a program with the types `datas` and the instance table `insts`. -/
def of (prog : Program) (datas : List DataDef) (insts : List (String × String × List Ty)) : Tail :=
  { prog, datas
    index := (prog.funcs.foldl (fun (h, i) f =>
      (if h.contains f.name then h else h.insert f.name i, i + 1)) (({} : Std.HashMap String Nat), 0)).1
    calls := CallMap.of prog.funcs
    native := CallMap.natives prog.funcs
    insts := insts.foldl (fun s (n, _) => s.insert n) {} }

/-- What `f`, as elaborated, says to the steps over the whole program: the instances it calls
and the generic types it uses, in order of first occurrence, and whether it asks `isPlain`. -/
private def says (t : Tail) (gs : List DataDef) (f : Func) :
    List String × List (String × List Ty) × Bool :=
  (((Mono.funcCalls f).filter t.insts.contains).eraseDups,
   if gs.isEmpty then [] else ((Mono.funcTys f).flatMap (Mono.genericUses gs)).eraseDups,
   (f.codeExprs ++ f.decreases).any Mono.asksPlain)

/-- `Recursion.check` of the group of `f`, with the functions of `new` as they are now: `f` with
its group and measure. `none` where the group says anything else than it did. -/
private def recheckGroup (t : Tail) (new : Std.HashMap String Func) (f old : Func) : Option Func := do
  let at_ (n : String) : Option (Nat × Func) := do
    let i ← t.index[n]?
    let g ← new[n]? <|> t.prog.funcs[i]?
    pure (i, g)
  let members ← old.recGroup.mapM at_
  let members := (members.toArray.qsort (·.1 < ·.1)).toList.map (·.2)
  let checked ← (Recursion.check members id t.datas).toOption
  let mut out := f
  for (a, b) in members.zip checked do
    unless b.recGroup == old.recGroup do none
    if a.name == f.name then out := b
    else unless new.contains a.name do
      unless b.decreases == a.decreases do none
  pure out

/-- Finish the changed functions `fs` (each as elaborated before and now): what `Elab`'s steps
over the whole program make of them, where they make of every other function what they made
(see the module comment). -/
def again (t : Tail) (fs : List (Func × Func)) : Option (Program × List Changed) := do
  let gs := t.datas.filter (!·.tparams.isEmpty)
  let env : RecordEnv := t.datas
  let progFuncs := t.prog.funcs.toArray
  -- each function through `Mono`
  let mut mono : List (Nat × Func × Func) := []
  for (f₀, f) in fs do
    unless f.name == f₀.name && f.tparams.isEmpty && !f.isExtern && !f.isKernel && !f.isSuspend && !f.comptime &&
      !f.musttail && f.native.isNone && f.hw.isNone && f.models.isNone && f.instOf.isNone do none
    unless says t gs f == says t gs f₀ do none
    let i ← t.index[f.name]?
    let old ← progFuncs[i]?
    let g := if gs.isEmpty then f else Mono.mapFunc (Mono.instTy gs) id f
    let g := Mono.plainFunc env g
    let g := if g.genericBody then { g with body := g.body.map (Mono.shareE env g.pos true) } else g
    mono := (i, old, g) :: mono
  let new : Std.HashMap String (List String) :=
    mono.foldl (fun h (_, _, g) => h.insert g.name (CallMap.callsOf g)) {}
  let newFuncs : Std.HashMap String Func := mono.foldl (fun h (_, _, g) => h.insert g.name g) {}
  let mut out : List Changed := []
  for (i, old, g) in mono do
    let was := t.calls.getD g.name []
    let now := new.getD g.name []
    let more := now.filter (!was.contains ·)
    let less := was.filter (!now.contains ·)
    -- no call out of a recursive group is gone from inside it, and no new call closes a cycle
    if less.any old.recGroup.contains then none
    let out_ := more.filter (!old.recGroup.contains ·)
    unless out_.isEmpty do
      if (t.calls.reach t.native new out_).contains g.name then none
    let g ← if old.recGroup.isEmpty then
        if g.decreases.isEmpty then some { g with recGroup := [] } else none
      else recheckGroup t newFuncs g old
    out := { index := i, old, new := Strings.eraseFunc g, mono := g, more, less } :: out
  let at_ : Std.HashMap Nat Func := out.foldl (fun h c => h.insert c.index c.new) {}
  let funcs := (progFuncs.mapIdx fun i f => (at_[i]?).getD f).toList
  pure ({ t.prog with funcs }, out)

/-- `t` with the functions `cs` in it (`again` gave them, and the program `prog`). -/
def update (t : Tail) (prog : Program) (cs : List Changed) : Tail :=
  { t with prog, calls := cs.foldl (fun h c => h.insert c.new.name (CallMap.callsOf c.new)) t.calls }

/-! ### A function more, a field more

An edit that adds a function changes nothing for those that do not call it, and before the edit
nobody does: `add` puts it, alone, in a finished program, as if it had always been there, and the
functions that call it now are then changed ones (`again`). `grow` puts fields at the end of a
record: what depends on the record is then changed too (`Elab` says which functions). -/

/-- Fields put at the end of the records of these names. -/
abbrev Growth := List (String × List FieldDef)

/-- `datas` with the fields of `g`. (Their types are the same before and after `Strings.erase`,
which leaves those of fields.) -/
def growDatas (g : Growth) (datas : List DataDef) : List DataDef :=
  if g.isEmpty then datas else datas.map fun d => match g.lookup d.name with
    | some fs => { d with fields := d.fields ++ fs }
    | none => d

/-- `xs` with `x` after the element `after` (`none`: before all) of those `index` places. -/
def insertAfter (xs : List Func) (index : Std.HashMap String Nat) (after : Option String)
    (x : Func) : Option (List Func × Std.HashMap String Nat) := do
  let i ← match after with
    | some n => (index[n]?).map (· + 1)
    | none => some 0
  unless i ≤ xs.length && !index.contains x.name do none
  let xs := (xs.toArray.insertIdx! i x).toList
  pure (xs, (xs.foldl (fun (h, i) f =>
    (if h.contains f.name then h else h.insert f.name i, i + 1)) (({} : Std.HashMap String Nat), 0)).1)

def grow (t : Tail) (g : Growth) : Tail :=
  { t with prog := { t.prog with datas := growDatas g t.prog.datas }, datas := growDatas g t.datas }

/-- `t` with the function `f`, as elaborated, after the function `after`; also `f` finished, and
before `Strings.erase`. No function of `t` calls `f`. `none`: it is not one that leaves every
other as it is (it uses an instance or a generic type, whose order is that of their first uses), or
may be an error. -/
def add (t : Tail) (f : Func) (after : Option String) : Option (Tail × Func × Func) := do
  let gs := t.datas.filter (!·.tparams.isEmpty)
  unless f.tparams.isEmpty && !f.isExtern && !f.isExport && !f.isKernel && !f.isSuspend && !f.isPartial &&
    !f.comptime && !f.musttail && !f.preserveNone && !f.usesUnsafe && !f.noabort && !f.genericBody && f.native.isNone && f.hw.isNone && f.models.isNone &&
    f.instOf.isNone && f.requires.isEmpty && f.ensures.isEmpty && f.loopInvs.isEmpty && f.decreases.isEmpty &&
    f.existsProof.isNone && f.hostSymbol.isNone && f.varArgs.isNone && f.origin == .user do none
  unless says t gs f == ([], [], false) do none
  let calls := CallMap.callsOf f
  unless calls.all fun c => c != f.name && t.index.contains c do none
  let mono := { f with recGroup := [] }
  let g := Strings.eraseFunc mono
  let (funcs, index) ← insertAfter t.prog.funcs t.index after g
  pure ({ t with prog := { t.prog with funcs }, index, calls := t.calls.insert g.name (CallMap.callsOf g) }, g, mono)

end Tail

end Clever.Core
