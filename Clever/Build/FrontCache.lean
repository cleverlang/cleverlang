import Clever.Build.AstCache
import Clever.Build.ElabCache
import Clever.Pkg.Resolve

/-!
What the front end of a package build can start from: the parsed files (`Build.AstCache`) and
what the last build left (`Build.ElabCache`), both under one cache directory.
-/

namespace Clever.Build.FrontCache
open System (FilePath)

structure Loaded where
  parsed : Array (Option (Pkg.PFile × Array Syntax.Token)) := #[]
  snap : Option Driver.Base := none
  /-- Where that lives; `none`: nothing is cached. -/
  snapPath : Option FilePath := none
  /-- The files are in the lines of the build that left `snap` (`Pkg.Align`): good for as long as
  the edit is checked alone and is right. -/
  moved : Option Pkg.Moved := none
  /-- With `moved`: the same in the lines of the source, with nothing to start from. -/
  whole : Option (IO AstCache.Files) := none
  /-- `Pkg.segments` of the source, where it is a combined one. -/
  segs : Option (List Pkg.Seg × String) := none

/-- `phase NAME` under `CLEVER_BUILD_TIMING=1`: the time since the last one, on standard error. -/
def phases : IO (String → IO Unit) := do
  if (← IO.getEnv "CLEVER_BUILD_TIMING") != some "1" then return fun _ => pure ()
  let last ← IO.mkRef (← IO.monoNanosNow)
  return fun name => do
    let now ← IO.monoNanosNow
    IO.eprintln s!"  [time] {name}: {(now - (← last.get)) / 100000 |> fun t => s!"{t / 10}.{t % 10}"} ms"
    last.set now

/-- What `dir` holds for the combined source `src` (a single file is not cached: it is small).
`tag`: builds that keep more than others have their own. `align`: the files may be read in the
lines of the last build. `CLEVER_ELAB_CACHE=0` elaborates everything (to compare). -/
def load (dir : FilePath) (compiler : String) (platform : Core.Platform) (src : String)
    (tag : String := "") (align : Bool := true) : IO Loaded := do
  unless Pkg.isCombined src do return {}
  let ast := dir / "ast"
  let split := Pkg.segments src
  let segs := split.1.toArray
  if (← IO.getEnv "CLEVER_ELAB_CACHE") == some "0" then
    return { parsed := ← AstCache.files ast compiler segs, segs := some split }
  let segKey (s : Pkg.Seg) : String :=
    s!"{s.pkg}:{s.mod}:{(s.path : FilePath).fileName.getD s.path}"
  let p := ElabCache.path (dir / "elab") compiler (reprStr platform ++ tag) (split.1.map segKey)
  let base ← IO.asTask (ElabCache.read p)
  if align then
    let places ← ElabCache.readPlaces p
    if let some (parsed, moved) ← AstCache.aligned ast compiler segs places then
      let last ← IO.ofExcept (← IO.wait base)
      if moved.isNone then return { parsed, snap := last, snapPath := some p, segs := some split }
      if let some b := last then
        -- (another build may have written one and not yet the other)
        if ElabCache.placesOf b == places then
          return { parsed, snap := some b, snapPath := some p, moved, segs := some split
                   whole := some (AstCache.files ast compiler segs) }
  let parsed ← AstCache.files ast compiler segs
  return { parsed, snap := ← IO.ofExcept (← IO.wait base), snapPath := some p, segs := some split }

/-- `l` in the lines of the source. -/
def Loaded.inPlace (l : Loaded) : IO Loaded := do
  match l.whole with
  | some files => return { parsed := ← files, snapPath := l.snapPath, segs := l.segs }
  | none => return l

/-- Say it under `CLEVER_ELAB_VERBOSE=1`. -/
def tell (msg : String) : IO Unit := do
  if (← IO.getEnv "CLEVER_ELAB_VERBOSE") == some "1" then IO.eprintln s!"clever cache: {msg}"

/-- `CLEVER_ELAB_VERBOSE=1`: say how much of the program was elaborated and checked. -/
def Loaded.report (l : Loaded) (c : Driver.Checked) : IO Unit := do
  if l.snapPath.isSome && (← IO.getEnv "CLEVER_ELAB_VERBOSE") == some "1" then
    IO.eprintln <| "clever cache: " ++ match c.changed, c.base with
      | some fs, _ => s!"{fs.length} functions elaborated and checked again"
      | none, some _ => "checked whole, snapshot written"
      | none, none => "elaboration resumed from the snapshot, checked whole"

/-- Keep what the front end made for the next build, where it made anything. Only once every
check of the program passed. `flow`: its module (`Driver.Base.flow`). -/
def Loaded.keep (l : Loaded) (c : Driver.Checked)
    (flow : Unit → Option Flow.Relower.Base := fun _ => none) : IO Unit := do
  l.report c
  if let some p := l.snapPath then
    if let some b := c.base then ElabCache.write p { b () with flow := flow () } l.snap

/-- `Driver.frontWarnings` of `src`, which `l` was loaded for. -/
def Loaded.warnings (l : Loaded) (file src : String) (core : Core.Program) : List String :=
  match l.segs with
  | some (segs, _) => core.warnings.map fun w => Driver.formatError file (Pkg.relocateIn segs w)
  | none => Driver.frontWarnings file src core

/-- `Driver.checkSource` from `l`, and what it was in the end made from. -/
def Loaded.check (l : Loaded) (src : String) : IO (Except String (Core.Program × Driver.Checked)) := do
  let go (l : Loaded) := Driver.checkSource src l.parsed l.snap l.snapPath.isSome l.moved l.segs
  match go l with
  | .ok r =>
    -- (what is said of the program, against what is said of it in its own lines)
    if l.moved.isSome && Driver.incrVerify () then
      let said (c : Core.Program) := (c.warnings, Core.Effects.render c)
      match go {} with
      | .ok own => if said own.1 != said r.1 then
          return .error "CLEVER_INCR_VERIFY: in the source's own lines the check says something else"
      | .error e => return .error s!"CLEVER_INCR_VERIFY: refused in its own lines: {e}"
    return .ok r
  | .error e =>
    if Driver.incrVerifyFound e || l.moved.isNone then return .error e
    tell s!"not checked alone: {e}"
    return go (← l.inPlace)

/-- `Driver.checkSourceWith` with the tests, from `l`. -/
def Loaded.checkTests (l : Loaded) (src : String) :
    IO (Except String (Core.Program × Driver.Checked × List Syntax.Tests.TestCase)) := do
  let go (l : Loaded) := Driver.checkSourceWith true src l.parsed l.snap l.snapPath.isSome l.moved l.segs
  match go l with
  | .ok r => return .ok r
  | .error e =>
    if Driver.incrVerifyFound e || l.moved.isNone then return .error e
    tell s!"not checked alone: {e}"
    return go (← l.inPlace)

end Clever.Build.FrontCache
