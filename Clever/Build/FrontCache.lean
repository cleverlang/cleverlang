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

/-- What `dir` holds for the combined source `src` (a single file is not cached: it is small).
`tag`: builds that keep more than others have their own. `CLEVER_ELAB_CACHE=0` elaborates everything (to compare). -/
def load (dir : FilePath) (compiler : String) (platform : Core.Platform) (src : String)
    (tag : String := "") : IO Loaded := do
  unless Pkg.isCombined src do return {}
  if (← IO.getEnv "CLEVER_ELAB_CACHE") == some "0" then
    return { parsed := ← AstCache.files (dir / "ast") compiler src }
  let p := ElabCache.path (dir / "elab") compiler (reprStr platform ++ tag)
    ((Pkg.segments src).1.map (·.path))
  let base ← IO.asTask (ElabCache.read p)
  let parsed ← AstCache.files (dir / "ast") compiler src
  return { parsed, snap := ← IO.ofExcept (← IO.wait base), snapPath := some p }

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
    if let some b := c.base then ElabCache.write p { b () with flow := flow () }

end Clever.Build.FrontCache
