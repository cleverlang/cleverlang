import Clever.Build.AutoGc
import Clever.Build.Region
import Clever.Driver
import Clever.Hash.Fast

/-!
What the last build of a program left for the next one's front end (`Driver.Base`: the
elaboration snapshot, the checked program and its Flow), kept in `$CLEVER_CACHE/elab`. The file is
named by the compiler, the platform and the files of the build; whether it serves is decided by the
elaborator, which compares the declarations themselves.

The functions, in the forms the steps keep them, are nearly all of it. They are written in `Slice`s
beside the rest (`Region.writeParts`).

A base is tens of megabytes, and good for one compiler. So its name ends in that of its project (the
platform and the files), and when another compiler writes one of the same project, the last one's
goes (`AutoGc.supersede`).
-/

namespace Clever.Build.ElabCache
open System (FilePath)

/-- Where the base of the program of the files `paths` lives. -/
def path (dir : FilePath) (compiler platform : String) (paths : List String) : FilePath :=
  let name := Hash.Fast.hexStr s!"elab5 {compiler} {platform} {paths}" ++ "-" ++
    Hash.Fast.hexStr s!"elab project {platform} {paths}"
  dir / (name.take 2).toString / (name ++ ".elab")

/-- A part of every long list of a base. They are in about the same order, so the forms of one
function, which share much, are in one slice. -/
structure Slice where
  names   : Array (String × Array Pkg.Renamed) := #[]
  decls   : Array Syntax.Decl := #[]
  funcs   : Array Core.Func := #[]
  tail    : Array Core.Func := #[]
  checked : Array Core.Func := #[]
  flow    : Array Flow.Func := #[]
  datas   : Array Flow.DataSeg := #[]
  deriving Inhabited

private def slices : Nat := 16

/-- Slice `k` of `xs`. -/
private def cut {α : Type} (xs : Array α) (k : Nat) : Array α :=
  xs.extract (xs.size * k / slices) (xs.size * (k + 1) / slices)

/-- `b` without its long lists, and those. -/
def split (b : Driver.Base) : Driver.Base × Array Slice :=
  let files := (b.names.map (·.files)).getD #[]
  let decls := b.snap.decls.toArray
  let funcs := b.snap.st.funcs
  let tail := b.snap.tail.prog.funcs.toArray
  let checked := (b.checked.map (·.prog.funcs.toArray)).getD #[]
  let flow := (b.flow.map (·.module.funcs.toArray)).getD #[]
  let datas := (b.flow.map (·.module.datas.toArray)).getD #[]
  let { names, snap, checked := c, flow := fl } := b
  let names := names.map ({ · with files := #[] })
  let snap := { snap with decls := [], st := { snap.st with funcs := #[] }
                          tail := { snap.tail with prog := { snap.tail.prog with funcs := [] } } }
  let c := c.map fun c => { c with prog := { c.prog with funcs := [] }, shares := { c.shares with funcs := {} } }
  let fl := fl.map fun f => { f with module := { f.module with funcs := [], datas := [] } }
  ({ names, snap, checked := c, flow := fl }, (Array.range slices).map fun k =>
    { names := cut files k, decls := cut decls k, funcs := cut funcs k, tail := cut tail k, checked := cut checked k
      flow := cut flow k, datas := cut datas k })

/-- What `split` took apart. -/
def join (b : Driver.Base) (parts : Array Slice) : Driver.Base :=
  let all {α : Type} (f : Slice → Array α) : Array α := parts.foldl (fun out s => out ++ f s) #[]
  let { names, snap, checked := c, flow := fl } := b
  { names := names.map ({ · with files := all (·.names) })
    snap := { snap with decls := (all (·.decls)).toList, st := { snap.st with funcs := all (·.funcs) }
                        tail := { snap.tail with prog := { snap.tail.prog with funcs := (all (·.tail)).toList } } }
    checked := c.map fun c =>
      let fs := all (·.checked)
      { c with prog := { c.prog with funcs := fs.toList }
               -- (as `Moves.sharesOf` makes it: `Checked.of` holds the names to be distinct)
               shares := { c.shares with funcs := fs.foldl (fun h f => h.insert f.name f) (Std.HashMap.emptyWithCapacity fs.size) } }
    flow := fl.map fun f =>
      { f with module := { f.module with funcs := (all (·.flow)).toList, datas := (all (·.datas)).toList } } }

def read (p : FilePath) : IO (Option Driver.Base) :=
  return (← Region.readParts? Driver.Base Slice p).map fun (b, parts) => join b parts

/-- The files of a build (`Pkg.Place`), beside its base: they are read first, for the places of
the next one's. -/
private def placesPath (p : FilePath) : FilePath := p.toString ++ ".places"

def placesOf (b : Driver.Base) : Array Pkg.Place :=
  match b.names with
  | some k => (k.tables.files.zip k.files).map fun (f, key, _) => { start := f.seg.start, lines := f.lines, key }
  | none => #[]

def readPlaces (p : FilePath) : IO (Array Pkg.Place) :=
  return (← Region.read? (Array Pkg.Place) (placesPath p)).getD #[]

def write (p : FilePath) (b : Driver.Base) : IO Unit := do
  Region.write (placesPath p) "places" (placesOf b)
  let (root, parts) := split b
  Region.writeParts p (p.fileName.getD "elab") root parts
  let some snaps := p.parent.bind (·.parent) | return
  -- (`writeParts` says nothing where it could not write)
  if ← p.pathExists then AutoGc.supersede snaps (p.fileStem.getD "")
  -- `clever check` and `clever test` keep theirs in `units/`, and are done with that cache now; a
  -- build is not with its own, and looks after it at its end (`Pkg.Build.buildBy`)
  if let some cache := snaps.parent then
    if cache.fileName == some "units" then AutoGc.maybeRun cache ""

end Clever.Build.ElabCache
