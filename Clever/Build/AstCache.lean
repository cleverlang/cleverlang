import Clever.Build.Region
import Clever.Pkg.Resolve
import Clever.Hash.Fast
import Clever.Par

/-!
The parsed files of a package build, kept in `$CLEVER_CACHE/ast`: a file whose text and place
in the combined source did not change is neither lexed nor parsed again (`Pkg.parseFile` is a
function of those). An entry is the objects themselves, mapped back in
(`Build.Region`), so it is good only for the compiler that wrote it, which its key
names (`Build.Region`).
-/

namespace Clever.Build.AstCache
open System (FilePath)

/-- What an entry holds: its whole key, and what `Pkg.parseFile` answered. -/
structure Entry where
  key : String
  file : Pkg.PFile
  toks : Array Syntax.Token
  deriving Inhabited

/-- Everything `Pkg.parseFile s i` reads, and the compiler. -/
private def keyOf (compiler : String) (s : Pkg.Seg) (i : Nat) : String :=
  s!"ast2 {compiler} {i} {s.start} {s.isEntry} {repr (s.path, s.pkg, s.mod, s.deps, s.hash)} " ++
    s!"{s.text.utf8ByteSize} {Hash.Fast.hexStr s.text}"

/-- Re-exported for callers (`Pkg.Build` Flow snapshot checksums). -/
abbrev sum64 := Region.sum64

/-- `Pkg.parseFile` of every file of the combined source `src`, from `dir` where it is there,
else parsed now and kept. `none`: the file does not parse (`Pkg.resolve` says why). A cache
that cannot be read or written is one that has nothing. The files are read, or parsed, side by
side; a parsed one is mapped back in from its entry, as a later build does: the objects of a
region are shared by threads at no cost, those a task made are counted atomically. -/
def files (dir : FilePath) (compiler src : String) :
    IO (Array (Option (Pkg.PFile × Array Syntax.Token))) := do
  let one (s : Pkg.Seg) (i : Nat) : IO (Option (Pkg.PFile × Array Syntax.Token)) := do
    let key := keyOf compiler s i
    let name := Hash.Fast.hexStr key
    let path := dir / (name.take 2).toString / (name ++ ".ast")
    let kept : IO (Option (Pkg.PFile × Array Syntax.Token)) := do
      let some e ← Region.read? Entry path | return none
      return if e.key == key then some (e.file, e.toks) else none
    if let some r ← kept then return some r
    let .ok (file, toks) := Pkg.parseFile s i | return none
    let file := { file with key := name }
    Region.write path name ({ key, file, toks } : Entry)
    return (← kept) <|> some (file, toks)
  let segs := (Pkg.segments src).1.toArray
  -- a few files a task: most are small
  let tasks ← (Par.chunks ((segs.size + 63) / 64) segs.zipIdx).mapM fun c =>
    IO.asTask (c.mapM fun (s, i) => one s i)
  let mut out := #[]
  for t in tasks do out := out ++ (← IO.ofExcept (← IO.wait t))
  return out

end Clever.Build.AstCache
