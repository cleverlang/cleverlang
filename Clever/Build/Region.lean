import Lean.CompactedRegion

/-!
Objects kept in a file and mapped back in (`Lean.CompactedRegion`): good only for the compiler
that wrote them, which the caller's name for the file must say, and read as the type the
writer had. Mapping a damaged file would crash the compiler, so each has its bytes' checksum
beside it (`.sum`), checked first.
-/

namespace Clever.Build.Region
open System (FilePath)

/-- A checksum of `bytes` (`runtime/clever_exit.c`; `Hash.Fast` is ten times the cost here). -/
@[extern "clever_sum64"]
opaque sum64 (bytes : @& ByteArray) : UInt64

private unsafe def readImpl (α : Type) [Nonempty α] (path : FilePath) : IO α :=
  -- (the region is never freed: the objects live in it)
  return (← Lean.CompactedRegion.read (α := α) path #[]).1

@[implemented_by readImpl] private opaque readRegion (α : Type) [Nonempty α] (path : FilePath) :
    IO α

private unsafe def writeImpl {α : Type} (path : FilePath) (name : String) (x : α) : IO Unit := do
  discard <| Lean.CompactedRegion.save path (.str .anonymous name) x #[] none

@[implemented_by writeImpl] private opaque writeRegion {α : Type} (path : FilePath)
    (name : String) (x : α) : IO Unit

private def sumFile (path : FilePath) : FilePath := path.toString ++ ".sum"

/-- What `write` put at `path`; `none` where there is nothing sound there. -/
def read? (α : Type) [Nonempty α] (path : FilePath) : IO (Option α) := do
  try
    let sum ← IO.FS.readFile (sumFile path)
    if sum != toString (sum64 (← IO.FS.readBinFile path)) then return none
    return some (← readRegion α path)
  catch _ => return none

/-- The files of `writeParts` at `path`: the root (`0`) and the parts of the write `gen`. -/
private def partFile (path : FilePath) (gen : String) (k : Nat) : FilePath := s!"{path}.{gen}.{k}"

/-- The files at `path` in `partFile`'s form, of any write. -/
private def partFiles (path : FilePath) : IO (Array FilePath) := do
  let some dir := path.parent | return #[]
  let pre := path.fileName.getD "" ++ "."
  return (← dir.readDir).filterMap fun e =>
    match if e.fileName.startsWith pre then ((e.fileName.drop pre.length).toString.splitOn ".") else [] with
    | [gen, k] => if gen.startsWith "g" && k.isNat then some e.path else none
    | _ => none

/-- Keep `root` and `parts` at `path`, each compacted by a task of its own: compacting is a pass
over a table of every object, slow and the slower the more there are. What two parts share is
written twice. The file at `path` names the write and has the checksum of each of its files, and
is put there last: a reader sees one write or the other. -/
def writeParts {α β : Type} (path : FilePath) (name : String) (root : α) (parts : Array β) :
    IO Unit := do
  let gen := s!"g{← IO.Process.getPID}t{← IO.monoNanosNow}"
  try
    if let some d := path.parent then IO.FS.createDirAll d
    let old ← partFiles path
    let tasks ← parts.mapIdxM fun k x => IO.asTask (prio := .dedicated) (one gen (k + 1) x)
    let first ← (one gen 0 root).toBaseIO
    let rest := tasks.map (·.get)
    let mut sums := #[]
    for r in #[first] ++ rest do sums := sums.push (← IO.ofExcept r)
    let tmp : FilePath := s!"{path}.tmp{← IO.Process.getPID}"
    IO.FS.writeFile tmp ("\n".intercalate (gen :: sums.toList))
    IO.FS.rename tmp path
    -- (a build that maps one of these now has it still, or starts from nothing)
    for p in old do remove p
  catch _ => for k in [:parts.size + 1] do remove (partFile path gen k)
where
  one {γ : Type} (gen : String) (k : Nat) (x : γ) : IO String := do
    let p := partFile path gen k
    writeRegion p s!"{name}{k}" x
    return toString (sum64 (← IO.FS.readBinFile p))
  remove (p : FilePath) : IO Unit := do try IO.FS.removeFile p catch _ => pure ()

/-- What `writeParts` put at `path`; `none` where there is nothing sound there. -/
def readParts? (α β : Type) [Nonempty α] [Nonempty β] (path : FilePath) :
    IO (Option (α × Array β)) := do
  try
    let gen :: sum :: sums := (← IO.FS.readFile path).splitOn "\n" | return none
    let one (γ : Type) [Nonempty γ] (k : Nat) (sum : String) : IO (Option γ) := do
      let p := partFile path gen k
      if sum != toString (sum64 (← IO.FS.readBinFile p)) then return none
      return some (← readRegion γ p)
    let tasks ← sums.toArray.mapIdxM fun k sum => IO.asTask (one β (k + 1) sum)
    let some root ← one α 0 sum | return none
    let mut parts := #[]
    for t in tasks do
      let some x ← IO.ofExcept (← IO.wait t) | return none
      parts := parts.push x
    return some (root, parts)
  catch _ => return none

/-- Keep `x` at `path`. A cache that cannot be written is one that has nothing. -/
def write {α : Type} (path : FilePath) (name : String) (x : α) : IO Unit := do
  try
    if let some d := path.parent then IO.FS.createDirAll d
    let tmp : FilePath := s!"{path}.tmp{← IO.Process.getPID}"
    writeRegion tmp name x
    let sum := toString (sum64 (← IO.FS.readBinFile tmp))
    IO.FS.rename tmp path
    IO.FS.writeFile tmp sum
    IO.FS.rename tmp (sumFile path)
  catch _ => pure ()

end Clever.Build.Region
