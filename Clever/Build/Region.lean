import Lean.CompactedRegion
import Std.Data.HashSet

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

/-- Parse a `parts2` manifest: each line after the header is `<fileName> <sum>`. -/
private def parseManifest (path : FilePath) (text : String) : Option (Array (String × String)) := do
  let pre := path.fileName.getD "" ++ "."
  match text.splitOn "\n" with
  | "parts2" :: lines =>
    let mut out := Array.mkEmpty lines.length
    for l in lines do
      match l.splitOn " " with
      | [fname, sum] =>
        if fname.startsWith pre && !fname.contains '/' && !sum.isEmpty then
          out := out.push (fname, sum)
        else none
      | _ => none
    if out.isEmpty then none else some out
  | _ => none

/-- Keep `root` and `parts` at `path`, each compacted by a task of its own: compacting is a pass
over a table of every object, slow and the slower the more there are. What two parts share is
written twice.

`files`: what `readParts?` said of the write that the caller started from (the root first). Where
`reuse[k]` is `true` the caller has found the `k`th of that write (`0`: the root) to be what it is
now: its file is kept in place, and nothing is written for it. It is never the file that the manifest
names now, which may be another build's. The manifest at `path` names each part's file and
checksum, and is put there last: a reader sees one write or the other. -/
def writeParts {α β : Type} (path : FilePath) (name : String) (root : α) (parts : Array β)
    (reuse : Array Bool := #[]) (files : Array (String × String) := #[]) : IO Unit := do
  let gen := s!"g{← IO.Process.getPID}t{← IO.monoNanosNow}"
  let some dir := path.parent | return
  try
    IO.FS.createDirAll dir
    let old ← partFiles path
    let mut kept : Array (Option (String × String)) := Array.replicate (parts.size + 1) none
    if reuse.size == parts.size + 1 && files.size == parts.size + 1 then
      for k in [:parts.size + 1] do
        if reuse[k]! && (← (dir / files[k]!.1).pathExists) then kept := kept.set! k files[k]!
    let tasks ← parts.mapIdxM fun k x =>
      match kept[k + 1]! with
      | some entry => pure (Task.pure (Except.ok entry))
      | none => IO.asTask (prio := .dedicated) (one gen (k + 1) x)
    let first ← match kept[0]! with
      | some entry => pure (Except.ok entry)
      | none => (one gen 0 root).toBaseIO
    let rest := tasks.map (·.get)
    let mut entries : Array (String × String) := #[]
    for r in #[first] ++ rest do entries := entries.push (← IO.ofExcept r)
    let text := "\n".intercalate ("parts2" :: (entries.toList.map fun (f, s) => s!"{f} {s}"))
    -- (every part as it was, and nobody wrote since: there is nothing to say)
    if kept.all (·.isSome) && (← try some <$> IO.FS.readFile path catch _ => pure none) == some text then
      return
    let tmp : FilePath := s!"{path}.tmp{← IO.Process.getPID}"
    IO.FS.writeFile tmp text
    IO.FS.rename tmp path
    let live : Std.HashSet String := entries.foldl (fun h (f, _) => h.insert f) {}
    -- (a build that maps one of these now has it still, or starts from nothing)
    for p in old do
      unless live.contains (p.fileName.getD "") do remove p
  catch _ => for k in [:parts.size + 1] do remove (partFile path gen k)
where
  one {γ : Type} (gen : String) (k : Nat) (x : γ) : IO (String × String) := do
    let p := partFile path gen k
    writeRegion p s!"{name}{k}" x
    let sum := toString (sum64 (← IO.FS.readBinFile p))
    return (p.fileName.getD "", sum)
  remove (p : FilePath) : IO Unit := do try IO.FS.removeFile p catch _ => pure ()

/-- What `writeParts` put at `path`, and its files with their checksums (for the next
`writeParts`); `none` where there is nothing sound there. -/
def readParts? (α β : Type) [Nonempty α] [Nonempty β] (path : FilePath) :
    IO (Option (α × Array β × Array (String × String))) := do
  try
    let some dir := path.parent | return none
    let some entries := parseManifest path (← IO.FS.readFile path) | return none
    let (rootFile, rootSum) := entries[0]!
    let one (γ : Type) [Nonempty γ] (fname sum : String) : IO (Option γ) := do
      let p := dir / fname
      if sum != toString (sum64 (← IO.FS.readBinFile p)) then return none
      return some (← readRegion γ p)
    let partEntries := entries.extract 1 entries.size
    let tasks ← partEntries.mapM fun (fname, sum) => IO.asTask (one β fname sum)
    let some root ← one α rootFile rootSum | return none
    let mut parts := #[]
    for t in tasks do
      let some x ← IO.ofExcept (← IO.wait t) | return none
      parts := parts.push x
    return some (root, parts, entries)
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
