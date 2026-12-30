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
written twice. When `reuse[k]` is `true` and the previous manifest at `path` names a live file for
part `k + 1`, that file is kept in place with zero bytes written to disk. The manifest at `path`
names each part's file and checksum, and is put there last: a reader sees one write or the other. -/
def writeParts {α β : Type} (path : FilePath) (name : String) (root : α) (parts : Array β)
    (reuse : Array Bool := #[]) : IO Unit := do
  let gen := s!"g{← IO.Process.getPID}t{← IO.monoNanosNow}"
  let some dir := path.parent | return
  try
    IO.FS.createDirAll dir
    let old ← partFiles path
    let prevManifest : Option (Array (String × String)) ←
      if reuse.size == parts.size && reuse.any id then
        try
          let txt ← IO.FS.readFile path
          match parseManifest path txt with
          | some entries =>
            if entries.size == parts.size + 1 then pure (some entries) else pure none
          | none => pure none
        catch _ => pure none
      else pure none
    let mut reused : Array (Option (String × String)) := Array.replicate parts.size none
    if let some prev := prevManifest then
      for k in [:parts.size] do
        if reuse[k]! then
          let (fname, sum) := prev[k + 1]!
          if ← (dir / fname).pathExists then
            reused := reused.set! k (some (fname, sum))
    let tasks ← parts.mapIdxM fun k x =>
      match reused[k]! with
      | some entry => pure (Task.pure (Except.ok entry))
      | none => IO.asTask (prio := .dedicated) (one gen (k + 1) x)
    let first ← (one gen 0 root).toBaseIO
    let rest := tasks.map (·.get)
    let mut entries : Array (String × String) := #[]
    for r in #[first] ++ rest do entries := entries.push (← IO.ofExcept r)
    let lines := "parts2" :: (entries.toList.map fun (f, s) => s!"{f} {s}")
    let tmp : FilePath := s!"{path}.tmp{← IO.Process.getPID}"
    IO.FS.writeFile tmp ("\n".intercalate lines)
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

/-- What `writeParts` put at `path`; `none` where there is nothing sound there. -/
def readParts? (α β : Type) [Nonempty α] [Nonempty β] (path : FilePath) :
    IO (Option (α × Array β)) := do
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
