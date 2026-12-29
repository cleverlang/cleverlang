import Clever.Pkg.Load

/-!
# Clever.Pkg.Direct — builds answered before the compiler starts

A build with no edit is a lookup, but the lookup used to cost what starting the compiler costs
(every module's initializers, some 30 ms), several `stat` processes and the reading of the
sources. So a command that succeeded leaves a **ticket** in `direct/` of the build cache: its key
(the compiler's identity, the working directory, the arguments, the variables a build reads), what
it printed, and everything the answer depends on with its identity at that time. The next run of
the same command checks the ticket in a constructor, before the Lean runtime is initialized
(`direct` in `runtime/clever_llvm_ffi.c`, which defines the file's format); if one thing differs
it does nothing, and the build runs as always and finds the caches of `Pkg.Build`.

What a ticket depends on:

* each source file, manifest and lock of the build, by device, inode, size, and the times of its
  last content and status change;
* the listing of each package directory, as far as the loader looks at it: a new source file;
* where the loader or a tool lookup found *nothing*: `clever.toml` in a directory above, an `opt`
  earlier on `PATH`. A file that appears there is a change;
* the tools and the SDK, and the output itself: one that was removed or overwritten is made again.

A file that changed after this process started may have been read before the change, so then no
ticket is written (`commit`). Whoever builds something a ticket cannot describe calls `refuse`.
-/

namespace Clever.Pkg.Direct

open System (FilePath)

/-- `device.inode.size.modified.changed` of a file (links followed), or `-` if there is none. -/
@[extern "clever_file_identity"]
opaque identity (path : @& String) : BaseIO String

/-- A digest of the names in a directory the package loader looks at; with `deep`, those of its
directories too. `-` if there is none. -/
@[extern "clever_dir_listing"]
opaque listing (path : @& String) (deep : Bool) : BaseIO String

@[extern "clever_direct_key"] private opaque key : BaseIO String
@[extern "clever_direct_ticket"] private opaque ticket : BaseIO String
@[extern "clever_direct_started"] private opaque started : BaseIO UInt64
@[extern "clever_exec"] private opaque execv (args : @& Array String) : BaseIO UInt32

/-- What the ticket of this command will say. -/
structure State where
  /-- Dependencies by line, `file PATH`, `dir PATH` or `tree PATH`, and whether this command
  itself may have just written it. -/
  deps : Std.HashMap String Bool := {}
  refused : Bool := false
  /-- What the next run of this command prints (`say`). -/
  print : String := ""
  deriving Inhabited

initialize state : IO.Ref State ← IO.mkRef {}

private def add (line : String) (own := false) : BaseIO Unit :=
  state.modify fun s => if s.deps.contains line then s else { s with deps := s.deps.insert line own }

private def absolute (p : FilePath) : IO FilePath := do
  if p.isAbsolute then return p
  return (← IO.currentDir) / p

/-- The answer depends on the file at `p`, or on there being none. -/
def file (p : FilePath) : IO Unit := do add s!"file {← absolute p}"

/-- `p` is what the command made. -/
def output (p : FilePath) : IO Unit := do add s!"file {← absolute p}" true

/-- This command has no ticket. -/
def refuse : BaseIO Unit := state.modify ({ · with refused := true })

/-- The next run of this command prints `line`. -/
def say (line : String) : BaseIO Unit := state.modify fun s => { s with print := s.print ++ line ++ "\n" }

/-- The directories of a package below its `src/`, and the source files in them. -/
private partial def tree (dir : FilePath) : IO Unit := do
  add s!"tree {dir}"
  for e in ← dir.readDir do
    if Pkg.isSourceFile e.fileName then file e.path
    else if !e.fileName.startsWith "." then
      -- (the loader does not follow links)
      if (← e.path.symlinkMetadata).type == .dir then tree e.path

/-- `package`, which may throw. -/
private partial def packageFiles (dir : FilePath) : IO Unit := do
  let dir ← try IO.FS.realPath dir catch _ => absolute dir
  if (← state.get).deps.contains s!"dir {dir}" then return
  add s!"dir {dir}"
  let manifest := dir / Pkg.manifestFile
  file manifest
  -- (the build did without it: what counts is that it is still not there)
  unless ← dir.isDir do return
  for e in ← dir.readDir do
    if Pkg.isSourceFile e.fileName then file e.path
  if ← (dir / "src").isDir then tree (dir / "src")
  if ← manifest.pathExists then
    match Pkg.parseManifest manifest.toString (← IO.FS.readFile manifest) with
    | .error _ => refuse
    | .ok m =>
      -- (C files, which the C compiler reads with their headers)
      unless m.objects.isEmpty do refuse
      for d in m.deps ++ m.overrides do
        if let some p := d.path then packageFiles (dir / p)

/-- A build that succeeded does not fail because its ticket cannot be written. -/
private def orRefuse (act : IO Unit) : IO Unit := do
  try act catch _ => refuse

/-- The package in `dir`: its manifest and its source files, wherever it keeps them, and the
packages its `[deps]` name by path. -/
def package (dir : FilePath) : IO Unit := orRefuse (packageFiles dir)

/-- The program whose entry file is `entry`, loaded as `src` (`Driver.loadSource`): its files,
the packages they are in, and each directory above that was asked for a `clever.toml`. -/
def program (entry : FilePath) (src : String) : IO Unit := orRefuse do
  file entry
  -- `@budget` measures the output after the build and may print
  if (src.splitOn "@budget").length > 1 then refuse
  if !Pkg.isCombined src then
    -- the expansions of `generate`, beside the file
    let name := entry.toString
    let stem := if name.endsWith ".clvr" then name.dropEnd 5 else if name.endsWith ".clv" then name.dropEnd 4 else name.toSlice
    file (stem.toString ++ ".gen.clvr")
    file (stem.toString ++ ".gen.clv")
    return
  let real ← try IO.FS.realPath entry catch _ => absolute entry
  let mut files := #[real]
  for s in (Pkg.segments src).1 do
    unless s.path.isEmpty || s.isEntry do files := files.push (← absolute s.path)
  let mut seen : Std.HashSet String := {}
  for f in files do
    file f
    let mut dir := f.parent
    -- the loader takes the nearest manifest (`findManifestUp`), or that above a `src/`
    -- (`srcRootOf`); of one further up it only sees that it is there
    let mut found := false
    let mut below := ""
    for _ in [0:256] do
      let some d := dir | break
      if seen.contains d.toString then break
      seen := seen.insert d.toString
      file (d / Pkg.manifestFile)
      if ← (d / Pkg.manifestFile).pathExists then
        if !found || below == "src" then packageFiles d
        found := true
      below := d.fileName.getD ""
      dir := if d.parent == some d then none else d.parent
  -- where this compiler's `std` is (`Toolchain.root`)
  if let some r := (← Toolchain.selfPath).parent.bind (·.parent) then
    file (r / "toolchain.toml")
    if let some r := r.parent.bind (·.parent) then file (r / "lib" / "std" / Pkg.manifestFile)

/-- The time of the last status change in an `identity`, in nanoseconds. -/
private def changed (id : String) : Nat := ((id.splitOn ".").getLast?.bind (·.toNat?)).getD 0

/-- Leave the ticket of this command, which succeeded and, for `clever run --native`, is about to
become `program`. Never an error: without a ticket the next build is only slower. -/
def commit (program : Option FilePath := none) : IO Unit := do
  let (key, path, s) := (← key, ← ticket, ← state.get)
  if s.refused || key.isEmpty || path.isEmpty then return
  -- a build that shows its phases, tools or units has to run
  for v in ["CLEVER_BUILD_TIMING", "CLEVER_BUILD_DUMP", "CLEVER_TRACE_EXEC"] do
    if (← IO.getEnv v).any (!·.isEmpty) then return
  -- (a file system's clock may be a tick, up to 10 ms, behind)
  let limit := (← started).toNat - 20000000
  let head := ["clever-direct 1", key, toString ((s.print.splitOn "\n").length - 1)]
  let mut deps := #[]
  for (d, own) in s.deps do
    if d.contains '\n' then return
    let kind := (d.takeWhile (· != ' ')).toString
    let p := (d.drop (kind.length + 1)).toString
    let id ← if kind == "file" then identity p else listing p (kind == "tree")
    if kind == "file" && !own && changed id > limit then return
    if own && id == "-" then return
    deps := deps.push s!"{kind} {id} {p}"
  let program := (program.map (·.toString)).getD ""
  if program.contains '\n' then return
  let text := "\n".intercalate head ++ "\n" ++ s.print ++ program ++ "\n" ++
    String.join (deps.toList.map (· ++ "\n")) ++ "end\n"
  try
    let path : FilePath := path
    if let some d := path.parent then IO.FS.createDirAll d
    let tmp : FilePath := s!"{path}.tmp{← IO.Process.getPID}"
    IO.FS.writeFile tmp text
    IO.FS.rename tmp path
  catch _ => pure ()

/-- Become the program `exe` with these arguments: its streams, its exit status and the signals
it gets are this process's. Returns only on failure. -/
def exec (exe : FilePath) (args : List String) : IO UInt32 := do
  (← IO.getStdout).flush
  discard <| execv (#[exe.toString] ++ args)
  IO.eprintln s!"clever run: cannot run {exe}"
  return 2

end Clever.Pkg.Direct
