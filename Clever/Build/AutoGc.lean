import Std.Time.DateTime.Timestamp
import Std.Data.HashMap

/-!
# Clever.Build.AutoGc — a cache that stays within its budget by itself

Every cache here is named by content and by the compiler, so nothing in it is ever wrong and,
without somebody running `clever cache gc`, nothing in it ever goes: each new compiler leaves all
that the last one kept. `maybeRun` is called at the end of a build (`Pkg.Build.buildBy`) and of a
check that kept a new snapshot (`ElabCache.write`). At most once in ten minutes it looks at the
cache, and

1. removes what is garbage whatever the size: snapshots of the front end whose project has one by
   a newer compiler (`elab/.projects`), temporary files older than a day;
2. if more than the budget is left, removes entries until three quarters of it are: first
   the snapshots of compilers that did not say whose they are and those in forms that no compiler
   writes any more (`legacy`), then what was used longest ago.

A build looks after `build/` and a check after `units/`; each then looks after the other too, where the
two are beside each other (`sibling`): a cache that only one of them still uses does not stay as the other
left it. Each has a budget, a stamp and a rate of its own.

An **entry** is all the files of one key, or a whole directory of `out/`, `work/`, ... It is never
removed while

* it was written in the last ten minutes, or has a temporary file of the last day;
* the build that calls this needs it (`keep`, and the tools of `currentCompiler` in `nat/`);
* another build is running (`building`) and the entry is one that a build finds first and opens later
  (`Part.held`: objects, executables). The rest is read at once, and what is not there is made again.

"Used" is the later of the times the file system has for reading and writing. APFS, and Linux with
`relatime`, record few reads, so there it is nearly the time of writing: an old entry still in
use may go, and costs one build that makes it again.

    CLEVER_CACHE_AUTO_GC=0            never
    CLEVER_CACHE_MAX_MB=N             the budget of a cache directory (2048)
    CLEVER_CACHE_GC_INTERVAL_SEC=N    how often at most (600)
    CLEVER_CACHE_GC_MIN_AGE_SEC=N     what was written since is left alone (600)
-/

namespace Clever.Build.AutoGc
open System (FilePath)

/-- Seconds since 1970. -/
private def now : IO Int := return (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val

private def number (var : String) (default : Nat) : IO Nat :=
  return ((← IO.getEnv var).bind (·.trimAscii.toString.toNat?)).getD default

private def attempt {α : Type} (act : IO α) : IO (Option α) := try some <$> act catch _ => pure none

private def stampOf (root : FilePath) : FilePath := root / ".last-gc"

/-- Was the last sweep so long ago (or never, or, by a clock since set back, yet to come)? -/
private def stale (root : FilePath) : IO Bool := do
  let some m ← attempt (stampOf root).metadata | return true
  -- (empty: made by `claim`, for the first sweep)
  if m.byteSize == 0 then return true
  let age := (← now) - m.modified.sec
  return age < 0 || age ≥ (← number "CLEVER_CACHE_GC_INTERVAL_SEC" 600)

/-- Would `maybeRun` look at the cache? One `stat` where the answer is no. -/
def due (root : FilePath) : IO Bool := do
  if (← IO.getEnv "CLEVER_CACHE_AUTO_GC") == some "0" then return false
  try stale root catch _ => return false

/-! ## Builds in progress -/

private def buildingDir (root : FilePath) : FilePath := root / ".building"

/-- Say that a build is running, until `built` (or for an hour, if it is killed). -/
def building (root : FilePath) : IO (Option FilePath) := attempt do
  let f := buildingDir root / s!"{← IO.Process.getPID}-{← IO.monoNanosNow}"
  IO.FS.createDirAll (buildingDir root)
  IO.FS.writeFile f ""
  return f

def built (mark : Option FilePath) : IO Unit := do
  if let some f := mark then discard <| attempt (IO.FS.removeFile f)

/-- Is there a build but those that have ended? The marks of killed ones are removed. -/
private def othersBuild (root : FilePath) (t : Int) : IO Bool := do
  let mut any := false
  for e in (← attempt (buildingDir root).readDir).getD #[] do
    let some m ← attempt e.path.symlinkMetadata | continue
    if t - m.modified.sec < 3600 then any := true else built (some e.path)
  return any

/-! ## Entries -/

/-- A directory of the cache. -/
private structure Part where
  name : String
  /-- A build looks whether an entry is there, and opens it later. -/
  held : Bool := false

/-- The directories of `build/` and of `units/`. (`flow/snap` holds one directory for each
program.) -/
private def parts : List Part :=
  (["elab", "ast", "flow", "flow/snap", "direct", "prelude", "tok", "tc", "llvm-abi", "lockok",
    "src", "c", "check"].map ({ name := · })) ++
  (["out", "obj", "llvm-obj", "linkobj", "wasm", "work", "nat", "lto"].map ({ name := ·, held := true }))

private structure Entry where
  /-- Files, or one directory. -/
  paths : Array FilePath := #[]
  isDir : Bool := false
  bytes : Nat := 0
  used  : Int := 0
  wrote : Int := 0
  /-- The last write of a temporary file in it. -/
  tmp   : Option Int := none
  /-- Not to be removed now. -/
  held  : Bool := false
  /-- To be removed before others: it is of a compiler that no longer runs, as far as one can say. -/
  old   : Bool := false
  /-- To be removed in any case. -/
  dead  : Bool := false
  deriving Inhabited

/-- Is the file `name` of a form that was written before: parsed files as mapped objects (`.ast`, now
the compressed `.src`), Flow snapshots as such (`.reg`, now `.csnap`)? They are ten to a hundred times
as large as what replaced them. -/
private def legacy (part name : String) : Bool :=
  let is (ext : String) := name.endsWith ext || name.endsWith (ext ++ ".sum")
  (part == "ast" && is ".ast") || (part == "flow/snap" && is ".reg")

private def isTmp (name : String) : Bool := name.contains ".tmp"

private def Entry.add (u : Entry) (name : String) (m : IO.FS.Metadata) : Entry :=
  { u with bytes := u.bytes + m.byteSize.toNat
           used := max u.used (max m.accessed.sec m.modified.sec), wrote := max u.wrote m.modified.sec
           tmp := if isTmp name then some (max (u.tmp.getD m.modified.sec) m.modified.sec) else u.tmp }

/-- `u` with every file below `d`. Links are not followed. `part`: the directory of the cache. -/
private partial def addTree (part : String) (u : Entry) (d : FilePath) : IO Entry := do
  let mut u := u
  for e in (← attempt d.readDir).getD #[] do
    let some m ← attempt e.path.symlinkMetadata | continue
    u ← if m.type == .dir then addTree part u e.path
      else pure { u.add e.fileName m with old := u.old || legacy part e.fileName }
  return u

private def isShard (n : String) : Bool :=
  n.length == 2 && n.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- The entries in `d` with their keys: a directory, or the files whose names are the same up to the
first `.`; a temporary file is one for itself. `top`: directories named by a key's first two digits
hold entries themselves. Other names with a dot in front are not entries. -/
private partial def entriesIn (part : String) (d : FilePath) (top : Bool) : IO (Array (String × Entry)) := do
  let mut out := #[]
  let mut byKey : Std.HashMap String Entry := {}
  let mut tasks := #[]
  for e in (← attempt d.readDir).getD #[] do
    let name := e.fileName
    if name.startsWith "." then continue
    if top && isShard name then
      -- (a link by such a name has no entries: below, what is no file or directory is left alone)
      if (← attempt e.path.symlinkMetadata).any (·.type == .dir) then
        tasks := tasks.push (← IO.asTask (entriesIn part e.path false))
      continue
    let some m ← attempt e.path.symlinkMetadata | continue
    match m.type with
    | .dir =>
      let u ← addTree part { paths := #[e.path], isDir := true, wrote := m.modified.sec, used := m.modified.sec } e.path
      out := out.push (name, if isTmp name then { u with tmp := some u.wrote } else u)
    | .file =>
      let key := if isTmp name then name else (name.takeWhile (· != '.')).toString
      byKey := byKey.alter key fun u =>
        let u := (u.getD {}).add name m
        some { u with paths := u.paths.push e.path, old := u.old || legacy part name }
    | _ => pure ()
  for t in tasks do out := out ++ (← IO.ofExcept (← IO.wait t))
  return out ++ byKey.toArray

/-! ## The projects of `elab/`

A snapshot is named `<key>-<project>`: `key` hashes the compiler too, `project` only the platform
and the files of the program. `elab/.projects/<project>.cur` has the key that was written last. -/

private def projectsDir (snaps : FilePath) : FilePath := snaps / ".projects"

/-- `key` and `project` of a snapshot's name (without extension). -/
private def projectOf? (name : String) : Option (String × String) :=
  let hex (s : String) := s.length == 32 && s.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')
  match name.splitOn "-" with
  | [key, project] => if hex key && hex project then some (key, project) else none
  | _ => none

private def current? (snaps : FilePath) (project : String) : IO (Option String) :=
  return (← attempt (IO.FS.readFile (projectsDir snaps / (project ++ ".cur")))).map (·.trimAscii.toString)

/-- The snapshot `name` was written in `snaps`: the one that the compiler before this one left of the
same project, tens of megabytes that no build is likely to read again, goes at once. -/
def supersede (snaps : FilePath) (name : String) : IO Unit := discard <| attempt do
  let some (key, project) := projectOf? name | return
  let was ← current? snaps project
  if was == some key then return
  let cur := projectsDir snaps / (project ++ ".cur")
  IO.FS.createDirAll (projectsDir snaps)
  let tmp : FilePath := s!"{cur}.tmp{← IO.Process.getPID}"
  IO.FS.writeFile tmp key
  IO.FS.rename tmp cur
  let some was := was | return
  -- (what the file says is part of a path below)
  let gone := s!"{was}-{project}"
  if (projectOf? gone).isNone then return
  for e in ← (snaps / (was.take 2).toString).readDir do
    if e.fileName.startsWith (gone ++ ".") && !isTmp e.fileName then
      discard <| attempt (IO.FS.removeFile e.path)

/-! ## The sweep -/

/-- Entries of `elab/` that newer compilers replaced; what `.projects` says of snapshots that are
gone is removed. -/
private def markElab (snaps : FilePath) (us : Array (String × Entry)) : IO (Array (String × Entry)) := do
  let names : Std.HashMap String Unit := us.foldl (fun h (n, _) => h.insert n ()) {}
  let mut cur : Std.HashMap String String := {}
  for e in (← attempt (projectsDir snaps).readDir).getD #[] do
    let project := (e.fileName.takeWhile (· != '.')).toString
    if let some key ← current? snaps project then
      if names.contains s!"{key}-{project}" then cur := cur.insert project key
      -- (one written since the entries were read is there)
      else if !(← (snaps / (key.take 2).toString / s!"{key}-{project}.elab").pathExists) then
        discard <| attempt (IO.FS.removeFile e.path)
  return us.map fun (n, u) => (n, match projectOf? n with
    | some (key, project) => { u with dead := cur[project]?.any (· != key) }
    | none => { u with old := true })

private def scan (root : FilePath) (currentCompiler : String) : IO (Array Entry) := do
  let tasks ← parts.toArray.filterMapM fun p => do
    let d := root / p.name
    -- (not what a link names)
    unless (← attempt d.symlinkMetadata).any (·.type == .dir) do return none
    return some (p, ← IO.asTask do
      let us ← entriesIn p.name d true
      let us := if p.name == "flow" then us.filter (·.1 != "snap") else us
      if p.name == "elab" then markElab d us else pure us)
  let others ← othersBuild root (← now)
  let mut out := #[]
  for (p, t) in tasks do
    for (n, u) in ← IO.ofExcept (← IO.wait t) do
      out := out.push { u with held := (p.held && others) ||
        -- (a check does not know the hash of the native backend's compiler)
        (p.name == "nat" && (n == currentCompiler || currentCompiler.isEmpty)) }
  return out

private def remove (u : Entry) : IO Bool := do
  try
    if u.isDir then
      -- out of the way first: a reader has all of it or nothing
      let some d := u.paths[0]? | return false
      let gone : FilePath := s!"{d}.tmp{← IO.Process.getPID}-gc"
      IO.FS.rename d gone
      IO.FS.removeDirAll gone
    else
      for p in u.paths do
        try IO.FS.removeFile p catch e => if ← p.pathExists then throw e
    return true
  catch _ => return false

/-- Remove `us`, the first first, by a few threads at once, for `ms` milliseconds at most: after
years without a sweep there may be hundreds of thousands, and the next sweep goes on. -/
private def removeAll (us : Array Entry) (ms : Nat) : IO Unit := do
  let next ← IO.mkRef 0
  let stop := (← IO.monoMsNow) + ms
  let worker : IO Unit := do
    for _ in [0:us.size] do
      let some u := us[← next.modifyGet fun n => (n, n + 1)]? | break
      if (← IO.monoMsNow) ≥ stop then break
      discard <| remove u
  let ts ← (List.range (min 8 us.size)).mapM fun _ => IO.asTask worker .dedicated
  for t in ts do discard <| IO.wait t

private def sweep (root : FilePath) (currentCompiler : String) (keep : Array FilePath) : IO Unit := do
  let target := (← number "CLEVER_CACHE_MAX_MB" 2048) * 1000000
  let minAge ← number "CLEVER_CACHE_GC_MIN_AGE_SEC" 600
  let us ← scan root currentCompiler
  let t ← now
  let kept := keep.map (·.toString)
  let free := us.filter fun u =>
    !u.held && !u.tmp.any (t - · < 86400) && t - u.wrote ≥ minAge &&
      !u.paths.any fun p => kept.any fun k => k == p.toString || k.startsWith (p.toString ++ "/")
  let isDead (u : Entry) := u.dead || u.tmp.isSome
  let mut gone := free.filter isDead
  let sum (us : Array Entry) := us.foldl (· + ·.bytes) 0
  let mut left := sum us - sum gone
  if left > target then
    for u in (free.filter (!isDead ·)).qsort fun a b => if a.old != b.old then a.old else a.used < b.used do
      if left ≤ target / 4 * 3 then break
      left := left - u.bytes
      gone := gone.push u
  removeAll gone 3000

/-- The other one of `build/` and `units/`, where both are in one directory (`CLEVER_CACHE`). -/
private def sibling (root : FilePath) : Option FilePath :=
  match root.fileName, root.parent with
  | some "build", some d => some (d / "units")
  | some "units", some d => some (d / "build")
  | _, _ => none

private def runOne (root : FilePath) (currentCompiler : String) (keep : Array FilePath) : IO Unit := do
  unless ← due root do return
  try
    unless ← root.isDir do return
    -- one process sweeps: it has the lock (which ends with it), and says so before it starts
    let h ← IO.FS.Handle.mk (stampOf root) .append
    unless ← h.tryLock do return
    unless ← stale root do return
    IO.FS.writeFile (stampOf root) "the last sweep of this cache (Clever.Build.AutoGc)\n"
    sweep root currentCompiler keep
    h.unlock
  catch _ => pure ()

/-- Look after the cache at `root`, and its `sibling`, if that was not done for a while (see above).
`keep`: files in it that the caller still needs. Whatever goes wrong here, the build that calls it
went well. -/
def maybeRun (root : FilePath) (currentCompiler : String) (keep : Array FilePath := #[]) :
    IO Unit := do
  runOne root currentCompiler keep
  if let some other := sibling root then
    -- (not what a link names, nor a directory that only has the name: the compiler wrote a snapshot there)
    if (← attempt other.symlinkMetadata).any (·.type == .dir) && (← (projectsDir (other / "elab")).isDir) then
      runOne other currentCompiler keep

end Clever.Build.AutoGc
