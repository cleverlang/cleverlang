import Clever.Build.TestCache
import Clever.Pkg.Build
import Clever.Pkg.Load
import Clever.Proof.Cache

/-!
# Clever.Cli.Cache — what the caches hold, and less of it

    clever cache stats                 the size of every cache, by directory
    clever cache gc [--max-mb N] [--proof-max-mb N] [--dry-run]
                                       remove the entries used longest ago until at most N MB
                                       (default 512) are left; and of the proof caches' SAT
                                       certificates, until at most N MB of those (default 512) are

Every cache is content-addressed: an entry that is gone is made again. What `gc` removes is an
**entry**, all its files or none (`Entry`): the parts of a snapshot, a record and its checksum, the
directory of a build. The least recently used goes first, by the later of the times the file system
has for reading and writing it.

`gc` removes only what is in a directory the compiler makes (`parts`), below a cache's root, and
never what a symbolic link names. It does not touch

* a temporary file (`.tmp`) of the last day: somebody is writing it;
* a directory in which something changed in the last ten minutes: a build may be working in it;
* the package store (dependencies, which are fetched, not made);
* the verdicts (`.json`) and proof objects (`.proof`, ..) of a proof cache: they are small, and one
  can stand for minutes of search. Its SAT certificates (`.lrat`) are nearly all of its bytes and
  have a budget of their own, `--proof-max-mb`: a run that misses one asks the solver again;
* the proof cache `CLEVER_PROVE_CACHE` names: other people may use it. `stats` shows it all.

The proof caches are the default one (`Proof.defaultCacheDir`) and `out/proof-cache` here, the
default of older compilers and what tests and scripts pass as `--cache`.

Sizes are the files' lengths: files the file system stores once and shares count each time.
-/

namespace Clever.Cli.Cache
open System (FilePath)

def usage : String := "clever cache stats | gc [--max-mb N] [--proof-max-mb N] [--dry-run]"

/-- A directory of a cache. -/
structure Part where
  /-- The cache it is of. -/
  group : String
  root : FilePath
  name : String
  what : String
  /-- Does `gc` remove its entries? -/
  collected : Bool := true

def Part.path (p : Part) : FilePath := if p.name.isEmpty then p.root else p.root / p.name

private def nonempty (v : String) : IO (Option FilePath) := do
  return (← IO.getEnv v).bind fun s => if s.isEmpty then none else some (s : FilePath)

/-- Every directory the compiler caches in, here and now. -/
def parts : IO (Array Part) := do
  let home : FilePath := (← IO.getEnv "HOME").getD "."
  let build ← Pkg.Build.cacheRoot
  let units ← do
    if let some c ← nonempty "CLEVER_CACHE" then pure (c / "units") else
    if let some x ← nonempty "XDG_CACHE_HOME" then pure (x / "clever" / "units") else
    pure (home / ".cache" / "clever" / "units")
  let sources := "sources of the last builds"
  let snapshot := "checked programs"
  let mut out := #[]
  for (n, what) in [("elab", snapshot), ("ast", sources), ("flow", "optimized functions"),
      ("flow/snap", "optimized programs"),
      ("obj", "objects"), ("llvm-obj", "objects"), ("linkobj", "objects"), ("lto", "objects"),
      ("wasm", "objects"), ("out", "whole builds"), ("work", "directories builds work in"),
      ("direct", "native builds"), ("nat", "the native backend"), ("llvm-abi", "target facts"),
      ("prelude", "parsed preludes"), ("tok", "sources seen"), ("tc", "digests of tools"),
      ("lockok", "locks checked")] do
    out := out.push { group := "build", root := build, name := n, what }
  for (n, what) in [("elab", snapshot), ("ast", sources), ("src", "sources compiled"), ("c", "C"),
      ("check", "sources checked"), ("tc", "digests of tools")] do
    out := out.push { group := "units", root := units, name := n, what }
  out := out.push { group := "tests", root := ← Build.TestCache.dir, name := "", what := "tests that passed" }
  -- (one directory under two names is counted once, and is the shared one if that is one of them)
  let shared ← nonempty "CLEVER_PROVE_CACHE"
  let mut seen := #[]
  for d in shared.toArray ++ #[← Proof.defaultCacheDir, "out/proof-cache"] do
    let real ← try IO.FS.realPath d catch _ => pure d
    if seen.contains real then continue
    seen := seen.push real
    let isShared := some d == shared
    out := out.push { group := "proofs", root := d, name := "", collected := !isShared
                      what := if isShared then "verdicts and proofs, shared" else "verdicts and proofs" }
  out := out.push { group := "store", root := ← Pkg.storeRoot, name := "", what := "fetched packages", collected := false }
  return out

/-- An entry: the files that go together. -/
structure Entry where
  /-- Files, or one directory. -/
  paths : Array FilePath := #[]
  isDir : Bool := false
  files : Nat := 0
  bytes : Nat := 0
  /-- When it was last read or written, and last written (seconds). -/
  used  : Int := 0
  wrote : Int := 0
  /-- The last write of a temporary file in it. -/
  tmp   : Option Int := none
  /-- A SAT certificate of a proof cache. -/
  cert  : Bool := false
  deriving Inhabited

private def isTmp (name : String) : Bool := (name.splitOn ".tmp").length > 1

private def Entry.add (u : Entry) (name : String) (m : IO.FS.Metadata) : Entry :=
  { u with files := u.files + 1, bytes := u.bytes + m.byteSize.toNat
           used := max u.used (max m.accessed.sec m.modified.sec), wrote := max u.wrote m.modified.sec
           tmp := if isTmp name then some (max (u.tmp.getD m.modified.sec) m.modified.sec) else u.tmp }

/-- May `gc` remove the entry `u` of `p`? Of a proof cache only certificates, and temporary files a
run left behind. -/
def Part.collects (p : Part) (u : Entry) : Bool :=
  p.collected && (p.group != "proofs" || u.cert || (u.tmp.isSome && !u.isDir))

/-- `u` with every file below `d`. A link is not followed, and nothing is said of what cannot be read. -/
private partial def addTree (u : Entry) (d : FilePath) : IO Entry := do
  let mut u := u
  for e in ← (try d.readDir catch _ => pure #[]) do
    let some m ← (try some <$> e.path.symlinkMetadata catch _ => pure none) | continue
    match m.type with
    | .dir => u ← addTree u e.path
    | _ => u := u.add e.fileName m
  return u

private def isShard (n : String) : Bool :=
  n.length == 2 && n.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- The entries in `d`: a directory is one, and so are the files whose names start with the same
key (up to the first `.`), a temporary file and a certificate each for itself. `shards`: directories named by a key's first
two digits hold entries themselves. -/
private partial def unitsIn (d : FilePath) (shards : Bool) : IO (Array Entry) := do
  let mut out := #[]
  let mut byKey : Std.HashMap String Entry := {}
  let mut tasks := #[]
  for e in ← (try d.readDir catch _ => pure #[]) do
    let some m ← (try some <$> e.path.symlinkMetadata catch _ => pure none) | continue
    match m.type with
    | .dir =>
      if shards && isShard e.fileName then tasks := tasks.push (← IO.asTask (unitsIn e.path false))
      else
        let u ← addTree { paths := #[e.path], isDir := true, wrote := m.modified.sec, used := m.modified.sec } e.path
        out := out.push (if isTmp e.fileName then { u with tmp := some u.wrote } else u)
    | .file =>
      let cert := e.path.extension == some "lrat"
      let key := if cert || isTmp e.fileName then e.fileName else (e.fileName.splitOn ".").headD ""
      byKey := byKey.alter key fun u =>
        let u := (u.getD {}).add e.fileName m
        some { u with paths := u.paths.push e.path, cert }
    | _ => pure ()
  for t in tasks do out := out ++ (← IO.ofExcept (← IO.wait t))
  return out ++ byKey.toArray.map (·.2)

private def now : IO Int := do
  -- (the clock of the file system: `IO.monoNanosNow` has another zero)
  let (h, p) ← IO.FS.createTempFile
  h.putStr "."
  h.flush
  let m ← p.metadata
  IO.FS.removeFile p
  return m.modified.sec

/-- Why `gc` leaves `u` alone at the time `t`. -/
def Entry.busy (u : Entry) (t : Int) : Bool :=
  u.tmp.any (t - · < 86400) || (u.isDir && t - u.wrote < 600)

private def mb (n : Nat) : String :=
  let t := (n * 10 + 500000) / 1000000
  s!"{t / 10}.{t % 10} MB"

private def padL (n : Nat) (s : String) : String := "".pushn ' ' (n - s.length) ++ s
private def padR (n : Nat) (s : String) : String := s.pushn ' ' (n - s.length)

private def row (name : String) (entries files bytes : Nat) (what : String) : String :=
  s!"{padR 12 name}{padL 9 (toString entries)} entries{padL 9 (toString files)} files{padL 13 (mb bytes)}  {what}"

/-- Every part there is, with its entries. -/
private def scan : IO (Array (Part × Array Entry)) := do
  let tasks ← (← parts).filterMapM fun p => do
    unless ← p.path.isDir do return none
    -- (`flow/snap` is a part of its own)
    return some (p, ← IO.asTask do
      let us ← unitsIn p.path true
      return if p.name == "flow" then us.filter (!·.paths.contains (p.path / "snap")) else us)
  tasks.mapM fun (p, t) => return (p, ← IO.ofExcept (← IO.wait t))

private def sum (us : Array Entry) (f : Entry → Nat) : Nat := us.foldl (· + f ·) 0

def cmdStats : IO UInt32 := do
  let all ← scan
  let mut group := ""
  let mut tmp := 0
  for (p, us) in all do
    if p.group != group || p.name.isEmpty then
      IO.println s!"{p.group}: {p.root}"
      group := p.group
    let (certs, others) := us.partition (·.cert)
    IO.println ("  " ++ row (if p.name.isEmpty then "." else p.name) others.size (sum others (·.files)) (sum others (·.bytes)) p.what)
    if p.group == "proofs" then
      IO.println ("  " ++ row ".lrat" certs.size (sum certs (·.files)) (sum certs (·.bytes))
        (if p.collected then "SAT certificates" else "SAT certificates, shared (`gc` leaves them)"))
    tmp := tmp + (us.filter (·.tmp.isSome)).size
  let bytes (sel : Part → Bool) : Nat := all.foldl (fun n (p, us) => if sel p then n + sum us (·.bytes) else n) 0
  let can (proofs : Bool) : Nat := all.foldl (fun n (p, us) =>
    if (p.group == "proofs") == proofs then n + sum (us.filter p.collects) (·.bytes) else n) 0
  IO.println ""
  for (g, what) in [("build", "build snapshots, objects and outputs"), ("units", "`clever check` and `clever c`"),
      ("tests", "test cache"), ("proofs", "proof cache"), ("store", "package store")] do
    IO.println s!"{padR 14 g}{padL 13 (mb (bytes (·.group == g)))}  {what}"
  IO.println s!"{padR 14 "total"}{padL 13 (mb (bytes fun _ => true))}  of which `clever cache gc` can remove {mb (can false + can true)} ({mb (can true)} in proof caches)"
  if tmp > 0 then IO.println s!"{tmp} entries have temporary files"
  return 0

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
        -- (another `gc`, or the build that replaced it, was here first)
        try IO.FS.removeFile p catch e => if ← p.pathExists then throw e
    return true
  catch _ => return false

/-- Remove the entries of `us` used longest ago (of two used at one time the larger) until at most
`maxMb` are left. How many could not be removed. -/
private def collect (us : Array Entry) (what : String) (maxMb : Nat) (dry : Bool) (t : Int) : IO Nat := do
  let before := sum us (·.bytes)
  let target := maxMb * 1000000
  let busy := us.filter (·.busy t)
  let free := (us.filter (!·.busy t)).qsort fun a b => a.used < b.used || (a.used == b.used && a.bytes > b.bytes)
  let mut left := before
  let mut gone := 0
  let mut failed := 0
  for u in free do
    if left ≤ target then break
    if ← (if dry then pure true else remove u) then
      left := left - u.bytes
      gone := gone + 1
    else failed := failed + 1
  IO.println s!"{if dry then "would remove" else "removed"} {gone} of {us.size} {what}, {mb (before - left)}; {mb left} left (at most {maxMb} MB asked)"
  if !busy.isEmpty then IO.println s!"kept {busy.size} {what} in use, {mb (sum busy (·.bytes))}"
  return failed

def cmdGc (maxMb proofMaxMb : Nat) (dry : Bool) : IO UInt32 := do
  let t ← now
  let all ← scan
  let pick (proofs : Bool) : Array Entry := all.foldl (fun out (p, us) =>
    if (p.group == "proofs") == proofs then out ++ us.filter p.collects else out) #[]
  let failed := (← collect (pick false) "entries" maxMb dry t) +
    (← collect (pick true) "proof certificates" proofMaxMb dry t)
  if failed > 0 then
    IO.eprintln s!"clever cache gc: {failed} entries could not be removed"
    return 2
  return 0

def dispatch (argv : List String) : Option (IO UInt32) :=
  let bad : IO UInt32 := do
    IO.eprintln s!"usage: {usage}"
    return 2
  let rec gc (rest : List String) (max proofMax : Nat) (dry : Bool) : IO UInt32 := match rest with
    | [] => cmdGc max proofMax dry
    | "--dry-run" :: rest => gc rest max proofMax true
    | "--max-mb" :: n :: rest => match n.toNat? with
      | some n => gc rest n proofMax dry
      | none => bad
    | "--proof-max-mb" :: n :: rest => match n.toNat? with
      | some n => gc rest max n dry
      | none => bad
    | _ => bad
  match argv with
  | ["cache", "stats"] => some cmdStats
  | "cache" :: "gc" :: rest => some (gc rest 512 512 false)
  | "cache" :: _ => some bad
  | _ => none

end Clever.Cli.Cache
