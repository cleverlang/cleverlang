import Clever.Driver
import Clever.Proof.DepKey
import Clever.Hash.Fast
import Clever.Pkg.Build
import Clever.Flow.Cache

/-!
# Clever.Build.Cache — the content-hash cache of `clever c` and `clever check` (SPEC-v3 §6.5)

Owner: `packages` (build system). Opt-in: on when `$CLEVER_CACHE` is set and not empty (the
entries are under `$CLEVER_CACHE/units`), or with `--cache` (then under `$XDG_CACHE_HOME/clever/units`,
else `~/.cache/clever/units`, the default of §6.5); never with `--no-cache`, `-g` (its `#line`
directives hold source positions) or `--exe` (`Pkg.Build` has the caches of native builds:
the whole build, the optimizer's functions and the object files, under `$CLEVER_CACHE/build`).
Without either, `clever c` and `clever check` read and write nothing, as before.

Two levels, both content-addressed, every key prefixed by the compiler binary's hash
(`Pkg.Build.compilerId`) and the options that change the output:

1. **Source** (`src/`, `check/`): the exact text of the program (the combined source with
   its packages and `std`, `Driver.loadSource`) and the file name the messages print. A hit
   skips everything, the front end included: `clever check` prints the stored line and
   warnings, `clever c` writes the stored C and prints the stored warnings.
2. **Program** (`c/`): the checked program, by `programKey`: every declaration's named
   canonical form (`Proof.DepKey.defForm`: `Hash.Canon`'s serialization of the elaborated
   Core with the names of locals, parameters and fields, and every attribute of the
   declaration), in program order, and the program's tables (traits, impls, capabilities,
   limits). Source positions, comments and formatting are not in it, so a reformatted or
   re-commented program, or one whose lines moved, misses level 1 and finds its C here
   after the front end, without Lower, the optimizer or the C emitter. Names and order are
   in it because the C prints them (`v2_hits`, the order of the functions). So are the names
   of lambdas, which hold the line of the lambda in the combined source (`f$lam4216_16`): a
   program that imports a package with lambdas misses level 2 after an edit that adds or
   removes lines of its own (the package's lambdas move down in the combined source), while
   an edit that keeps its lines (formatting, a comment's text) hits.

A level-2 entry is written only for a build with no warning of its own (`Built.warnings`
carry positions and are not stored); the front end's warnings are recomputed from the
program on a level-2 hit. Errors are never stored. Each entry is written through a
temporary file and a rename (`Pkg.Build.writeAtomic`), so a concurrent or interrupted build
leaves no partial entry, and a failure to read or write the cache only costs the cache.

`CLEVER_CACHE_VERBOSE=1` prints one line per lookup on standard error (`clever cache: hit
(source)`, `hit (program)`, `miss, stored`, `miss, not stored`), for tests.

What §6.5 asks beyond this is not done: units smaller than a program (per definition, with
the inlined callees, the impls Mono resolved and the proofs used in their dependency lists)
and their link; `Pkg.Build`'s per-function Flow cache is the incremental part today.
-/

namespace Clever.Build.Cache

open System (FilePath)

/-- The cache's directory when it is on (see above). -/
def dir? (flag noCache : Bool) : IO (Option FilePath) := do
  if noCache then return none
  if let some c ← IO.getEnv "CLEVER_CACHE" then
    if !c.isEmpty then return some ((c : FilePath) / "units")
  if !flag then return none
  if let some x ← IO.getEnv "XDG_CACHE_HOME" then
    if !x.isEmpty then return some ((x : FilePath) / "clever" / "units")
  let home := (← IO.getEnv "HOME").getD "."
  return some ((home : FilePath) / ".cache" / "clever" / "units")

/-- One line on standard error under `CLEVER_CACHE_VERBOSE=1`. -/
def note (msg : String) : IO Unit := do
  if (← IO.getEnv "CLEVER_CACHE_VERBOSE") == some "1" then IO.eprintln s!"clever cache: {msg}"

/-- The key of a checked program (level 2): the named canonical form of every declaration in
program order (each with its kind and length), then the program's other fields with the
declarations, the warnings and every source position taken out. -/
private def programKeyBytes (p : Core.Program) : ByteArray × String := Id.run do
  let loops := p.loopHints.map fun (q, u) => (q, if u then "@unroll" else "@rolled")
  let defs := Hash.defsOf p ++ p.ctFuncs.map fun (c : String × Core.Func) => Hash.Def.func c.2
  let mut out : ByteArray := "clever-program v1\n".toUTF8
  for d in defs do
    let st := (((Proof.DepKey.defForm loops d).run fun _ => none).run { named := true }).2
    out := Hash.str d.kind out
    out := Hash.leb st.out.size out ++ st.out
  let rest : Core.Program :=
    { p with consts := [], datas := [], funcs := [], laws := [], generics := [], ctFuncs := [],
             warnings := [], loopHints := [], reduces := [] }
  let tail := reprStr rest ++ "\n" ++ reprStr (p.loopHints.map (·.2)) ++ "\n" ++
    reprStr (p.reduces.map (·.2))
  return (out, tail)

def programKey (p : Core.Program) : String :=
  let (out, tail) := programKeyBytes p
  Hash.Fast.hexBytes (out ++ tail.toUTF8)

/-- What `clever c` prints that is not in the program: the optimizer's options, the proofs
used, the host options and `--consensus`. -/
def cOptions (optimize : Bool) (proven : List (String × Nat × String))
    (opts : Flow.Optimize.Options) (count : Bool) (host : Backend.C.HostOpts) (noabort : Bool) :
    IO String := do
  let h := s!"caps={host.caps} trap={host.trapReturn} heap={host.heapHost} fs={host.freestanding} " ++
    s!"z={host.zeroize} dit={host.dit} sb={host.sandbox}"
  return s!"opt={optimize} count={count} noabort={noabort} consensus={← Driver.consensusBuild.get}\n" ++
    Flow.Cache.optionsText opts ++ "\n" ++ h ++ "\n" ++ reprStr proven

private def keyOf (parts : List String) : String := Hash.Fast.hexStr ("\n".intercalate parts)

private def readText? (p : FilePath) : IO (Option String) := do
  try
    if ← p.pathExists then return some (← IO.FS.readFile p) else return none
  catch _ => return none

private def write (p : FilePath) (text : String) : IO Unit := do
  try Pkg.Build.writeAtomic p text.toUTF8 catch _ => pure ()

/-- Lines of a stored list (one per line; an empty text is no line). -/
private def linesOf (t : String) : List String :=
  if t.isEmpty then [] else t.splitOn "\n"

/-- `clever c F` through the cache in `d`: the C and the warnings, as `Driver.compileCWarn`
gives them. -/
def compileCWarn (d : FilePath) (file src : String) (optimize : Bool)
    (proven : List (String × Nat × String)) (opts : Flow.Optimize.Options) (count : Bool)
    (host : Backend.C.HostOpts) (noabort : Bool) : IO (Except String (String × List String)) := do
  let cid ← Pkg.Build.compilerId d
  let ot ← cOptions optimize proven opts count host noabort
  let srcKey := keyOf ["clever-unit-src v1", cid, "c", ot, file, Hash.Fast.hexStr src]
  let srcEntry := Pkg.Build.entryPath (d / "src") srcKey ""
  -- 1. this exact source: the key of its C, then its warnings
  if let some idx ← readText? srcEntry then
    match idx.splitOn "\n" with
    | art :: ws =>
      if let some c ← readText? (Pkg.Build.entryPath (d / "c") art ".c") then
        note "hit (source)"
        return .ok (c, linesOf ("\n".intercalate ws))
    | [] => pure ()
  -- 2. the checked program
  match Driver.frontend src host.caps with
  | .error e => return .error e
  | .ok core =>
    let art := keyOf ["clever-unit v1", cid, "c", ot, programKey core]
    let artEntry := Pkg.Build.entryPath (d / "c") art ".c"
    let front := Driver.frontWarnings file src core
    if let some c ← readText? artEntry then
      note "hit (program)"
      write srcEntry ("\n".intercalate (art :: front))
      return .ok (c, front)
    let built : Except String (String × List String) := do
      let b ← Driver.buildFlow core .c optimize proven opts
      if noabort then Driver.checkNoAbortBuild core b.module
      if host.freestanding then Driver.checkFreestandingBuild core b.module
      pure (← Backend.C.emitCWith .native b.module count host, b.warnings file)
    match built with
    | .error e => return .error e
    | .ok (c, bws) =>
      if bws.isEmpty then
        write artEntry c
        write srcEntry ("\n".intercalate (art :: front))
        note "miss, stored"
      else note "miss, not stored (the build has warnings)"
      return .ok (c, front ++ bws)

/-- `clever check F` from the cache in `d`: the line it prints and its warnings, when this
exact source checked before. -/
def checkHit? (d : FilePath) (file src : String) : IO (Option (String × List String)) := do
  let cid ← Pkg.Build.compilerId d
  let key := keyOf ["clever-unit-check v1", cid, s!"consensus={← Driver.consensusBuild.get}", file,
    Hash.Fast.hexStr src]
  match ← readText? (Pkg.Build.entryPath (d / "check") key "") with
  | some t =>
    match t.splitOn "\n" with
    | line :: ws => note "hit (source)"; return some (line, linesOf ("\n".intercalate ws))
    | [] => return none
  | none => return none

/-- Store what `clever check F` printed for a program that checked. -/
def checkStore (d : FilePath) (file src line : String) (ws : List String) : IO Unit := do
  let cid ← Pkg.Build.compilerId d
  let key := keyOf ["clever-unit-check v1", cid, s!"consensus={← Driver.consensusBuild.get}", file,
    Hash.Fast.hexStr src]
  write (Pkg.Build.entryPath (d / "check") key "") ("\n".intercalate (line :: ws))
  note "miss, stored"

end Clever.Build.Cache
