import Clever.Toolchain
import Clever.Util.Json
import Clever.Proof.Key

/-!
# Clever.Proof.Cache — the proof cache of `clever prove` (SPEC-v1 §11.4)

A directory of small files. Two kinds:

* **verdicts**, `<key>.json`: what was decided for the thing the key names. A verdict is a claim:
  whoever can write the directory can write one;
* **proofs**: `<hash of the claim>.lrat`, SAT refutations, and `<key>.proof`, proof objects of the
  data kernel, with `<key>.reads` and `<key>.contract`, which lead to one after an edit it does
  not depend on (`Tactic.RecFile`). They are untrusted: Clever's kernel checks one every time it is used, so a wrong
  one costs the search it would have saved. `<key>.none` says that an automatic search (for a
  lemma nobody wrote) finds nothing; it is written and read locally only, and believing it can
  only lose a lemma.

**Certificates** are most of the bytes, so a `.lrat` file is compressed (`Zlib`: a `CLZ1` frame, or
the plain bytes, as older compilers wrote them and as an incompressible one is kept), and one that
the solver finds again quickly, or that is very large, is not stored (`Cache.putCert`). A frame that
is damaged is a miss.

**Directories.** The local one is `--cache DIR`, or `$CLEVER_CACHE/proofs`, else
`~/.clever/cache/proofs` (`defaultCacheDir`): one for all projects of a user. `CLEVER_PROVE_CACHE`, when
set and not empty, names a second, shared one, read when the local one has no entry and written
as well (best effort: it may be read-only). `--cache` does not turn it off. `--verify` reads
neither.

**Who is trusted.** A verdict from the local directory may end in a manifest, and so license an
assumption (`--use-proofs`), only for laws Lean proved, as before: SPEC-v1 §11.4 calls the
cache's honesty trusted input. The verdicts of Clever's kernel are never read from any cache by a
run that writes a manifest: the kernel runs (SPEC-v3 §9.3 K3). A verdict from the **shared**
directory is never licensing: a run that writes a manifest takes only certificates from it. Only
`clever prove --incremental`, which writes no manifest, reads verdicts from both, and kernel and
`@noabort` verdicts at all. So somebody who can write the shared directory can make
`--incremental` print a wrong verdict, or slow a run down; to license an assumption they must
write the local directory (or be given it as `--cache`). `--verify M` trusts neither.

**Entries.** An entry holds its own kind and key and a digest of its fields; one that is
truncated, damaged, or copied under another name is a miss. Files are written to a temporary
name in the same directory and renamed, so a reader never sees half of one, and two writers of
one key leave one of the two (equal) entries.

**The compiler's fingerprint** (part of every verdict's key, `DepKey`) is a digest of the running
executable's bytes, read afresh by every process, on another thread while the front end runs. A
commit hash would miss a dirty rebuild; a digest remembered by path, size and modification time
would trust the file system to change one of them (a build that pins time stamps does not), and
would itself be a claim in the cache directory. It is a SHA-256 over the 64-bit hashes of the
file's 1 MiB pieces: against accidents, not against somebody who picks the compiler's bytes, who
has no need of the cache. The compiler is linked statically, Lean's runtime included. The file is
read right after the process starts: replacing the executable within those milliseconds is the
one case it does not see. When `clever`'s code is interpreted (`lean --run`) there is no such
file, and the verdict cache is off.
-/

namespace Clever.Proof

open System (FilePath)

/-! ## The fingerprint -/

/-- Little-endian bytes of a hash. -/
private def bytesOf (h : UInt64) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for i in [0:8] do out := out.push (h >>> (8 * i).toUInt64).toUInt8
  return out

/-- A digest of the file `p` (see the module documentation). -/
def fileDigest (p : FilePath) : IO String := do
  let h ← IO.FS.Handle.mk p .read
  let mut pieces := ByteArray.empty
  let mut size := 0
  let mut fin := false
  while !fin do
    let b ← h.read 1048576
    if b.size == 0 then fin := true
    else
      pieces := pieces ++ bytesOf b.hash
      size := size + b.size
  return Sha256.hex (pieces ++ (toString size).toUTF8)

/-- The fingerprint of this compiler; `none` when the running executable is not it. -/
def compilerFingerprint : IO (Option String) := do
  try
    let app ← IO.appPath
    if app.fileStem == some "lean" then return none
    return some (← fileDigest app)
  catch _ => return none

/-! ## Running Lean -/

def leanCmd : IO String := Toolchain.leanExe

/-- `4.34.0` from `Lean (version 4.34.0, ...)`; `.error why` when Lean cannot be run. -/
def leanVersion? : IO (Except String String) := do
  let cmd ← leanCmd
  try
    let o ← IO.Process.output { cmd, args := #["--version"] }
    match o.stdout.splitOn "version " with
    | _ :: rest :: _ =>
      if o.exitCode == 0 then return .ok ((rest.splitOn ",").headD "unknown").trimAscii.toString
      else return .error s!"`{cmd} --version` exited with {o.exitCode}: {o.stderr.trimAscii}"
    | _ =>
      let said := (o.stdout ++ o.stderr).trimAscii.toString
      return Except.error (s!"`{cmd} --version` exited with {o.exitCode}" ++
        (if said.isEmpty then " and printed nothing" else s!": {said}"))
  catch e => return .error s!"`{cmd}` could not be started ({e})"

/-- The text of `tools/proof_audit.lean`, embedded in this compiler: the script that decides
whether Lean's verdict on a law stands. It is never looked for in the working directory, whose
files may be somebody else's: whoever writes the judge writes the verdict. (`include_str` is not
a tracked input: edit this comment with the file, rev 5.) -/
def auditScript : String := include_str "../../tools/proof_audit.lean"

/-- `CLEVER_PROOF_AUDIT`: another audit script, for work on the script itself. -/
def auditOverride? : IO (Option String) := do
  return (← IO.getEnv "CLEVER_PROOF_AUDIT").filter (!·.isEmpty)

/-- The audit script of this run: `auditScript`, or the file `CLEVER_PROOF_AUDIT` names. -/
def auditText : IO String := do
  match ← auditOverride? with
  | some p => IO.FS.readFile p
  | none => return auditScript

/-- Say on standard error that the verdicts of this run rest on another audit script. -/
def warnAuditOverride : IO Unit := do
  if let some p ← auditOverride? then
    IO.eprintln s!"clever prove: warning: CLEVER_PROOF_AUDIT is set: {p} decides which Lean proofs \
      count, not the audit built into this compiler; a wrong script makes a false law `proven`"

/-! ## Compression (`runtime/clever_exit.c`) -/

namespace Zlib

/-- `bytes` as a `CLZ1` frame (magic, length, zlib stream), or `bytes` when that is not shorter. -/
@[extern "clever_zlib_compress"]
opaque compress (bytes : @& ByteArray) : ByteArray

/-- The data of a `CLZ1` frame, `none` when it is damaged; other bytes are themselves. -/
@[extern "clever_zlib_decompress"]
opaque decompress (bytes : @& ByteArray) : Option ByteArray

end Zlib

/-! ## The handle -/

/-- The directory without `--cache`: `$CLEVER_CACHE/proofs`, else `~/.clever/cache/proofs`. It is
the *local* directory, whose Lean verdicts may end in a manifest; `CLEVER_PROVE_CACHE` does not
replace it, as what that names is never licensing. -/
def defaultCacheDir : IO FilePath := do
  if let some c ← IO.getEnv "CLEVER_CACHE" then
    if !c.isEmpty then return (c : FilePath) / "proofs"
  return ((← IO.getEnv "HOME").getD "." : FilePath) / ".clever" / "cache" / "proofs"

/-- An open cache: what several runs in one process share. -/
structure Cache where
  dir    : FilePath
  shared : Option FilePath := none
  /-- `none`: verdicts are neither read nor written. Computed lazily on first need. -/
  fingerprint : IO.Ref (Option (Task (Option String)))
  /-- The answer of `lean --version`, once asked for. -/
  lean   : IO.Ref (Option (Task (Except String String)))
  /-- SHA-256 of the audit script (`auditText`: it decides a Lean law's verdict). Computed lazily. -/
  audit  : IO.Ref (Option (Task String))
  /-- Read nothing (`--verify`); certificates are then not used either. -/
  off    : Bool := false

/-- Open the cache `--cache DIR` (default `defaultCacheDir`) and `CLEVER_PROVE_CACHE`. -/
def Cache.openDir (dir : Option String) (off : Bool := false) : IO Cache := do
  let shared ← match ← IO.getEnv "CLEVER_PROVE_CACHE" with
    | some p => pure (if p.isEmpty then none else some (FilePath.mk p))
    | none => pure none
  warnAuditOverride
  let dir ← match dir with
    | some d => pure (d : FilePath)
    | none => defaultCacheDir
  return { dir, shared
           fingerprint := ← IO.mkRef none
           audit := ← IO.mkRef none
           lean := ← IO.mkRef none, off }

/-- Start computing the compiler fingerprint in the background, once per handle. -/
def Cache.startFingerprint (c : Cache) : IO Unit := do
  if (← c.fingerprint.get).isNone then
    let fp ← IO.asTask compilerFingerprint (prio := .dedicated)
    c.fingerprint.set (some (fp.map fun | .ok r => r | .error _ => none))

/-- Compiler fingerprint, computed lazily once per handle. -/
def Cache.getFingerprint (c : Cache) : IO (Option String) := do
  c.startFingerprint
  match ← c.fingerprint.get with
  | some t => return t.get
  | none => compilerFingerprint

/-- Start computing the audit script digest in the background, once per handle. -/
def Cache.startAudit (c : Cache) : IO Unit := do
  if (← c.audit.get).isNone then
    let t ← IO.asTask do
      try return Sha256.hexOfString (← auditText) catch _ => return "none"
    c.audit.set (some (t.map fun | .ok r => r | .error _ => "none"))

/-- SHA-256 of the audit script, computed lazily once per handle. -/
def Cache.getAudit (c : Cache) : IO String := do
  c.startAudit
  match ← c.audit.get with
  | some t => return t.get
  | none => try return Sha256.hexOfString (← auditText) catch _ => return "none"

/-- Ask Lean for its version now, without waiting for the answer (`leanVersion`). -/
def Cache.startLean (c : Cache) : IO Unit := do
  c.startFingerprint
  c.startAudit
  if (← c.lean.get).isNone then
    let t ← IO.asTask leanVersion? (prio := .dedicated)
    c.lean.set (some (t.map fun | .ok r => r | .error e => .error (toString e)))

/-- `leanVersion?`, once per handle. -/
def Cache.leanVersion (c : Cache) : IO (Except String String) := do
  c.startLean
  match ← c.lean.get with
  | some t => return t.get
  | none => leanVersion?

/-! ## Length-prefixed hashing

Every key is the SHA-256 of a list of fields, each written as its length and its bytes: two
different lists never have the same encoding, whatever characters their fields hold. -/

def field (c : Sha256.Ctx) (s : String) : Sha256.Ctx :=
  let b := s.toUTF8
  (c.updateStr s!"{b.size}:").update b

def fields (c : Sha256.Ctx) (ss : List String) : Sha256.Ctx :=
  ss.foldl field (c.updateStr s!"[{ss.length}]")

/-- `sha256:..` of a list of fields, the first naming what the key is for. -/
def keyOf (ss : List String) : String := "sha256:" ++ (fields {} ss).hex

/-! ## Entries -/

/-- A cached verdict: the lines of a report, or manifest entries. -/
structure Verdict where
  entries : List Entry := []
  lines   : List String := []
  deriving Inhabited

private def entryFields (e : Entry) : List String :=
  [e.name, e.kind, (if e.function.isSome then "f" else "-"), e.function.getD "", e.key, e.status,
   toString e.axioms.length] ++ e.axioms ++ [e.message]

/-- The digest an entry holds of itself. -/
private def Verdict.sum (v : Verdict) (kind key : String) : String :=
  keyOf (["clever-cache-entry-v1", kind, key, toString v.entries.length] ++
    v.entries.flatMap entryFields ++ v.lines)

private def entryJson (e : Entry) : Clever.Util.Json :=
  .mkObj [("name", .str e.name), ("kind", .str e.kind),
    ("function", match e.function with | some f => .str f | none => .null),
    ("key", .str e.key), ("status", .str e.status),
    ("axioms", .arr (e.axioms.map .str).toArray), ("message", .str e.message)]

private def Verdict.json (v : Verdict) (kind key : String) : String :=
  Clever.Util.Json.compress (.mkObj [("cache", 1), ("kind", .str kind), ("key", .str key),
    ("entries", .arr (v.entries.map entryJson).toArray),
    ("lines", .arr (v.lines.map .str).toArray),
    ("sum", .str (v.sum kind key))]) ++ "\n"

private def Verdict.parse (text kind key : String) : Option Verdict := do
  let j ← (Clever.Util.Json.parse text).toOption
  let str (f : String) : Option String := (j.getObjValAs? String f).toOption
  guard (str "kind" == some kind && str "key" == some key)
  let es ← (j.getObjValAs? (Array Clever.Util.Json) "entries").toOption
  let es ← es.toList.mapM entryOfJson
  let ls ← (j.getObjValAs? (Array String) "lines").toOption
  let v : Verdict := { entries := es, lines := ls.toList }
  guard (str "sum" == some (v.sum kind key))
  return v

private def Cache.file (dir : FilePath) (key ext : String) : FilePath :=
  dir / ((if key.startsWith "sha256:" then (key.drop 7).toString else key) ++ ext)

/-- The bytes of a file of the cache (a certificate's: decompressed), `none` when it cannot be read
or is a damaged frame. -/
private def readBytes (dir : FilePath) (key ext : String) : IO (Option ByteArray) := do
  try
    let b ← IO.FS.readBinFile (Cache.file dir key ext)
    return if ext == ".lrat" then Zlib.decompress b else some b
  catch _ => return none

/-- The same as text, `none` also when it is not UTF-8. -/
private def readText (dir : FilePath) (key ext : String) : IO (Option String) := do
  return (← readBytes dir key ext).bind String.fromUTF8?

/-- Write `data` as it is to `dir/<key><ext>` so that no reader sees part of it. A directory that
cannot be written is left alone: the cache only ever saves time. -/
private def writeRaw (dir : FilePath) (key ext : String) (data : ByteArray) : IO Unit := do
  try
    IO.FS.createDirAll dir
    let tmp := dir / s!".tmp-{← IO.Process.getPID}-{← IO.monoNanosNow}-{← IO.rand 0 0xffffffff}"
    let stored ← (do
      IO.FS.writeBinFile tmp data
      IO.FS.rename tmp (Cache.file dir key ext) : IO Unit).toBaseIO
    unless stored.isOk do IO.FS.removeFile tmp
  catch _ => pure ()

/-- The verdict stored for `key`; `withShared`: also from the shared directory (only for what
licenses nothing). -/
def Cache.get? (c : Cache) (kind key : String) (withShared : Bool) : IO (Option Verdict) := do
  if c.off then return none
  if let some t ← readText c.dir key ".json" then
    if let some v := Verdict.parse t kind key then return some v
  if withShared then
    if let some s := c.shared then
      if let some t ← readText s key ".json" then
        return Verdict.parse t kind key
  return none

/-- Store a verdict in both directories. -/
def Cache.put (c : Cache) (kind key : String) (v : Verdict) : IO Unit := do
  if c.off then return
  let text := v.json kind key
  writeRaw c.dir key ".json" text.toUTF8
  if let some s := c.shared then writeRaw s key ".json" text.toUTF8

/-- A file of untrusted bytes (a certificate, a proof object: checked by the kernel wherever it is
used), local first; `withShared := false`: local only. -/
def Cache.bytes? (c : Cache) (name ext : String) (withShared : Bool := true) :
    IO (Option ByteArray) := do
  if c.off then return none
  if let some b ← readBytes c.dir name ext then return some b
  if withShared then
    if let some s := c.shared then return ← readBytes s name ext
  return none

/-- `bytes?` as text. -/
def Cache.text? (c : Cache) (name ext : String) (withShared : Bool := true) : IO (Option String) := do
  if c.off then return none
  if let some t ← readText c.dir name ext then return some t
  if withShared then
    if let some s := c.shared then return ← readText s name ext
  return none

/-- Store what is already in the form a file has. -/
private def Cache.putRaw (c : Cache) (name ext : String) (data : ByteArray) (toShared : Bool) :
    IO Unit := do
  writeRaw c.dir name ext data
  if toShared then
    if let some s := c.shared then writeRaw s name ext data

/-- Store a file; a `.lrat` is compressed. -/
def Cache.putBytes (c : Cache) (name ext : String) (data : ByteArray) (toShared : Bool := true) :
    IO Unit := do
  if c.off then return
  c.putRaw name ext (if ext == ".lrat" then Zlib.compress data else data) toShared

def Cache.putText (c : Cache) (name ext text : String) (toShared : Bool := true) : IO Unit :=
  c.putBytes name ext text.toUTF8 toShared

/-! ## Which certificates are worth their bytes -/

/-- A certificate of at most this many bytes is always kept. -/
def smallCert : Nat := 65536

private def envNat (name : String) (default : Nat) : IO Nat := do
  return ((← IO.getEnv name).bind (·.trimAscii.toString.toNat?)).getD default

/-- Store the SAT certificate `cert` of the claim `name`, which the solver took `solverMs` to find,
if it is worth it: it took at least `CLEVER_PROVE_LRAT_MIN_MS` (default 500; 0: always) or is small
(`smallCert`), and its file has at most `CLEVER_PROVE_LRAT_MAX_MB` MiB (default 32; 0: no limit).
One that is not stored costs a later run the solver's time and changes no verdict. -/
def Cache.putCert (c : Cache) (name : String) (cert : ByteArray) (solverMs : Nat) : IO Unit := do
  if c.off then return
  unless cert.size ≤ smallCert || solverMs ≥ (← envNat "CLEVER_PROVE_LRAT_MIN_MS" 500) do return
  let file := Zlib.compress cert
  let maxMb ← envNat "CLEVER_PROVE_LRAT_MAX_MB" 32
  if maxMb == 0 || file.size ≤ maxMb * 1024 * 1024 then c.putRaw name ".lrat" file true

end Clever.Proof
