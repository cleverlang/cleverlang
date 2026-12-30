import Clever.Build.Region
import Clever.Pkg.Align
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

@[extern "clever_zlib_compress"]
private opaque astZlibCompress (bytes : @& ByteArray) : ByteArray

@[extern "clever_zlib_decompress"]
private opaque astZlibDecompress (bytes : @& ByteArray) : Option ByteArray

private def pathOf (dir : FilePath) (name : String) : FilePath :=
  dir / (name.take 2).toString / (name ++ ".ast")

private def srcPathOf (dir : FilePath) (name : String) : FilePath :=
  dir / (name.take 2).toString / (name ++ ".src")

private def writeSrc (dir : FilePath) (name text : String) : IO Unit := do
  try
    let p := srcPathOf dir name
    if ← p.pathExists then return
    if let some d := p.parent then IO.FS.createDirAll d
    let tmp : FilePath := s!"{p}.tmp{← IO.Process.getPID}"
    IO.FS.writeBinFile tmp (astZlibCompress text.toUTF8)
    IO.FS.rename tmp p
  catch _ => pure ()

private def readOldToks? (dir : FilePath) (s : Pkg.Seg) (name : String) :
    IO (Option (Array Syntax.Token)) := do
  try
    let raw ← IO.FS.readBinFile (srcPathOf dir name)
    let some plain := astZlibDecompress raw | return none
    let some oldText := String.fromUTF8? plain | return none
    match Pkg.lexFile { s with text := oldText } with
    | .ok toks => return some toks
    | .error _ => return none
  catch _ => return none

/-- The files of a build, by index: what `Pkg.parseFile` answered (`none`: it does not parse;
`Pkg.resolve` says why). -/
abbrev Files := Array (Option (Pkg.PFile × Array Syntax.Token))

/-- `one` of every file, side by side, a few files a task: most are small. -/
private def each (segs : Array Pkg.Seg)
    (one : Pkg.Seg → Nat → IO (Option (Pkg.PFile × Array Syntax.Token))) : IO Files := do
  let tasks ← (Par.chunks ((segs.size + 63) / 64) segs.zipIdx).mapM fun c =>
    IO.asTask (c.mapM fun (s, i) => one s i)
  let mut out := #[]
  for t in tasks do out := out ++ (← IO.ofExcept (← IO.wait t))
  return out

/-- The file `s` from its entry, `key` being its whole key and `name` that key's hash. -/
private def kept? (dir : FilePath) (key name : String) :
    IO (Option (Pkg.PFile × Array Syntax.Token)) := do
  let some e ← Region.read? Entry (pathOf dir name) | return none
  return if e.key == key then some (e.file, e.toks) else none

/-- `Pkg.parseFile` of file `s`. By default, parses directly in memory and stores only the tiny
zlib-compressed source text (`.src`, ~200× smaller than `CompactedRegion` `.ast` dumps) for
incremental token alignment (`aligned`). Set `CLEVER_AST_CACHE=1` to opt into legacy
`CompactedRegion` `.ast` caching, or `CLEVER_AST_CACHE=0` to write nothing. -/
private def one (dir : FilePath) (compiler : String) (s : Pkg.Seg) (i : Nat) :
    IO (Option (Pkg.PFile × Array Syntax.Token)) := do
  let key := keyOf compiler s i
  let name := Hash.Fast.hexStr key
  let mode ← IO.getEnv "CLEVER_AST_CACHE"
  if mode == some "1" then
    if let some r ← kept? dir key name then return some r
    let .ok (file, toks) := Pkg.parseFile s i | return none
    let file := { file with key := name }
    Region.write (pathOf dir name) name ({ key, file, toks } : Entry)
    return (← kept? dir key name) <|> some (file, toks)
  let .ok (file, toks) := Pkg.parseFile s i | return none
  let file := { file with key := name }
  if mode != some "0" then writeSrc dir name s.text
  return some (file, toks)

/-- `Pkg.parseFile` of every file of the combined source `src`, from `dir` where it is there,
else parsed now and kept (`segs`: its files). -/
def files (dir : FilePath) (compiler : String) (segs : Array Pkg.Seg) : IO Files :=
  each segs (one dir compiler)

/-- The files of `src` in the lines of the last build, whose files `last` says (`Pkg.Align`):
those with the text they had are those that build read. No `Pkg.Moved`: nothing the last build had
is elsewhere, and these are the files in their own lines (`files`). `none`: they cannot be read in
those of the last build. -/
def aligned (dir : FilePath) (compiler : String) (segs : Array Pkg.Seg) (last : Array Pkg.Place) :
    IO (Option (Files × Option Pkg.Moved)) := do
  if segs.size != last.size || segs.isEmpty then return none
  let legacy := (← IO.getEnv "CLEVER_AST_CACHE") == some "1"
  -- each file, its place then and now, and its tokens' places where it is another
  let edited ← IO.mkRef (#[] : Array (Nat × Array (Pos × Pos)))
  let failed ← IO.mkRef false
  let moved ← IO.mkRef false
  let read (s : Pkg.Seg) (i : Nat) : IO (Option (Pkg.PFile × Array Syntax.Token)) := do
    let some was := last[i]? | return none
    let now := s.start
    let s := { s with start := was.start }
    if now != was.start then moved.set true
    let key := keyOf compiler s i
    let name := Hash.Fast.hexStr key
    if name == was.key then
      if legacy then
        if let some r ← kept? dir key name then return some r
      else
        if let .ok (file, toks) := Pkg.parseFile s i then
          return some ({ file with key := name }, toks)
    let r : Option (Pkg.PFile × Array Syntax.Token × Array Syntax.Token) ← do
      let oldToks? : Option (Array Syntax.Token) ←
        if legacy then
          match ← Region.read? Entry (pathOf dir was.key) with
          | some e => pure (if Hash.Fast.hexStr e.key == was.key then some e.toks else none)
          | none => pure none
        else
          match ← readOldToks? dir s was.key with
          | some ts => pure (some ts)
          | none =>
            match ← Region.read? Entry (pathOf dir was.key) with
            | some e => pure (if Hash.Fast.hexStr e.key == was.key then some e.toks else none)
            | none => pure none
      let some oldToks := oldToks? | pure none
      let .ok toks := Pkg.lexFile s | pure none
      let some there := Pkg.Align.align oldToks toks | pure none
      let .ok file := Pkg.parseToks s i there was.lines | pure none
      pure (some ({ file with key := "moved " ++ name }, there, toks))
    let some (file, there, toks) := r | failed.set true; return none
    let places := (there.zip toks).map fun (a, b) => (a.pos, { b.pos with line := b.pos.line - was.start + now })
    if (there.zip toks).any fun (a, b) => a.pos.col < Pkg.Align.far && a.pos != b.pos then moved.set true
    edited.modify (·.push (i, places))
    return some (file, there)
  let files ← each segs read
  if ← failed.get then return none
  if !(← moved.get) then
    let mut files := files
    for (i, _) in ← edited.get do
      let some s := segs[i]? | return none
      files := files.set! i (← one dir compiler s i)
    return some (files, none)
  let mut out := (last.zip segs).map fun (p, s) => (p, s.start, (#[] : Array (Pos × Pos)))
  for (i, ps) in ← edited.get do out := out.modify i fun (p, now, _) => (p, now, ps)
  return some (files, some { files := out })

end Clever.Build.AstCache
