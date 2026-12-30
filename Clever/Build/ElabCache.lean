import Clever.Build.AutoGc
import Clever.Build.Region
import Clever.Driver
import Clever.Hash.Fast

/-!
What the last build of a program left for the next one's front end (`Driver.Base`: the
elaboration snapshot, the checked program and its Flow), kept in `$CLEVER_CACHE/elab`. The file is
named by the compiler, the platform and the files of the build; whether it serves is decided by the
elaborator, which compares the declarations themselves.

The functions, in the forms the steps keep them, are nearly all of it. They are written in `Slice`s
beside the rest (`Region.writeParts`).

A base is tens of megabytes, and good for one compiler. So its name ends in that of its project (the
platform and the files), and when another compiler writes one of the same project, the last one's
goes (`AutoGc.supersede`).
-/

namespace Clever.Build.ElabCache
open System (FilePath)

/-- Where the base of the program of the files `paths` lives. -/
def path (dir : FilePath) (compiler platform : String) (paths : List String) : FilePath :=
  let name := Hash.Fast.hexStr s!"elab6 {compiler} {platform} {paths}" ++ "-" ++
    Hash.Fast.hexStr s!"elab project {platform} {paths}"
  dir / (name.take 2).toString / (name ++ ".elab")

/-- A hash-bucketed part of every long list of a base. Items of the same name land in the same
slice (so their forms share memory and adding/editing one declaration only dirties its bucket). -/
structure Slice where
  names   : Array (String × Array Pkg.Renamed) := #[]
  decls   : Array Syntax.Decl := #[]
  funcs   : Array Core.Func := #[]
  tail    : Array Core.Func := #[]
  checked : Array Core.Func := #[]
  flow    : Array Flow.Func := #[]
  datas   : Array Flow.DataSeg := #[]
  deriving Inhabited

/-- The root saved beside `Slice`s: the base without its long lists, plus 1-byte-per-item bucket
order tables so `join` restores every list's exact original order without storing shifting indices
inside the slices themselves. -/
structure Root where
  base         : Driver.Base
  namesOrder   : ByteArray := .empty
  declsOrder   : ByteArray := .empty
  funcsOrder   : ByteArray := .empty
  tailOrder    : ByteArray := .empty
  checkedOrder : ByteArray := .empty
  flowOrder    : ByteArray := .empty
  datasOrder   : ByteArray := .empty
  deriving Inhabited

private def slices : Nat := 16

private def bucketOf (key : String) : Nat := (hash key).toNat % slices

private def declBucketKey (d : Syntax.Decl) : String :=
  let n := d.name
  if !n.isEmpty then n else
  match d with
  | .impl i => s!"impl:{i.trait}:{reprStr i.head}"
  | .limits .. => "limits"
  | .budget .. => "budget"
  | .sandbox .. => "sandbox"
  | .consensus .. => "consensus"
  | .loopHints .. => "loopHints"
  | _ => "_"

private def bucketize {α : Type} (xs : Array α) (key : α → String) :
    ByteArray × Array (Array α) := Id.run do
  let mut order := ByteArray.emptyWithCapacity xs.size
  let mut buckets : Array (Array α) := Array.replicate slices #[]
  for x in xs do
    let b := bucketOf (key x)
    order := order.push b.toUInt8
    buckets := buckets.modify b (·.push x)
  return (order, buckets)

private def unbucket {α : Type} (order : ByteArray) (buckets : Array (Array α)) : Array α := Id.run do
  let mut pos : Array Nat := Array.replicate buckets.size 0
  let mut out : Array α := Array.mkEmpty order.size
  for i in [:order.size] do
    let b := (order.get! i).toNat
    let p := pos[b]!
    if let some bs := buckets[b]? then
      if let some v := bs[p]? then
        out := out.push v
        pos := pos.set! b (p + 1)
  return out

private unsafe def ptrEqImpl {α : Type} (a b : α) : Bool := ptrAddrUnsafe a == ptrAddrUnsafe b

@[implemented_by ptrEqImpl]
private def ptrEq {α : Type} (_a _b : α) : Bool := false

private def sameArray {α : Type} [BEq α] [Inhabited α] (a b : Array α) : Bool := Id.run do
  if ptrEq a b then return true
  if a.size != b.size then return false
  for i in [:a.size] do
    let x := a[i]!
    let y := b[i]!
    if !ptrEq x y && x != y then return false
  return true

private def sameSlice (a b : Slice) : Bool :=
  sameArray a.names b.names &&
  sameArray a.decls b.decls &&
  sameArray a.funcs b.funcs &&
  sameArray a.tail b.tail &&
  sameArray a.checked b.checked &&
  sameArray a.flow b.flow &&
  sameArray a.datas b.datas

/-- `b` without its long lists, and those bucketed by stable name hash. -/
def split (b : Driver.Base) : Root × Array Slice :=
  let filePaths : Array String := (b.names.map fun k => k.tables.files.map (·.seg.path)).getD #[]
  let namesIndexed := ((b.names.map (·.files)).getD #[]).zipIdx
  let (namesOrder, namesB) := bucketize namesIndexed fun (x, idx) =>
    let p := filePaths[idx]?.getD ""
    if !p.isEmpty then p else s!"file#{idx}"
  let namesB := namesB.map (·.map (·.1))
  let (declsOrder, declsB) := bucketize b.snap.decls.toArray declBucketKey
  let (funcsOrder, funcsB) := bucketize b.snap.st.funcs (·.name)
  let (tailOrder, tailB) := bucketize b.snap.tail.prog.funcs.toArray (·.name)
  let (checkedOrder, checkedB) := bucketize ((b.checked.map (·.prog.funcs.toArray)).getD #[]) (·.name)
  let (flowOrder, flowB) := bucketize ((b.flow.map (·.module.funcs.toArray)).getD #[]) (·.name)
  let (datasOrder, datasB) := bucketize ((b.flow.map (·.module.datas.toArray)).getD #[]) (·.name)
  let { names, snap, checked := c, flow := fl } := b
  let names := names.map ({ · with files := #[] })
  let snap := { snap with decls := [], st := { snap.st with funcs := #[] }
                          tail := { snap.tail with prog := { snap.tail.prog with funcs := [] } } }
  let c := c.map fun c => { c with prog := { c.prog with funcs := [] }, shares := { c.shares with funcs := {} } }
  let fl := fl.map fun f => { f with module := { f.module with funcs := [], datas := [] } }
  let root : Root := {
    base := { names, snap, checked := c, flow := fl }
    namesOrder, declsOrder, funcsOrder, tailOrder, checkedOrder, flowOrder, datasOrder
  }
  (root, (Array.range slices).map fun k =>
    { names := namesB[k]!, decls := declsB[k]!, funcs := funcsB[k]!, tail := tailB[k]!,
      checked := checkedB[k]!, flow := flowB[k]!, datas := datasB[k]! })

/-- What `split` took apart. -/
def join (r : Root) (parts : Array Slice) : Driver.Base :=
  let { names, snap, checked := c, flow := fl } := r.base
  let namesArr := unbucket r.namesOrder (parts.map (·.names))
  let declsArr := unbucket r.declsOrder (parts.map (·.decls))
  let funcsArr := unbucket r.funcsOrder (parts.map (·.funcs))
  let tailArr := unbucket r.tailOrder (parts.map (·.tail))
  let checkedArr := unbucket r.checkedOrder (parts.map (·.checked))
  let flowArr := unbucket r.flowOrder (parts.map (·.flow))
  let datasArr := unbucket r.datasOrder (parts.map (·.datas))
  { names := names.map ({ · with files := namesArr })
    snap := { snap with decls := declsArr.toList, st := { snap.st with funcs := funcsArr }
                        tail := { snap.tail with prog := { snap.tail.prog with funcs := tailArr.toList } } }
    checked := c.map fun c =>
      { c with prog := { c.prog with funcs := checkedArr.toList }
               -- (as `Moves.sharesOf` makes it: `Checked.of` holds the names to be distinct)
               shares := { c.shares with funcs := checkedArr.foldl (fun h f => h.insert f.name f) (Std.HashMap.emptyWithCapacity checkedArr.size) } }
    flow := fl.map fun f =>
      { f with module := { f.module with funcs := flowArr.toList, datas := datasArr.toList } } }

def read (p : FilePath) : IO (Option Driver.Base) :=
  return (← Region.readParts? Root Slice p).map fun (r, parts) => join r parts

/-- The files of a build (`Pkg.Place`), beside its base: they are read first, for the places of
the next one's. -/
private def placesPath (p : FilePath) : FilePath := p.toString ++ ".places"

def placesOf (b : Driver.Base) : Array Pkg.Place :=
  match b.names with
  | some k => (k.tables.files.zip k.files).map fun (f, key, _) => { start := f.seg.start, lines := f.lines, key }
  | none => #[]

def readPlaces (p : FilePath) : IO (Array Pkg.Place) :=
  return (← Region.read? (Array Pkg.Place) (placesPath p)).getD #[]

def write (p : FilePath) (b : Driver.Base) (prev? : Option Driver.Base := none) : IO Unit := do
  let places := placesOf b
  let prevPlaces := prev?.map placesOf
  unless prevPlaces == some places && (← (placesPath p).pathExists) do
    Region.write (placesPath p) "places" places
  let (root, parts) := split b
  let reuse : Array Bool ← match prev? with
    | some prev =>
      let (_, prevParts) := split prev
      let tasks ← (Array.range slices).mapM fun k =>
        IO.asTask (pure (sameSlice prevParts[k]! parts[k]!))
      tasks.mapM fun t => do IO.ofExcept (← IO.wait t)
    | none => pure #[]
  Region.writeParts p (p.fileName.getD "elab") root parts reuse
  let some snaps := p.parent.bind (·.parent) | return
  -- (`writeParts` says nothing where it could not write)
  if ← p.pathExists then AutoGc.supersede snaps (p.fileStem.getD "")
  -- `clever check` and `clever test` keep theirs in `units/`, and are done with that cache now; a
  -- build is not with its own, and looks after it at its end (`Pkg.Build.buildBy`)
  if let some cache := snaps.parent then
    if cache.fileName == some "units" then AutoGc.maybeRun cache ""

end Clever.Build.ElabCache
