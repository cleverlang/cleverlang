import Clever.Build.AutoGc
import Clever.Build.Region
import Clever.Driver
import Clever.Hash.Fast

/-!
What the last build of a program left for the next one's front end (`Driver.Base`: the
elaboration snapshot, the checked program and its Flow), kept in `$CLEVER_CACHE/elab`. The file is
named by the compiler, the platform and the files of the build; whether it serves is decided by the
elaborator, which compares the declarations themselves.

Everything a program has many of (`Col`: declarations, functions, call graphs, types, constants, ..)
is dealt to `slices` parts by the name it is about, and written beside the rest (`Region.writeParts`).
What several columns say of one name lands in one part, where what is equal is written once
(`Lean.CompactedRegion.save` shares equal objects of a region, and nothing between regions); an edit
rewrites the parts of the names it changes and the small `Root`. The tables that follow from the
lists (`Derived`) are not written at all.

A base is tens of megabytes, and good for one compiler. So its name ends in that of its project (the
platform and the files), and when another compiler writes one of the same project, the last one's
goes (`AutoGc.supersede`).
-/

namespace Clever.Build.ElabCache
open System (FilePath)

/-- Where the base of the program of the files `paths` lives. -/
def path (dir : FilePath) (compiler platform : String) (paths : List String) : FilePath :=
  let name := Hash.Fast.hexStr s!"elab7 {compiler} {platform} {paths}" ++ "-" ++
    Hash.Fast.hexStr s!"elab project {platform} {paths}"
  dir / (name.take 2).toString / (name ++ ".elab")

deriving instance BEq for Pkg.GDecl, Core.Elab.FunSig

/-- The lists that are dealt to the slices, where their order matters (`Root.orders`). -/
inductive Col where
  | heads | names | gdecls | decls | calls | funcs | consts | datas | ctFuncs
  | tail | tailConsts | tailDatas | tailGenerics | tailLaws | tailCt | types
  | checked | ckConsts | ckDatas | ckGenerics | ckLaws | ckCt
  | flow | segs

/-- A hash-bucketed part of every long list of a base. Items of the same name land in the same
slice (so their forms share memory and adding/editing one declaration only dirties its bucket). -/
structure Slice where
  /-- `Pkg.Tables.files`' declarations, `Pkg.Kept.files`' and `Pkg.Tables.decls`. -/
  heads   : Array Syntax.Decl := #[]
  names   : Array Pkg.Renamed := #[]
  gdecls  : Array Pkg.GDecl := #[]
  /-- `Core.Elab.Snapshot`: `decls`, and of `st`. -/
  decls   : Array Syntax.Decl := #[]
  calls   : Array (String × List (String × Pos)) := #[]
  funcs   : Array Core.Func := #[]
  consts  : Array Core.Const := #[]
  datas   : Array Core.DataDef := #[]
  ctFuncs : Array (String × Core.Func) := #[]
  /-- `Core.Tail`: of `prog`, and `datas`. -/
  tail         : Array Core.Func := #[]
  tailConsts   : Array Core.Const := #[]
  tailDatas    : Array Core.DataDef := #[]
  tailGenerics : Array Core.Func := #[]
  tailLaws     : Array Core.Law := #[]
  tailCt       : Array (String × Core.Func) := #[]
  types        : Array Core.DataDef := #[]
  /-- `Core.Checked.prog`. -/
  checked    : Array Core.Func := #[]
  ckConsts   : Array Core.Const := #[]
  ckDatas    : Array Core.DataDef := #[]
  ckGenerics : Array Core.Func := #[]
  ckLaws     : Array Core.Law := #[]
  ckCt       : Array (String × Core.Func) := #[]
  /-- `Flow.Relower.Base.module`. -/
  flow    : Array Flow.Func := #[]
  segs    : Array Flow.DataSeg := #[]
  /-- Tables by name, each sorted: `st.sigs`, `Snapshot.apart`, `Tail.calls`, and of
  `Core.Checked`. -/
  sigs    : Array (String × Core.Elab.FunSig) := #[]
  apart   : Array String := #[]
  tailCalls : Array (String × List String) := #[]
  heap    : Array String := #[]
  own     : Array (String × Core.Eff × Bool) := #[]
  uses    : Array ((String × Nat) × Array Core.Moves.Use) := #[]
  deriving Inhabited

/-- Which tables follow from the lists and are not written: all of them, by how the steps make them;
but that is said in other files, and a base that comes back as another one is a wrong program. So
`split` makes each and compares. -/
structure Derived where
  /-- `Pkg.Tables`. -/
  byName     : Bool := false
  rootNames  : Bool := false
  /-- `Core.Elab.St`. -/
  constIx    : Bool := false
  cvals      : Bool := false
  funcNames  : Bool := false
  /-- `Core.Tail.index`. -/
  tailIndex  : Bool := false
  /-- `Core.Checked.index` and `.shares.funcs`. -/
  index      : Bool := false
  shareFuncs : Bool := false
  deriving BEq, Inhabited

/-- The root saved beside `Slice`s: the base without its long lists, plus 1-byte-per-item bucket
order tables so `join` restores every list's exact original order without storing shifting indices
inside the slices themselves. -/
structure Root where
  base   : Driver.Base
  /-- By `Col`. -/
  orders : Array ByteArray := #[]
  /-- How many declarations each file has in `Col.heads`, and in `Col.names`. -/
  headsOf : Array Nat := #[]
  namesOf : Array Nat := #[]
  /-- The tables that are not in `base`. -/
  derived : Derived := {}
  deriving Inhabited

private def slices : Nat := 16

/-- The slice of what is about `key`. A name as the source has it, its global name
(`Pkg.gnameOf`: `pkg::file::name`), its instances (`name<..>`) and its lambdas (`name$lam0`) are one:
their forms have most in common, and change together. -/
private def bucketOf (key : String) : Nat :=
  let key := (key.splitOn "<").headD key
  let key := (key.splitOn "$lam").headD key
  (hash ((key.splitOn "::").getLastD key)).toNat % slices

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
  sameArray a.heads b.heads && sameArray a.names b.names && sameArray a.gdecls b.gdecls &&
  sameArray a.decls b.decls && sameArray a.calls b.calls && sameArray a.funcs b.funcs &&
  sameArray a.consts b.consts && sameArray a.datas b.datas && sameArray a.ctFuncs b.ctFuncs &&
  sameArray a.tail b.tail && sameArray a.tailConsts b.tailConsts &&
  sameArray a.tailDatas b.tailDatas && sameArray a.tailGenerics b.tailGenerics &&
  sameArray a.tailLaws b.tailLaws && sameArray a.tailCt b.tailCt && sameArray a.types b.types &&
  sameArray a.checked b.checked && sameArray a.ckConsts b.ckConsts &&
  sameArray a.ckDatas b.ckDatas && sameArray a.ckGenerics b.ckGenerics &&
  sameArray a.ckLaws b.ckLaws && sameArray a.ckCt b.ckCt &&
  sameArray a.flow b.flow && sameArray a.segs b.segs &&
  sameArray a.sigs b.sigs && sameArray a.apart b.apart && sameArray a.tailCalls b.tailCalls &&
  sameArray a.heap b.heap && sameArray a.own b.own && sameArray a.uses b.uses

/-! What is left in a `Root` is small, and compared whole. (Every field, by `deriving`: one that is
added to these types is compared too, or this file does not compile.) -/
deriving instance BEq for Core.Traits.TraitInfo, Core.Traits.ImplInfo, Core.Index.Entry, Script.Info
deriving instance BEq for Core.Elab.Local
deriving instance BEq for Core.Elab.FnBind, Core.Elab.TplCtx, Core.Elab.TyFacts
deriving instance BEq for Core.Elab.FState
deriving instance BEq for Core.Elab.PeekEntry
deriving instance BEq for Core.Elab.St
deriving instance BEq for Core.Tail, Core.Moves.Shares
deriving instance BEq for Core.Elab.Snapshot, Core.Checked
deriving instance BEq for Pkg.PFile, Pkg.ReExp
deriving instance BEq for Pkg.Tables
deriving instance BEq for Pkg.Kept
deriving instance BEq for Flow.HeapEnum.Tables
deriving instance BEq for Flow.Relower.Base
deriving instance BEq for Driver.Base
deriving instance BEq for Root

private def sameRoot (a b : Root) : Bool := a == b

/-! ## Tables that follow from the lists -/

/-- As `Pkg.tables` makes it. -/
private def byNameOf (ds : Array Pkg.GDecl) : Std.HashMap String (Array Nat) :=
  ds.size.fold (fun i h m => m.alter ds[i].name fun o => some ((o.getD #[]).push i))
    (Std.HashMap.emptyWithCapacity ds.size)

/-- As `Pkg.tables` makes it. `files`: the first is of the root package. -/
private def rootNamesOf (files : Array Pkg.PFile) (ds : Array Pkg.GDecl) : Std.HashSet String :=
  let root := (files[0]?.map (·.seg.pkg)).getD ""
  ds.foldl (fun h g => if g.pkg == root then h.insert g.name else h) {}

/-- As `Core.Elab.getConst` keeps it: `cs` has the newest first, the table the first there was. -/
private def constIxOf (cs : List Core.Const) : Std.HashMap String Core.Const :=
  cs.foldr (fun c h => h.insertIfNew c.name c) {}

private def cvalsOf (cs : List Core.Const) : List (String × Core.Value) := cs.map fun c => (c.name, c.value)

private def namesOf (fs : Array Core.Func) : Std.HashSet String :=
  fs.foldl (fun h f => h.insert f.name) (Std.HashSet.emptyWithCapacity fs.size)

/-- Where each function is, the first of a name (`Core.Tail.of`, `Core.Checked.of`). -/
private def indexOf (fs : Array Core.Func) : Std.HashMap String Nat :=
  fs.size.fold (fun i h m => m.insertIfNew fs[i].name i) (Std.HashMap.emptyWithCapacity fs.size)

/-- As `Core.Moves.sharesOf` makes it. -/
private def funcMap (fs : Array Core.Func) : Std.HashMap String Core.Func :=
  fs.foldl (fun h f => h.insert f.name f) (Std.HashMap.emptyWithCapacity fs.size)

/-- `f` on another thread, unless that is not worth it. `prio`: see `write`. -/
private def par {α : Type} (prio : Task.Priority) (n : Nat) (f : Unit → α) : Task α :=
  if n < 256 then .pure (f ()) else Task.spawn f prio

private def derivedOf (b : Driver.Base) (tail checked : Array Core.Func) : Derived :=
  let st := b.snap.st
  { byName := b.names.all fun k => k.tables.byName == byNameOf k.tables.decls
    rootNames := b.names.all fun k => k.tables.rootNames == rootNamesOf k.tables.files k.tables.decls
    constIx := st.constIx == constIxOf st.consts
    cvals := st.cvals == cvalsOf st.consts
    funcNames := st.funcNames == namesOf st.funcs
    tailIndex := b.snap.tail.index == indexOf tail
    index := b.checked.all fun c => c.index == indexOf checked
    shareFuncs := b.checked.all fun c =>
      let made := funcMap checked
      -- (they are `prog`'s own functions, or are compared the long way)
      c.shares.funcs.size == made.size &&
        c.shares.funcs.fold (fun ok n f => ok && made[n]?.any fun g => ptrEq f g || f == g) true }

/-! ## Apart and together -/

/-- Items of a table by the slices of their names, in an order that only they decide. -/
private def scatter {α : Type} (xs : Array α) (key : α → String) (lt : α → α → Bool) :
    Array (Array α) :=
  (bucketize xs key).2.map (·.qsort lt)

private def ofMap {α : Type} (m : Std.HashMap String α) : Array (Array (String × α)) :=
  scatter m.toArray (·.1) (·.1 < ·.1)

private def ofSet (m : Std.HashSet String) : Array (Array String) := scatter m.toArray id (· < ·)

private def toMap {κ α : Type} [BEq κ] [Hashable κ] (prio : Task.Priority) (xs : Array (Array (κ × α))) : Task (Std.HashMap κ α) :=
  let n := xs.foldl (· + ·.size) 0
  par prio n fun _ => xs.foldl (fun h ys => ys.foldl (fun h (k, v) => h.insert k v) h)
    (Std.HashMap.emptyWithCapacity n)

private def toSet (prio : Task.Priority) (xs : Array (Array String)) : Task (Std.HashSet String) :=
  let n := xs.foldl (· + ·.size) 0
  par prio n fun _ => xs.foldl (fun h ys => ys.foldl (·.insert ·) h) (Std.HashSet.emptyWithCapacity n)

/-- `prog` without what `Col` has of it. -/
private def bare (prog : Core.Program) : Core.Program :=
  { prog with funcs := [], consts := [], datas := [], generics := [], laws := [], ctFuncs := [] }

/-- `b` without its long lists, and those bucketed by stable name hash. -/
def split (b : Driver.Base) : Root × Array Slice := Id.run do
  let mut orders : Array ByteArray := #[]
  let mut out : Array Slice := Array.replicate slices default
  let tables := b.names.map (·.tables)
  let files := (tables.map (·.files)).getD #[]
  let kept := (b.names.map (·.files)).getD #[]
  let st := b.snap.st
  let t := b.snap.tail
  let ck := b.checked.map (·.prog)
  let ofCk {α : Type} (f : Core.Program → List α) : Array α := ((ck.map f).getD []).toArray
  let funcs := #[st.funcs, t.prog.funcs.toArray, ofCk (·.funcs)]
  -- in the order of `Col`
  let (o, bs) := bucketize (files.flatMap (·.decls.toArray)) declBucketKey
  orders := orders.push o; out := out.mapIdx fun k s => { s with heads := bs[k]! }
  let (o, bs) := bucketize (kept.flatMap (·.2)) (declBucketKey ·.1)
  orders := orders.push o; out := out.mapIdx fun k s => { s with names := bs[k]! }
  let (o, bs) := bucketize ((tables.map (·.decls)).getD #[]) (·.name)
  orders := orders.push o; out := out.mapIdx fun k s => { s with gdecls := bs[k]! }
  let (o, bs) := bucketize b.snap.decls.toArray declBucketKey
  orders := orders.push o; out := out.mapIdx fun k s => { s with decls := bs[k]! }
  let (o, bs) := bucketize st.callGraph.toArray (·.1)
  orders := orders.push o; out := out.mapIdx fun k s => { s with calls := bs[k]! }
  let (o, bs) := bucketize st.funcs (·.name)
  orders := orders.push o; out := out.mapIdx fun k s => { s with funcs := bs[k]! }
  let (o, bs) := bucketize st.consts.toArray (·.name)
  orders := orders.push o; out := out.mapIdx fun k s => { s with consts := bs[k]! }
  let (o, bs) := bucketize st.datas.toArray (·.name)
  orders := orders.push o; out := out.mapIdx fun k s => { s with datas := bs[k]! }
  let (o, bs) := bucketize st.ctFuncs.toArray (·.1)
  orders := orders.push o; out := out.mapIdx fun k s => { s with ctFuncs := bs[k]! }
  let (o, bs) := bucketize funcs[1]! (·.name)
  orders := orders.push o; out := out.mapIdx fun k s => { s with tail := bs[k]! }
  let (o, bs) := bucketize t.prog.consts.toArray (·.name)
  orders := orders.push o; out := out.mapIdx fun k s => { s with tailConsts := bs[k]! }
  let (o, bs) := bucketize t.prog.datas.toArray (·.name)
  orders := orders.push o; out := out.mapIdx fun k s => { s with tailDatas := bs[k]! }
  let (o, bs) := bucketize t.prog.generics.toArray (·.name)
  orders := orders.push o; out := out.mapIdx fun k s => { s with tailGenerics := bs[k]! }
  let (o, bs) := bucketize t.prog.laws.toArray (·.name)
  orders := orders.push o; out := out.mapIdx fun k s => { s with tailLaws := bs[k]! }
  let (o, bs) := bucketize t.prog.ctFuncs.toArray (·.1)
  orders := orders.push o; out := out.mapIdx fun k s => { s with tailCt := bs[k]! }
  let (o, bs) := bucketize t.datas.toArray (·.name)
  orders := orders.push o; out := out.mapIdx fun k s => { s with types := bs[k]! }
  let (o, bs) := bucketize funcs[2]! (·.name)
  orders := orders.push o; out := out.mapIdx fun k s => { s with checked := bs[k]! }
  let (o, bs) := bucketize (ofCk (·.consts)) (·.name)
  orders := orders.push o; out := out.mapIdx fun k s => { s with ckConsts := bs[k]! }
  let (o, bs) := bucketize (ofCk (·.datas)) (·.name)
  orders := orders.push o; out := out.mapIdx fun k s => { s with ckDatas := bs[k]! }
  let (o, bs) := bucketize (ofCk (·.generics)) (·.name)
  orders := orders.push o; out := out.mapIdx fun k s => { s with ckGenerics := bs[k]! }
  let (o, bs) := bucketize (ofCk (·.laws)) (·.name)
  orders := orders.push o; out := out.mapIdx fun k s => { s with ckLaws := bs[k]! }
  let (o, bs) := bucketize (ofCk (·.ctFuncs)) (·.1)
  orders := orders.push o; out := out.mapIdx fun k s => { s with ckCt := bs[k]! }
  let (o, bs) := bucketize ((b.flow.map (·.module.funcs.toArray)).getD #[]) (·.name)
  orders := orders.push o; out := out.mapIdx fun k s => { s with flow := bs[k]! }
  let (o, bs) := bucketize ((b.flow.map (·.module.datas.toArray)).getD #[]) (·.name)
  orders := orders.push o; out := out.mapIdx fun k s => { s with segs := bs[k]! }
  let sigs := ofMap st.sigs
  let apart := ofSet b.snap.apart
  let calls := ofMap t.calls
  let heap := ofSet ((b.checked.map (·.heap)).getD {})
  let own := ofMap ((b.checked.map (·.own)).getD {})
  let uses := scatter ((b.checked.map fun (c : Core.Checked) => c.shares.uses).getD {}).toArray (·.1.1) fun x y =>
    x.1.1 < y.1.1 || (x.1.1 == y.1.1 && x.1.2 < y.1.2)
  out := out.mapIdx fun k s => { s with
    sigs := sigs[k]!, apart := apart[k]!, tailCalls := calls[k]!, heap := heap[k]!, own := own[k]!, uses := uses[k]! }
  let derived := derivedOf b funcs[1]! funcs[2]!
  let left {α : Type} [EmptyCollection α] (is : Bool) (x : α) : α := if is then {} else x
  let base : Driver.Base := {
    names := b.names.map fun k => { k with
      files := k.files.map fun (key, _) => (key, #[])
      tables := { k.tables with
        files := k.tables.files.map ({ · with decls := [] }), decls := #[]
        byName := left derived.byName k.tables.byName, rootNames := left derived.rootNames k.tables.rootNames } }
    snap := { b.snap with
      decls := [], apart := {}
      st := { st with
        callGraph := [], funcs := #[], consts := [], datas := [], ctFuncs := [], sigs := {}
        constIx := left derived.constIx st.constIx, cvals := left derived.cvals st.cvals, funcNames := left derived.funcNames st.funcNames }
      tail := { t with prog := bare t.prog, datas := [], calls := {}, index := left derived.tailIndex t.index } }
    checked := b.checked.map fun c => { c with
      prog := bare c.prog, heap := {}, own := {}, index := left derived.index c.index
      shares := { c.shares with uses := {}, funcs := left derived.shareFuncs c.shares.funcs } }
    flow := b.flow.map fun f => { f with module := { f.module with funcs := [], datas := [] } } }
  return ({ base, orders, derived, headsOf := files.map (·.decls.length), namesOf := kept.map (·.2.size) }, out)

/-- What `split` took apart. -/
def join (r : Root) (parts : Array Slice) (prio : Task.Priority := .default) : Driver.Base :=
  -- (every long list on a thread of its own, with the tables that follow from it: a warm check waits
  -- for this)
  let get {α β : Type} (c : Col) (f : Slice → Array α) (as : Array α → β) : Task β :=
    let order := r.orders[c.ctorIdx]?.getD .empty
    par prio order.size fun _ => as (unbucket order (parts.map f))
  let list {α : Type} (c : Col) (f : Slice → Array α) : Task (List α) := get c f (·.toList)
  let sigs := toMap prio (parts.map (·.sigs))
  let apart := toSet prio (parts.map (·.apart))
  let calls := toMap prio (parts.map (·.tailCalls))
  let heap := toSet prio (parts.map (·.heap))
  let own := toMap prio (parts.map (·.own))
  let uses := toMap prio (parts.map (·.uses))
  let heads := get .heads (·.heads) id
  let names := get .names (·.names) id
  let b := r.base
  let is := r.derived
  let gdecls := get .gdecls (·.gdecls) fun ds => (ds, if is.byName then byNameOf ds else {},
    if is.rootNames then rootNamesOf ((b.names.map (·.tables.files)).getD #[]) ds else {})
  let stFuncs := get .funcs (·.funcs) fun fs => (fs, if is.funcNames then namesOf fs else {})
  let tail := get .tail (·.tail) fun fs => (fs.toList, if is.tailIndex then indexOf fs else {})
  let index := get .checked (·.checked) fun fs => if is.index then indexOf fs else {}
  let checked := get .checked (·.checked) fun fs => (fs.toList, if is.shareFuncs then funcMap fs else {})
  let lDecls := list .decls (·.decls)
  let lCalls := list .calls (·.calls)
  let lConsts := list .consts (·.consts)
  let lDatas := list .datas (·.datas)
  let lCtFuncs := list .ctFuncs (·.ctFuncs)
  let lTypes := list .types (·.types)
  let lTailConsts := list .tailConsts (·.tailConsts)
  let lTailDatas := list .tailDatas (·.tailDatas)
  let lTailGenerics := list .tailGenerics (·.tailGenerics)
  let lTailLaws := list .tailLaws (·.tailLaws)
  let lTailCt := list .tailCt (·.tailCt)
  let lCkConsts := list .ckConsts (·.ckConsts)
  let lCkDatas := list .ckDatas (·.ckDatas)
  let lCkGenerics := list .ckGenerics (·.ckGenerics)
  let lCkLaws := list .ckLaws (·.ckLaws)
  let lCkCt := list .ckCt (·.ckCt)
  let lFlow := list .flow (·.flow)
  let lSegs := list .segs (·.segs)
  -- where the items of each file start
  let starts (ns : Array Nat) := (ns.foldl (fun (out, n) k => (out.push n, n + k)) (#[], 0)).1
  let headAt := starts r.headsOf
  let nameAt := starts r.namesOf
  let t := b.snap.tail
  let st := b.snap.st
  let consts := lConsts.get
  {
    names := b.names.map fun k => { k with
      files := k.files.mapIdx fun i (key, _) =>
        (key, names.get.extract nameAt[i]! (nameAt[i]! + r.namesOf[i]!))
      tables := { k.tables with
        decls := gdecls.get.1
        byName := if is.byName then gdecls.get.2.1 else k.tables.byName
        rootNames := if is.rootNames then gdecls.get.2.2 else k.tables.rootNames
        files := k.tables.files.mapIdx fun i f =>
          { f with decls := (heads.get.extract headAt[i]! (headAt[i]! + r.headsOf[i]!)).toList } } }
    snap := { b.snap with
      decls := lDecls.get, apart := apart.get
      st := { st with
        callGraph := lCalls.get, funcs := stFuncs.get.1, consts
        funcNames := if is.funcNames then stFuncs.get.2 else st.funcNames
        constIx := if is.constIx then constIxOf consts else st.constIx
        cvals := if is.cvals then cvalsOf consts else st.cvals
        datas := lDatas.get
        ctFuncs := lCtFuncs.get, sigs := sigs.get }
      tail := { t with
        datas := lTypes.get, calls := calls.get
        index := if is.tailIndex then tail.get.2 else t.index
        prog := { t.prog with
          funcs := tail.get.1, consts := lTailConsts.get
          datas := lTailDatas.get
          generics := lTailGenerics.get
          laws := lTailLaws.get, ctFuncs := lTailCt.get } } }
    checked := b.checked.map fun c => { c with
      heap := heap.get, own := own.get
      index := if is.index then index.get else c.index
      shares := { c.shares with
        uses := uses.get, funcs := if is.shareFuncs then checked.get.2 else c.shares.funcs }
      prog := { c.prog with
        funcs := checked.get.1, consts := lCkConsts.get
        datas := lCkDatas.get, generics := lCkGenerics.get
        laws := lCkLaws.get, ctFuncs := lCkCt.get } }
    flow := b.flow.map fun f => { f with module := { f.module with
      funcs := lFlow.get, datas := lSegs.get } } }

/-- What `read` gave last, as it is on the disk: `write` compares with that, and keeps the files of
that very write. (The base is held here, so no other object is ever at its address.) -/
private structure LastRead where
  path  : FilePath
  base  : Driver.Base
  root  : Root
  parts : Array Slice
  files : Array (String × String)

private initialize lastRead : IO.Ref (Option LastRead) ← IO.mkRef none

def read (p : FilePath) : IO (Option Driver.Base) := do
  let some (root, parts, files) ← Region.readParts? Root Slice p | return none
  let base := join root parts
  lastRead.set (some { path := p, base, root, parts, files })
  return some base

/-- The files of a build (`Pkg.Place`), beside its base: they are read first, for the places of
the next one's. -/
private def placesPath (p : FilePath) : FilePath := p.toString ++ ".places"

def placesOf (b : Driver.Base) : Array Pkg.Place :=
  match b.names with
  | some k => (k.tables.files.zip k.files).map fun (f, key, _) => { start := f.seg.start, lines := f.lines, key }
  | none => #[]

def readPlaces (p : FilePath) : IO (Array Pkg.Place) :=
  return (← Region.read? (Array Pkg.Place) (placesPath p)).getD #[]

/-- Keep `b` at `p`. `prev?`: what `read` gave, if it gave any.

Everything here that runs beside it has a thread of its own (`.dedicated`). A build that is refused
ends while this is at work; the process then waits for such threads, but what is still in the queue
of the common ones is never run, and to wait for that is to wait forever. -/
def write (p : FilePath) (b : Driver.Base) (prev? : Option Driver.Base := none) : IO Unit := do
  let places := placesOf b
  let prevPlaces := prev?.map placesOf
  unless prevPlaces == some places && (← (placesPath p).pathExists) do
    Region.write (placesPath p) "places" places
  let (root, parts) := split b
  if Driver.incrVerify () && join root parts .dedicated != b then
    -- (a build does not look at what became of its cache writes)
    IO.eprintln "CLEVER_INCR_VERIFY: the snapshot does not come back as it was (Build.ElabCache)"
    IO.Process.exit 1
  -- (`prev?` is what `read` gave: its slices are at hand, with the files that hold them)
  let was ← match prev? with
    | some prev => (← lastRead.get).filterM fun l => pure (l.path == p && ptrEq l.base prev)
    | none => pure none
  let mut reuse := #[]
  if let some was := was then
    if was.parts.size == slices then
      let tasks := (Array.range slices).map fun k =>
        Task.spawn (prio := .dedicated) fun _ => sameSlice was.parts[k]! parts[k]!
      reuse := #[sameRoot was.root root] ++ tasks.map (·.get)
  Region.writeParts p (p.fileName.getD "elab") root parts reuse ((was.map (·.files)).getD #[])
  let some snaps := p.parent.bind (·.parent) | return
  -- (`writeParts` says nothing where it could not write)
  if ← p.pathExists then AutoGc.supersede snaps (p.fileStem.getD "")
  -- `clever check` and `clever test` keep theirs in `units/`, and are done with that cache now; a
  -- build is not with its own, and looks after it at its end (`Pkg.Build.buildBy`)
  if let some cache := snaps.parent then
    if cache.fileName == some "units" then AutoGc.maybeRun cache ""

end Clever.Build.ElabCache
