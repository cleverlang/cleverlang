import Std.Data.HashMap
import Clever.Core.Core
import Clever.Core.Recursion
import Clever.Core.Walk
import Clever.Proof.Sha256

/-!
# Clever.Hash.Canon — content-hash identity of definitions (SPEC-v3 §6.4)

The identity of a definition is the SHA-256 of a canonical serialization of its elaborated
Core. The serialization:

* tags every constructor with a fixed ASCII name (`E.lit`, `S.let`, `T.uint`, ...) written as
  a length-prefixed string; every natural number (widths, literals, indices, counts) is
  unsigned LEB128;
* writes **local variables as indices** in binding order (parameters first, then every
  binder in the order a left-to-right walk meets it; Core binder names are unique within
  a function, Core invariant 2), so renaming a local changes nothing;
* leaves out source positions, the source text of clauses (`Requires.text`), field names
  of records and comments (Core has none);
* writes a **reference to another definition as that definition's code hash** (a Merkle
  DAG). A recursive group (a strongly connected component of the reference graph, which
  includes self-recursion) is hashed as one unit: its members, sorted by name, are
  serialized with references inside the group written as the member's index, the unit
  hash is the hash of that list, and member `i`'s hash is `sha256(unit ++ LEB128 i)`.

Two hashes per definition:

* the **code hash** covers everything that can affect run-time behaviour and the code a
  backend prints: parameter types and modes, result type, body, `requires` (a run-time
  check), `decreases` (a run-time check), `export`/`extern`/`inline`/`partial`/`pure`/`kernel`,
  `@hw`, `models`, `@native`, export and extern symbol names, data layouts (`repr`, discriminants,
  field types) and the names a value renders with (data and variant names), constant
  values; a Mono instance is its generic's code hash and its type arguments;
* the **spec hash** covers what does not: `ensures` claims and proofs, `@noabort`, secrecy
  labels, and for a `law` its proof text. A law's code hash is its statement (parameters
  and claim), its spec hash the proof.

`clever hash F.clv` prints `name sha256:<code> spec sha256:<spec>` per definition, sorted
by name. `programHash` (the `build` line of the trust report, §6.1) hashes the sorted list
of `name code` lines.

Leaf enumerations without names in them (`BinOp`, `SliceOp`, `Prim`, `CastKind`, ...) are
written as their `repr` string, which is deterministic for a given compiler; the compiler
hash is part of every cache key (§6.5).

**Named mode** (`St.named`) is for the keys of the proof cache (`Clever/Proof/DepKey.lean`), not
for an identity: it also writes what a proof script can see, the names of locals and fields, and
at each loop the tags of `St.loops` (a loop invariant and `@unroll` / `@rolled` are tied to their
loop by its position, which is not written).
-/

namespace Clever.Hash

open Clever.Core

/-! ## Byte writer -/

def leb (n : Nat) (out : ByteArray) : ByteArray := Id.run do
  let mut n := n
  let mut out := out
  while n ≥ 128 do
    out := out.push (UInt8.ofNat (n % 128 + 128))
    n := n / 128
  out.push (UInt8.ofNat n)

def str (s : String) (out : ByteArray) : ByteArray :=
  let b := s.toUTF8
  leb b.size out ++ b

/-- What a name refers to, from the point of view of the definition being serialized. -/
inductive Ref where
  /-- Another definition, by its code hash (64 hex digits). -/
  | hash (h : String)
  /-- Member `i` of the recursive group being hashed. -/
  | group (i : Nat)

structure St where
  out    : ByteArray := .empty
  locals : Std.HashMap String Nat := {}
  next   : Nat := 0
  /-- Every name passed to `ref` (to build the reference graph). -/
  seen   : List String := []
  /-- The type parameters of the function being serialized, written as their index. -/
  tvars  : List String := []
  /-- Named mode (see the module documentation). -/
  named  : Bool := false
  /-- Named mode: what to write at the loop at a position. -/
  loops  : List (Pos × String) := []

abbrev W := ReaderT (String → Option Ref) (StateM St)

def tag (t : String) : W Unit := modify fun s => { s with out := str t s.out }
def nat (n : Nat) : W Unit := modify fun s => { s with out := leb n s.out }
def bool (b : Bool) : W Unit := nat (if b then 1 else 0)
def text (t : String) : W Unit := modify fun s => { s with out := str t s.out }
def rp {α : Type} [Repr α] (x : α) : W Unit := text (reprStr x)

/-- A reference to a definition: its hash, its group index, or (a built-in such as
`Option`, a primitive or a name outside the program) its name. -/
def ref (n : String) : W Unit := do
  modify fun s => { s with seen := n :: s.seen }
  match (← read) n with
  | some (.hash h) => tag "ref"; text h
  | some (.group i) => tag "rec"; nat i
  | none => tag "name"; text n

/-- Bind a local: the next index. -/
def bind (n : String) : W Unit := modify fun s =>
  { s with locals := s.locals.insert n s.next, next := s.next + 1
           out := if s.named then str n s.out else s.out }

/-- Named mode: a name an identity leaves out. -/
def nameOnly (n : String) : W Unit := modify fun s =>
  if s.named then { s with out := str n s.out } else s

/-- Named mode: the tags of the loop at `p`. -/
def loopAt (p : Pos) : W Unit := modify fun s =>
  if !s.named then s else
  let ts := (s.loops.filter (·.1 == p)).map (·.2)
  { s with out := ts.foldl (fun o t => str t o) (leb ts.length s.out) }

/-- A use of a local (or of a name the function does not bind: `result`, `old.p` in a
contract, written by name). -/
def useLocal (n : String) : W Unit := do
  let ls := (← get).locals
  match ls[n]? with
  | some i => tag "loc"; nat i
  | none =>
    -- `old.p` in an `ensures` clause: the entry value of parameter `p`
    match ls[(n.drop 4).toString]? with
    | some i => if n.startsWith "old." then do tag "old"; nat i else do tag "free"; text n
    | none => tag "free"; text n

def list {α : Type} (xs : List α) (f : α → W Unit) : W Unit := do
  nat xs.length; xs.forM f

def opt {α : Type} (x : Option α) (f : α → W Unit) : W Unit := do
  match x with
  | none => nat 0
  | some a => nat 1; f a

def width (w : Width) : W Unit := nat w.bits

partial def ty : Ty → W Unit
  | .bool => tag "T.bool"
  | .uint w => do tag "T.uint"; width w
  | .sint w => do tag "T.sint"; width w
  | .float w f => do tag (if f then "T.fastFloat" else "T.float"); width w
  | .unit => tag "T.unit"
  | .array e n => do tag "T.array"; ty e; nat n
  | .record n => do tag "T.record"; ref n
  | .vec l n => do tag "T.vec"; width l; nat n
  | .slice e => do tag "T.slice"; ty e
  | .tuple ts => do tag "T.tuple"; list ts ty
  | .adt n as => do tag "T.adt"; ref n; list as ty
  | .buf e => do tag "T.buf"; ty e
  | .str => tag "T.str"
  | .rawPtr => tag "T.rawPtr"
  | .tvar n => do
    tag "T.tvar"
    match (← get).tvars.idxOf? n with
    | some i => nat i
    | none => text n

partial def labels : Labels → W Unit
  | .leaf s => do tag "L.leaf"; bool s
  | .elems e => do tag "L.elems"; labels e
  | .tuple ls => do tag "L.tuple"; list ls labels

partial def value : Value → W Unit
  | .bool b => do tag "V.bool"; bool b
  | .uint w n => do tag "V.uint"; width w; nat n
  | .sint w n => do tag "V.sint"; width w; nat n
  | .float w n => do tag "V.float"; width w; nat n
  | .unit => tag "V.unit"
  | .array e xs => do tag "V.array"; ty e; list xs value
  | .record n fs => do tag "V.record"; ref n; list fs value
  | .slice e xs => do tag "V.slice"; ty e; list xs value
  | .tuple xs => do tag "V.tuple"; list xs value
  | .variant t v fs => do tag "V.variant"; ty t; text v; list fs value
  | .buf e xs => do tag "V.buf"; ty e; list xs value
  | .str bs => do tag "V.str"; list bs (fun n => tag (toString n))

def mode (m : BorrowMode) : W Unit := rp m

mutual
partial def expr : Expr → W Unit
  | .lit t v => do tag "E.lit"; ty t; nat v
  | .boolLit t v => do tag "E.bool"; ty t; bool v
  | .unit t => do tag "E.unit"; ty t
  | .var t n m => do tag "E.var"; ty t; useLocal n; mode m
  | .const t n => do tag "E.const"; ty t; ref n
  | .unary t op a => do tag "E.unary"; ty t; rp op; expr a
  | .binary t _ op a b => do tag "E.binary"; ty t; rp op; expr a; expr b
  | .cast t k a => do tag "E.cast"; ty t; rp k; expr a
  | .intrinsic t op as => do tag "E.intrinsic"; ty t; rp op; list as expr
  | .call t _ c as => do tag "E.call"; ty t; ref c; list as callArg
  | .field t r rec n i => do tag "E.field"; ty t; expr r; ref rec; nat i; nameOnly n
  | .index t _ a i c => do tag "E.index"; ty t; expr a; expr i; bool c
  | .record t n fs => do tag "E.record"; ty t; ref n; list fs expr
  | .arrayLit t es => do tag "E.arrayLit"; ty t; list es expr
  | .arrayRepeat t e n => do tag "E.arrayRepeat"; ty t; expr e; nat n
  | .ite t c a b => do tag "E.ite"; ty t; expr c; expr a; expr b
  | .block t ss r => do tag "E.block"; ty t; list ss stmt; expr r
  | .unreachable t => do tag "E.unreachable"; ty t
  | .prim t p as => do tag "E.prim"; ty t; rp p; list as expr
  | .tuple t es => do tag "E.tuple"; ty t; list es expr
  | .ofPlace t p => do tag "E.ofPlace"; ty t; place p
  | .sliceOp t _ op ps as c => do
    tag "E.sliceOp"; ty t; rp op; list ps place; list as expr; bool c
  | .construct t v as => do tag "E.construct"; ty t; nat v; list as expr
  | .cases t s arms d => do
    tag "E.cases"; ty t; expr s
    list arms fun a => do list a.variants nat; expr a.body
    opt d expr
  | .variantField t e v f => do tag "E.variantField"; ty t; expr e; nat v; nat f
  | .unwrapFail t _ => do tag "E.unwrapFail"; ty t

partial def callArg : CallArg → W Unit
  | .val e => do tag "A.val"; expr e
  | .ref p => do tag "A.ref"; place p
  | .refMut p => do tag "A.refMut"; place p
  | .refTemp e => do tag "A.refTemp"; expr e

partial def place : Place → W Unit
  | .var t n m => do tag "P.var"; ty t; useLocal n; mode m
  | .const t n => do tag "P.const"; ty t; ref n
  | .index t _ b i c => do tag "P.index"; ty t; place b; expr i; bool c
  | .field t b rec n i => do tag "P.field"; ty t; place b; ref rec; nat i; nameOnly n
  | .sub t _ b o n c => do tag "P.sub"; ty t; place b; expr o; expr n; bool c
  | .records t _ b o n c => do tag "P.records"; ty t; place b; expr o; expr n; bool c
  | .variantField t b v k => do tag "P.variantField"; ty t; place b; nat v; nat k

partial def stmt : Stmt → W Unit
  | .let _ n t m e => do
    -- the initializer is in scope before the binder
    tag "S.let"; ty t; bool m; expr e; bind n
  | .assign _ p v => do tag "S.assign"; place p; expr v
  | .forRange p v w lo hi body => do
    tag "S.forRange"; loopAt p; width w; expr lo; expr hi; bind v; list body stmt
  | .ret _ v => do tag "S.ret"; expr v
  | .expr _ e => do tag "S.expr"; expr e
  | .letTuple _ ns e => do
    tag "S.letTuple"; expr e
    list ns fun (n, t) => do
      ty t
      match n with
      | some n => do bool true; bind n
      | none => bool false
  | .forChunks p par i srcs body => do
    tag "S.forChunks"; loopAt p; rp par
    list srcs fun c => do place c.src; ty c.elem; nat c.n; mode c.mode
    bind i
    for c in srcs do bind c.name
    list body stmt
  | .while p c m body => do tag "S.while"; loopAt p; expr c; opt m expr; list body stmt
  | .brk _ => tag "S.brk"
end

def param (p : Param) : W Unit := do ty p.ty; mode p.mode

/-! ## Definitions -/

/-- One definition of the program, with what it references. -/
inductive Def where
  | func (f : Func)
  | generic (f : Func)
  | const (c : Const)
  | data (d : DataDef)
  | law (l : Law)

def Def.name : Def → String
  | .func f | .generic f => f.name
  | .const c => c.name
  | .data d => d.name
  | .law l => l.name

def Def.kind : Def → String
  | .func _ => "fun" | .generic _ => "generic" | .const _ => "const" | .data _ => "data"
  | .law _ => "law"

/-- The code part of a definition. -/
def codeOf : Def → W Unit
  | .func f | .generic f => do
    match f.instOf with
    | some (g, args) => do tag "D.inst"; ref g; list args ty
    | none => do
      tag "D.fun"
      modify fun s => { s with tvars := f.tparams }
      list f.tparams fun _ => pure ()
      list f.bounds fun (_, trs) => list trs ref
      list f.params fun p => do param p; bind p.name
      ty f.ret
      bool f.isExport; bool f.isExtern; bool f.isInline; bool f.isPartial; bool f.isPure
      bool f.isKernel
      -- the symbol of an export or extern is behaviour; other names are not
      if f.isExport || f.isExtern then text f.name
      -- `@variadic(N)`: the C prototype is behaviour too (only written when present, so the
      -- hash of every other function stays what it was)
      if let some k := f.varArgs then do tag "D.variadic"; nat k
      opt f.hw text
      opt f.models ref
      -- `@native(g)` (SPEC-v1 §8.5): written only when present, so the hash of every
      -- function without one is what it was
      if let some g := f.native then
        tag "@native"; ref g
      list f.requires fun r => expr r.clause
      list f.decreases expr
      opt f.body expr
  | .const c => do tag "D.const"; ty c.ty; value c.value
  | .data d => do
    tag "D.data"; text d.name; bool d.isEnum; opt d.repr width
    list d.fields fun fd => ty fd.ty
    list d.variants fun v => do text v.name; nat v.discr; list v.fields fun fd => ty fd.ty
  | .law l => do
    tag "D.law"
    list l.params fun p => do param p; bind p.name
    expr l.claim

/-- The spec part of a definition. -/
def specOf : Def → W Unit
  | .func f | .generic f => do
    tag "D.spec"
    modify fun s => { s with tvars := f.tparams }
    list f.params fun p => do labels p.labels; bind p.name
    labels f.retLabels
    list f.bindLabels fun (_, l) => labels l
    bool f.noabort; bool f.noabortStrict
    list f.ensures fun e => do expr e.claim; opt e.proof text
  | .const _ => tag "D.spec"
  | .data d => do
    tag "D.spec"
    list d.fields fun fd => labels fd.labels
    list d.variants fun v => list v.fields fun fd => labels fd.labels
  | .law l => do tag "D.spec"; opt l.proof text

def run (resolve : String → Option Ref) (k : W Unit) : ByteArray :=
  ((k.run resolve).run {}).2.out

def sha (b : ByteArray) : String := Proof.Sha256.hex b

/-! ## References -/

/-- Every name a definition's serializations reference (its code and spec parts). -/
def Def.refs (d : Def) : List String :=
  let k : W Unit := do codeOf d; specOf d
  (((k.run fun _ => none).run {}).2.seen).eraseDups

/-- Every definition of a program: functions (Mono instances included: an instance is
hashed as its generic and type arguments), generic functions, constants, data
declarations and laws. -/
def defsOf (p : Program) : List Def :=
  p.datas.map .data ++ p.consts.map .const ++ p.funcs.map .func ++ p.generics.map .generic ++
    p.laws.map .law

structure Entry where
  name : String
  kind : String
  code : String
  spec : String
  deriving Repr, Inhabited

/-- Code and spec hashes of every definition, sorted by name. -/
def hashProgram (p : Program) : List Entry := Id.run do
  let defs := defsOf p
  let names := (defs.map (·.name)).mergeSort (· < ·)
  let byName : Std.HashMap String Def := defs.foldl (fun m d => m.insert d.name d) {}
  let succMap : Std.HashMap String (List String) := defs.foldl (fun m d =>
    m.insert d.name (d.refs.filter (byName.contains ·))) {}
  let succ (n : String) : List String := succMap.getD n []
  let groups := Recursion.sccs names succ
  let mut code : Std.HashMap String String := {}
  -- `sccs` lists a component after every component it reaches (Tarjan): dependencies first
  for g in groups do
    let members := g.mergeSort (· < ·)
    let recursive := members.length > 1 || members.any fun m => (succ m).contains m
    let resolve (inGroup : Bool) (n : String) : Option Ref :=
      match (if inGroup then members.idxOf? n else none) with
      | some i => some (.group i)
      | none => code[n]?.map .hash
    if recursive then
      let unit := members.foldl (fun acc m =>
        match byName[m]? with
        | some d => acc ++ run (resolve true) (codeOf d)
        | none => acc) (leb members.length (str "group" .empty))
      let uh := sha unit
      for (m, i) in members.zipIdx do
        code := code.insert m (sha (leb i (str uh .empty)))
    else
      for m in members do
        if let some d := byName[m]? then
          code := code.insert m (sha (run (resolve false) (codeOf d)))
  let resolveAll (n : String) : Option Ref := code[n]?.map .hash
  return names.filterMap fun n => byName[n]?.map fun d =>
    { name := n, kind := d.kind, code := code.getD n "",
      spec := sha (run resolveAll (specOf d)) }

/-- The `build` hash of the trust report: the sorted `name code` lines of every
definition. -/
def programHash (es : List Entry) : String :=
  sha (String.join (es.map fun e => s!"{e.name} {e.code}\n")).toUTF8

def render (es : List Entry) : String :=
  String.join (es.map fun e => s!"{e.name} sha256:{e.code} spec sha256:{e.spec}\n")

end Clever.Hash
