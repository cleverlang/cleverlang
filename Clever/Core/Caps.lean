import Clever.Syntax.AST
import Clever.Core.Core
import Clever.Core.Walk
import Clever.Core.Moves

/-!
# Clever.Core.Caps — capabilities and their models (SPEC-v3 §4.4, §4.6)

`cap class C models M { extern fun m(&this, ...) ... }` declares a capability type `C`
whose meaning is the ordinary data type `M` (its *model*), and members whose meaning is the
extension function `M.m` of the same signature (with `M` for `C`).

* **`desugar`** (Syntax, before `Elab`): the capability becomes a record type `C` with its
  model's fields (so it has its model's layout, and the model value can stand for it), and
  each member the top-level extern `C$m`. The `data` declaration keeps `capModel`, which is
  how `Elab` knows `C` is a capability: it refuses to construct one, to read its fields, to
  copy it, to put it in an array or a record, and it gives contracts the model view.
* **`run`** (Core, after `Elab`): checks that every member has its model function with the
  member's signature, checks affinity (a capability is never used by value), then
  substitutes the model (*model mode*, the default for every target, §4.6): the type `C`
  becomes `M`, every call of a member `C$m` a call of `M$m`, and the capability's record
  and members disappear. What remains is ordinary Core: every backend and the Lean model
  run it unchanged, and laws about functions over `&mut C` are laws about the model.
  Which functions used which capability is kept beside the program (`uses`,
  `Program.capUses`), for the tools that audit authority.

Owner: `effects`.
-/

namespace Clever.Core.Caps

/-! ## Syntax: `cap class` to a record and externs -/

/-- Expand every `cap class` (see the module doc). -/
def desugar (p : Syntax.Program) : Except String Syntax.Program := do
  let datas := p.decls.filterMap fun d => match d with
    | .data dd => some dd
    | _ => none
  let mut out : Array Syntax.Decl := #[]
  for d in p.decls do
    match d with
    | .data dd =>
      match dd.capModel with
      | none => out := out.push d
      | some (mp, m) =>
        let some md := datas.find? (·.name == m)
          | throw (mp.errorAt s!"cap class {dd.name}: its model `{m}` is not a `data` type of this program")
        if md.capModel.isSome then
          throw (mp.errorAt s!"cap class {dd.name}: its model `{m}` is a capability; a model is plain data")
        let members := dd.capMembers.map fun f =>
          Syntax.Decl.func { f with name := dd.name ++ "$" ++ f.name }
        out := out.push (.data { dd with fields := md.fields, capMembers := [] }) ++ members.toArray
    | _ => out := out.push d
  pure { p with decls := out.toList }

/-! ## Core: substitution of the model -/

/-- The name of a record after the substitution `m` of capabilities by their models: the
capability's own name becomes its model's, and an instance of a generic record over
capabilities (`Tuple$2<Net, Net>`, SPEC-v3 §4.4 `split`) is renamed argument by argument
(`Tuple$2<NetAt, NetAt>`). -/
def instName (m : List (String × String)) (n : String) : String :=
  if !n.contains '<' then (m.lookup n).getD n else Id.run do
    -- a global name of a package's or module's capability (`pkg::/net::C`) is one word
    let isId (c : Char) := c.isAlphanum || c == '_' || c == '$' || c == ':' || c == '/'
    let flush (out w : String) : String := out ++ ((m.lookup w).getD w)
    let mut out := ""
    let mut w := ""
    for c in n.toList do
      if isId c then w := w.push c
      else
        out := flush out w |>.push c
        w := ""
    flush out w

/-- The datas after the substitution: capabilities removed, field types and instance names
substituted, an instance that now coincides with another kept once. -/
def substDatas (m : List (String × String)) (ty : Ty → Ty) (ds : List DataDef) : List DataDef :=
  let ds := (ds.filter fun d => (m.lookup d.name).isNone).map fun d =>
    let sf (fd : FieldDef) : FieldDef := { fd with ty := ty fd.ty }
    { d with name := instName m d.name, fields := d.fields.map sf
             instOf := d.instOf.map fun (g, ts) => (g, ts.map ty)
             variants := d.variants.map fun v => { v with fields := v.fields.map sf } }
  ds.foldl (fun acc d => if acc.any (·.name == d.name) then acc else acc ++ [d]) []

section Subst
variable (ty : Ty → Ty) (callee : String → String) (rec : String → String)
  (args : List CallArg → List CallArg := id)

partial def substTy : Ty → Ty
  | .array e n => .array (substTy e) n
  | .slice e => .slice (substTy e)
  | .buf e => .buf (substTy e)
  | .tuple ts => .tuple (ts.map substTy)
  | .adt n ts => .adt n (ts.map substTy)
  | t => ty t

mutual
partial def substE : Expr → Expr
  | .lit t v => .lit (substTy ty t) v
  | .boolLit t v => .boolLit (substTy ty t) v
  | .unit t => .unit (substTy ty t)
  | .var t n m => .var (substTy ty t) n m
  | .const t n => .const (substTy ty t) n
  | .unary t op a => .unary (substTy ty t) op (substE a)
  | .binary t p op l r => .binary (substTy ty t) p op (substE l) (substE r)
  | .cast t k a => .cast (substTy ty t) k (substE a)
  | .intrinsic t op as => .intrinsic (substTy ty t) op (as.map substE)
  | .call t p c as => .call (substTy ty t) p (callee c) ((args as).map substA)
  | .field t r rn n i => .field (substTy ty t) (substE r) (rec rn) n i
  | .index t p a i c => .index (substTy ty t) p (substE a) (substE i) c
  | .record t n fs => .record (substTy ty t) (rec n) (fs.map substE)
  | .arrayLit t es => .arrayLit (substTy ty t) (es.map substE)
  | .arrayRepeat t e n => .arrayRepeat (substTy ty t) (substE e) n
  | .ite t c a b => .ite (substTy ty t) (substE c) (substE a) (substE b)
  | .block t ss r => .block (substTy ty t) (ss.map substS) (substE r)
  | .unreachable t => .unreachable (substTy ty t)
  | .prim t p as => .prim (substTy ty t) p (as.map substE)
  | .tuple t es => .tuple (substTy ty t) (es.map substE)
  | .ofPlace t p => .ofPlace (substTy ty t) (substP p)
  | .sliceOp t p op ps as c => .sliceOp (substTy ty t) p op (ps.map substP) (as.map substE) c
  | .construct t v as => .construct (substTy ty t) v (as.map substE)
  | .cases t sc arms d =>
    .cases (substTy ty t) (substE sc) (arms.map fun a => match a with | .mk vs b => .mk vs (substE b))
      (d.map substE)
  | .variantField t e v f => .variantField (substTy ty t) (substE e) v f
  | .unwrapFail t p => .unwrapFail (substTy ty t) p

partial def substA : CallArg → CallArg
  | .val e => .val (substE e)
  | .ref p => .ref (substP p)
  | .refMut p => .refMut (substP p)
  | .refTemp e => .refTemp (substE e)

partial def substP : Place → Place
  | .var t n m => .var (substTy ty t) n m
  | .const t n => .const (substTy ty t) n
  | .index t p b i c => .index (substTy ty t) p (substP b) (substE i) c
  | .field t b rn n i => .field (substTy ty t) (substP b) (rec rn) n i
  | .sub t p b o n c => .sub (substTy ty t) p (substP b) (substE o) (substE n) c
  | .records t p b o n c => .records (substTy ty t) p (substP b) (substE o) (substE n) c
  | .variantField t b v k => .variantField (substTy ty t) (substP b) v k

partial def substS : Stmt → Stmt
  | .let p n t m e => .let p n (substTy ty t) m (substE e)
  | .assign p pl v => .assign p (substP pl) (substE v)
  | .forRange p v w lo hi b => .forRange p v w (substE lo) (substE hi) (b.map substS)
  | .ret p e => .ret p (substE e)
  | .expr p e => .expr p (substE e)
  | .letTuple p ns e => .letTuple p (ns.map fun (n, t) => (n, substTy ty t)) (substE e)
  | .forChunks p par idx srcs b =>
    .forChunks p par idx (srcs.map fun c => ChunkBind.mk c.name (substP c.src) (substTy ty c.elem) c.n c.mode)
      (b.map substS)
  | .while p c m b => .while p (substE c) (m.map substE) (b.map substS)
  | .brk p => .brk p
end

def substFunc (f : Func) : Func :=
  { f with
    params := f.params.map fun q => { q with ty := substTy ty q.ty }
    ret := substTy ty f.ret
    body := f.body.map (substE ty callee rec args)
    requires := f.requires.map fun r => { r with clause := substE ty callee rec args r.clause }
    ensures := f.ensures.map fun e => { e with claim := substE ty callee rec args e.claim }
    loopInvs := f.loopInvs.map fun e => { e with claim := substE ty callee rec args e.claim } }

end Subst

/-! ## Core: checks -/

/-- The capability a type is (or contains), if any. -/
partial def capIn (caps : List (String × String)) : Ty → Option String
  | .record n => if (caps.lookup n).isSome then some n else none
  | .array e _ | .slice e | .buf e => capIn caps e
  | .tuple ts => ts.findSome? (capIn caps)
  | .adt n ts => (if (caps.lookup n).isSome then some n else none) <|> ts.findSome? (capIn caps)
  | _ => none

/-- All records and enums that transitively hold any capability in `caps` (through record
fields or enum variant fields). -/
def capHolders (datas : List DataDef) (caps : List (String × String)) : List String := Id.run do
  let mut holders : List String := []
  let mut changed := true
  while changed do
    changed := false
    let known := caps ++ holders.map (·, "")
    for d in datas do
      if !holders.contains d.name && (caps.lookup d.name).isNone then
        let hasCap := d.fields.any (fun fd => (capIn known fd.ty).isSome) ||
          d.variants.any (fun v => v.fields.any fun fd => (capIn known fd.ty).isSome)
        if hasCap then
          holders := holders ++ [d.name]
          changed := true
  holders

/-- What every function uses of the custom capabilities `caps` (`CapUse`), for the functions
that use any, in program order. Asked before the models take the capabilities' place. -/
def uses (p : Program) (caps : List (String × String)) : List CapUse := Id.run do
  if caps.isEmpty then return []
  -- each capability with the types that are or hold it
  let held := caps.map fun c => (c.1, c :: (capHolders p.datas [c]).map (·, ""))
  let externs : Std.HashSet String := p.funcs.foldl (fun s f => if f.isExtern then s.insert f.name else s) {}
  -- a `spawn` calls the extern that stands for starting the task's body
  let target (n : String) : String :=
    if externs.contains n && n.endsWith "$spawn" then (n.dropEnd "$spawn".length).toString else n
  let calls (f : Func) : List String :=
    (f.codeExprs.flatMap Expr.callees).map target ++ f.native.toList
  let mut callers : Std.HashMap String (List String) := {}
  let mut direct : Std.HashMap String (List String) := {}
  for f in p.funcs do
    let cs := calls f
    for g in cs do callers := callers.alter g fun o => some (f.name :: o.getD [])
    let tys := f.ret :: f.params.map (·.ty)
    let ds := held.filterMap fun (c, types) =>
      if tys.any (fun t => (capIn types t).isSome) || (f.name :: cs).any (·.startsWith (c ++ "$"))
      then some c else none
    unless ds.isEmpty do direct := direct.insert f.name ds
  -- from the functions that use `c` directly to their callers, each visited once
  let mut all : Std.HashMap String (List String) := {}
  for (c, _) in caps do
    let mut todo := (p.funcs.map (·.name)).filter fun n => (direct.getD n []).contains c
    let mut seen : Std.HashSet String := {}
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail
      if seen.contains n then continue
      seen := seen.insert n
      all := all.alter n fun o => some (c :: o.getD [])
      todo := callers.getD n [] ++ todo
  let sorted (xs : List String) : List String := xs.eraseDups.mergeSort (· ≤ ·)
  return (p.funcs.filter fun f => target f.name == f.name).filterMap fun f => (all.get? f.name).map fun cs =>
    { func := f.name, pos := f.pos, direct := sorted (direct.getD f.name []), all := sorted cs }

-- `f` calls a member of `C`, `g` and `h` call each other and `g` calls `f`, `k` holds a `D` in
-- a record and calls `h`, `z` calls nothing: `C` reaches all but `z`, the cycle ends, and the
-- extern member is a user too (model mode drops it)
#guard
  let fn (name : String) (params : List Ty) (calls : List String) : Func :=
    { name, params := params.map fun ty => { name := "x", ty }, ret := .unit
      body := some (.block .unit (calls.map fun c => .expr {} (.call .unit {} c [])) (.unit .unit)) }
  let p : Program :=
    { datas := [{ name := "R", fields := [{ name := "d", ty := .record "D" }] }]
      funcs := [{ fn "C$m" [.record "C"] [] with body := none, isExtern := true },
        fn "f" [] ["C$m"], fn "g" [] ["h", "f"], fn "h" [] ["g"], fn "k" [.record "R"] ["h"], fn "z" [] []] }
  (uses p [("D", "N"), ("C", "M")]).map (fun u => (u.func, u.direct, u.all)) ==
    [("C$m", ["C"], ["C"]), ("f", ["C"], ["C"]), ("g", [], ["C"]), ("h", [], ["C"]), ("k", ["D"], ["C", "D"])]

/-- Check the original authority of a lowered entry, including parameters
which are unused or hold the authority inside a record. World substitution
preserves the capability/model association in `Program.caps`. -/
def receivesWorld (p : Program) (entry : Func) (name : String) : Bool := Id.run do
  if !p.worldCaps.contains name then return false
  let some model := p.caps.lookup name | return false
  let caps := [(model, name)]
  if entry.params.any (fun q => (capIn caps q.ty).isSome) then return true
  let holders := (capHolders p.datas caps).map (·, name)
  return entry.params.any fun q => (capIn holders q.ty).isSome

/-- The root variable of a place. -/
def placeRoot : Place → String
  | .var _ n _ | .const _ n => n
  | .index _ _ b _ _ | .field _ b _ _ _ | .sub _ _ b _ _ _ | .records _ _ b _ _ _
  | .variantField _ b _ _ => placeRoot b

/-- Affinity (§4.4): a capability moves. Reading one by value (passing it by value,
returning it, binding it, destructuring the record that holds it) moves it, and a moved
capability cannot be used again (`Moves`, in its capability mode). A capability is never
moved out of a borrow (`&`/`&mut` parameter) or out of a field or an element: that would
leave two model values of one host resource. `aff` says which types are affine (a
capability, a record holding capabilities such as `Io`, a tuple of them). -/
def affine (aff : Ty → Bool) (f : Func) : Except String Unit := do
  let some b := f.body | return
  -- a borrowed capability read by value, except as the receiver of a field read (inside its
  -- cap class, an attenuation reads the model's fields in place)
  let borrowedReads := foldExpr (fun acc e => match e with
    | .var t n m => if aff t && m != .own then acc ++ [n] else acc
    | _ => acc) [] b
  let fieldReads := foldExpr (fun acc e => match e with
    | .field _ (.var t n m) .. => if aff t && m != .own then acc ++ [n] else acc
    | _ => acc) [] b
  let moved := borrowedReads.find? fun n => borrowedReads.count n > fieldReads.count n
  let bad := (moved.map fun n => s!"function `{f.name}`: capability `{n}` is borrowed: a capability cannot be moved out of a borrow; pass it on as `&` or `&mut` (SPEC-v3 §4.4)").orElse fun _ =>
    foldExpr (fun acc e => acc <|> match e with
    | .ofPlace t pl => if aff t then some s!"function `{f.name}`: a capability cannot be moved out of `{placeRoot pl}` (a field or an element); borrow it (`&mut`) or destructure the record that holds it (SPEC-v3 §4.4)" else none
    | _ => none) none b
  if let some m := bad then throw (f.pos.errorAt m)
  ((Moves.expr f.pos b).run { where_ := s!"function `{f.name}`", env := aff, caps := true }).run' {}

/-- The member function of model `m` that gives member `C$x` its meaning: `m$x`. -/
def modelFn (c m member : String) : String := m ++ "$" ++ (member.drop (c.length + 1)).toString

/-- `pure extern fun f(..) models g` (SPEC-v3 §4.7): `g` is a logic function with `f`'s
signature. In model mode (the default for every target) every call of `f` is a call of `g`,
so `f = g` holds by construction there and is assumed of the foreign symbol. In `--caps=host`
mode (`host = true`), calls keep the foreign symbol `f` so native C builds link against it. -/
def externModels (p : Program) (host : Bool := false) : Except String Program := do
  let ms := p.funcs.filterMap fun f => f.models.map (f, ·)
  if ms.isEmpty then return p
  for (f, g) in ms do
    let some gf := p.findFunc? g
      | throw (f.pos.errorAt s!"pure extern fun {f.name}: its model `{g}` is not a function of this program")
    if gf.isExtern then
      throw (f.pos.errorAt s!"pure extern fun {f.name}: its model `{g}` is an extern; a model is a Clever function")
    if gf.isPartial || gf.isSuspend then
      throw (f.pos.errorAt s!"pure extern fun {f.name}: its model `{g}` must be logic (not `partial` or `suspend`)")
    let want := f.params.map fun q => (q.mode, q.ty)
    let got := gf.params.map fun q => (q.mode, q.ty)
    if want != got || f.ret != gf.ret then
      throw (f.pos.errorAt s!"pure extern fun {f.name}: model signature mismatch: `{g}` must take {", ".intercalate (want.map fun (md, t) => md.toString ++ toString t)} and return {f.ret}")
  if host then
    return { p with laws := [] }
  let callee : String → String := fun n => ((ms.find? (·.1.name == n)).map (·.2)).getD n
  pure { p with
    funcs := p.funcs.map (substFunc id callee id id)
    laws := p.laws.map fun l => { l with claim := substE id callee id id l.claim } }

/-! ## Host mode (`--caps=host`, SPEC-v3 §4.6, §4.9)

A capability is the host's: it has no value in the program. Every parameter of a capability
type disappears (an export's capability parameters take no argument on the ABI: the host is
the authority for the module it loads), so does every argument of one, and a member call is
a call of the member's host symbol (`@symbol("sym")`, default `C_m`) without the receiver.
Affinity guarantees that capabilities occur nowhere else. Contracts are about the model: an
`ensures` that mentions a capability is dropped (it was proven of the model, §4.7), a
`requires` that reads one cannot be checked against the host and is an error, and laws are
left out (a host build is code only; they are proven in model mode). -/

/-- The host symbol of member `C$m`. -/
def hostSymbol (c : String) (f : Func) : String :=
  -- a capability of a package (`pkg::/net::C`): a C identifier (`pkg___net__C_m`)
  let cId := String.ofList (c.toList.map fun ch => if ch.isAlphanum || ch == '_' then ch else '_')
  f.hostSymbol.getD (cId ++ "_" ++ (f.name.drop (c.length + 1)).toString)

/-- Does contract clause `e` of `f` read a capability? Contracts see a capability
parameter as its model (§4.6), so this asks whether `e` names such a parameter. -/
def mentionsCap (caps : List (String × String)) (f : Func) (e : Expr) : Bool :=
  let names := (f.params.filter fun q => (capIn caps q.ty).isSome).map (·.name)
  let named : Place → Bool := fun p => names.contains (placeRoot p)
  !names.isEmpty && foldExpr (fun acc x => acc || match x with
    | .var _ n _ => names.contains n
    | .ofPlace _ p => named p
    | .call _ _ _ as => as.any fun
      | .ref p | .refMut p => named p
      | _ => false
    | _ => false) false e

/-- Check the members, then erase the capabilities (see above). -/
def runHost (p : Program) (caps : List (String × String)) : Except String Program := do
  let isMember (f : Func) : Option (String × String) :=
    caps.find? fun (c, _) => f.isExtern && f.name.startsWith (c ++ "$")
  let syms := p.funcs.filterMap fun f => (isMember f).map fun (c, _) => (f.name, hostSymbol c f)
  for (n, sym) in syms do
    if p.funcs.any (·.name == sym) || (syms.filter (·.2 == sym)).length > 1 then
      let some f := p.findFunc? n | continue
      throw (f.pos.errorAt s!"host symbol `{sym}` of `{n}` is also the name of another function or member")
  let affCaps := caps ++ (capHolders p.datas caps).map (·, "")
  let callee : String → String := fun n => (syms.lookup n).getD n
  let keep : CallArg → Bool := fun
    | .ref q | .refMut q => (capIn affCaps q.ty).isNone
    | .val e | .refTemp e => (capIn affCaps e.ty).isNone
  let args : List CallArg → List CallArg := (·.filter keep)
  let mut funcs : Array Func := #[]
  for f in p.funcs do
    -- an erased capability has no value to move: by-value capabilities (attenuations) are
    -- model-mode only for now (SPEC-v3 §4.13)
    let owned := f.params.any (fun q => q.mode == .own && (capIn affCaps q.ty).isSome) ||
      (capIn affCaps f.ret).isSome ||
      f.body.any (foldExpr (fun acc e => acc || match e with
        | .block _ ss _ => ss.any fun | .let _ _ t _ _ => (capIn affCaps t).isSome | _ => false
        | _ => false) false)
    if owned && (isMember f).isNone then
      throw (f.pos.errorAt s!"function `{f.name}`: a capability passed, bound or returned by value is not supported in a `--caps=host` build yet (SPEC-v3 §4.13); borrow it")
    for r in f.requires do
      if mentionsCap affCaps f r.clause then
        throw (r.pos.errorAt s!"function `{f.name}`: a `requires` that reads a capability cannot be checked in a `--caps=host` build (the capability is the host's)")
    let f' := substFunc id callee id args { f with ensures := f.ensures.filter (!mentionsCap affCaps f ·.claim) }
    let ensures := f'.ensures
    let params := f'.params.filter fun q => (capIn affCaps q.ty).isNone
    -- `@variadic(N)`: the variadic parameters are counted from the end, so only an erased
    -- capability among them changes the count
    let varArgs := f'.varArgs.map fun k =>
      k - ((f'.params.drop (f'.params.length - k)).filter fun q => (capIn affCaps q.ty).isSome).length
    match isMember f with
    | some _ => funcs := funcs.push { f' with name := callee f.name, params, ensures, isPure := false, varArgs }
    | none => funcs := funcs.push { f' with params, ensures, varArgs }
  pure { p with
    datas := p.datas.filter fun d => (affCaps.lookup d.name).isNone
    funcs := funcs.toList, laws := []
    capUses := p.capUses.map fun u => { u with func := callee u.func } }

/-! ## World capabilities (SPEC-v3 §4.4: `Io` and its fields)

On every target, model mode included, a member of a world capability runs the host: the
member is the extern named by its host symbol, with its receiver (the model value, which
the host keeps up to date) and the model type for the capability. `worldModels` records
each symbol's model function, which the Lean model calls instead (state passing). `main`
with an `Io` parameter is the program's entry, the export `clever_main`. -/

/-- What `worldSubst` of `p` makes of a function, and of a claim: a function of the signatures
and attributes of `p`'s functions, its types, and whether `main` calls `Threads$run`. -/
structure WorldStep where
  func : Func → Func
  /-- The new name of a callee. -/
  callee : String → String
  toModel : Ty → Ty
  /-- Each member with its host symbol and its model function. -/
  syms : List (String × String × String)

def worldStep (p : Program) (wc : List (String × String)) : WorldStep :=
  let toModel : Ty → Ty := fun t => match t with
    | .record n => .record (instName wc n)
    | t => t
  let isMember (f : Func) : Option (String × String) :=
    if f.isExtern then wc.find? fun (c, _) => f.name.startsWith (c ++ "$") else none
  let syms := p.funcs.filterMap fun f => (isMember f).map fun (c, m) =>
    (f.name, hostSymbol c f, modelFn c m f.name)
  let entry := p.funcs.find? fun f => f.name == "main" && f.params.any (·.ty == .record "Io")
  -- A callback borrowing a NativeAddon environment is an entry point only
  -- for a library or an executable granted NativeAddon. Otherwise normal
  -- reachability removes it (including from sandboxed/Wasm-only hosts).
  let native (t : Ty) := t == .record "NativeAddon" || t == .record "NativeModule" || match t with
    | .record n => (p.recordEnv.find? n).any (·.fields.head?.any (·.ty == .record "NativeAddon"))
    | _ => false
  let noAddon := entry.any fun f => !f.params.any (native ·.ty)
  let domains := entry.any fun f => f.params.any (·.ty == .record "Threads") &&
    f.codeExprs.any (·.callees.contains "Threads$run")
  -- (the first of a name, as `find?`)
  let symIx : Std.HashMap String String :=
    syms.foldl (fun h (n, sym, _) => if h.contains n then h else h.insert n sym) {}
  let callee : String → String := fun n =>
    if n == "main" && entry.isSome then "clever_main" else symIx.getD n n
  let rec_ : String → String := fun n => instName wc n
  let func (f : Func) : Func :=
    let f' := substFunc toModel callee rec_ id f
    let f' := if noAddon && f.isExport && f.params.any (native ·.ty) then { f' with isExport := false } else f'
    match isMember f with
    | some _ => { f' with name := callee f.name, isPure := false }
    | none =>
      if f.name == "main" && entry.isSome then { f' with name := "clever_main", isExport := true }
      else if domains && ["domainWorker", "domainIngress"].contains f.name then { f' with isExport := true }
      else f'
  { func, callee, toModel, syms }

def worldSubst (p : Program) (wc : List (String × String)) : Except String Program := do
  let w := worldStep p wc
  pure { p with
    datas := substDatas wc (substTy w.toModel) p.datas
    funcs := p.funcs.map w.func
    laws := p.laws.map fun l => { l with
      params := l.params.map fun q => { q with ty := substTy w.toModel q.ty }
      claim := substE w.toModel w.callee (instName wc) id l.claim }
    worldModels := w.syms.map fun (_, sym, g) => (sym, g)
    capUses := p.capUses.map fun u => { u with func := w.callee u.func } }

/-- Reserve both the private ABI and the host symbols that consume world capabilities.
Test the effective C name too, including default and explicit member symbols. -/
def checkPlatformNames (p : Program) : Except String Unit := do
  for f in p.funcs do
    -- the entry `worldSubst` makes of `main(io: Io)`
    if f.origin == .user && f.name == "clever_main" then
      throw (f.pos.errorAt "`clever_main` is reserved: it is the compiler's name for the entry it makes of `main(io: Io)`; rename the function")
    if f.origin.isSystem then
      if f.isExport then throw (f.pos.errorAt "a system module cannot export platform handles or scratch storage")
      if f.isExtern && !(f.name.startsWith "sysabi_") then
        throw (f.pos.errorAt "expected a private platform extern")
    else if f.origin == .user && (f.isExtern || f.isExport) then
      let sym := match p.caps.find? (fun (c, _) => f.name.startsWith (c ++ "$")) with
        | some (c, _) => hostSymbol c f
        | none => f.name
      if sym == "clever_main" then
        throw (f.pos.errorAt "host symbol `clever_main` is reserved for the program's entry (`main(io: Io)`)")
      if ["sysabi_", "sysio_", "clever_io_", "clever_fs_", "clever_net_", "clever_jit_", "clever_addon_", "clever_domain_"].any (sym.startsWith ·) ||

          ["ioArgCount", "ioArgLen", "ioArgByte", "ioEnvLen", "ioEnvByte"].contains sym then
        throw (f.pos.errorAt s!"private platform symbol `{sym}` is reserved for compiler-embedded I/O")

/-- The group is a lexical authority boundary. Check before world substitution:
the model types themselves are ordinary user-constructible records. -/
private def checkDomains (p : Program) : Except String Unit := do
  if !p.worldCaps.contains "Threads" then return
  let grants := [("Threads", ""), ("Domain", ""), ("Ports", "")]
  if let n :: _ := capHolders p.datas grants then
    throw s!"`{n}`: domain capabilities cannot be stored in records or enums"
  let enabled := (p.findFunc? "main").any (·.params.any (·.ty == .record "Threads"))
  let mut runs := false
  for f in p.funcs do
    if f.origin == .ioPrelude then continue
    if f.name == "domainIngress" && !enabled && f.params.any (·.ty == .record "Io") then
      throw (f.pos.errorAt "domainIngress requires an explicit Threads grant")
    if (capIn grants f.ret).isSome then
      throw (f.pos.errorAt "domain capabilities may not escape their group")
    for q in f.params do
      let some c := capIn grants q.ty | continue
      let root := match c with
        | "Domain" => "domainWorker"
        | "Ports" => "domainIngress"
        | _ => "main"
      unless enabled && q.ty == .record c && !f.isExtern && !f.isExport &&
          (f.name == root || (c != "Threads" && q.mode != .own && !f.isSuspend)) do
        throw (q.pos.errorAt s!"`{c}` is minted only for `{root}` by a main with Threads; only synchronous reborrows are allowed")
    for c in f.codeExprs.flatMap Expr.callees do
      if c == "Threads$run" then
        if f.name != "main" || f.isSuspend then throw (f.pos.errorAt "only synchronous main may call threads.run")
        runs := true
      if enabled && ["main", "domainWorker", "domainIngress"].contains c then
        throw (f.pos.errorAt s!"`{c}` is a runtime entry, not a callable function")
  if !enabled then return
  let some main := p.findFunc? "main" | throw "Threads requires main"
  let allowedMain := [.record "Io", .record "Threads", .record "Jit", .record "NativeAddon"]
  unless main.params.any (·.ty == .record "Io") && main.params.any (·.ty == .record "Threads") &&
      main.params.all (fun q => q.mode == .own && allowedMain.contains q.ty) &&
      (main.params.map (·.ty)).eraseDups.length == main.params.length do
    throw (main.pos.errorAt "expected main(io: Io, ..., threads: Threads) with owned unique world capabilities")
  for (name, params, ret) in [("domainWorker", [Ty.record "Domain", .uint .w32], Ty.uint .w64),
                               ("domainIngress", [.record "Io", .record "Ports"], .uint .w8)] do
    let some f := p.findFunc? name | if runs then throw s!"threads.run requires `{name}`" else continue
    unless f.params.map (·.ty) == params && f.params.all (·.mode == .own) &&
        f.ret == ret && !f.isExtern && !f.isSuspend && !f.usesUnsafe do
      throw (f.pos.errorAt s!"expected synchronous `{name}` with parameters {params} and result {ret}")

/-- The affine types of `p` (`affine`, by `capIn`): the capabilities and what holds them. -/
def affineCaps (p : Program) : List (String × String) :=
  p.caps ++ (capHolders p.datas p.caps).map (·, "")

/-- Check the members' model functions and affinity, then substitute the models
(model mode). `p.caps` lists `(capability, model)`. -/
def run (p : Program) (host : Bool := false) : Except String Program := do
  checkPlatformNames p
  checkDomains p
  for f in p.funcs do
    if f.existsProof.isSome && !f.isPure then
      throw (f.pos.errorAt s!"extern fun {f.name}: `exists by` is only allowed on a `pure extern fun` (SPEC-v3 §4.7)")
  let p ← externModels p host
  if p.caps.isEmpty then return p
  let caps := p.caps
  let toModel : Ty → Ty := fun t => match t with
    | .record n => .record ((caps.lookup n).getD n)
    | t => t
  let isMember (f : Func) : Option (String × String) :=
    caps.find? fun (c, _) => f.isExtern && f.name.startsWith (c ++ "$")
  -- every member has its meaning: `M$m` with the member's signature, `M` for `C`
  for f in p.funcs do
    if let some (c, m) := isMember f then
      let g := modelFn c m f.name
      let member := (f.name.drop (c.length + 1)).toString
      let some gf := p.findFunc? g
        | throw (f.pos.errorAt s!"cap class {c}: member `{member}` has no model function: declare `fun {m}.{member}(..)` with the member's signature (`{m}` for `{c}`)")
      let want := f.params.map fun q => (q.mode, substTy toModel q.ty)
      let got := gf.params.map fun q => (q.mode, q.ty)
      if want != got || substTy toModel f.ret != gf.ret then
        throw (gf.pos.errorAt s!"cap class {c}: model signature mismatch: `{m}.{member}` must take {", ".intercalate (want.map fun (md, t) => md.toString ++ toString t)} and return {substTy toModel f.ret}, as member `{member}` does (with `{m}` for `{c}`)")
      if gf.isPartial || gf.isSuspend then
        throw (gf.pos.errorAt s!"cap class {c}: the model function `{m}.{member}` must be logic (not `partial` or `suspend`)")
  -- affinity, in every body (contracts are specifications and see the model, §4.6)
  let holders := affineCaps p
  let aff : Ty → Bool := fun t => (capIn holders t).isSome
  for f in p.funcs do affine aff f
  -- SPEC-v3 §4.5 rule 1: only `main` receives `Io`
  if !p.worldCaps.isEmpty then
    for f in p.funcs do
      if f.name != "main" && f.name != "domainIngress" && f.origin != .ioPrelude && f.params.any (·.ty == .record "Io") then
        throw (f.pos.errorAt s!"`{f.name}` takes an `Io`: only `main(io: Io)` receives it (SPEC-v3 §4.5); pass the capability it needs, such as `io.out` as `&mut Out`")
  let world := caps.filter fun (c, _) => p.worldCaps.contains c
  let caps := caps.filter fun (c, _) => !p.worldCaps.contains c
  let p := { p with capUses := uses p caps }
  if host then return ← worldSubst (← runHost p caps) world
  -- (every capability is the world's: no model takes the place of one here)
  if caps.isEmpty then return ← worldSubst { p with datas := substDatas [] id p.datas } world
  -- model mode: `C` is `M`, members are their model functions
  let toModel : Ty → Ty := fun t => match t with
    | .record n => .record (instName caps n)
    | t => t
  let isMember (f : Func) : Option (String × String) :=
    caps.find? fun (c, _) => f.isExtern && f.name.startsWith (c ++ "$")
  let callee : String → String := fun n =>
    match caps.find? fun (c, _) => n.startsWith (c ++ "$") && (p.findFunc? n).any (·.isExtern) with
    | some (c, m) => modelFn c m n
    | none => n
  let rec_ : String → String := fun n => instName caps n
  let funcs := p.funcs.filter (isMember · |>.isNone)
  worldSubst { p with
    datas := substDatas caps (substTy toModel) p.datas
    funcs := funcs.map (substFunc toModel callee rec_ id)
    -- the members are gone; an attenuation is a function like any other
    capUses := p.capUses.filter fun u => funcs.any (·.name == u.func)
    laws := p.laws.map fun l => { l with
      params := l.params.map fun q => { q with ty := substTy toModel q.ty }
      claim := substE toModel callee rec_ id l.claim } } world

/-- Do the capabilities of `p` leave its calls as they are, apart from the names of the world's
members? (`again` is for these programs.) -/
def onlyWorld (p : Program) : Bool :=
  p.caps.all (p.worldCaps.contains ·.1) && p.funcs.all (·.models.isNone)

/-- `run`, in model mode, of the functions `fs` of `p`: what it makes of each, where it makes of
every other function of `p` what it made of it when `fs` had other bodies. `p` is `onlyWorld`,
and none of `fs` is a runtime entry or calls one. -/
def again (p : Program) (fs : List Func) : Except String (List Func × (String → String)) := do
  if p.caps.isEmpty then return (fs, id)
  let holders := affineCaps p
  let aff : Ty → Bool := fun t => (capIn holders t).isSome
  for f in fs do affine aff f
  let w := worldStep p p.caps
  return (fs.map w.func, w.callee)

end Clever.Core.Caps
