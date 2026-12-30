import Clever.Backend.LLVM.Base
import Clever.Flow.Heap

/-! Access metadata derived from the source ABI. A scope is local to one
call. Its declaration lets LLVM clone it when it duplicates a loop body.
Only writes are exclusive: two shared views of the same bytes are legal. -/
namespace Clever.Backend.LLVM
open Flow

private def freshMD : M String := do
  let n ← getTheState (·.nextScope)
  modify fun s => { s with nextScope := n + 1 }
  return s!"!{n}"

private def mdList (items : List String) : String :=
  "!{" ++ ", ".intercalate items ++ "}"

/-- A writeonly parameter may be a direct destination. Any escape,
derived address or read inhibits the attribute. -/
private partial def otherUses (xs : List Inst) : List LocalId := xs.flatMap fun
  | .block _ b | .loop _ b => otherUses b
  | .ite c t e => reads [.ite c [] []] ++ otherUses t ++ otherUses e
  | .store _ _ v | .vstore _ _ _ v => match v with | .local d => [d] | _ => []
  | .memset .. => []
  | i => reads [i]

structure Borrows where
  params : List String
  declarations : List String
  pointers : Std.HashMap LocalId Pointer
  countLimits : List (LocalId × Nat)

/-- Functions whose return pointer is guaranteed 16-byte aligned in bare/cleverlibc mode
(every block originates from `sysio_alloc`/`sysio_resize` or the 16-aligned `clv$empty` segment). -/
private def isHeapAlignedFn (c : Context) (name : String) : Bool :=
  c.bare && (c.freshFns.contains name || name == Heap.reserveFn ||
    name == Heap.cloneFn || name == Heap.uniqueFn)

/-- Internal heap helpers whose first parameter `h` is always a 16-byte aligned heap block handle. -/
private def hasHeapHandleParam0 (c : Context) (f : Func) : Bool :=
  c.bare && (f.name == Heap.dropFn || f.name == Heap.shareFn ||
    f.name == Heap.reserveFn || f.name == Heap.cloneFn || f.name == Heap.uniqueFn)

/-- Collect all mutable `.ptr` locals whose every write in `f.body` produces a 16-byte aligned
pointer (e.g. `blk` in `Heap.allocFunc`, assigned only by `halloc`/`hrealloc`). Since mutable
slots are zero-initialized (`null`, 16-aligned), every load from such a slot is 16-aligned. -/
private partial def alignedPtrSlots (c : Context) (f : Func) (known16 : Std.HashSet LocalId) :
    Std.HashSet LocalId := Id.run do
  let mut bad0 : Std.HashSet LocalId := {}
  for p in f.params do
    unless known16.contains p do bad0 := bad0.insert p
  let rec visit (xs : List Inst) (g b : Std.HashSet LocalId) :
      Std.HashSet LocalId × Std.HashSet LocalId :=
    xs.foldl (fun (g, b) i =>
      match i with
      | .block _ body | .loop _ body => visit body g b
      | .ite _ t e =>
        let (g, b) := visit t g b
        visit e g b
      | .switch _ _ arms d =>
        let (g, b) := arms.foldl (fun (g, b) (_, body) => visit body g b) (g, b)
        visit d g b
      | .halloc d _ a =>
        if (if c.bare then max 16 a else max 1 a) >= 16 then (g.insert d, b) else (g, b.insert d)
      | .hrealloc d _ _ =>
        if c.bare then (g.insert d, b) else (g, b.insert d)
      | .dataAddr d n =>
        if c.dataAlign.getD n 1 >= 16 then (g.insert d, b) else (g, b.insert d)
      | .alloca d _ a =>
        if a >= 16 then (g.insert d, b) else (g, b.insert d)
      | .call .direct [d] name _ =>
        if isHeapAlignedFn c name then (g.insert d, b) else (g, b.insert d)
      | .mov d (.local src) =>
        if known16.contains src then (g.insert d, b) else (g, b.insert d)
      | _ =>
        let ws := writes [i]
        (g, ws.foldl (·.insert ·) b)) (g, b)
  let (good, bad) := visit f.body {} bad0
  let mut out : Std.HashSet LocalId := {}
  for l in f.locals do
    if l.mutable && l.ty == .ptr && good.contains l.id && !bad.contains l.id then
      out := out.insert l.id
  return out

def borrows (c : Context) (f : Func) : M Borrows := do
  let stable (id : LocalId) (t : VTy) := (c.locals.get? id).any fun l => !l.mutable && l.ty == t
  -- A hidden result pointer, for example, is exclusive even without a
  -- known size. Conversely `&Locked` can write despite its shared mode.
  let roots := f.params.filter fun id => stable id .ptr && !f.aliased.contains id
  let other := if roots.isEmpty then {} else Std.HashSet.ofList (otherUses f.body)
  let mut params := []
  let mut scopes := []
  let mut decls := []
  if roots.length > 1 then
    let domain ← freshMD
    declare (domain ++ " = distinct !{" ++ domain ++ "}")
    declare "declare void @llvm.experimental.noalias.scope.decl(metadata)"
    for id in roots do
      let scope ← freshMD
      declare (scope ++ " = distinct " ++ mdList [scope,domain])
      scopes := (id,scope) :: scopes
      decls := ("call void @llvm.experimental.noalias.scope.decl(metadata " ++ mdList [scope] ++ ")") :: decls
  let mut pointers := {}
  let mut countLimits := []
  let mut known16 : Std.HashSet LocalId := {}
  let heapP0 := hasHeapHandleParam0 c f
  for ((id,t), idx) in (f.params.zip f.paramTys).zipIdx do
    let mut attrs := ""
    if roots.contains id then
      let ro := f.readOnly.contains id
      -- The public ABI permits arbitrary byte alignment and null empty slices.
      attrs := " noalias align 1"
      if ro then attrs := attrs ++ " readonly"
      else if !other.contains id then attrs := attrs ++ " writeonly"
      let mut storage := false
      if let some (_,len,stride) := f.extents.find? (fun x => x.1 == id) then
        match len with
        | .imm _ n =>
          let bytes := n * stride
          if 0 < bytes && bytes < 2^63 then
            storage := true
            attrs := attrs ++ s!" nonnull dereferenceable({bytes})"
        | .local ln =>
          if stride > 0 && stable ln (.bv .w64) && f.params.contains ln then
            storage := true
            -- The ABI requires len * stride valid bytes (§3.5). Bound
            -- len by division, never by a potentially wrapping product.
            if stride > 1 then countLimits := (ln, W.w64.mask / stride) :: countLimits
      let mut md := ""
      if let some scope := scopes.lookup id then
        let disjoint := scopes.filterMap fun (j,s) =>
          if j == id || (ro && f.readOnly.contains j) then none else some s
        md := ", !alias.scope " ++ mdList [scope]
        if !disjoint.isEmpty then md := md ++ ", !noalias " ++ mdList disjoint
      pointers := Std.HashMap.insert pointers id { metadata := md, storage }
    else if idx == 0 && heapP0 && t == .ptr then
      attrs := " align 16"
      pointers := Std.HashMap.insert pointers id { alignment := 16, storage := true }
      known16 := known16.insert id
    params := s!"{ty t}{attrs} %a{id}" :: params
  for slotId in alignedPtrSlots c f known16 do
    pointers := Std.HashMap.insert pointers slotId { alignment := 16, storage := true }
  return ⟨params.reverse, decls, pointers, countLimits⟩

/-- Track pointer provenance only through SSA copies, addresses, and 16-byte aligned heap
allocations. Loading an arbitrary pointer (e.g. from a slice) starts an unknown object. -/
def withPointer (c : Context) (i : Inst) : Context := Id.run do
  let some (d, info) := (match i with
    | .alloca d size a => some (d, { alignment := max 1 a, storage := size > 0 })
    | .dataAddr d n => some (d, { alignment := c.dataAlign.getD n 1, storage := true, constant := true })
    | .halloc d _ a => some (d, { alignment := if c.bare then max 16 a else max 1 a, storage := true })
    | .hrealloc d _ _ => if c.bare then some (d, { alignment := 16, storage := true }) else none
    | .call .direct [d] name _ =>
      if isHeapAlignedFn c name then some (d, { alignment := 16, storage := true }) else none
    | .addr d a => (pointer c a).map fun p => (d, { p with storage := false })
    | .mov d (.local src) => (c.pointers.get? src).map (d, ·)
    | .select d .ptr _ (.local a) (.local b) =>
      match c.pointers.get? a, c.pointers.get? b with
      | some pa, some pb => some (d,
        { alignment := Nat.gcd pa.alignment pb.alignment, storage := pa.storage && pb.storage })
      | _, _ => none
    | _ => none : Option (LocalId × Pointer)) | return c
  if c.locals.get? d |>.any (·.mutable) then return c
  return { c with pointers := c.pointers.insert d info }

def memoryAttrs (c : Context) (a : Addr) (load := false) : String :=
  let p := (pointer c a).getD {}
  -- A shared borrow only freezes its bytes for this call. LLVM's
  -- invariant.load promises lifetime immutability, as for constant data.
  let inv := if load && p.constant then ", !invariant.load !{}" else ""
  s!", align {p.alignment}{p.metadata}{inv}"

def loadRange (c : Context) (id : LocalId) (t : VTy) : String := Id.run do
  let .bv w := t | return ""
  let some hi := c.bounds.get? id | return ""
  if hi == 0 || hi ≥ w.modulus then return ""
  return ", !range " ++ mdList [s!"{w} 0",s!"{w} {hi}"]

end Clever.Backend.LLVM
