import Clever.Backend.LLVM.Base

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
  for (id,t) in f.params.zip f.paramTys do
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
    params := s!"{ty t}{attrs} %a{id}" :: params
  return ⟨params.reverse, decls, pointers, countLimits⟩

/-- Track pointer provenance only through SSA copies and addresses.
Loading another pointer (e.g. through a COW cell) starts a new object. -/
def withPointer (c : Context) (i : Inst) : Context := Id.run do
  let some (d, info) := (match i with
    | .alloca d size a => some (d, { alignment := max 1 a, storage := size > 0 })
    | .dataAddr d n => some (d, { alignment := c.dataAlign.getD n 1, storage := true, constant := true })
    | .addr d a => (pointer c a).map fun p => (d, { p with storage := false })
    | .mov d (.local src) => (c.pointers.get? src).map (d, ·)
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
