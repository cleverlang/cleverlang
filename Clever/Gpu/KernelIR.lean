import Std

/-! Portable one-dimensional compute SSA. Instruction numbers are register IDs;
side effects do not define a register. Buffer offsets and strides are bytes, never
native shader struct sizes. Dispatch exactly `groups` full workgroups. -/
namespace Clever.Gpu.Compute

inductive Ty where
  | u32 | f32 | u32x4 | f32x4
  deriving Repr, BEq, Inhabited

def Ty.scalar : Ty → Ty
  | .f32 | .f32x4 => .f32
  | _ => .u32

def Ty.lanes (t : Ty) : Nat := if t == t.scalar then 1 else 4
def Ty.bytes (t : Ty) := 4 * t.lanes

structure Field where
  name : String
  ty : Ty
  offset : Nat
  /-- Arrays of scalars retain scalar alignment, including three-element arrays. -/
  count : Nat := 1
  deriving Repr, Inhabited

def Field.align (f : Field) := f.ty.bytes
def Field.stop (f : Field) := f.offset + f.ty.bytes * f.count

structure Layout where
  fields : Array Field
  stride : Nat
  align : Nat
  deriving Repr, Inhabited

private def alignUp (n a : Nat) := (n + a - 1) / a * a

def layout (members : List (String × Ty × Nat)) : Layout := Id.run do
  let mut fields := #[]
  let mut off := 0
  let mut a := 1
  for (name, ty, count) in members do
    let f : Field := {name, ty, count, offset := alignUp off ty.bytes}
    fields := fields.push f
    off := f.stop
    a := max a f.align
  return ⟨fields, alignUp off a, a⟩

inductive Space where
  | device | constant | workgroup
  deriving Repr, BEq, Inhabited

inductive Access where
  | read | write | readWrite | atomic
  deriving Repr, BEq, Inhabited

structure Binding where
  addrSpace : Space := .device
  access : Access
  elemTy : Ty
  stride : Nat
  aliasSet : Nat
  byteSize : Nat
  /-- Offset of this view in the leased allocation. The bound pointer is the view base. -/
  byteOffset : Nat := 0
  fields : Array Field := #[]
  deriving Repr, Inhabited

structure Tile where
  elemTy : Ty
  count : Nat
  deriving Repr, Inhabited

structure Lease where
  aliasSet : Nat
  start : Nat
  bytes : Nat
  access : Access
  deriving Repr, Inhabited

def Binding.lease (b : Binding) : Lease := ⟨b.aliasSet, b.byteOffset, b.byteSize, b.access⟩

def Lease.conflicts (a b : Lease) : Bool :=
  a.aliasSet == b.aliasSet && (a.access != .read || b.access != .read) &&
  a.start < b.start + b.bytes && b.start < a.start + a.bytes

structure Command where
  deps : List Nat := []
  leases : List Lease
  deriving Repr, Inhabited

/-- Commands are submitted in topological order. A dependency orders all of
its ancestors, not just the immediately preceding writer. -/
def verifyDAG (cmds : Array Command) : Except String Unit := do
  let mut ancestors : Array (Std.HashSet Nat) := #[]
  for c in cmds do
    let mut seen : Std.HashSet Nat := {}
    for d in c.deps do
      let some prev := ancestors[d]? | throw "GPU: dependency is cyclic or not yet submitted"
      seen := prev.fold (init := seen.insert d) fun acc i => acc.insert i
    let mut own : List Lease := []
    for l in c.leases do
      if l.bytes == 0 || l.start + l.bytes > 2^64 then throw "GPU: invalid lease extent"
      if own.any (l.conflicts ·) then throw "GPU: conflicting leases within command"
      for i in [:ancestors.size] do
        if !seen.contains i && cmds[i]!.leases.any (l.conflicts ·) then
          throw s!"GPU: unordered conflicting lease with command {i}"
      own := l :: own
    ancestors := ancestors.push seen

/-- Integer arithmetic wraps; floating add/sub/mul/div round independently.
Only `fma` contracts. `dp4a` is unsigned and `sdot` signed, four packed
little-endian bytes plus a wrapping word accumulator. -/
inductive Op where
  | literal | globalId | localId | groupId
  | load | store | tileLoad | tileStore | barrier | atomicAdd | atomicExchange
  | add | sub | mul | band | bor | bxor | shl | shr
  | fadd | fsub | fmul | fdiv | fma | dp4a | sdot
  | lt | select | splat | extract | pack | bitcast
  deriving Repr, BEq, Inhabited

structure Inst where
  op : Op
  ty : Ty := .u32
  args : List Nat := []
  /-- Literal bits, binding/tile number or vector component. -/
  imm : Nat := 0
  /-- Record address: field number and constant array index. -/
  field : Option (Nat × Nat) := none
  deriving Repr, Inhabited

structure GpuKernelIR where
  name : String
  groups : Nat
  groupSize : Nat
  bindings : Array Binding
  tiles : Array Tile := #[]
  code : Array Inst
  deriving Repr, Inhabited

def GpuKernelIR.command (k : GpuKernelIR) (deps : List Nat := []) : Command :=
  {deps, leases := k.bindings.toList.map Binding.lease}

def Binding.address (b : Binding) (field : Option (Nat × Nat)) : Except String (Ty × Nat) := do
  match field with
  | none =>
    unless b.fields.isEmpty do throw "GPU: missing field selection"
    return (b.elemTy, 0)
  | some (j, i) =>
    let some f := b.fields[j]? | throw "GPU: unknown field"
    unless i < f.count do throw "GPU: field array index out of bounds"
    return (f.ty, f.offset + i * f.ty.bytes)

private def checkBinding (b : Binding) : Except String Unit := do
  if b.addrSpace == .workgroup || (b.addrSpace == .constant && b.access != .read) then
    throw "GPU: illegal binding address space or access"
  let mut stop := if b.fields.isEmpty then b.elemTy.bytes else 0
  let mut alignment := if b.fields.isEmpty then b.elemTy.bytes else 1
  for f in b.fields do
    if f.count == 0 || f.offset % f.align != 0 || f.offset < stop then
      throw "GPU: overlapping, empty or misaligned field"
    stop := f.stop
    alignment := max alignment f.align
  if b.stride < stop || b.stride % alignment != 0 || b.byteOffset % alignment != 0 ||
      b.stride >= 2^32 || b.byteSize < b.stride || b.byteSize > 2^32 then throw "GPU: invalid buffer layout"

private structure Value where
  ty : Ty
  uniform : Bool
  hi : Nat := 0xffffffff
  deriving Inhabited

private def checkInst (k : GpuKernelIR) (i : Inst) (vs : List Value) : Except String (Option Value) := do
  let t := i.ty
  let types := vs.map (·.ty)
  let expect (ts : List Ty) : Except String Unit := do
    unless types == ts do throw s!"wrong operands for {repr i.op}"
  let result (hi : Nat) := some (Value.mk t (vs.all (·.uniform)) (min hi 0xffffffff))
  let require (cond : Bool) : Except String Unit := do
    unless cond do throw s!"invalid type or immediate for {repr i.op}"
  let a := vs[0]?.getD default
  let b := vs[1]?.getD default
  if i.field.isSome && ![Op.load, .store, .atomicAdd, .atomicExchange].contains i.op then
    throw "unexpected field selection"
  match i.op with
  | .literal =>
    expect []; require (t.lanes == 1 && i.imm < 2^32)
    return result i.imm
  | .globalId | .localId | .groupId =>
    expect []; require (t == .u32)
    let n := if i.op == .globalId then k.groups * k.groupSize else if i.op == .localId then k.groupSize else k.groups
    return some ⟨t, i.op == .groupId, n - 1⟩
  | .load | .store | .atomicAdd | .atomicExchange =>
    let some buf := k.bindings[i.imm]? | throw "unknown binding"
    let (ty, off) ← buf.address i.field
    require (ty == t)
    expect (if i.op == .load then [.u32] else [.u32, t])
    if a.hi * buf.stride + off + t.bytes > buf.byteSize then throw "buffer access out of bounds"
    if i.op == .load then
      unless [.read, Access.readWrite].contains buf.access do throw "binding is not readable"
      return some ⟨t, a.uniform && buf.access == .read, 0xffffffff⟩
    if i.op == .store then
      unless [.write, Access.readWrite].contains buf.access do throw "binding is not writable"
      return none
    unless buf.access == .atomic && t == .u32 do throw "expected atomic device word"
    return some ⟨t, false, 0xffffffff⟩
  | .tileLoad | .tileStore =>
    let some tile := k.tiles[i.imm]? | throw "unknown workgroup tile"
    expect (if i.op == .tileLoad then [.u32] else [.u32, t])
    require (t == tile.elemTy)
    if a.hi >= tile.count then throw "tile access out of bounds"
    if i.op == .tileStore then return none
    return some ⟨t, false, 0xffffffff⟩
  | .barrier =>
    require (t == .u32)
    if !vs.isEmpty then
      expect [.u32]
      unless a.uniform do throw "divergent workgroup barrier"
    return none
  | .add | .sub | .mul | .band | .bor | .bxor | .shl | .shr =>
    expect [t, t]; require (t.scalar == .u32)
    match i.op with
    | .add => return result (a.hi + b.hi)
    | .mul => return result (a.hi * b.hi)
    | .band => return result (min a.hi b.hi)
    | .shl | .shr => if b.hi >= 32 then throw "shift out of range"
    | _ => pure ()
  | .fadd | .fsub | .fmul | .fdiv | .fma =>
    expect (if i.op == .fma then [t,t,t] else [t,t]); require (t.scalar == .f32)
  | .dp4a | .sdot => expect [.u32,.u32,.u32]; require (t == .u32)
  | .lt => expect [.u32,.u32]; require (t == .u32); return result 1
  | .select => expect [.u32,t,t]; return result (max b.hi vs[2]!.hi)
  | .splat => expect [t.scalar]; require (t.lanes == 4); return result a.hi
  | .extract => expect [a.ty]; require (a.ty.lanes == 4 && t == a.ty.scalar && i.imm < 4); return result a.hi
  | .pack => expect (List.replicate 4 t.scalar); require (t.lanes == 4)
  | .bitcast => expect [a.ty]; require (t.lanes == a.ty.lanes); return result a.hi
  return result 0xffffffff

def verify (k : GpuKernelIR) : Except String Unit := do
  unless (k.name.toList.head?.any Char.isAlpha) && k.name.toList.all (fun c => c.isAlphanum || c == '_') do
    throw "GPU: invalid entry name"
  if k.groups == 0 || k.groupSize == 0 || k.groupSize > 1024 || k.groups * k.groupSize > 2^32 then
    throw "GPU: invalid dispatch dimensions"
  for b in k.bindings do checkBinding b
  verifyDAG #[k.command]
  if k.tiles.any (·.count == 0) || k.tiles.foldl (fun n t => n + t.elemTy.bytes * t.count) 0 > 32768 then
    throw "GPU: invalid workgroup tile allocation"
  let mut env : Array (Option Value) := #[]
  for i in k.code do
    let args ← i.args.mapM fun r => do
      let some (some v) := env[r]? | throw s!"GPU: unavailable register {r}"
      pure v
    let v ← (checkInst k i args).mapError fun e => s!"GPU instruction {env.size}: {e}"
    env := env.push v

/-- The shared lane visitor scalarizes four-wide operations without introducing
a second IR. Registers hold raw 32-bit words; memory addresses are in words.
Rearrangements are copies of the selected operand. -/
structure Lane where
  op : Op
  dst : Nat
  args : List Nat
  imm : Nat
  stride : Nat := 0
  offset : Nat := 0
  deriving Inhabited

def GpuKernelIR.forLanes {m : Type → Type} [Monad m] (k : GpuKernelIR)
    (emit : Lane → m Unit) : m Unit := do
  for i in [:k.code.size] do
    let ins := k.code[i]!
    let mut stride := 0
    let mut off := 0
    match ins.op with
    | .load | .store | .atomicAdd | .atomicExchange =>
      let b := k.bindings[ins.imm]!
      stride := b.stride / 4
      if let some (f, j) := ins.field then
        let fld := b.fields[f]!
        off := fld.offset / 4 + j * fld.ty.lanes
    | .tileLoad | .tileStore => stride := ins.ty.lanes
    | _ => pure ()
    for j in [:ins.ty.lanes] do
      let args := ins.args
      let (op, rs) := match ins.op with
        | .extract => (Op.bitcast, [4 * args[0]! + ins.imm])
        | .splat => (.bitcast, [4 * args[0]!])
        | .pack => (.bitcast, [4 * args[j]!])
        | op => (op, args.map fun a => 4 * a + if k.code[a]!.ty.lanes == 1 then 0 else j)
      emit ⟨op, 4 * i + j, rs, ins.imm, stride, off + j⟩

end Clever.Gpu.Compute
