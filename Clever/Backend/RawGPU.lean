import Clever.Core.Core
import Clever.Gpu.KernelIR

/-! The standalone compute ABI: `kernel fun f(i: U32, inputs..., out: &mut T)`.
`i` is GlobalInvocationId.x and `out` is element `i`. The caller supplies exact
byte extents in parameter order. There is no trap channel in this ABI, so only
statically safe indexing and nontrapping arithmetic are admitted. -/
namespace Clever.Backend.RawGPU
open Core

private def scalar : Ty → Except String Gpu.Compute.Ty
  | .uint .w32 | .sint .w32 => pure .u32
  | .float .w32 false => pure .f32
  | _ => throw "GPU: expected a 32-bit integer or strict F32"

/-- The Core ABI is authoritative, including explicit record alignment. -/
def recordLayout (env : RecordEnv) (name : String) : Except String Gpu.Compute.Layout := do
  let some d := env.find? name | throw s!"GPU: unknown record {name}"
  let fields ← (d.fields.zip (fieldOffsets env d)).mapM fun (f, offset) => do
    let (ty, n) := match f.ty with | .array t n => (t,n) | t => (t,1)
    pure (Gpu.Compute.Field.mk f.name (← scalar ty) offset n)
  return ⟨fields.toArray, Ty.sizeOf env (.record name), Ty.alignOf env (.record name)⟩

private structure State where
  names : Array String
  signedDots : List String
  env : List (String × Nat)
  code : Array Gpu.Compute.Inst := #[{op := .globalId}]

private abbrev M := StateT State (Except String)

private def push (i : Gpu.Compute.Inst) : M Nat := do
  let n := (← get).code.size
  if n >= 65536 then throw "GPU: kernel exceeds static instruction limit"
  modify fun s => {s with code := s.code.push i}
  return n

private def readReg (name : String) : M Nat := do
  let some r := (← get).env.lookup name | throw s!"GPU: unbound scalar {name}"
  return r

private def setReg (name : String) (r : Nat) : M Unit :=
  modify fun s => {s with env := (name,r) :: s.env.filter (·.1 != name)}

private partial def expr : Expr → M Nat
  | .var _ name .own => readReg name
  | .lit ty bits => do push {op := .literal, ty := ← scalar ty, imm := bits}
  | .ofPlace ty place => do
    let (p, field) := match place with
      | .field _ base _ _ f => (base, some (f,0))
      | .index _ _ (.field _ base _ _ f) (.lit _ j) _ => (base, some (f,j))
      | p => (p, none)
    let .index _ _ (.var _ name .ref) index _ := p | throw "GPU: expected indexed input"
    let some b := (← get).names.findIdx? (· == name) | throw s!"GPU: unbound input {name}"
    push {op := .load, ty := ← scalar ty, imm := b, args := [← expr index], field}
  | .call _ _ name [.val a, .val b, .val acc] => do
    unless (← get).signedDots.contains name do throw s!"GPU: unsupported call to {name}"
    push {op := .sdot, args := [← expr a, ← expr b, ← expr acc]}
  | .prim t (.float fp) args => do
    let op : Gpu.Compute.Op ← match fp with
      | .add .w32 => pure .fadd
      | .sub .w32 => pure .fsub
      | .mul .w32 => pure .fmul
      | .div .w32 => pure .fdiv
      | .fma .w32 => pure .fma
      | .toBits .w32 | .fromBits .w32 => pure .bitcast
      | _ => throw "GPU: unsupported float operation"
    push {op, ty := ← scalar t, args := ← args.mapM expr}
  | .binary _ _ bop a b => do
    let op : Gpu.Compute.Op ← match bop with
      | .addWrap => pure .add
      | .subWrap => pure .sub
      | .mulWrap => pure .mul
      | .band => pure .band
      | .bor => pure .bor
      | .bxor => pure .bxor
      | .shlChecked | .shlInRange => pure .shl
      | .lshrChecked | .lshrInRange => pure .shr
      | .ult => pure .lt
      | _ => throw "GPU: unsupported or trapping arithmetic"
    push {op, args := [← expr a, ← expr b]}
  | .ite t cond a b => do push {op := .select, ty := ← scalar t, args := [← expr cond, ← expr a, ← expr b]}
  | .block _ [] e => expr e
  | _ => throw "GPU: unsupported standalone kernel expression"

private partial def statements (ss : List Stmt) : M Unit := do
  for s in ss do
    match s with
    | .let _ name _ _ e | .assign _ (.var _ name .own) e => setReg name (← expr e)
    | .forRange _ name .w32 (.lit _ lo) (.lit _ hi) body =>
      if hi - lo > 4096 then throw "GPU: loop exceeds static unroll limit"
      for v in [lo:hi] do
        setReg name (← push {op := .literal, imm := v})
        statements body
    | _ => throw "GPU: expected scalar assignments or a static U32 loop"

def lower (prog : Program) (groups groupSize : Nat) (sizes : Array Nat) : Except String Gpu.Compute.GpuKernelIR := do
  let [fn] := prog.funcs.filter (·.isKernel) | throw "GPU: expected one kernel fun"
  unless fn.requires.isEmpty do throw "GPU: standalone kernels cannot enforce requires clauses"
  let i :: params := fn.params | throw "GPU: missing invocation index"
  unless i.ty == .uint .w32 && i.mode == .own do throw "GPU: expected U32 invocation index"
  let some out := params.getLast? | throw "GPU: missing output"
  unless out.mode == .refMut && params.length == sizes.size && sizes.size <= 31 do
    throw "GPU: expected up to 31 buffer extents ending in a mutable output"
  let mut bindings := #[]
  for (param, j) in params.zipIdx do
    let (t, access) ← if j + 1 == sizes.size then pure (param.ty, Gpu.Compute.Access.write) else do
      let .slice t := param.ty | throw "GPU: expected slice input"
      unless param.mode == .ref do throw "GPU: expected immutable input"
      pure (t, Gpu.Compute.Access.read)
    let (elemTy, fields) ← match t with
      | .record name => do pure (Gpu.Compute.Ty.u32, (← recordLayout prog.datas name).fields)
      | _ => do pure (← scalar t, #[])
    let b : Gpu.Compute.Binding := {access, elemTy, stride := Ty.sizeOf prog.datas t, aliasSet := j,
                                    byteSize := sizes[j]!, fields}
    bindings := bindings.push b
  let some (.block _ ss (.unit _)) := fn.body | throw "GPU: expected a unit kernel block"
  let some (.assign _ (.var ty dest .refMut) value) := ss.getLast? | throw "GPU: expected final output store"
  unless dest == out.name do throw "GPU: destination must be the last parameter"
  let action : M Unit := do
    statements ss.dropLast
    let _ ← push {op := .store, ty := ← scalar ty, imm := bindings.size - 1, args := [0, ← expr value]}
  let signedDots := prog.funcs.filterMap fun f => if f.hw == some "dp4a" then some f.name else none
  let (_, st) ← action.run {names := (params.map (·.name)).toArray, env := [(i.name,0)], signedDots}
  let k : Gpu.Compute.GpuKernelIR := {name := fn.name, groups, groupSize, bindings, code := st.code}
  Gpu.Compute.verify k
  return k

end Clever.Backend.RawGPU
