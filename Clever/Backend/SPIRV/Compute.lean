import Clever.Gpu.KernelIR

/-! SPIR-V 1.5, Logical GLSL450. Buffer views are StorageBuffer blocks of
words. The IR's explicit byte layout determines every access chain. -/
namespace Clever.Backend.SPIRV.Compute
open Gpu.Compute

private def word (buf : ByteArray) (x : Nat) : ByteArray :=
  (((buf.push x.toUInt8).push (x >>> 8).toUInt8).push (x >>> 16).toUInt8).push (x >>> 24).toUInt8

private def inst (buf : ByteArray) (op : Nat) (args : List Nat) : ByteArray :=
  args.foldl word (word buf (((args.length + 1) <<< 16) ||| op))

private def str (name : String) : List Nat :=
  let bytes := word name.toUTF8 0
  (List.range (bytes.size / 4)).map fun i =>
    (List.range 4).foldl (fun x j => x ||| (bytes[4*i+j]!.toNat <<< (8*j))) 0

-- IDs 1..18 are the module's common types, entry point and invocation builtins.
private structure Module where
  next : Nat := 19
  annotations : ByteArray := {}
  decls : ByteArray := {}
  globals : ByteArray := {}
  body : ByteArray := {}
  constants : Std.HashMap Nat Nat := {}
  regs : Std.HashMap Nat Nat := {}
  buffers : Array Nat := #[]
  tiles : Array Nat := #[]

private abbrev M := StateM Module
private def fresh : M Nat := modifyGet fun s => (s.next, {s with next := s.next + 1})
private def decorate (id kind : Nat) (args : List Nat := []) : M Unit :=
  modify fun s => {s with annotations := inst s.annotations 71 (id :: kind :: args)}
private def decl (op : Nat) (args : List Nat) : M Unit :=
  modify fun s => {s with decls := inst s.decls op args}
private def globalVar (ty id space : Nat) : M Unit :=
  modify fun s => {s with globals := inst s.globals 59 [ty,id,space]}
private def emitOp (op : Nat) (args : List Nat := []) : M Unit :=
  modify fun s => {s with body := inst s.body op args}
private def val (op ty : Nat) (args : List Nat) : M Nat := do
  let id ← fresh
  emitOp op (ty :: id :: args)
  return id
private def constId (bits : Nat) : M Nat := do
  if let some c := (← get).constants[bits]? then return c
  let id ← fresh
  decl 43 [3,id,bits]
  modify fun s => {s with constants := s.constants.insert bits id}
  return id

private def init (k : GpuKernelIR) : M Unit := do
  decl 19 [1]; decl 20 [2]; decl 21 [3,32,0]; decl 22 [4,32]
  decl 23 [5,3,3]; decl 32 [6,1,5]; decl 33 [7,1]
  decl 29 [8,3]; decl 30 [9,8]; decl 32 [10,12,9]; decl 32 [11,12,3]; decl 32 [12,4,3]
  decorate 8 6 [4] -- ArrayStride
  decorate 9 2 -- Block
  modify fun s => {s with annotations := inst s.annotations 72 [9,0,35,0]}
  for (id, builtin) in [(15,28),(16,27),(17,26)] do
    decorate id 11 [builtin]
    globalVar 6 id 1
  for i in [:k.bindings.size] do
    let id ← fresh
    decorate id 34 [0]; decorate id 33 [i]
    let access := k.bindings[i]!.access
    if access == .read then decorate id 24
    if access == .write then decorate id 25
    globalVar 10 id 12
    modify fun s => {s with buffers := s.buffers.push id}
  for t in k.tiles do
    let arr ← fresh
    let ptr ← fresh
    let id ← fresh
    decl 28 [arr,3,← constId (t.count * t.elemTy.lanes)]
    decl 32 [ptr,4,arr]
    globalVar ptr id 4
    modify fun s => {s with tiles := s.tiles.push id}
  emitOp 54 [1,14,0,7]
  emitOp 248 [18]

private def lane (v : Lane) : M Unit := do
  let s ← get
  let rs := v.args.map fun i => s.regs[i]!
  let a := rs.getD 0 0
  let b := rs.getD 1 0
  let c := rs.getD 2 0
  let bind (r : Nat) := modify (m := M) fun st => {st with regs := st.regs.insert v.dst r}
  let bin (op : Nat) : M Unit := do bind (← val op 3 [a,b])
  match v.op with
  | .literal => bind (← constId v.imm)
  | .globalId | .localId | .groupId =>
    let varId := if v.op == .globalId then 15 else if v.op == .localId then 16 else 17
    bind (← val 81 3 [← val 61 5 [varId],0])
  | .load | .store | .atomicAdd | .atomicExchange | .tileLoad | .tileStore =>
    let mut index := a
    if v.stride != 1 then index ← val 132 3 [index,← constId v.stride]
    if v.offset != 0 then index ← val 128 3 [index,← constId v.offset]
    let ptr ← if v.op == .tileLoad || v.op == .tileStore then val 65 12 [s.tiles[v.imm]!,index]
      else do val 65 11 [s.buffers[v.imm]!,← constId 0,index]
    if v.op == .store || v.op == .tileStore then emitOp 62 [ptr,b]
    else if v.op == .load || v.op == .tileLoad then bind (← val 61 3 [ptr])
    else bind (← val (if v.op == .atomicAdd then 234 else 229) 3 [ptr,← constId 1,← constId 0,b])
  | .barrier =>
    let scope ← constId 2
    let sem ← constId 0x148 -- AcquireRelease | WorkgroupMemory | UniformMemory
    if rs.isEmpty then emitOp 224 [scope,scope,sem]
    else
      let cond ← val 171 2 [a,← constId 0]
      let yes ← fresh
      let done ← fresh
      emitOp 247 [done,0]; emitOp 250 [cond,yes,done]; emitOp 248 [yes]
      emitOp 224 [scope,scope,sem]; emitOp 249 [done]; emitOp 248 [done]
  | .add => bin 128
  | .sub => bin 130
  | .mul => bin 132
  | .shr => bin 194
  | .shl => bin 196
  | .bor => bin 197
  | .bxor => bin 198
  | .band => bin 199
  | .fadd | .fsub | .fmul | .fdiv | .fma =>
    let fs ← rs.mapM fun x => val 124 4 [x]
    let x ← if v.op == .fma then val 12 4 (13 :: 50 :: fs) -- GLSL.std.450 Fma
      else do
        let op := if v.op == .fadd then 129 else if v.op == .fsub then 131 else if v.op == .fmul then 133 else 136
        let r ← val op 4 fs
        decorate r 42 -- NoContraction
        pure r
    bind (← val 124 3 [x])
  | .dp4a | .sdot =>
    -- Core 1.5 does not require the integer dot-product extension.
    let op := if v.op == .sdot then 202 else 203
    let mut acc := c
    for j in [:4] do
      let off ← constId (8*j)
      let width ← constId 8
      let x ← val op 3 [a,off,width]
      let y ← val op 3 [b,off,width]
      acc ← val 128 3 [acc,← val 132 3 [x,y]]
    bind acc
  | .lt => bind (← val 169 3 [← val 176 2 [a,b],← constId 1,← constId 0])
  | .select => bind (← val 169 3 [← val 171 2 [a,← constId 0],b,c])
  | .bitcast | .pack | .splat | .extract => bind a

def emit (k : GpuKernelIR) : Except String ByteArray := do
  verify k
  let (_, s) := (do init k; k.forLanes lane; emitOp 253; emitOp 56 : M Unit).run {}
  let header := [0x07230203,0x00010500,0,s.next,0].foldl word ByteArray.empty
  let h := inst header 17 [1]
  let h := inst h 11 (13 :: str "GLSL.std.450")
  let h := inst h 14 [0,1]
  let h := inst h 15 ([5,14] ++ str k.name ++ [15,16,17] ++ s.buffers.toList ++ s.tiles.toList)
  let h := inst h 16 [14,17,k.groupSize,1,1]
  return h ++ s.annotations ++ s.decls ++ s.globals ++ s.body

end Clever.Backend.SPIRV.Compute
