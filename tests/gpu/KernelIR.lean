import Clever.Driver

open Clever Clever.Gpu.Compute

private def check (v : Except String α) : IO α :=
  match v with | .ok a => pure a | .error e => throw (IO.userError e)

private def reject (name : String) (v : Except String α) : IO Unit := do
  if let .ok _ := v then throw (IO.userError s!"accepted {name}")

private def boxSource := "data Box(val lo: Array<U32, 3>, val color: U32, val hi: Array<U32, 3>, val flags: U32)\n"

private def exampleKernel (box : Layout) : GpuKernelIR := {
  name := "mixWords", groups := 2, groupSize := 32
  bindings := #[
    {access := .read, elemTy := .u32, aliasSet := 0, stride := box.stride, byteSize := 2048, fields := box.fields},
    {access := .write, elemTy := .f32x4, aliasSet := 1, stride := 16, byteSize := 1024},
    {access := .atomic, elemTy := .u32, aliasSet := 2, stride := 4, byteSize := 4}]
  tiles := #[⟨.u32, 32⟩]
  code := #[
    {op := .globalId}, {op := .localId}, {op := .groupId}, {op := .literal, imm := 0},
    {op := .load, args := [0], field := some (3,0)},
    {op := .tileStore, args := [1,4]}, {op := .barrier}, {op := .tileLoad, args := [1]},
    {op := .literal, imm := 8}, {op := .shr, args := [7,8]}, {op := .shl, args := [7,8]},
    {op := .bor, args := [9,10]}, {op := .band, args := [4,11]}, {op := .bxor, args := [4,12]},
    {op := .dp4a, args := [4,13,3]}, {op := .sdot, args := [4,13,14]},
    {op := .add, args := [4,15]}, {op := .sub, args := [16,8]}, {op := .mul, args := [16,17]},
    {op := .lt, args := [2,8]}, {op := .barrier, args := [19]}, {op := .select, args := [19,18,15]},
    {op := .atomicAdd, imm := 2, args := [3,21]}, {op := .atomicExchange, imm := 2, args := [3,21]},
    {op := .bitcast, ty := .f32, args := [21]}, {op := .splat, ty := .f32x4, args := [24]},
    {op := .extract, ty := .f32, args := [25], imm := 3},
    {op := .pack, ty := .f32x4, args := [26,24,26,24]},
    {op := .fmul, ty := .f32x4, args := [25,27]}, {op := .fadd, ty := .f32x4, args := [28,25]},
    {op := .fsub, ty := .f32x4, args := [29,27]}, {op := .fdiv, ty := .f32x4, args := [30,25]},
    {op := .fma, ty := .f32x4, args := [31,27,25]}, {op := .store, ty := .f32x4, imm := 1, args := [0,32]}]
}

-- Execute both pieces of the actual CUDA outlining pass on the reference
-- machine. Different selectors must use the same launch bases and grid.
private def rows : Except String Unit := do
  let core ← Driver.frontend "export fun scatter(a: &mut Slice<U32>, b: &mut Slice<U32>, pos: &Slice<U64>, heads: U64) {
    val width = heads * 2u64
    val off = pos[1] * width
    par(gpu) for (h, x in a.sub(off, width).chunksExact(2), y in b.sub(off, width).chunksExact(2)) {
      x[0] = pos[1].truncU32()
      y[1] = h.truncU32()
    }
  }" (gpu := .cuda)
  let (m, notes) ← Flow.Lower.lowerProgramWith core true false true []
  let r := Flow.DeviceRows.run (← Flow.GpuKernel.extract m notes.gpuLoops "clever_cuda")
  let [k] := r.kernels | throw "expected one scatter launch"
  let launch : Flow.Interp.ExternFn := fun _ args mem => do
    let .bv .w64 2 :: .ptr 0 :: .ptr 48 :: .ptr 96 :: .bv .w64 2 :: caps := args
      | throw "scatter changed launch geometry or baked in the position"
    let mut mem := mem
    for i in [:2] do
      let ins := [Flow.Interp.Val.bv .w64 i,.ptr 0,.ptr 48,.ptr 96] ++ caps
      let (outcome, next) ← Flow.Interp.callFunc k.module k.entry ins mem
      if outcome != .returned [] then return (outcome, next)
      mem := next
    return (.returned [], mem)
  for pos in [:4] do
    let mem := (ByteArray.mk (Array.replicate 112 0)).set! 104 pos.toUInt8
    let args := [Flow.Interp.Val.ptr 0,.bv .w64 12,.ptr 48,.bv .w64 12,.ptr 96,.bv .w64 2,.bv .w64 2]
    let (outcome, ref) ← Flow.Interp.callFunc m "scatter" args mem
    let got ← Flow.Interp.callFuncWith {host := launch} r.host "scatter" args mem
    unless outcome == got.outcome && ref == got.mem do throw s!"scatter mismatch at position {pos}"

def main (args : List String) : IO Unit := do
  check rows
  let prog ← check (Driver.frontend (boxSource ++
    "kernel fun quant(i: U32, boxes: &Slice<Box>, out: &mut I32) {
      out = dp4a(boxes[i].flags, boxes[i].color, 0i32)
    }"))
  let box ← check (Backend.RawGPU.recordLayout prog.datas "Box")
  unless box.stride == 32 && box.align == 4 && box.fields.map (·.offset) == #[0,12,16,28] do
    throw (IO.userError "Box is not ABI-compatible")
  let quant ← check (Backend.RawGPU.lower prog 2 32 #[2048,256])
  reject "short record array" (Backend.RawGPU.lower prog 2 32 #[2044,256])
  let k := exampleKernel box
  check (verify k)
  reject "nonuniform barrier" (verify {k with code := k.code.push {op := .barrier, args := [1]}})
  reject "buffer overrun" (verify {k with groups := 3})
  reject "tile overrun" (verify {k with tiles := #[⟨.u32, 31⟩]})
  reject "constant write" (verify {k with bindings := k.bindings.modify 1 ({· with addrSpace := .constant})})
  reject "misaligned field" (verify {k with bindings := k.bindings.modify 0 fun b =>
    {b with fields := box.fields.modify 3 ({· with offset := 29})}})
  reject "arithmetic type mismatch" (verify {k with code := k.code.push {op := .add, args := [0,24]}})
  let wr : Command := {leases := [⟨5,16,16,.write⟩]}
  let rd : Command := {leases := [⟨5,24,16,.read⟩]}
  reject "unordered read/write" (verifyDAG #[wr,rd])
  reject "cycle" (verifyDAG #[{wr with deps := [0]}])
  check (verifyDAG #[wr,{leases := [⟨5,32,16,.write⟩], deps := [0]},{rd with deps := [1]}])
  check (verifyDAG #[rd,rd])
  let src := "kernel fun axpy(i: U32, a: &Slice<F32>, b: &Slice<F32>, out: &mut F32) { out = a[i] * 2.0f32 + b[i] }"
  let core ← check (Driver.frontend src)
  reject "undersized axpy" (Backend.RawGPU.lower core 2 32 #[252,256,256])
  let add ← check (Backend.RawGPU.lower core 2 32 #[256,256,256])
  for (target, ext) in [(Driver.KernelTarget.metal,"metal"),(.spirv,"spv"),(.ptx,"ptx")] do
    let axpy ← check (Driver.emitGpuKernel add target)
    let mixed ← check (Driver.emitGpuKernel k target)
    let dot ← check (Driver.emitGpuKernel quant target)
    if let some dir := args.head? then
      IO.FS.writeBinFile (dir ++ "/axpy." ++ ext) axpy
      IO.FS.writeBinFile (dir ++ "/mixWords." ++ ext) mixed
      IO.FS.writeBinFile (dir ++ "/quant." ++ ext) dot
    IO.println s!"{ext}: axpy {axpy.size} bytes, mixWords {mixed.size} bytes"
  IO.println "GPU checks passed: 32-byte Box, typed accesses, barriers and command leases"
