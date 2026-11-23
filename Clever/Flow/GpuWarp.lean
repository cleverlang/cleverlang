import Clever.Flow.GpuKernel
import Clever.Prim.GpuHw

/-!
# Clever.Flow.GpuWarp — warp reductions as SIMT code (`clever cuda`)

A warp reduction (`warpSumF32 { l -> e }`, `Clever/Prelude/gpu.clv`) means its reference
body: `e(0) .. e(31)` combined by the fixed tree of SPEC-v3 §5.4 (grain 1). Every target but
CUDA runs that body. For a `par(gpu)` kernel on the CUDA path, `rewrite` runs on the kernel
module straight out of `GpuKernel.extract` (before `Optimize`, so the body is Lower's) and
replaces the body of each copy of a warp reduction by its SIMT form:

```
lane := clv$gpu$lane()                       -- threadIdx.x & 31
v := lam(captures.., lane)                   -- the lane function at this lane
v := combine(v, clv$gpu$shfl_downW(v, 1))    -- likewise at 2, 4, 8, 16
r := clv$gpu$shflW(v, 0)                     -- lane 0's value, in every lane
```

Lane 0 combines exactly the reference's pairs: after the step at offset `s` lane `j` (for
`j` a multiple of `2s`) holds the tree over `j .. j + 2s - 1`. Other lanes combine values no
one reads; the combines are total, so that is harmless. The kernel then runs 32 threads per
iteration (`Kernel.lanes`); outside the lane functions every lane computes the same values,
and `Backend.Cuda` makes lane 0 alone write the iteration's chunks.

A warp update (`warpUpdateF32(c) { i, v -> e }`) means its reference body: lane `l`'s
worker updates `c[l]`, `c[l + 32]`, ... for each `l`. Its copy becomes

```
lane := clv$gpu$lane()
worker(c, lane, captures..)                  -- this lane's elements
clv$gpu$syncwarp()                           -- the writes before every lane's next reads
```

and the worker is listed in `Kernel.laneWriters`: each lane writes its own elements of the
chunk (`Backend.Cuda` makes lane 0 alone write chunks elsewhere). The function given to the
update cannot see `c`'s memory (`c` is passed `&mut`, so the ownership rules forbid any other
borrow of it in the call), so the elements are independent and the lanes' order does not
matter.

Checked here: a lane function (the function given to a reduction or an update) writes no
memory it receives (a `&mut` capture would be one copy per lane on the GPU and one shared
variable in the reference) and runs no warp reduction or update itself. Lane functions and
workers are
`noinline`: the copy calls them at one lane, and `Backend.Cuda` makes a trap in them every
lane's trap before the shuffles and the barrier.

The `clv$gpu$` imports exist only in kernel modules of `clever cuda`.
-/

namespace Clever.Flow.GpuWarp

open Clever.Flow.GpuKernel (Kernel flat reachable)

def laneName : String := "clv$gpu$lane"
def syncName : String := "clv$gpu$syncwarp"
def shflDownName (w : W) : String := s!"clv$gpu$shfl_down{w.bits}"
def shflName (w : W) : String := s!"clv$gpu$shfl{w.bits}"

def imports : List Import :=
  { name := laneName, params := [], results := [.bv .w32] } ::
  { name := syncName, params := [], results := [] } ::
  [W.w32, W.w64].flatMap fun w =>
    [{ name := shflDownName w, params := [.bv w, .bv .w32], results := [.bv w] },
     { name := shflName w, params := [.bv w, .bv .w32], results := [.bv w] }]

/-- Fresh locals for a rewritten body: the next id and the locals made so far. -/
abbrev FreshM := StateM (LocalId × Array Local)

def fresh (ty : VTy) (name : String) : FreshM LocalId :=
  modifyGet fun (n, ls) => (n, (n + 1, ls.push { id := n, name, ty }))

/-- The SIMT instructions of the warp reduction `wr` whose lane function is the call
`lam(args)`, where `isLane` picks the lane-index argument. A reduction of `wr.arity` values
calls the lane function once and combines each value as the one-value reduction does. -/
def simtBody (wr : Prim.GpuHw.Warp) (lam : String) (args : List Operand)
    (isLane : Operand → Bool) : FreshM (List Inst) := do
  let w := wr.width
  let lane ← fresh (.bv .w32) "lane"
  let mut vs : Array LocalId := #[]
  for _ in [0:wr.arity] do vs := vs.push (← fresh (.bv w) "v")
  let mut out : Array Inst := #[.call .extern [lane] laneName [],
    .call .direct vs.toList lam (args.map fun a => if isLane a then .local lane else a)]
  for off in [1, 2, 4, 8, 16] do
    let mut nvs : Array LocalId := #[]
    for v in vs do
      let t ← fresh (.bv w) "t"
      let c ← fresh (.bv .w1) "c"
      let nv ← fresh (.bv w) "v"
      out := out.push (.call .extern [t] (shflDownName w) [.local v, .imm .w32 off])
      out := out ++ match wr.combine with
        | .fadd => #[.prim [nv] (.float (.add .w32)) [.local v, .local t]]
        | .fmax => #[.prim [c] (.float (.cmp .lt .w32)) [.local v, .local t],
                     .select nv (.bv w) (.local c) (.local t) (.local v)]
        | .umax => #[.bin c .ult w (.local v) (.local t),
                     .select nv (.bv w) (.local c) (.local t) (.local v)]
      nvs := nvs.push nv
    vs := nvs
  let mut rs : Array LocalId := #[]
  for v in vs do
    let r ← fresh (.bv w) "r"
    out := out.push (.call .extern [r] (shflName w) [.local v, .imm .w32 0])
    rs := rs.push r
  pure (out.push (.ret (rs.toList.map .local))).toList

def warpOf (f : Func) : Option Prim.GpuHw.Warp := f.hw.bind Prim.GpuHw.findWarp?

/-- Is `f` a copy of a warp update? -/
def isUpdate (f : Func) : Bool := f.hw.any (Prim.GpuHw.updates.contains ·)

/-- Is `f` a copy of a warp reduction or update? -/
def isWarpOp (f : Func) : Bool := (warpOf f).isSome || isUpdate f

/-- The call of the lane function in `f`, a copy of a warp reduction (straight out of Lower):
its one direct call. -/
def laneCall? (f : Func) : Option (String × List Operand) :=
  match (flat f.body).filterMap (fun | .call .direct _ n as_ => some (n, as_) | _ => none) with
  | [c] => some c
  | _ => none

/-- The rules of warp reductions and updates in a kernel, on every target: the function given
to one writes no memory it receives and runs no warp reduction or update. -/
def check (k : Kernel) : Except String Unit := do
  let m := k.module
  let err {α : Type} (msg : String) : Except String α := throw (k.pos.errorAt s!"{k.what}: {msg}")
  for f in m.funcs do
    unless isWarpOp f do continue
    let name := f.hw.getD f.name
    let some (call, _) := laneCall? f | err s!"internal error: `{f.name}` does not call its lane function once"
    -- an update's copy calls its worker, which calls the given function
    let some lam := (if isUpdate f then (m.findFunc? call).bind (laneCall? · |>.map (·.1)) else some call)
      | err s!"internal error: `{call}` does not call the function given to `{name}` once"
    let some lf := m.findFunc? lam | err s!"internal error: lane function `{lam}` not found"
    let writable := lf.params.filter fun id =>
      (lf.findLocal? id).any (·.ty == .ptr) && !lf.readOnly.contains id
    unless writable.isEmpty do
      err s!"the function given to `{name}` assigns a variable or memory from outside it; on the GPU every lane has its own copy of them (SPEC-v3 §5.4)"
    if (reachable m [lam]).any isWarpOp then
      err s!"a warp reduction or update cannot run inside the function given to `{name}`"

/-- `f`, a copy of a warp update, with its SIMT body; and its worker. -/
def simtUpdate (f : Func) : Except String (Func × String) := do
  let some (worker, args) := laneCall? f
    | throw s!"GpuWarp: internal error: `{f.name}` does not call its worker once"
  let isLane : Operand → Bool
    | .local id => !f.params.contains id
    | .imm .. => true
  unless (args.filter isLane).length == 1 do
    throw s!"GpuWarp: internal error: `{f.name}` passes more than the lane index to `{worker}`"
  let (body, (_, locals)) := (do
      let lane ← fresh (.bv .w32) "lane"
      pure [.call .extern [lane] laneName [],
            .call .direct [] worker (args.map fun a => if isLane a then .local lane else a),
            .call .extern [] syncName [], .ret []] : FreshM (List Inst)).run (f.nextLocalId, #[])
  let keep := f.locals.filter (f.params.contains ·.id)
  pure ({ f with body, locals := keep ++ locals.toList }, worker)

/-- `f`, a copy of the warp reduction `wr`, with its SIMT body; and its lane function. -/
def simt (wr : Prim.GpuHw.Warp) (f : Func) : Except String (Func × String) := do
  let some (lam, args) := laneCall? f
    | throw s!"GpuWarp: internal error: `{f.name}` does not call its lane function once"
  -- the lane index is the one argument that is not a parameter of the copy
  let isLane : Operand → Bool
    | .local id => !f.params.contains id
    | .imm .. => true
  unless (args.filter isLane).length == 1 do
    throw s!"GpuWarp: internal error: `{f.name}` passes more than the lane index to `{lam}`"
  let (body, (_, locals)) := (simtBody wr lam args isLane).run (f.nextLocalId, #[])
  let keep := f.locals.filter (f.params.contains ·.id)
  pure ({ f with body, locals := keep ++ locals.toList }, lam)

/-- `k` with every warp reduction and update of its module in SIMT form, their lane
functions and workers `noinline`, the workers in `laneWriters`, and `lanes := 32` when it has
one; `k` unchanged otherwise. -/
def rewrite (k : Kernel) : Except String Kernel := do
  let m := k.module
  unless m.funcs.any isWarpOp do return k
  check k
  let mut lams : List String := []
  let mut workers : List String := []
  let mut funcs : List Func := []
  for f in m.funcs do
    match warpOf f with
    | some wr =>
      let (f', lam) ← simt wr f
      lams := lam :: lams
      funcs := funcs ++ [f']
    | none =>
      if isUpdate f then
        let (f', w) ← simtUpdate f
        workers := w :: workers
        funcs := funcs ++ [f']
      else funcs := funcs ++ [f]
  let funcs' := funcs.map fun f =>
    if lams.contains f.name || workers.contains f.name then { f with noinline := true } else f
  pure { k with lanes := 32, laneWriters := workers,
                module := { m with funcs := funcs', imports := m.imports ++ imports } }

end Clever.Flow.GpuWarp
