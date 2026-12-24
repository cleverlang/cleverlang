import Clever.Flow.GpuKernel

/-! Sink a checked `row = selector[i] * width` and its zipped `.sub(row, width)`
addresses into an outlined kernel. The grid depends only on width. CUDA graphs
then capture the original allocation bases, not the first token's row pointers.
The CPU still executes the ordinary slice loop. -/
namespace Clever.Flow.DeviceRows
open Flow Flow.GpuKernel

private def sink? (f : Func) (k : Kernel) : Option (Func × Kernel × List VTy) := do
  let entry ← k.module.findFunc? k.entry
  let callIdx ← f.body.findIdx? fun i => match i with
    | .call .extern [] n _ => n == k.name
    | _ => false
  let some (.call _ _ _ (count :: args)) := f.body[callIdx]? | none
  let pre := f.body.take callIdx
  let start ← (pre.zipIdx.reverse.find? (·.1 matches .load ..)).map Prod.snd
  let .load sel .w64 {base := .local table, ..} ::
      .bin hi .mulhiU .w64 (.local a) (.local width) ::
      .bin ov .ne .w64 (.local hi') (.imm .w64 0) ::
      .ite (.local ov') [.trap .overflow _] [] ::
      .bin off .mul .w64 (.local a') (.local width') :: rest := pre.drop start | none
  guard (a == sel && a' == sel && width == width' && hi == hi' && ov == ov')
  -- Only an immutable captured selector can be reread by every invocation.
  guard (f.readOnly.contains table && entry.readOnly.contains table)
  let n := k.strides.length
  let some idx := entry.params.head? | none
  let chunks := (entry.params.drop 1).take n
  let mut moved := (pre.drop start).take 5
  let mut kept := pre.take start
  let mut tail := rest
  let mut roots := []
  let mut extents := []
  let mut addresses := []
  for ((arg, stride), chunk) in ((args.take n).zip k.strides).zip chunks do
    let .bin b .ugt .w64 (.local o) (.local len) :: .ite (.local b') [.trap .outOfBounds _] [] ::
        .bin room .sub .w64 (.local l) (.local o') ::
        .bin e .ugt .w64 (.local w) (.local r) :: .ite (.local e') [.trap .outOfBounds _] [] ::
        .addr sub {base := .local base, index := some (.local z), scale, offset := 0} ::
        div@(.bin c .udiv .w64 (.local width'') (.imm .w64 elems)) :: more := tail | none
    guard (o == off && o' == off && z == off && l == len && r == room && e == e' && b == b' &&
      w == width && width'' == width && arg == .local sub && elems * scale == stride && elems > 0)
    guard (f.extents.contains (base, .local len, scale) && !entry.params.contains base)
    -- With an empty grid width must be zero, so all the moved checks are vacuous.
    guard (kept.any fun i => match i with
      | .bin d .mul .w64 _ (.imm .w64 m) => d == width && m % elems == 0
      | _ => false)
    if roots.isEmpty then guard (count == .local c)
    roots := roots ++ [base]
    extents := extents ++ [(base, Operand.local len, scale)]
    addresses := addresses ++ [Inst.addr chunk {base := .local sub, index := some (.local idx), scale := stride}]
    moved := moved ++ tail.take 6
    kept := kept ++ [div]
    tail := more
  -- Nothing observable may intervene between the checks and the launch.
  guard (tail.all fun i => match i with
    | .bin _ .ne .. | .ite _ [.trap .outOfBounds _] [] | .mov _ (.imm ..) => true
    | _ => false)
  let (reads, defs) := usesDefs moved
  let extra := reads.eraseDups.filter fun d =>
    !defs.contains d && !entry.params.contains d && !roots.contains d
  guard (extra.all fun d => (f.findLocal? d).any (·.ty == .bv .w64))
  let newArgs := count :: roots.map Operand.local ++ args.drop n ++ extra.map Operand.local
  let body := kept ++ tail ++ [.call .extern [] k.name newArgs] ++ f.body.drop (callIdx + 1)
  guard (!(usesDefs body).1.any defs.contains)
  let params := idx :: roots ++ entry.params.drop (1 + n) ++ extra
  let ids := roots ++ defs ++ extra
  guard (!ids.any fun x => (entry.findLocal? x).isSome)
  let locals := entry.locals ++ f.locals.filter (ids.contains ·.id)
  let readOnly := entry.readOnly.filter (!chunks.contains ·) ++
    (roots.zip k.writable).filterMap fun (d, wr) => if wr then none else some d
  let entry := {entry with params, locals, extents, readOnly, body := moved ++ addresses ++ entry.body}
  let funcs := k.module.funcs.map fun g => if g.name == entry.name then entry else g
  let k := {k with module := {k.module with funcs}, caps := k.caps ++ List.replicate extra.length .w64}
  return ({f with body}, k, List.replicate extra.length (.bv .w64))

/-- Apply before warp lowering and optimization, while host and kernel locals
still share IDs. The entry's extents describe the full transferred allocations. -/
def run (r : Result) : Result := Id.run do
  let mut host := r.host
  let mut kernels := #[]
  for k in r.kernels do
    if let some (f, k', ts) := (host.findFunc? k.host).bind (sink? · k) then
      let funcs := host.funcs.map fun g => if g.name == k.host then f else g
      let imports := host.imports.map fun i =>
        if i.name == k.name then {i with params := i.params ++ ts} else i
      host := {host with funcs, imports}
      kernels := kernels.push k'
    else kernels := kernels.push k
  return {host, kernels := kernels.toList}

end Clever.Flow.DeviceRows
