import Clever.Flow.IR
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Clever.Flow.ParConstProp — Propagate constant `par for` captures into worker thunks

`Lower.parRegion` outlines each `par for` body into a single-call-site `$thunk` before
`Optimize.foldFunc` runs. Constant scalars (`aaF = 4.0`, `wF = 1024.0`), rodata addresses,
and constant read-only stack aggregates (`Vec3(...)`, constant `Array`s) are packed into
`parctx` and loaded opaquely inside the thunk. This module pass propagates those constants
into the thunk and folds the result, unlocking LLVM/NatIR constant folding (e.g. turning
divisions by power-of-2 constants into exact multiplications).
-/

namespace Clever.Flow.ParConstProp

private inductive CapKind where
  | scalar (v : Operand)
  | data   (name : String)
  | agg    (id : LocalId)

private structure ParCap where
  off  : Nat
  w    : W
  kind : CapKind

private structure ParSite where
  caller : Nat
  thunk  : Nat
  ctx    : LocalId
  prev   : List Inst

private partial def countRefs (fnIdx : Std.HashMap String Nat) (caller : Nat)
    (xs : List Inst) (parCnt dirCnt : Array Nat) (sites : Array ParSite) :
    Array Nat × Array Nat × Array ParSite := Id.run do
  let mut p := parCnt
  let mut d := dirCnt
  let mut s := sites
  let mut pref : List Inst := []
  for i in xs do
    match i with
    | .par name ctx _ =>
      if let some z := fnIdx.get? name then
        p := p.set! z (p[z]! + 1)
        if let .local cid := ctx then
          s := s.push { caller, thunk := z, ctx := cid, prev := pref }
    | .call .direct _ name _ =>
      if let some z := fnIdx.get? name then
        d := d.set! z (d[z]! + 1)
    | .block _ b | .loop _ b =>
      let (p', d', s') := countRefs fnIdx caller b p d s
      p := p'; d := d'; s := s'
    | .ite _ t e =>
      let (p', d', s') := countRefs fnIdx caller t p d s
      let (p'', d'', s'') := countRefs fnIdx caller e p' d' s'
      p := p''; d := d''; s := s''
    | .switch _ _ as fb =>
      for (_, b) in as do
        let (p', d', s') := countRefs fnIdx caller b p d s
        p := p'; d := d'; s := s'
      let (p', d', s') := countRefs fnIdx caller fb p d s
      p := p'; d := d'; s := s'
    | _ => pure ()
    pref := i :: pref
  (p, d, s)

private partial def ctxLoadsOnly (ctx : LocalId) (xs : List Inst) : Bool :=
  xs.all fun i => match i with
    | .load d _ a =>
      d != ctx && a.index != some (.local ctx) &&
      (a.base != .local ctx || (a.index.isNone && a.scale == 0))
    | .block _ b | .loop _ b => ctxLoadsOnly ctx b
    | .ite c t e => c != .local ctx && ctxLoadsOnly ctx t && ctxLoadsOnly ctx e
    | .switch c _ as fb =>
      c != .local ctx && as.all (ctxLoadsOnly ctx ·.2) && ctxLoadsOnly ctx fb
    | _ => !(reads [i]).contains ctx && !(writes [i]).contains ctx

private structure CallerDefs where
  allocas : Std.HashMap LocalId (Nat × Nat) := {}
  datas   : Std.HashMap LocalId String := {}

private partial def scanDefsGo (xs : List Inst)
    (cnt : Std.HashMap LocalId Nat) (as : Std.HashMap LocalId (Nat × Nat))
    (ds : Std.HashMap LocalId String) :
    Std.HashMap LocalId Nat × Std.HashMap LocalId (Nat × Nat) × Std.HashMap LocalId String :=
  xs.foldl (fun (c, a, d) i =>
    let c := (writes [i]).foldl (fun m x => m.insert x (m.getD x 0 + 1)) c
    match i with
    | .alloca x sz al => (c, a.insert x (sz, al), d)
    | .dataAddr x name => (c, a, d.insert x name)
    | .block _ b | .loop _ b => scanDefsGo b c a d
    | .ite _ t e =>
      let (c, a, d) := scanDefsGo t c a d
      scanDefsGo e c a d
    | .switch _ _ arms fb =>
      let (c, a, d) := arms.foldl (fun (c, a, d) (_, b) => scanDefsGo b c a d) (c, a, d)
      scanDefsGo fb c a d
    | _ => (c, a, d)) (cnt, as, ds)

private def scanCallerDefs (f : Func) : CallerDefs := Id.run do
  let (cnt, as, ds) := scanDefsGo f.body {} {} {}
  let mut allocas : Std.HashMap LocalId (Nat × Nat) := {}
  let mut datas : Std.HashMap LocalId String := {}
  for (k, v) in as do if cnt.getD k 0 == 1 then allocas := allocas.insert k v
  for (k, v) in ds do if cnt.getD k 0 == 1 then datas := datas.insert k v
  { allocas, datas }

private def pureBetween (defs : CallerDefs) (ctx : LocalId) : Inst → Bool
  | .bin .. | .not .. | .zext .. | .trunc .. | .sext .. | .select .. | .mov ..
  | .dataAddr .. | .addr .. | .load .. | .vload .. | .assume .. | .alloca .. => true
  | .store _ a _ =>
    match a.base with
    | .local b => b != ctx && defs.allocas.contains b
    | _ => false
  | _ => false

private def collectParCaps (site : ParSite) (defs : CallerDefs) : List ParCap := Id.run do
  let mut caps : List ParCap := []
  let mut seen : Std.HashSet Nat := {}
  for i in site.prev do
    match i with
    | Inst.store w a v =>
      if a.base == .local site.ctx then
        if a.index.isSome || a.scale != 0 then break
        let off := a.offset
        unless seen.contains off do
          seen := seen.insert off
          match v with
          | .imm _ _ => caps := caps ++ [{ off, w, kind := .scalar v }]
          | .local id =>
            if w == .w64 then
              if let some dn := defs.datas.get? id then
                caps := caps ++ [{ off, w := .w64, kind := .data dn }]
              else if let some (sz, _) := defs.allocas.get? id then
                if sz > 0 && sz ≤ 1024 then
                  caps := caps ++ [{ off, w := .w64, kind := .agg id }]
      else unless pureBetween defs site.ctx i do break
    | _ => unless pureBetween defs site.ctx i do break
  caps

private def writeLe (bytes : Array UInt8) (off : Nat) (w : W) (v : Nat) : Array UInt8 := Id.run do
  let nb := w.bytes
  let mut bs := bytes
  let mut x := v
  for k in [:nb] do
    bs := bs.set! (off + k) (UInt8.ofNat (x &&& 0xff))
    x := x >>> 8
  bs

private partial def mentionsId (target : LocalId) (xs : List Inst) : Bool :=
  xs.any fun i =>
    (reads [i]).contains target || (writes [i]).contains target || match i with
      | .block _ b | .loop _ b => mentionsId target b
      | .ite _ t e => mentionsId target t || mentionsId target e
      | .switch _ _ as fb => as.any (mentionsId target ·.2) || mentionsId target fb
      | _ => false

/-- 0 = fail, 1 = continue, 2 = reached `FI.par` site. -/
private partial def evalConstAgg (dataMap : Std.HashMap String (Array UInt8))
    (defs : CallerDefs) (ctx agg : LocalId) (thunkName : String) (sz : Nat)
    (inBlock : Bool) (blkLabel : String) (xs : List Inst) (bytes : Array UInt8) :
    Nat × Array UInt8 := Id.run do
  let mut bs := bytes
  let len := xs.length
  let mut j := 0
  for i in xs do
    match i with
    | .par name (.local cid) _ =>
      if name == thunkName && cid == ctx then return (2, bs)
      if mentionsId agg [i] then return (0, bs)
    | .alloca d _ _ =>
      if d == agg then j := j + 1; continue
    | .store w a v =>
      if a.base == .local agg then
        match v with
        | .imm _ n =>
          let nb := w.bytes
          if a.index.isSome || a.scale != 0 || nb == 0 || a.offset + nb > sz then return (0, bs)
          bs := writeLe bs a.offset w n
          j := j + 1; continue
        | _ => return (0, bs)
      if a.base == .local ctx && v == .local agg then j := j + 1; continue
      if (reads [i]).contains agg || (writes [i]).contains agg then return (0, bs)
    | .memset a byte n =>
      if a.base == .local agg then
        if a.index.isSome || a.scale != 0 || a.offset + n > sz then return (0, bs)
        for k in [:n] do bs := bs.set! (a.offset + k) (UInt8.ofNat byte)
        j := j + 1; continue
      if (reads [i]).contains agg then return (0, bs)
    | .memcpy dst src n =>
      if dst.base == .local agg then
        if dst.index.isSome || dst.scale != 0 || src.index.isSome || src.scale != 0 then return (0, bs)
        if dst.offset + n > sz then return (0, bs)
        let .local sid := src.base | return (0, bs)
        let some dn := defs.datas.get? sid | return (0, bs)
        let some sbs := dataMap.get? dn | return (0, bs)
        if src.offset + n > sbs.size then return (0, bs)
        for k in [:n] do bs := bs.set! (dst.offset + k) sbs[src.offset + k]!
        j := j + 1; continue
      if (reads [i]).contains agg then return (0, bs)
    | .block lbl b =>
      if !mentionsId agg b && !mentionsId ctx b then j := j + 1; continue
      let (r, bs') := evalConstAgg dataMap defs ctx agg thunkName sz true lbl b bs
      if r != 1 then return (r, bs')
      bs := bs'
    | .br lbl =>
      if inBlock && lbl == blkLabel && j + 1 == len then return (1, bs)
      return (0, bs)
    | .loop _ b =>
      if mentionsId agg b then return (0, bs)
    | .ite _ t e =>
      if mentionsId agg t || mentionsId agg e then return (0, bs)
    | .switch _ _ as fb =>
      if as.any (mentionsId agg ·.2) || mentionsId agg fb then return (0, bs)
    | .load d _ a =>
      if a.base == .local agg && d != agg && a.index != some (.local agg) then j := j + 1; continue
      if (reads [i]).contains agg || (writes [i]).contains agg then return (0, bs)
    | _ =>
      if (reads [i]).contains agg || (writes [i]).contains agg then return (0, bs)
    j := j + 1
  (1, bs)

private partial def collectSlotDests (ctx : LocalId) (off : Nat) (xs : List Inst) : List LocalId :=
  xs.flatMap fun i => match i with
    | .load d .w64 a =>
      if a.base == .local ctx && a.index.isNone && a.scale == 0 && a.offset == off then [d] else []
    | .block _ b | .loop _ b => collectSlotDests ctx off b
    | .ite _ t e => collectSlotDests ctx off t ++ collectSlotDests ctx off e
    | .switch _ _ as fb => as.flatMap (collectSlotDests ctx off ·.2) ++ collectSlotDests ctx off fb
    | _ => []

/-- Conservative read-only check for a promoted stack aggregate inside `thunk`. -/
private partial def ptrUsesOf (xs : List Inst) :
    List (LocalId × Nat × LocalId × String) :=
  -- kind: 0 = read, 1 = write, 2 = derive (target), 3 = call arg (pos, callee), 4 = escape
  let opUse (o : Operand) (k : Nat) (t : LocalId) (fn : String) := match o with
    | .local id => [(id, k, t, fn)]
    | .imm .. => []
  let addrUse (a : Addr) (w : Bool) :=
    opUse a.base (if w then 1 else 0) 0 "" ++ (a.index.map (opUse · 4 0 "")).getD []
  xs.flatMap fun i => match i with
    | .mov d a => opUse a 2 d ""
    | .addr d a => opUse a.base 2 d "" ++ (a.index.map (opUse · 4 0 "")).getD []
    | .load _ _ a | .vload _ _ _ a => addrUse a false
    | .store _ a v | .vstore _ _ a v => addrUse a true ++ opUse v 4 0 ""
    | .memset a _ _ => addrUse a true
    | .memcpy dst src _ => addrUse dst true ++ addrUse src false
    | .copyBytes dst src sz => addrUse dst true ++ addrUse src false ++ opUse sz 4 0 ""
    | .fillBytes dst b sz => addrUse dst true ++ opUse b 4 0 "" ++ opUse sz 4 0 ""
    | .call .direct _ fn args => args.zipIdx.flatMap fun (a, pos) => opUse a 3 pos fn
    | .block _ b | .loop _ b => ptrUsesOf b
    | .ite c t e => opUse c 4 0 "" ++ ptrUsesOf t ++ ptrUsesOf e
    | .switch c _ as fb =>
      opUse c 4 0 "" ++ as.flatMap (ptrUsesOf ·.2) ++ ptrUsesOf fb
    | _ => (reads [i]).map fun id => (id, 4, 0, "")

private def computeReadOnlyParams (m : Module) : Std.HashMap String (List Bool) := Id.run do
  -- `bad[fn][pos] = true` iff param `pos` of `fn` may be written or escape.
  let mut direct : Std.HashMap String (Array Bool) := {}
  let mut calls : Std.HashMap String (List (List Nat × String × Nat)) := {}
  for f in m.funcs do
    let n := f.params.length
    let isOpaque := f.hw.isSome || f.name == "clv$dispatch" || f.name.startsWith "clv$atomic$" ||
      f.name.startsWith "clv$locked$" || f.name.startsWith "clv$sched$"
    if isOpaque then
      direct := direct.insert f.name (Array.replicate n true)
      calls := calls.insert f.name []
      continue
    let mut taint : Std.HashMap LocalId (List Nat) := {}
    for (p, idx) in f.params.zipIdx do taint := taint.insert p [idx]
    let uses := ptrUsesOf f.body
    let mut ch := true
    while ch do
      ch := false
      for (id, k, target, _) in uses do
        if k == 2 then
          let ms := taint.getD id []
          let mut cur := taint.getD target []
          for p in ms do
            unless cur.contains p do cur := p :: cur; ch := true
          taint := taint.insert target cur
    let mut bad := Array.replicate n false
    let mut cs : List (List Nat × String × Nat) := []
    for (id, k, target, fn) in uses do
      let ms := taint.getD id []
      unless ms.isEmpty do
        if k == 3 then cs := (ms, fn, target) :: cs
        if k == 1 || k == 4 then
          for p in ms do bad := bad.set! p true
    direct := direct.insert f.name bad
    calls := calls.insert f.name cs
  let mut changed := true
  while changed do
    changed := false
    for f in m.funcs do
      let mut bad := direct.getD f.name #[]
      for (ms, callee, pos) in calls.getD f.name [] do
        let calleeBad := match direct.get? callee with
          | some arr => arr[pos]?.getD true
          | none => true
        if calleeBad then
          for p in ms do
            if !bad[p]! then bad := bad.set! p true; changed := true
      direct := direct.insert f.name bad
  return direct.fold (fun acc k v => acc.insert k v.toList) ({} : Std.HashMap String (List Bool))

private def slotReadOnly (badParams : Std.HashMap String (List Bool)) (thunk : Func)
    (dests : List LocalId) : Bool := Id.run do
  if dests.isEmpty then return false
  let mut taint : Std.HashSet LocalId := {}
  for d in dests do taint := taint.insert d
  let uses := ptrUsesOf thunk.body
  let mut ch := true
  while ch do
    ch := false
    for (id, k, target, _) in uses do
      if k == 2 && taint.contains id && !taint.contains target then
        taint := taint.insert target
        ch := true
  for (id, k, target, fn) in uses do
    if !taint.contains id then continue
    if k == 1 || k == 4 then return false
    if k == 3 then
      let bad := match badParams.get? fn with
        | some bs => bs[target]?.getD true
        | none => true
      if bad then return false
  true

private partial def rewriteLoads (ctx : LocalId) (caps : List ParCap) (xs : List Inst) :
    List Inst × Bool :=
  xs.foldl (fun (out, did) i => match i with
    | .load d w a =>
      if a.base == .local ctx && a.index.isNone && a.scale == 0 then
        match caps.find? (fun c => c.off == a.offset && c.w == w) with
        | some { kind := .scalar v, .. } => (out ++ [.mov d v], true)
        | some { kind := .data dn, .. } => (out ++ [.dataAddr d dn], true)
        | _ => (out ++ [i], did)
      else (out ++ [i], did)
    | .block l b =>
      let (b', d') := rewriteLoads ctx caps b
      (out ++ [.block l b'], did || d')
    | .loop l b =>
      let (b', d') := rewriteLoads ctx caps b
      (out ++ [.loop l b'], did || d')
    | .ite c t e =>
      let (t', dt) := rewriteLoads ctx caps t
      let (e', de) := rewriteLoads ctx caps e
      (out ++ [.ite c t' e'], did || dt || de)
    | .switch c w as fb =>
      let (as', da) := as.foldl (fun (acc, da) (ks, b) =>
        let (b', d') := rewriteLoads ctx caps b
        (acc ++ [(ks, b')], da || d')) ([], false)
      let (fb', df) := rewriteLoads ctx caps fb
      (out ++ [.switch c w as' fb'], did || da || df)
    | _ => (out ++ [i], did)) ([], false)

/-- Run constant-capture propagation over all `par for` thunks in `m`. Returns the updated
module and the names of the thunks whose bodies changed. -/
def runModule (m : Module) : Module × List String := Id.run do
  let funcs := m.funcs.toArray
  let n := funcs.size
  let mut fnIdx : Std.HashMap String Nat := {}
  for j in [:n] do fnIdx := fnIdx.insert funcs[j]!.name j
  let mut parCnt := Array.replicate n 0
  let mut dirCnt := Array.replicate n 0
  let mut sites : Array ParSite := #[]
  for j in [:n] do
    let (p, d, s) := countRefs fnIdx j funcs[j]!.body parCnt dirCnt sites
    parCnt := p; dirCnt := d; sites := s
  if sites.isEmpty then return (m, [])
  let mut data := m.datas
  let mut dataMap : Std.HashMap String (Array UInt8) := {}
  for seg in data do dataMap := dataMap.insert seg.name seg.bytes
  let mut badParams? : Option (Std.HashMap String (List Bool)) := none
  let mut outFuncs := funcs
  let mut changed : List String := []
  for site in sites do
    let tj := site.thunk
    if parCnt[tj]! != 1 || dirCnt[tj]! != 0 then continue
    let thunk := outFuncs[tj]!
    if thunk.export_.isSome || thunk.hw.isSome then continue
    let some ctxParam := thunk.params.head? | continue
    unless ctxLoadsOnly ctxParam thunk.body do continue
    let caller := outFuncs[site.caller]!
    let defs := scanCallerDefs caller
    unless defs.allocas.contains site.ctx do continue
    let rawCaps := collectParCaps site defs
    if rawCaps.isEmpty then continue
    let mut caps : List ParCap := []
    for c in rawCaps do
      match c.kind with
      | .scalar _ | .data _ => caps := caps ++ [c]
      | .agg aggId =>
        let dests := collectSlotDests ctxParam c.off thunk.body
        if dests.isEmpty then continue
        let bp ← match badParams? with
          | some bp => pure bp
          | none =>
            let bp := computeReadOnlyParams m
            badParams? := some bp
            pure bp
        unless slotReadOnly bp thunk dests do continue
        let some (sz, al) := defs.allocas.get? aggId | continue
        let (res, bs) := evalConstAgg dataMap defs site.ctx aggId thunk.name sz false ""
          caller.body (Array.replicate sz 0)
        if res == 2 then
          let dname := s!"clv$parconst${data.length}"
          let align := max al 8
          data := data ++ [{ name := dname, bytes := bs, align }]
          dataMap := dataMap.insert dname bs
          caps := caps ++ [{ off := c.off, w := .w64, kind := .data dname }]
    if caps.isEmpty then continue
    let (body', did) := rewriteLoads ctxParam caps thunk.body
    if did then
      outFuncs := outFuncs.set! tj { thunk with body := body' }
      changed := changed ++ [thunk.name]
  ({ m with funcs := outFuncs.toList, datas := data }, changed)

end Clever.Flow.ParConstProp
