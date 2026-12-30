import Clever.Driver
import Clever.Flow.CallGraph
import Clever.Flow.Scalarize

/-! Flow → clever-nat's text interchange. Keep immutable temporaries in SSA. Only
mutable slots need mem2reg. The same builder emits the process entry and call harness. -/
namespace Clever.Backend.NatIR
open Flow

def ty : VTy → String
  | .ptr => "i64"
  | .bv w => toString w
  | .vec l n => s!"v{n}i{l.bits}"

def hex (bs : Array UInt8) : String := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut s := ""
  for b in bs do
    s := (s.push digits[b.toNat / 16]!).push digits[b.toNat % 16]!
  return s

/-- A host function on wasm: its module's signature after `prepare`, and the checks the host's
narrow results need (`Legalize.importFixes`). -/
structure HostImport where
  params  : List VTy
  results : List VTy
  fixes   : Array (Nat × Legalize.HostFix)
  deriving Inhabited

structure State where
  lines : Array String := #[]
  decls : Array String := #[]
  globals : Array String := #[]
  segments : Std.HashMap String Nat := {}
  names : Std.HashMap String String := {}
  types : Std.HashMap Nat VTy := {}
  vars : Std.HashMap Nat Nat := {}
  temps : Std.HashMap Nat String := {}
  inverted : Std.HashMap Nat (String × String × String) := {}
  labels : Std.HashMap String Nat := {}
  next : Nat := 0
  blocks : Nat := 1
  slots : Nat := 0
  closed : Bool := false
  wide : Bool := false
  stack : Option (Nat × Nat) := none
  indirect : Option String := none
  /-- `Func.loadBounds` of the function being emitted: a load into a key gets `@load_bound`. -/
  bounds : Std.HashMap Nat Nat := {}
  /-- Emitting for `clever wasm --nat`: the host functions of the program (by name) are wasm
  imports, not calls of the native runtime. -/
  host : Option (Std.HashMap String HostImport) := none
  /-- Emitting for wasm, which has no fused multiply-add: the functions that compute it. -/
  fma : W → Option String := fun _ => none
  /-- Keep the mutable locals of a function with `manyJoins` in memory. -/
  spill : Bool := false
  /-- The mutable locals kept in memory, with their addresses. -/
  spilled : Std.HashMap Nat String := {}
  /-- The runtime functions called so far. -/
  called : Std.HashSet String := {}
  /-- Bytes of static data so far, laid out as `natwasm` does: from 1024, in order. -/
  dataEnd : Nat := 1024
  deriving Inhabited

abbrev Emit := StateT State (Except String)

def line (s : String) : Emit Unit := modify fun st => { st with lines := st.lines.push s }
def fresh : Emit String := do
  let i := (← get).next
  modify fun s => { s with next := i+1 }
  return s!"%{i}"

def valOf (rhs : String) : Emit String := do
  let v ← fresh
  line s!"  {v} = {rhs}"
  return v

def constOf (n : Nat) (t := "i64") := valOf s!"const {t} #{n}"
def blockId : Emit Nat := do
  let n := (← get).blocks
  modify fun s => { s with blocks := n+1 }
  return n

def term (s : String) : Emit Unit := do
  unless (← get).closed do
    line ("  " ++ s)
    modify fun st => { st with closed := true }

def start (b : Nat) : Emit Unit := do
  term s!"br b{b}"
  line s!"b{b}:"
  modify fun st => { st with closed := false }

def global (bs : Array UInt8) (mut_ := false) (al := 16) : Emit Nat := do
  let i := (← get).globals.size
  let attr := if mut_ then "mut " else ""
  let init := if bs.isEmpty then "zero 1" else "hex \"" ++ hex bs ++ "\""
  modify fun s => { s with
    globals := s.globals.push s!"global {attr}#{i} align {al} {init}"
    dataEnd := Core.alignUp s.dataEnd al + max bs.size 1 }
  return i

def data (bs : Array UInt8) (writable := false) : Emit String := do
  valOf s!"gaddr i64 #{← global bs writable}"

def slot (n al : Nat) : Emit String := do
  let i := (← get).slots
  modify fun s => { s with slots := i+1, decls := s.decls.push s!"slot #{i} size {max n 1} align {al}" }
  valOf s!"slotaddr i64 #{i}"

def typeOf (d : Nat) : Emit VTy := do
  let some t := (← get).types[d]? | throw s!"unknown local {d}"
  return t

def put (d : Nat) (v : String) : Emit Unit := do
  if let some k := (← get).vars[d]? then line s!"  vset #{k} {v}"
  else if let some a := (← get).spilled[d]? then line s!"  store {v}, {a}"
  else modify fun s => { s with temps := s.temps.insert d v }

def operand : Operand → Emit String
  | .imm w n => constOf n (toString w)
  | .local d => do
    if let some k := (← get).vars[d]? then valOf s!"vget {ty (← typeOf d)} #{k}"
    else if let some a := (← get).spilled[d]? then valOf s!"load {ty (← typeOf d)} {a}"
    else
      let some v := (← get).temps[d]? | throw s!"undefined local {d}"
      return v

def opTy : Operand → Emit String
  | .imm w _ => pure (toString w)
  | .local d => do return ty (← typeOf d)

def cast (op src dst v : String) : Emit String :=
  if src == dst then pure v else valOf s!"{op} {dst} {v}"

def extend (v : Operand) : Emit String := do cast "zext" (← opTy v) "i64" (← operand v)
def condOf (v : Operand) : Emit String := do
  let t ← opTy v
  if t == "i1" then operand v else valOf s!"icmp i1 ne {← operand v}, {← constOf 0 t}"

def addr (a : Addr) : Emit String := do
  let mut p ← operand a.base
  if let some i := a.index then
    let mut x ← extend i
    if a.scale != 1 then x ← valOf s!"mul i64 {x}, {← constOf a.scale}"
    p ← valOf s!"add i64 {p}, {x}"
  if a.offset != 0 then p ← valOf s!"add i64 {p}, {← constOf (W.w64.wrap a.offset)}"
  return p

def noteCall (name : String) : Emit Unit := do
  if name.startsWith "__rt_" then modify fun s => { s with called := s.called.insert name }

def call (name : String) (args : List String) (result := "i64") : Emit String := do
  noteCall name
  valOf s!"call {result} @{name} {", ".intercalate args}"

def invoke (name : String) (args : List String) : Emit Unit := do
  noteCall name
  line s!"  call @{name} {", ".intercalate args}"

def results (name : String) (args ts : List String) : Emit (List String) := do
  -- The common result-register budget is nine. Large tuples (including
  -- scalarized SIMD groups) use an extra pointer to caller-owned storage.
  if ts.length > 9 then
    let buf ← slot (16*ts.length) 16
    invoke name (buf :: args)
    return ← ts.zipIdx.mapM fun (t,i) => valOf s!"load {t} #{16*i} {buf}"
  let t :: rest := ts | invoke name args; return []
  let v ← call name args t
  let mut vs := [v]
  for (u,k) in rest.zipIdx do
    vs := vs ++ [← valOf s!"res2 {u} #{k+1} {v}"]
  return vs

def symbol (n : String) : Emit String := do
  let some s := (← get).names[n]? | throw s!"unknown function {n}"
  return s

def hostCall (n : String) (args : List String) : Emit (String × List String) := do
  match n with
  | "clever_io_clock_now" => return ("__rt_clock_mono_ns", [])
  | "clever_io_wall_now" => return ("__rt_clock_wall_ns", [])
  | "ioArgCount" => return ("__rt_flow_args", args)
  | "ioArgLen" => return ("__rt_flow_arglen", args)
  | "ioArgByte" => return ("__rt_flow_argbyte", args)
  | "ioEnvLen" => return ("__rt_flow_envlen", args)
  | "ioEnvByte" => return ("__rt_flow_envbyte", args)
  | "clever_io_read" =>
    let [stream, p, len] := args | throw "invalid In.read arguments"
    return ("__rt_read_full", [← valOf s!"load i64 {stream}", p, len])
  | "clever_io_read_some" => return ("__rt_flow_read", args)
  | "clever_io_read_byte" => return ("__rt_flow_read_byte", args)
  | "clever_io_write" => return ("__rt_flow_write", args)
  | "clever_io_println" => return ("__rt_flow_println", args)
  | "clever_io_print_u64" => return ("__rt_flow_print", args)
  | _ => throw s!"unsupported host import {n}"

def trapCode : TrapReason → Nat
  | .overflow => 1 | .divByZero => 2 | .badShift => 3 | .outOfBounds => 4
  | .unreachable => 5 | .unwrap => 6 | .contract => 8 | .measure => 9
  | .outOfMemory => 10 | .overlap => 11 | .recMeasure => 12
  | .deadlock => 13 | .boundary => 14 | .stackOverflow => 15

def assign (d : Nat) (rhs : String) : Emit Unit := do put d (← valOf rhs)
def dest (d : Nat) : Emit String := do return ty (← typeOf d)

-- Flow keeps IEEE bits in integer locals. Cross into the FP register class
-- only around FP operations, canonicalizing NaNs at observable boundaries.
def canonical (w : W) (x : String) : Emit String := do
  let f := FloatPrim.fmtOf w
  let t := toString w
  let mag ← valOf s!"and {w} {x}, {← constOf (w.minBits-1) t}"
  let nan ← valOf s!"icmp i1 ugt {mag}, {← constOf (f.expMax * 2^f.mb) t}"
  valOf s!"select {w} {nan}, {← constOf f.qnan t}, {x}"

def floating (p : FloatPrim) (vs : List String) (t : String) : Emit String := do
  let x :: _ := vs | throw "missing floating-point operand"
  let fp (w : W) := s!"f{w.bits}"
  let bits (v : String) := valOf s!"bitcast {t} {v}"
  let asFP (w : W) (v : String) := valOf s!"bitcast {fp w} {v}"
  match p.exact with
  | .fromBits _ | .relabel _ => return x
  | .toBits w => canonical w x
  | .ofInt sg src dst =>
    let op := if sg then "sitofp" else "uitofp"
    let a ← if src.bits < 32 then cast (if sg then "sext" else "zext") (toString src) "i32" x else pure x
    bits (← valOf s!"{op} {fp dst} {a}")
  | .cvt src dst =>
    let op := if src == .w32 then "fpext" else "fptrunc"
    bits (← valOf s!"{op} {fp dst} {← asFP src x}")
  | .cmp op w =>
    let cc := if op == .eq || op == .ne then op.name else "s" ++ op.name
    let c ← valOf s!"fcmp i1 {cc} {", ".intercalate (← vs.mapM (asFP w))}"
    cast "zext" "i1" t c
  | .toIntOk sg src dst =>
    let f := FloatPrim.fmtOf src
    let bound := 2 ^ (dst.bits - (if sg then 1 else 0))
    let hi ← constOf (SoftFloat.ofInt f false bound) (fp src)
    -- When MIN-1 rounds to MIN, MIN itself is the first admissible FP value.
    let exact := sg && SoftFloat.ofInt f true (bound+1) == SoftFloat.ofInt f true bound
    let lo ← constOf (SoftFloat.ofInt f true (if sg then bound+1 else 1)) (fp src)
    let a ← asFP src x
    let left ← valOf s!"fcmp i1 {if exact then "sge" else "sgt"} {a}, {lo}"
    let right ← valOf s!"fcmp i1 slt {a}, {hi}"
    cast "zext" "i1" t (← valOf s!"and i1 {left}, {right}")
  | .toInt sg src dst =>
    -- SSE has only signed 64-bit conversion. Translate the upper half
    -- exactly by 2^63 and restore that bit after the signed conversion.
    if !sg && dst == .w64 then
      let a ← asFP src x
      let half ← constOf (SoftFloat.ofInt (FloatPrim.fmtOf src) false (2^63)) (fp src)
      let upper ← valOf s!"fcmp i1 sge {a}, {half}"
      let delta ← valOf s!"fsub {fp src} {a}, {half}"
      let biased ← valOf s!"bitcast {src} {delta}"
      let raw ← valOf s!"select {src} {upper}, {biased}, {x}"
      let lo ← asFP src raw
      let sign ← valOf s!"select i64 {upper}, {← constOf (2^63)}, {← constOf 0}"
      return ← valOf s!"xor i64 {← valOf s!"fptosi i64 {lo}"}, {sign}"
    let op := if sg then "fptosi" else "fptoui"
    let u := if dst.bits < 32 then "i32" else toString dst
    cast "trunc" u t (← valOf s!"{op} {u} {← asFP src x}")
  | .rsqrt w =>
    let root ← valOf s!"fsqrt {fp w} {← asFP w x}"
    let one ← constOf (SoftFloat.ofInt (FloatPrim.fmtOf w) false 1) (fp w)
    bits (← valOf s!"fdiv {fp w} {one}, {root}")
  | .add w | .sub w | .mul w | .div w | .neg w | .abs w | .sqrt w | .fma w =>
    if p.exact matches .fma _ then
      if let some f := (← get).fma w then return ← call f vs t
    let op := match p.exact with
      | .add _ => "fadd" | .sub _ => "fsub" | .mul _ => "fmul" | .div _ => "fdiv"
      | .neg _ => "fneg" | .abs _ => "fabs" | .sqrt _ => "fsqrt" | _ => "fma"
    bits (← valOf s!"{op} {fp w} {", ".intercalate (← vs.mapM (asFP w))}")
  | .fast _ => throw "unexpected nested fast float"

/-- Lower lane permutations to byte tables. A missing lane reads zero, so
the two tables have disjoint support and natwasm folds their OR to one shuffle. -/
private def byteTable (a : String) (width base : Nat) (idx : List Nat) : Emit String := do
  let bytes := idx.flatMap fun i => (List.range width).map fun j =>
    let k := i * width + j
    if base ≤ k && k < base + 16 then k - base else 255
  let word (xs : List Nat) := xs.foldr (fun x acc => x + 256 * acc) 0
  let lo ← constOf (word (bytes.take 8))
  let hi ← constOf (word (bytes.drop 8))
  let pair ← valOf s!"insert v2i64 #1 {← valOf s!"splat v2i64 {lo}"}, {hi}"
  let mask ← valOf s!"bitcast v16i8 {pair}"
  let src ← if width == 1 then pure a else valOf s!"bitcast v16i8 {a}"
  valOf s!"vtbl1 v16i8 {src}, {mask}"

def prim (ds : List Nat) (p : Prim) (xs : List Operand) : Emit Unit := do
  let vs ← xs.mapM operand
  let d :: _ := ds | throw s!"empty primitive {p.name}"
  let t ← dest d
  let args := ", ".intercalate vs
  match p, ds, vs with
  | .float f, _, _ => put d (← floating f vs t)
  | .ct .ctBool, _, [v] => put d (← cast "zext" (← opTy xs.head!) "i64" v)
  | .ct (.declassify _), _, [v] => put d v
  | .scalar (.addCarry _), [lo,hi], _ | .scalar (.subBorrow _), [lo,hi], _ =>
    let op := if p.name == "addCarry" then "adc" else "sbc"
    let [a,b,cin] := vs | throw "carry arity"
    let carry ← cast "zext" (← opTy xs.getLast!) t cin
    let v ← valOf s!"{op} {t} {a}, {b}, {carry}"
    let c ← valOf s!"{op}o i1 {a}, {b}, {carry}"
    put lo v
    put hi (← cast "zext" "i1" (← dest hi) c)
  | .scalar (.byteSwap _), _, _ => assign d s!"bswap {t} {args}"
  | .scalar (.clz _), _, _ | .scalar (.ctz _), _, _ | .scalar (.select _), _, _ =>
    assign d s!"{p.name} {t} {args}"
  | .scalar (.expect _), _, [a] => put d a
  | .vec (.cast ..), _, [a] => assign d s!"bitcast {t} {a}"
  | .vec (.shift op l _ k), _, [a] =>
    let code := match op with
      | .shl => "shl" | .shr => "lshr" | .sar => "ashr" | .rotl => "rotl" | .rotr => "rotr"
    assign d s!"{code} {t} {a}, {← constOf k s!"i{l.bits}"}"
  | .vec (.shuffle l _ idx), _, [a] =>
    let v ← byteTable a (l.bits / 8) 0 idx
    if t == "v16i8" then put d v else assign d s!"bitcast {t} {v}"
  | .vec (.shuffle2 l _ idx), _, [a,b] =>
    let x ← byteTable a (l.bits / 8) 0 idx
    let y ← byteTable b (l.bits / 8) 16 idx
    let v ← valOf s!"or v16i8 {x}, {y}"
    if t == "v16i8" then put d v else assign d s!"bitcast {t} {v}"
  | .vec .tbl16, _, _ | .vec (.lookup 16 16), _, _ => assign d s!"vtbl1 {t} {args}"
  | .vec (.splat ..), _, _ => assign d s!"splat {t} {args}"
  | .vec (.lane _ _ k), _, _ => assign d s!"extract {t} #{k} {args}"
  | .vec (.withLane _ _ k), _, _ => assign d s!"insert {t} #{k} {args}"
  | .vec (.cons ..), _, a :: rest =>
    let mut v ← valOf s!"splat {t} {a}"
    for (x,k) in rest.zipIdx do v ← valOf s!"insert {t} #{k+1} {v}, {x}"
    put d v
  | .vec (.bin op ..), _, [a,b] =>
    let code ← match op with
      | .add => pure "add" | .sub => pure "sub" | .mul => pure "mul"
      | .and => pure "and" | .or => pure "or" | .xor => pure "xor"
      | .eq => pure "vcmpeq" | .lt => pure "vcmhi" | .ltS => pure "vcmgt"
      | _ => throw "unsupported SIMD operation"
    let operands := if op == .lt || op == .ltS then s!"{b}, {a}" else args
    assign d s!"{code} {t} {operands}"
  | _, _, _ => throw s!"unsupported primitive {p.name}"

/-- What a host passed for a `Bool` (0 or 1, else the trap `boundary`) or a narrow integer (its
low bits), as an `i32`. -/
def checkHost (fix : Legalize.HostFix) (v : String) : Emit String := do
  match fix with
  | .bool =>
    line s!"  trapif #{trapCode .boundary} {← valOf s!"icmp i1 ugt {v}, {← constOf 1 "i32"}"}"
    return v
  | .mask m => valOf s!"and i32 {v}, {← constOf m "i32"}"

/-- The type a value of type `t` has at the wasm boundary: pointers and narrow integers are `i32`. -/
def hostTy : VTy → String
  | .ptr => "i32"
  | .bv w => if w.bits < 32 then "i32" else toString w
  | t => ty t

/-- A call of the host function `n` as a wasm import, with the ABI of `clever wasm`. -/
def importCall (n : String) (imp : HostImport) (ds : List Nat) (xs : List Operand) : Emit Unit := do
  let args ← (xs.zip imp.params).mapM fun (x, t) => do
    if t == .ptr then cast "trunc" "i64" "i32" (← extend x)
    else cast "zext" (← opTy x) (hostTy t) (← operand x)
  let vs ← results n args (imp.results.map hostTy)
  for ((d, v), k) in (ds.zip vs).zipIdx do
    let v ← match imp.fixes.find? (·.1 == k) with
      | some (_, fix) => checkHost fix v
      | none => pure v
    let src := ((imp.results[k]?).map hostTy).getD "i64"
    let dst ← dest d
    put d (← cast (if dst == "i64" then "zext" else "trunc") src dst v)

def label (l : String) : Emit Nat := do
  let some b := (← get).labels[l]? | throw s!"unbound label {l}"
  return b

partial def body (is : List Inst) : Emit Unit := do
  for i in is do
    if (← get).closed then break
    match i with
    | .bin d op w a b =>
      let x ← operand a
      let y ← operand b
      if (op == .uge || op == .sge) && !(← get).vars.contains d && !(← get).spilled.contains d then
        let cc := if op == .uge then "ult" else "slt"
        modify fun s => { s with inverted := s.inverted.insert d (cc,x,y) }
      if op.isComparison then
        let c ← valOf s!"icmp i1 {op.mnemonic} {x}, {y}"
        put d (← cast "zext" "i1" (← dest d) c)
      else if op == .mulhiU || op == .mulhiS then
        let signed := op == .mulhiS
        if w == .w64 then
          assign d s!"{if signed then "smulh" else "umulh"} i64 {x}, {y}"
        else
          let ext := if signed then "sext" else "zext"
          let m ← valOf s!"mul i64 {← cast ext (toString w) "i64" x}, {← cast ext (toString w) "i64" y}"
          assign d s!"trunc {w} {← valOf s!"lshr i64 {m}, {← constOf w.bits}"}"
      else assign d s!"{op.mnemonic} {w} {x}, {y}"
    | .mov d a => put d (← operand a)
    | .not d w a => assign d s!"xor {w} {← operand a}, {← constOf w.mask (toString w)}"
    | .zext d f t a => put d (← cast "zext" (toString f) (toString t) (← operand a))
    | .sext d f t a => put d (← cast "sext" (toString f) (toString t) (← operand a))
    | .trunc d f t a => put d (← cast "trunc" (toString f) (toString t) (← operand a))
    | .select d _ c a b => assign d s!"select {← dest d} {← condOf c}, {← operand a}, {← operand b}"
    | .alloca d n al =>
      let p ← slot n al
      put d p
      discard <| call "__rt_memset" [p, ← constOf 0, ← constOf n]
    | .dataAddr d n =>
      let some k := (← get).segments[n]? | throw s!"unknown segment {n}"
      assign d s!"gaddr i64 #{k}"
    | .addr d a => put d (← addr a)
    | .load d w a =>
      let t := if w == .w1 then "i8" else toString w
      let bits := if w == .w1 then 8 else w.bits
      -- NatIR keeps a bound only below 2^56 (and below the type's range, else it says nothing)
      let bound := match (← get).bounds[d]? with
        | some hi => if 0 < hi && hi < 2 ^ (min bits 56) then s!" @load_bound {hi}" else ""
        | none => ""
      let x ← valOf s!"load {t} #{W.w64.wrap a.offset} {← addr { a with offset := 0 }}{bound}"
      put d (← cast (if (← dest d) == "i1" then "trunc" else "zext") t (← dest d) x)
    | .store w a v =>
      let t := if w == .w1 then "i8" else toString w
      let x ← cast (if (← opTy v) == "i1" then "zext" else "trunc") (← opTy v) t (← operand v)
      line s!"  store #{W.w64.wrap a.offset} {x}, {← addr { a with offset := 0 }}"
    | .memcpy a b n => discard <| call "__rt_memmove" [← addr a, ← addr b, ← constOf n]
    | .memset a b n => discard <| call "__rt_memset" [← addr a, ← constOf b, ← constOf n]
    | .copyBytes a b n => discard <| call "__rt_memcpy" [← addr a, ← addr b, ← extend n]
    | .fillBytes a b n => discard <| call "__rt_memset" [← addr a, ← extend b, ← extend n]
    | .prim ds p xs => prim ds p xs
    | .vload d _ _ a => assign d s!"load {← dest d} #{W.w64.wrap a.offset} {← addr { a with offset := 0 }}"
    | .vstore _ _ a v => line s!"  store #{W.w64.wrap a.offset} {← operand v}, {← addr { a with offset := 0 }}"
    | .par n ctx count => invoke (← symbol n) [← operand ctx, ← constOf 0, ← operand count]
    | .call kind ds n xs =>
      if kind == .extern then
        if let some host := (← get).host then
          let some imp := host[n]? | throw s!"undeclared host function {n}"
          importCall n imp ds xs
          continue
      let args ← xs.mapM operand
      let (name, args) ← if kind == .direct then do pure (← symbol n, args) else hostCall n args
      let vs ← results name args (← ds.mapM dest)
      for (d,v) in ds.zip vs do
        if name == "__rt_read_full" then
          -- Unlike __rt_flow_read, the full read returns -errno on failure.
          let failed ← valOf s!"icmp i1 ugt {v}, {← constOf (2^64 - 4096)}"
          assign d s!"select i64 {failed}, {← constOf 0}, {v}"
        else put d v
    | .trap r _ => term s!"trap #{trapCode r}"
    | .block l xs | .loop l xs =>
      let b ← blockId
      modify fun s => { s with labels := s.labels.insert l b }
      if let .loop .. := i then start b
      body xs
      if let .block .. := i then start b
    | .ite c [.trap r _] [] => line s!"  trapif #{trapCode r} {← condOf c}"
    | .ite c [] [.trap r _] =>
      line s!"  trapif #{trapCode r} {← valOf s!"xor i1 {← condOf c}, {← constOf 1 "i1"}"}"
    | .ite c t e =>
      let a ← blockId
      let b ← blockId
      let j ← blockId
      term s!"cbr {← condOf c}, b{a}, b{b}"
      start a
      body t
      term s!"br b{j}"
      start b
      body e
      start j
    | .switch c w arms defBody =>
      let sv ← operand c
      let j ← blockId
      for (ks, armBody) in arms do
        let armBlk ← blockId
        for k in ks do
          let nxt ← blockId
          let cmp ← valOf s!"icmp i1 eq {sv}, {← constOf k (toString w)}"
          term s!"cbr {cmp}, b{armBlk}, b{nxt}"
          start nxt
        let skipBlk ← blockId
        term s!"br b{skipBlk}"
        start armBlk
        body armBody
        term s!"br b{j}"
        start skipBlk
      body defBody
      term s!"br b{j}"
      start j
    | .br l => term s!"br b{← label l}"
    | .brIf c l =>
      let b ← blockId
      -- Canonical counted loop: i < n enters the body, false exits.
      -- Keep the original comparison if it has other uses (DCE otherwise).
      let inversions := (← get).inverted
      let inv := match c with
        | .local d => inversions[d]?
        | _ => none
      if let some (cc,x,y) := inv then
        term s!"cbr {← valOf s!"icmp i1 {cc} {x}, {y}"}, b{b}, b{← label l}"
      else term s!"cbr {← condOf c}, b{← label l}, b{b}"
      start b
    | .ret xs =>
      if let some buf := (← get).indirect then
        for (v,k) in xs.zipIdx do line s!"  store #{16*k} {← operand v}, {buf}"
        term "ret"
      else term ("ret " ++ ", ".intercalate (← xs.mapM operand))
    | .halloc d n _ | .hrealloc d none n => put d (← call "__rt_flow_alloc" [← extend n])
    | .hfree p => invoke "__rt_flow_free" [← operand p]
    | .hrealloc d (some p) n => put d (← call "__rt_flow_resize" [← operand p, ← extend n])
    | .arenaEnter d => put d (← call "__rt_flow_enter" [] "i32")
    | .arenaExit a => invoke "__rt_flow_exit" [← operand a]
    | .assume c origin =>
      unless Flow.isGhost origin do
        let b ← blockId
        let dead ← blockId
        term s!"cbr {← condOf c}, b{b}, b{dead}"
        start dead
        term "trap #5"
        start b

def function (name : String) (ps rs : List String) (attrs : String) (code : Emit Unit) : Emit String := do
  let st ← get
  set ({ names := st.names, globals := st.globals, segments := st.segments, wide := st.wide, stack := st.stack,
         host := st.host, fma := st.fma, spill := st.spill, called := st.called, dataEnd := st.dataEnd } : State)
  line "b0:"
  code
  term (if rs.isEmpty then "ret" else "trap #5")
  let ret := match rs with
    | [] => "void" | [r] => r | _ => "(" ++ ", ".intercalate rs ++ ")"
  let s ← get
  let header := s!"fun @{name}({", ".intercalate ps}): {ret}{attrs} " ++ "{"
  return "\n".intercalate ([header] ++ s.decls.toList ++ s.lines.toList ++ ["}\n"])

/-- Split a guarded, single-write Buf loop at its first iteration. Reserve
preserves length and returns a unique handle. The loop can only write scalar
payload, so the handle, reference count and lengths stay invariant. Keep the
zero-trip exit ahead of ALL memory traffic, including the COW slow path. -/
private def uniqueLoop? (params mutableIds : List Nat) (iv : Nat) (exit back : String)
    (xs : List Inst) : Option (List Inst) := do
  let [.bin test .uge .w64 (.local i) n, .brIf (.local cond) out] := xs.take 2 | none
  guard (iv == i && cond == test && out == exit)
  let cow := (xs.drop 2).take 5
  let [.load h .w64 cell, .load rc .w64 r, .load len .w64 l,
       .bin eq .eq .w64 (.local rc') (.imm .w64 1),
       .ite (.local ok) [.mov dst (.local h')]
         [.call .direct [res] "clv$buf$reserve" [.local src, .local size, .imm _ _, .imm _ _],
          .store .w64 saved (.local v)]] := cow | none
  let .local p := cell.base | none
  guard (params.contains p && cell == {base := .local p} && saved == cell &&
    r == {base := .local h} && l == {base := .local h, offset := 8} &&
    rc == rc' && eq == ok && dst == res && res == v && h == src && h == h' && len == size)
  let tail := xs.drop 7
  let [.store _ a _, .bin inc .add .w64 (.local j) (.imm .w64 1), .br toBack] :=
    tail.drop (tail.length - 3) | none
  guard (toBack == back && iv == j && iv == inc && a.base == .local dst && a.offset == 32)
  let mid := tail.take (tail.length - 3)
  -- The checks and address arithmetic below must define single-assignment
  -- temporaries. The only loop-carried state is the induction variable.
  guard (!(writes mid).any mutableIds.contains)
  let changed := writes xs
  let invariant := fun (op : Operand) => match op with
    | .imm .. => true
    | .local d => !changed.contains d
  guard (invariant n && !changed.contains p && !(writes mid).contains iv &&
    !(writes mid).contains dst && ![h,rc,len,eq].any (reads tail).contains)
  -- Re-load through the cell after reserve. This gives dependence analysis
  -- the same pointer for payload reads and writes on both incoming edges.
  let mut pre := xs.take 2 ++ cow ++ [.load dst .w64 cell]
  let mut inner := xs.take 2
  let mut handles := [dst]
  let mut lengths : List Nat := []
  let mut offsets : List (Nat × Operand) := []
  let mut pending := none
  for inst in mid do
    if let some (testId, index, bound) := pending then
      let .ite (.local c) [.trap .outOfBounds site] [] := inst | none
      guard (c == testId && lengths.contains bound && (reads tail).count c == 1)
      let trap := Inst.ite (.local c) [.trap .outOfBounds site] []
      if index == iv then
        pre := pre ++ [.bin c .ugt .w64 n (.local bound), trap]
      else
        -- For [off, off+n), test by subtraction, never by wrapping off+n.
        -- Any failure reaches the same bounds trap before observable effects.
        let some off := offsets.lookup index | none
        pre := pre ++ [.bin c .ugt .w64 off (.local bound), trap,
          .bin index .sub .w64 (.local bound) off, .bin c .ugt .w64 n (.local index), trap]
      pending := none
      continue
    match inst with
    | .load d .w64 addr =>
      if let .local base := addr.base then
        if addr.index.isNone && addr.offset == 0 && params.contains base && invariant addr.base then
          handles := d :: handles
          pre := pre ++ [inst]
          continue
        if addr.index.isNone && addr.offset == 8 && handles.contains base then
          lengths := d :: lengths
          pre := pre ++ [inst]
          continue
    | .bin c .uge .w64 (.local idx) (.local b) =>
      pending := some (c, idx, b)
      continue
    | .bin d .add .w64 off (.local k) =>
      if k == iv && invariant off then offsets := (d,off) :: offsets
    | .bin .. | .not .. | .zext .. | .trunc .. | .sext .. | .select .. | .prim .. | .load .. => pure ()
    | _ => none
    inner := inner ++ [inst]
  guard pending.isNone
  return pre ++ [.loop back (inner ++ tail.drop (tail.length - 3))]

private partial def uniqueLoops (params mutableIds : List Nat) (xs : List Inst) : List Inst := Id.run do
  let mut prev := none
  let mut result := #[]
  for inst in xs do
    let next := match inst with
      | .block exit ys =>
        let opt := do
          let some iv := prev | none
          let [.loop back zs] := ys | none
          uniqueLoop? params mutableIds iv exit back zs
        Inst.block exit (match opt with | some zs => zs | none => uniqueLoops params mutableIds ys)
      | .loop l ys => .loop l (uniqueLoops params mutableIds ys)
      | .ite c a b => .ite c (uniqueLoops params mutableIds a) (uniqueLoops params mutableIds b)
      | other => other
    result := result.push next
    prev := match inst with
      | .mov i (.imm .w64 0) => some i
      | _ => prev.filter fun d => !(writes [inst]).contains d
  return result.toList

/-- The per-parameter borrow facts of `f` (Flow's `readOnly`, `aliased`, `extents`) as NatIR
header attributes, so that one aliased parameter (the function's `mayalias`) does not erase what
is known of the others: `@param_ro #K` (never written through), `@param_noalias #K` (no other
pointer of the call reaches its memory) and `@param_extent #K count (N | param J) stride S`.
Only stable (never reassigned) pointer parameters get them; `first` is the NatIR index of
`f.params[0]` (1 behind a hidden result buffer). -/
def paramFacts (f : Func) (first : Nat) : String := Id.run do
  let stable (id : LocalId) := (f.findLocal? id).any fun l => !l.mutable && l.ty == .ptr
  let index (id : LocalId) : Option Nat := (f.params.idxOf? id).map (· + first)
  let mut out := ""
  for (id, k) in f.params.zipIdx do
    if stable id then
      if f.readOnly.contains id then out := out ++ s!" @param_ro #{k + first}"
      if !f.aliased.contains id then out := out ++ s!" @param_noalias #{k + first}"
  let mut seen : List LocalId := []
  for (id, count, stride) in f.extents do
    let some k := index id | continue
    unless stable id && !seen.contains id && stride < 2 ^ 32 do continue
    let count? : Option String := match count with
      | .imm _ n => if n < 2 ^ 32 then some s!"{n}" else none
      | .local ln =>
        if (f.findLocal? ln).any fun l => !l.mutable && l.ty == .bv .w64 then
          (index ln).map (s!"param {·}")
        else none
    if let some c := count? then
      out := out ++ s!" @param_extent #{k} count {c} stride {stride}"
      seen := id :: seen
  return out

/-- May `natwasm` need very many wasm locals for `f`? It merges the mutable locals at the joins. -/
def manyJoins (f : Func) : Bool :=
  let joins := (GpuKernel.flat f.body).foldl (fun n i => match i with
    | .block .. | .loop .. | .ite .. | .brIf .. | .switch .. => n + 1
    | _ => n) 1
  (f.locals.filter (·.mutable)).length * joins > 20000

def emitFunc (f : Func) (recursive library : Bool) : Emit String := do
  let alias := if f.aliased.isEmpty then "" else " mayalias"
  -- Inlining reserve propagates mayalias from the cold copy path to the
  -- entire caller, hiding disjoint payload accesses from the vectorizer.
  let noinline := f.noinline || f.cold || f.name == Flow.Heap.reserveFn
  let indirect := f.results.length > 9
  let attrs := (if library && f.export_.isSome then " export" else "") ++ alias ++ (if noinline then " noinline" else "") ++
    paramFacts f (if indirect then 1 else 0)
  let ps := (if indirect then ["i64"] else []) ++ f.paramTys.map ty
  function (← symbol f.name) ps (if indirect then [] else f.results.map ty) attrs do
    -- A bound describes the one load that defines a temporary, never a reassigned slot.
    let temp (d : Nat) := (f.findLocal? d).any (!·.mutable)
    modify fun s => { s with bounds := f.loadBounds.foldl (fun m (d, hi) =>
      if !temp d then m else m.insert d (match m[d]? with | some h => min h hi | none => hi)) {} }
    if indirect then
      let p ← valOf "param i64 #0"
      modify fun s => { s with indirect := some p }
    let spill := (← get).spill && manyJoins f
    for l in f.locals do
      modify fun s => { s with types := s.types.insert l.id l.ty }
      if l.mutable && spill then
        let a ← slot 16 16
        modify fun s => { s with spilled := s.spilled.insert l.id a }
      else if l.mutable then
        modify fun s => { s with vars := s.vars.insert l.id s.vars.size, decls := s.decls.push s!"var #{s.vars.size} {ty l.ty}" }
    for (d,i) in f.params.zipIdx do assign d s!"param {← dest d} #{i + (if indirect then 1 else 0)}"
    if recursive then
      if let some (g,limit) := (← get).stack then
        let base ← valOf s!"load i64 {← valOf s!"gaddr i64 #{g}"}"
        let used ← valOf s!"sub i64 {base}, {← slot 8 8}"
        line s!"  trapif #15 {← valOf s!"icmp i1 sgt {used}, {← constOf limit}"}"
    body (if f.aliased.isEmpty then uniqueLoops f.params (f.locals.filter (·.mutable) |>.map (·.id)) f.body else f.body)

def writeText (s : String) : Emit Unit := do
  discard <| call "__rt_write" [← constOf 1, ← data s.toUTF8.data, ← constOf s.utf8ByteSize]

def plus (p : String) (n : Nat) : Emit String := do
  if n == 0 then return p
  valOf s!"add i64 {p}, {← constOf n}"

def load (p : String) (off := 0) (t := "i64") := valOf s!"load {t} #{off} {p}"

open Flow.Interp.Marshal

def scalarType (t : Core.Ty) : Emit String := do
  let some w := scalarW? t | throw s!"expected scalar {t}"
  return if (← get).wide && w.bits < 32 then "i32" else toString w

def printScalar (t : Core.Ty) (v : String) (hi := "") : Emit Unit := do
  let fd ← constOf 1
  if hi != "" then
    invoke (if t matches .sint _ then "__rt_print_i128" else "__rt_print_u128") [fd,v,hi]
    return
  let some w := scalarW? t | throw s!"cannot print {t}"
  match t with
  | .bool => invoke "__rt_print_bool" [fd,v]
  | .uint _ => invoke "__rt_print_u64_raw" [fd, ← cast "zext" (toString w) "i64" v]
  | .sint _ => invoke "__rt_print_i64" [fd, ← cast "sext" (toString w) "i64" v]
  | .float .w32 _ => invoke "__rt_print_f32bits" [fd, ← cast "zext" "i32" "i64" (← canonical .w32 v)]
  | .float .w64 _ => invoke "__rt_print_fbits" [fd,← canonical .w64 v]
  | _ => throw s!"cannot print {t}"

partial def printAt (env : Core.RecordEnv) (t : Core.Ty) (p : String) : Emit Unit := do
  match t with
  | .unit => writeText "()"
  | .array e n => elements e p (← constOf n)
  | .buf e =>
    let h ← load p
    if e == .u8 then invoke "__rt_flow_bytes" [h]
    else
      writeText "Buf"
      elements e (← plus h 32) (← load h 8)
  | .str => invoke "__rt_flow_string" [← load p]
  | .record r =>
    let some d := env.find? r | throw s!"unknown record {r}"
    let name := Core.Value.srcName r
    unless name.startsWith "Tuple$" do writeText name
    fields (d.fields.map (·.ty)) (Core.fieldOffsets env d)
  | .adt n _ =>
    let some d := env.enumDef? t | throw s!"unknown enum {n}"
    if d.variants.any (fun v => v.fields.any (·.boxed)) then
      throw s!"the NatIR call harness cannot render boxed fields of {n}"
    let w := toString (coreW d.tagWidth)
    let tag ← load p 0 w
    let join ← blockId
    for v in d.variants do
      let hit ← blockId
      let miss ← blockId
      let test ← valOf s!"icmp i1 eq {tag}, {← constOf v.discr w}"
      term s!"cbr {test}, b{hit}, b{miss}"
      start hit
      writeText (if n == "Option" || n == "Result" then v.name else Core.Value.srcName n ++ "." ++ v.name)
      unless v.fields.isEmpty do fields (v.fields.map (·.ty)) (Core.variantFieldOffsets env d v)
      term s!"br b{join}"
      start miss
    term "trap #14"
    start join
  | _ =>
    let some w := scalarW? t | throw s!"unsupported result {t}"
    if w == .w128 then printScalar t (← load p) (← load p 8)
    else if w == .w1 then printScalar t (← cast "trunc" "i8" "i1" (← load p 0 "i8"))
    else printScalar t (← load p 0 (toString w))
where
  fields (ts : List Core.Ty) (offs : List Nat) : Emit Unit := do
    writeText "("
    for ((u,o),k) in (ts.zip offs).zipIdx do
      if k > 0 then writeText ", "
      printAt env u (← plus p o)
    writeText ")"
  elements (e : Core.Ty) (ptr len : String) : Emit Unit := do
    let size := Core.Ty.sizeOf env e
    if e.isScalar && size <= 8 then
      let kind := match e with
        | .sint _ => 1 | .bool => 2 | .float .w32 _ => 3 | .float .. => 4 | _ => 0
      invoke "__rt_print_elems" [ptr,len,← constOf size,← constOf kind]
    else
      writeText "["
      let k := (← get).vars.size
      modify fun s => { s with vars := s.vars.insert k k, decls := s.decls.push s!"var #{k} i64" }
      line s!"  vset #{k} {← constOf 0}"
      let head ← blockId
      let step ← blockId
      let sep ← blockId
      let elem ← blockId
      let exit ← blockId
      start head
      let i ← valOf s!"vget i64 #{k}"
      term s!"cbr {← valOf s!"icmp i1 ult {i}, {len}"}, b{step}, b{exit}"
      start step
      term s!"cbr {← valOf s!"icmp i1 eq {i}, {← constOf 0}"}, b{elem}, b{sep}"
      start sep
      writeText ", "
      start elem
      let off ← valOf s!"mul i64 {i}, {← constOf size}"
      printAt env e (← valOf s!"add i64 {ptr}, {off}")
      line s!"  vset #{k} {← plus i 1}"
      term s!"br b{head}"
      start exit
      writeText "]"

/-- Each row starts with the function index, followed by (offset, count) pairs.
Arguments live in a writable image so an &mut invocation can update them in place. -/
def word (n : Nat) : Array UInt8 := (List.range 8).toArray.map fun i => (n >>> (8*i)).toUInt8

def pack (core : Core.Program) (calls : List (String × List String)) (ns : List String) :
    Except String (Array UInt8) := do
  let env := core.recordEnv
  let mut index := #[]
  let mut rows := #[]
  for (fn,args) in calls do
    let some f := core.findFunc? fn | throw s!"unknown function {fn}"
    unless args.length == f.params.length do throw s!"wrong argument count for {fn}"
    let tys := (f.hostSig.map Prod.fst).getD (f.params.map (·.ty))
    index := index ++ word (8*calls.length + rows.size)
    let mut row := word (ns.idxOf fn)
    let mut payload := #[]
    for ((q,u),arg) in (f.params.zip tys).zip args do
      -- Raw boundary fixtures may supply the exact byte image of a plain
      -- enum or record. Never accept fabricated pointers or heap handles.
      let raw := arg.startsWith "raw:"
      if raw && (!f.isExport || !(q.ty matches .adt .. | .record _) || heapAgg env q.ty) then
        throw s!"raw argument requires a plain exported aggregate in {fn}"
      let input := if raw then Core.Ty.array .u8 (Core.Ty.sizeOf env q.ty) else u
      let v ← Driver.parseValue env input (if raw then (arg.drop 4).toString else arg)
      let (t,x,count) := match v with
        | .slice e xs | .buf e xs => (Core.Ty.array e xs.length, Core.Value.array e xs, xs.length)
        | _ => (if raw then input else q.ty,v,0)
      let n := Core.Ty.sizeOf env t
      let bs ← encode env t x (Flow.Interp.zeroBytes n) 0
      row := row ++ word (8+16*args.length+payload.size) ++ word count
      payload := payload ++ bs.data ++ Array.replicate (Core.alignUp (max n 1) 16 - n) 0
    rows := rows ++ row ++ payload
  return index ++ rows

def runCall (core : Core.Program) (m : Flow.Module) (n row : String) : Emit Unit := do
  let some f := core.findFunc? n | throw s!"unknown function {n}"
  let some ff := m.findFunc? n | throw s!"no Flow for {n}"
  let env := core.recordEnv
  let mut args := []
  let mut mutated : List (String × Core.Ty × String × Option String) := []
  if ff.sret then args := [← slot (Core.Ty.sizeOf env f.ret) 16]
  for (q,i) in f.params.zipIdx do
    let p ← valOf s!"add i64 {row}, {← load row (8+16*i)}"
    let len ← load row (16+16*i)
    if let .slice e := q.ty then
      args := args ++ [p,len]
      if q.mode == .refMut then mutated := mutated ++ [(q.name,e,p,some len)]
    else if let .buf e := q.ty then
      let size ← valOf s!"mul i64 {len}, {← constOf (Core.Ty.sizeOf env e)}"
      let h ← call "__rt_flow_alloc" [← plus size 32]
      line s!"  store {← constOf 1}, {h}"
      line s!"  store #8 {len}, {h}"
      line s!"  store #16 {len}, {h}"
      discard <| call "__rt_memcpy" [← plus h 32,p,size]
      if q.mode == .own then args := args ++ [h]
      else
        let cell ← slot 8 8
        line s!"  store {h}, {cell}"
        args := args ++ [cell]
        if q.mode == .refMut then mutated := mutated ++ [(q.name,q.ty,cell,none)]
    else if q.mode == .own && q.ty.isScalar then
      let some w := scalarW? q.ty | throw "expected scalar"
      if w == .w128 then args := args ++ [← load p, ← load p 8]
      else
        let t := if w == .w1 then "i8" else toString w
        let u ← scalarType q.ty
        args := args ++ [← cast (if u == "i1" then "trunc" else "zext") t u (← load p 0 t)]
    else
      args := args ++ [p]
      if q.mode == .refMut then mutated := mutated ++ [(q.name,q.ty,p,none)]
  let vs ← results (← symbol n) args (ff.results.map ty)
  if ff.sret then
    let p :: _ := args | throw s!"missing aggregate result storage for {n}"
    printAt env f.ret p
  else if f.ret.isHeap then
    let cell ← slot 8 8
    let [h] := vs | throw s!"expected one heap handle from {n}"
    line s!"  store {h}, {cell}"
    printAt env (f.hostSig.map (·.2) |>.getD f.ret) cell
  else if f.ret == .unit then writeText "()"
  else
    let tuple := f.ret matches .tuple _
    if tuple then writeText "("
    let mut j := 0
    for (t,i) in f.ret.components.zipIdx do
      if i > 0 then writeText ", "
      let some w := scalarW? t | throw s!"unsupported result {t}"
      let some lo := vs[j]? | throw s!"missing result {j} from {n}"
      if w == .w128 then
        let some hi := vs[j+1]? | throw s!"missing high limb from {n}"
        printScalar t lo hi
        j := j+2
      else
        printScalar t (← cast "trunc" (← scalarType t) (toString w) lo)
        j := j+1
    if tuple then writeText ")"
  for (name,t,p,count) in mutated do
    writeText ("\n" ++ name ++ " = ")
    if let some len := count then printAt.elements env t p len
    else printAt env t p
  invoke "__rt_nl" [← constOf 1]
  term s!"ret {← constOf 0}"

def entry (core : Core.Program) (m : Flow.Module) (calls : Option (List (String × List String))) :
    Emit String := function "main" [] ["i64"] " mayalias" do
  if let some (g,_) := (← get).stack then
    line s!"  store {← slot 8 8}, {← valOf s!"gaddr i64 #{g}"}"
  invoke "__rt_flow_init" [← constOf m.limits.heap]
  if let some cs := calls then
    let ns := (cs.map Prod.fst).eraseDups
    let table ← data (← liftM (pack core cs ns)) true
    let argc ← call "__rt_argc" []
    let arg ← blockId
    let bad ← blockId
    term s!"cbr {← valOf s!"icmp i1 eq {argc}, {← constOf 2}"}, b{arg}, b{bad}"
    start bad
    term s!"ret {← constOf 2}"
    start arg
    let i ← call "__rt_parse_u64" [← call "__rt_argv" [← constOf 1]]
    let ok ← blockId
    term s!"cbr {← valOf s!"icmp i1 ult {i}, {← constOf cs.length}"}, b{ok}, b{bad}"
    start ok
    let pos ← valOf s!"mul i64 {i}, {← constOf 8}"
    let off ← load (← valOf s!"add i64 {table}, {pos}")
    let row ← valOf s!"add i64 {table}, {off}"
    let fn ← load row
    for (n,k) in ns.zipIdx do
      let hit ← blockId
      let miss ← blockId
      term s!"cbr {← valOf s!"icmp i1 eq {fn}, {← constOf k}"}, b{hit}, b{miss}"
      start hit
      runCall core m n row
      start miss
    term "trap #5"
  else
    let some f := core.findFunc? "clever_main" | throw "no main"
    let some ff := m.findFunc? "clever_main" | throw "no Flow main"
    let mut args := []
    for (q,v) in f.params.zip (← liftM (Driver.mainArgs core)) do
      let n := Core.Ty.sizeOf core.recordEnv q.ty
      args := args ++ [← data (Flow.Lower.writeValue core.recordEnv (Array.replicate n 0) 0 v) true]
    let vs ← results (← symbol f.name) args (ff.results.map ty)
    let status ← match vs, ff.results with
      | [x], [t] => cast "zext" (ty t) "i64" x
      | _, _ => constOf 0
    term s!"ret {status}"

def nativeVec (f : Func) (wasm := false) : Bool :=
  let body := GpuKernel.flat f.body
  -- Scalar expansion can eliminate lane traffic when vectors mainly feed
  -- scalar code. Only extend SIMD coverage when packed work pays for it.
  let laneHeavy := wasm && (f.paramTys ++ f.results).any (· matches .vec ..) &&
    (body.foldl (fun score i => match i with
    | .prim _ (.vec (.bin ..)) _ | .prim _ (.vec (.shift ..)) _ => score + 1
    | .prim _ (.vec (.lane ..)) _ | .prim _ (.vec (.withLane ..)) _ => score - 1
    | _ => score) (0 : Int)) < 0
  !laneHeavy && f.locals.all (fun l => match l.ty with
    | .vec w n => w.bits*n == 128
    | _ => true) && body.all fun
      | .select _ (.vec ..) .. | .prim _ (.scalar (.select (.vec ..))) _
      | .prim _ (.ct (.ctSelect (.vec ..))) _ => false
      | .prim _ (.vec v) _ => match v with
        | .splat .. | .cons .. | .lane .. | .withLane .. | .tbl16 | .lookup 16 16 => true
        | .cast .. | .shuffle .. | .shuffle2 .. | .shift .. => wasm
        | .bin op w _ => [.add,.sub,.and,.or,.xor,.lt,.ltS,.eq].contains op ||
            (op == .mul && (w == .w16 || w == .w32))
        | _ => false
      | _ => true

def prepare (m : Flow.Module) (wasm := false) : Except String (Flow.Module × Bool) := do
  let keep := Std.HashSet.ofList ((m.funcs.filter (nativeVec · wasm)).map (·.name))
  -- Vector-valued calls share a calling convention. Scalarize the module
  -- together if a callee or caller with such an edge needs lane expansion.
  let vectorABI := m.funcs.any fun f => (f.paramTys ++ f.results).any (· matches .vec ..)
  let m ← if vectorABI && keep.size != m.funcs.length then Scalarize.run m
          else Scalarize.runSelective m keep.contains
  -- (a constant index of 128 bits reaches its bounds check without a local of that width)
  let wide := m.funcs.any fun f => f.results.contains (.bv .w128) || (f.locals.any fun l => l.ty == .bv .w128) ||
    (GpuKernel.flat f.body).any fun
      | .bin _ _ w .. | .trunc _ w .. | .store w .. | .switch _ w .. => w == .w128
      | _ => false
  if wide then return (← Legalize.legalizeCuda m, true)
  return ({ m with funcs := m.funcs.map (Legalize.expandPrims · true) }, false)

/-- In a closed call harness, some host calls are provably dead. A parameter
is constant only if every entry row and every internal call agrees on the
same literal. The original function still handles all nonconstant arguments.
Do not assume anything about a thunk's implicit arguments. -/
def foldImports (core : Core.Program) (m : Flow.Module) (cs : List (String × List String)) :
    Except String Flow.Module := do
  let mut fs := #[]
  for f in m.funcs do
    let foreign := (GpuKernel.flat f.body).any fun
      | .call .extern _ n _ => !n.startsWith "clever_io_" && !n.startsWith "ioArg" && !n.startsWith "ioEnv"
      | _ => false
    if !foreign then
      fs := fs.push f
      continue
    let mut known : Option (List (Option Operand)) := none
    for caller in m.funcs do
      for inst in GpuKernel.flat caller.body do
        match inst with
        | .call .direct _ n xs =>
          if n == f.name then
            known := merge known (xs.map fun | x@(.imm ..) => some x | _ => none)
        | .par n .. => if n == f.name then known := some []
        | _ => pure ()
    for (n,args) in cs do
      if n != f.name then continue
      let some cf := core.findFunc? n | throw s!"no function {n}"
      let values ← Driver.parseCall core n args
      let mut row := if f.sret then [none] else []
      for (p,v) in cf.params.zip values do
        if p.ty matches .slice _ then row := row ++ [none,none]
        else if p.mode != .own then row := row ++ [none]
        else
          let literal := match v with
            | .bool b => some (Operand.imm .w1 b.toNat)
            | .uint w x | .sint w x | .float w x => some (.imm (coreW w) x)
            | _ => none
          row := row ++ [literal]
      known := merge known row
    let mut values : Std.HashMap Nat Operand := {}
    for (id,x) in f.params.zip (known.getD []) do
      if let some k := x then values := Std.HashMap.insert values id k
    fs := fs.push (Optimize.foldFunc { values } f).1
  return { m with funcs := fs.toList }
where
  merge (old : Option (List (Option Operand))) (xs : List (Option Operand)) :=
    some (match old with
      | none => xs
      | some ys => (ys.zip xs).map fun (a,b) => if a == b then a else none)

/-- `input` with the functions reachable from `roots`, the sequential entry of each par thunk
included. -/
def reachable (input : Flow.Module) (roots : List String) : Flow.Module := Id.run do
  let byName := Std.HashMap.ofList (input.funcs.map fun f => (f.name,f))
  let mut todo := roots
  let mut seen := ({} : Std.HashSet String)
  for _ in [:input.funcs.length+1] do
    if todo.isEmpty then break
    let mut more := []
    for n in todo do
      if seen.contains n then continue
      seen := seen.insert n
      if let some f := byName[n]? then
        for i in GpuKernel.flat f.body do
          match i with
          | .call .direct _ c _ | .par c .. => more := c :: more
          | _ => pure ()
    todo := more
  return { input with funcs := input.funcs.filter fun f => seen.contains f.name }

def emit (core : Core.Program) (input : Flow.Module) (calls : Option (List String)) (exe : Bool) :
    Except String String := do
  let cs := calls.map fun lines => lines.filterMap fun s =>
    match (s.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "") with
    | [] => none
    | fn :: args => some (fn, args)
  let hasMain := (core.findFunc? "clever_main").isSome
  if cs.isNone && (exe || hasMain) then Driver.exeMainCheck core
  -- The prelude includes capability methods even in pure programs. Only lower
  -- reachable definitions, including the sequential entry of each par thunk.
  let roots := match cs with
    | some calls => calls.map Prod.fst
    | none => if hasMain then ["clever_main"] else input.exports.map (·.2.name)
  let live := reachable input roots
  let live ← if let some rows := cs then foldImports core live rows else pure live
  let (m, wide) ← prepare live
  let code : Emit String := do
    for d in m.datas do
      let i ← global d.bytes false d.align
      modify fun s => { s with segments := s.segments.insert d.name i }
    for (f,k) in m.funcs.zipIdx do
      let n := s!"f{k}_" ++ (f.name.map fun c => if c.isAlphanum && c.toNat < 128 then c else '_')
      let n := if cs.isNone && !hasMain then f.export_.getD n else n
      modify fun s => { s with names := s.names.insert f.name n }
    let recs := CallGraph.recursive m
    unless recs.isEmpty do
      let g ← global (word 0) true
      modify fun s => { s with stack := some (g, m.limits.stack) }
    let mut fs := #[]
    for f in m.funcs do
      try fs := fs.push (← emitFunc f (recs.contains f.name) (cs.isNone && !hasMain))
      catch e => throw s!"NatIR in {f.name}: {e}"
    if cs.isSome || hasMain then fs := fs.push (← entry core m cs)
    return "\n".intercalate ((← get).globals.toList ++ fs.toList)
  return (← code.run { wide }).1

/-! ## `clever wasm --nat`

The same translation for wasm32, for `natwasm` (`lib/nat/src/wasm`). A module has the ABI of the
other routes of `clever wasm` (`Backend.C.emitCWith .wasm32`): pointers and narrow integers are
`i32` at the boundary, a `U128` is two `i64`, `Bool`s from the host are checked, the host
functions are imports of `env`. `natwasm` keeps pointers in `i64` inside, so each export is a
wrapper that converts.

The runtime below takes the place of `rt/natrt.clvr`, whose heap needs system calls. Its heap is
that of `runtime/clever_heap.h` on wasm32: free lists of powers of two over memory it grows
itself, so that what a host puts above `__heap_base` before a call is never reused, and the
accounting of `@limits(heap = ..)` in logical bytes. -/

/-- The runtime of a wasm module: `(name, the runtime functions it calls, text)`. `$G` is the
global of its state: bytes charged (0), limit (8), current arena (16), the fresh region (24, 32),
free lists by size class (64 + 8k). A block is `[size][arena][next][class]` and its payload, whose
address is a multiple of 16. -/
def wasmRuntime : List (String × List String × String) := [
  ("__rt_memset", [], "fun @__rt_memset(i64, i64, i64): i64 mayalias {
var #0 i64
b0:
  %0 = param i64 #0
  %1 = param i64 #1
  %2 = param i64 #2
  %3 = const i64 #255
  %4 = and i64 %1, %3
  %5 = const i64 #0x0101010101010101
  %6 = mul i64 %4, %5
  %7 = const i64 #0
  vset #0 %7
  %8 = const i64 #8
  %9 = const i64 #1
  br b1
b1:
  %10 = vget i64 #0
  %11 = sub i64 %2, %10
  %12 = icmp i1 uge %11, %8
  cbr %12, b2, b3
b2:
  %13 = vget i64 #0
  %14 = add i64 %0, %13
  store %6, %14
  %15 = add i64 %13, %8
  vset #0 %15
  br b1
b3:
  %16 = vget i64 #0
  %17 = icmp i1 ult %16, %2
  cbr %17, b4, b5
b4:
  %18 = vget i64 #0
  %19 = add i64 %0, %18
  %20 = trunc i8 %6
  store %20, %19
  %21 = add i64 %18, %9
  vset #0 %21
  br b3
b5:
  ret %0
}
"),
  ("__rt_memcpy", [], "fun @__rt_memcpy(i64, i64, i64): i64 mayalias {
var #0 i64
b0:
  %0 = param i64 #0
  %1 = param i64 #1
  %2 = param i64 #2
  %3 = const i64 #0
  vset #0 %3
  %4 = const i64 #8
  %5 = const i64 #1
  br b1
b1:
  %6 = vget i64 #0
  %7 = sub i64 %2, %6
  %8 = icmp i1 uge %7, %4
  cbr %8, b2, b3
b2:
  %9 = vget i64 #0
  %10 = add i64 %1, %9
  %11 = load i64 %10
  %12 = add i64 %0, %9
  store %11, %12
  %13 = add i64 %9, %4
  vset #0 %13
  br b1
b3:
  %14 = vget i64 #0
  %15 = icmp i1 ult %14, %2
  cbr %15, b4, b5
b4:
  %16 = vget i64 #0
  %17 = add i64 %1, %16
  %18 = load i8 %17
  %19 = add i64 %0, %16
  store %18, %19
  %20 = add i64 %16, %5
  vset #0 %20
  br b3
b5:
  ret %0
}
"),
  ("__rt_memmove", ["__rt_memcpy"], "fun @__rt_memmove(i64, i64, i64): i64 mayalias {
var #0 i64
b0:
  %0 = param i64 #0
  %1 = param i64 #1
  %2 = param i64 #2
  %3 = sub i64 %0, %1
  %4 = icmp i1 uge %3, %2
  cbr %4, b1, b2
b1:
  %5 = call i64 @__rt_memcpy %0, %1, %2
  ret %5
b2:
  vset #0 %2
  %6 = const i64 #8
  %7 = const i64 #1
  %8 = const i64 #0
  br b3
b3:
  %9 = vget i64 #0
  %10 = icmp i1 uge %9, %6
  cbr %10, b4, b5
b4:
  %11 = vget i64 #0
  %12 = sub i64 %11, %6
  %13 = add i64 %1, %12
  %14 = load i64 %13
  %15 = add i64 %0, %12
  store %14, %15
  vset #0 %12
  br b3
b5:
  %16 = vget i64 #0
  %17 = icmp i1 ne %16, %8
  cbr %17, b6, b7
b6:
  %18 = vget i64 #0
  %19 = sub i64 %18, %7
  %20 = add i64 %1, %19
  %21 = load i8 %20
  %22 = add i64 %0, %19
  store %21, %22
  vset #0 %19
  br b5
b7:
  ret %0
}
"),
  -- a block for `n` payload bytes, which are zero; not counted
  ("__rt_block", ["__rt_memset"], "fun @__wasm_memory_size(): i32
fun @__wasm_memory_grow(i32): i32
fun @__rt_block(i64): i64 noinline mayalias {
b0:
  %0 = param i64 #0
  %1 = const i64 #32
  %2 = add i64 %0, %1
  %3 = const i64 #1
  %4 = sub i64 %2, %3
  %5 = clz i64 %4
  %6 = const i64 #64
  %7 = sub i64 %6, %5
  %8 = icmp i1 uge %7, %1
  trapif #10 %8
  %9 = gaddr i64 #$G
  %10 = const i64 #3
  %11 = shl i64 %7, %10
  %12 = add i64 %9, %11
  %13 = load i64 #64 %12
  %14 = const i64 #0
  %15 = icmp i1 ne %13, %14
  cbr %15, b1, b2
b1:
  %16 = load i64 #16 %13
  store #64 %16, %12
  %17 = add i64 %13, %1
  %18 = call i64 @__rt_memset %17, %14, %0
  ret %13
b2:
  %19 = shl i64 %3, %7
  %20 = load i64 #24 %9
  %21 = load i64 #32 %9
  %22 = sub i64 %21, %20
  %23 = icmp i1 ult %22, %19
  cbr %23, b3, b6
b3:
  %24 = call i32 @__wasm_memory_size
  %25 = zext i64 %24
  %26 = const i64 #16
  %27 = shl i64 %25, %26
  %28 = icmp i1 ne %27, %21
  cbr %28, b4, b5
b4:
  store #24 %27, %9
  br b5
b5:
  %29 = load i64 #24 %9
  %30 = sub i64 %27, %29
  %31 = sub i64 %19, %30
  %32 = const i64 #65535
  %33 = add i64 %31, %32
  %34 = lshr i64 %33, %26
  %35 = trunc i32 %34
  %36 = call i32 @__wasm_memory_grow %35
  %37 = const i32 #0xffffffff
  %38 = icmp i1 eq %36, %37
  trapif #10 %38
  %39 = shl i64 %34, %26
  %40 = add i64 %27, %39
  store #32 %40, %9
  br b6
b6:
  %41 = load i64 #24 %9
  %42 = add i64 %41, %19
  store #24 %42, %9
  store #24 %7, %41
  ret %41
}
"),
  ("__rt_unblock", [], "fun @__rt_unblock(i64): void mayalias {
b0:
  %0 = param i64 #0
  %1 = gaddr i64 #$G
  %2 = load i64 #24 %0
  %3 = const i64 #3
  %4 = shl i64 %2, %3
  %5 = add i64 %1, %4
  %6 = load i64 #64 %5
  store #16 %6, %0
  store #64 %0, %5
  ret
}
"),
  ("__rt_flow_new", ["__rt_block"], "fun @__rt_flow_new(i64, i64): i64 noinline mayalias {
b0:
  %0 = param i64 #0
  %1 = param i64 #1
  %2 = gaddr i64 #$G
  %3 = load i64 #8 %2
  %4 = load i64 %2
  %5 = sub i64 %3, %4
  %6 = icmp i1 ugt %0, %5
  trapif #10 %6
  %7 = const i64 #31
  %8 = add i64 %0, %7
  %9 = const i64 #-16
  %10 = and i64 %8, %9
  %11 = icmp i1 ugt %10, %5
  trapif #10 %11
  %12 = add i64 %4, %10
  store %12, %2
  %13 = call i64 @__rt_block %0
  store %0, %13
  store #8 %1, %13
  %14 = const i64 #0
  %15 = icmp i1 ne %1, %14
  cbr %15, b1, b2
b1:
  %16 = load i64 #48 %1
  store #16 %16, %13
  store #48 %13, %1
  br b2
b2:
  %17 = const i64 #32
  %18 = add i64 %13, %17
  ret %18
}
"),
  ("__rt_flow_alloc", ["__rt_flow_new"], "fun @__rt_flow_alloc(i64): i64 mayalias {
b0:
  %0 = param i64 #0
  %1 = gaddr i64 #$G
  %2 = load i64 #16 %1
  %3 = call i64 @__rt_flow_new %0, %2
  ret %3
}
"),
  ("__rt_flow_release", ["__rt_unblock"], "fun @__rt_flow_release(i64): void mayalias {
b0:
  %0 = param i64 #0
  %1 = gaddr i64 #$G
  %2 = load i64 %0
  %3 = const i64 #31
  %4 = add i64 %2, %3
  %5 = const i64 #-16
  %6 = and i64 %4, %5
  %7 = load i64 %1
  %8 = sub i64 %7, %6
  store %8, %1
  call @__rt_unblock %0
  ret
}
"),
  ("__rt_flow_free", ["__rt_flow_release"], "fun @__rt_flow_free(i64): void mayalias {
b0:
  %0 = param i64 #0
  %1 = const i64 #0
  %2 = icmp i1 eq %0, %1
  cbr %2, b3, b1
b1:
  %3 = const i64 #32
  %4 = sub i64 %0, %3
  %5 = load i64 #8 %4
  %6 = icmp i1 eq %5, %1
  cbr %6, b2, b3
b2:
  call @__rt_flow_release %4
  br b3
b3:
  ret
}
"),
  -- in place while the block's class holds it; a block of an arena always moves (nothing of an
  -- arena is refunded before its end)
  ("__rt_flow_resize", ["__rt_flow_new", "__rt_flow_free", "__rt_memcpy"], "fun @__rt_flow_resize(i64, i64): i64 mayalias {
b0:
  %0 = param i64 #0
  %1 = param i64 #1
  %2 = const i64 #32
  %3 = sub i64 %0, %2
  %4 = load i64 %3
  %5 = load i64 #8 %3
  %6 = load i64 #24 %3
  %7 = const i64 #1
  %8 = shl i64 %7, %6
  %9 = sub i64 %8, %2
  %10 = icmp i1 ule %1, %9
  %11 = const i64 #0
  %12 = icmp i1 eq %5, %11
  %13 = and i1 %10, %12
  cbr %13, b1, b2
b1:
  %14 = gaddr i64 #$G
  %15 = load i64 #8 %14
  %16 = load i64 %14
  %17 = sub i64 %15, %16
  %18 = const i64 #31
  %19 = const i64 #-16
  %20 = add i64 %1, %18
  %21 = and i64 %20, %19
  %22 = icmp i1 ugt %21, %17
  trapif #10 %22
  %23 = add i64 %4, %18
  %24 = and i64 %23, %19
  %25 = add i64 %16, %21
  %26 = sub i64 %25, %24
  store %26, %14
  store %1, %3
  ret %0
b2:
  %27 = call i64 @__rt_flow_new %1, %5
  %28 = umin i64 %4, %1
  %29 = call i64 @__rt_memcpy %27, %0, %28
  call @__rt_flow_free %0
  ret %27
}
"),
  -- an arena is a block that is not counted: [parent][depth][blocks]
  ("__rt_flow_enter", ["__rt_block"], "fun @__rt_flow_enter(): i32 mayalias {
var #0 i64
b0:
  %0 = gaddr i64 #$G
  %1 = load i64 #16 %0
  %2 = const i64 #24
  %3 = call i64 @__rt_block %2
  %4 = const i64 #1
  vset #0 %4
  %5 = const i64 #0
  %6 = icmp i1 eq %1, %5
  cbr %6, b2, b1
b1:
  %7 = load i64 #40 %1
  %8 = add i64 %7, %4
  vset #0 %8
  br b2
b2:
  %9 = vget i64 #0
  store #32 %1, %3
  store #40 %9, %3
  store #16 %3, %0
  %10 = trunc i32 %9
  ret %10
}
"),
  ("__rt_flow_exit", ["__rt_flow_release", "__rt_unblock"], "fun @__rt_flow_exit(i32): void mayalias {
var #0 i64
b0:
  %0 = param i32 #0
  %1 = gaddr i64 #$G
  %2 = load i64 #16 %1
  %3 = const i64 #0
  %4 = icmp i1 eq %2, %3
  trapif #5 %4
  %5 = load i64 #40 %2
  %6 = zext i64 %0
  %7 = icmp i1 ne %5, %6
  trapif #5 %7
  %8 = load i64 #48 %2
  vset #0 %8
  br b1
b1:
  %9 = vget i64 #0
  %10 = icmp i1 ne %9, %3
  cbr %10, b2, b3
b2:
  %11 = vget i64 #0
  %12 = load i64 #16 %11
  call @__rt_flow_release %11
  vset #0 %12
  br b1
b3:
  %13 = load i64 #32 %2
  store #16 %13, %1
  call @__rt_unblock %2
  ret
}
")]

/-- The fused multiply-add of `clever wasm --nat`, on the bits of its operands: compiled like the
program's own functions, into a program that uses it (`usesFma`). A NaN result is the quiet one. -/
def softFma : String := "partial fun clz128(x: U128): I64 {
  val hi = (x >> 64u128).truncU64()
  if (hi != 0u64) { clz(hi).truncI64() } else { 64i64 +% clz(x.truncU64()).truncI64() }
}
// The sign bit sg, and m * 2^e (0 < m < 2^127, a sticky bit already folded into bit 0) rounded
// to nearest, ties to even, in the format of mb fraction and eb exponent bits.
partial fun fround(sg: U64, m: U128, e: I64, mb: I64, eb: I64): U64 {
  val one = 1u64
  val bias = (one << (eb -% 1i64).truncU64()).truncI64() -% 1i64
  val top = e +% 127i64 -% clz128(m)
  var q = top -% mb
  val low = 1i64 -% bias -% mb
  if (q < low) { q = low }
  var k = 0u64
  if (q <= e) { k = (m << (e -% q).truncU64().toU128()).truncU64() }
  else {
    val s = q -% e
    if (s < 128i64) {
      val n = s.truncU64().toU128()
      k = (m >> n).truncU64()
      val r = m & ((1u128 << n) -% 1u128)
      val half = 1u128 << (n -% 1u128)
      if (r > half || (r == half && (k & 1u64) == 1u64)) { k = k +% 1u64 }
    }
  }
  val hidden = one << mb.truncU64()
  if (k < hidden) { return sg | k }
  // a carry out of the fraction moves into the exponent, as IEEE's encoding intends
  val be = (q +% mb +% bias).truncU64()
  val inf = ((one << eb.truncU64()) -% 1u64) << mb.truncU64()
  val r = (be << mb.truncU64()) +% (k -% hidden)
  if (be >= (one << eb.truncU64()) || r > inf) { return sg | inf }
  sg | r
}
partial fun fmaBits(a: U64, b: U64, c: U64, mb: I64, eb: I64): U64 {
  val fw = mb.truncU64()
  val one = 1u64
  val emask = (one << eb.truncU64()) -% 1u64
  val fmask = (one << fw) -% 1u64
  val inf = emask << fw
  val sign = one << (fw +% eb.truncU64())
  val mag = sign -% 1u64
  val qnan = inf | (one << (fw -% 1u64))
  val bias = (emask >> 1u64).truncI64()
  val x = a & mag
  val y = b & mag
  val z = c & mag
  val sp = (a ^ b) & sign
  val sc = c & sign
  if (x > inf || y > inf || z > inf) { return qnan }
  if (x == inf || y == inf) {
    if (x == 0u64 || y == 0u64 || (z == inf && sc != sp)) { return qnan }
    return sp | inf
  }
  if (z == inf) { return c }
  val ea = x >> fw
  val eb2 = y >> fw
  val ec = z >> fw
  val ma = if (ea != 0u64) (x & fmask) | (fmask +% 1u64) else x
  val mb2 = if (eb2 != 0u64) (y & fmask) | (fmask +% 1u64) else y
  val mc = if (ec != 0u64) (z & fmask) | (fmask +% 1u64) else z
  val unit = bias +% mb
  val xa = (if (ea != 0u64) ea else 1u64).truncI64() -% unit
  val xb = (if (eb2 != 0u64) eb2 else 1u64).truncI64() -% unit
  val xc = (if (ec != 0u64) ec else 1u64).truncI64() -% unit
  var p = ma.toU128() *% mb2.toU128()
  var q = mc.toU128()
  var ep = xa +% xb
  var eq = xc
  if (p == 0u128) {
    if (q == 0u128) { return sp & sc }
    return c
  }
  if (q == 0u128) { return fround(sp, p, ep, mb, eb) }
  // both with their top bit at bit 125
  val sh = clz128(p) -% 2i64
  p = p << sh.truncU64().toU128()
  ep = ep -% sh
  val sh2 = clz128(q) -% 2i64
  q = q << sh2.truncU64().toU128()
  eq = eq -% sh2
  var s1 = sp
  if (eq > ep || (eq == ep && q > p)) {
    val t = p
    p = q
    q = t
    val u = ep
    ep = eq
    eq = u
    s1 = sc
  }
  val d = ep -% eq
  var sticky = 0u128
  if (d >= 126i64) { sticky = 1u128; q = 0u128 }
  else {
    val n = d.truncU64().toU128()
    if ((q & ((1u128 << n) -% 1u128)) != 0u128) { sticky = 1u128 }
    q = q >> n
  }
  // one guard position below, so the sticky bit cannot reach the kept bits
  p = p << 1u128
  q = q << 1u128
  val s = if (sp == sc) p +% q +% sticky else p -% q -% sticky
  if (s == 0u128) { return 0u64 }
  fround(s1, s | sticky, ep -% 1i64, mb, eb)
}
export partial fun fma32(a: U32, b: U32, c: U32): U32 = fmaBits(a.toU64(), b.toU64(), c.toU64(), 23i64, 8i64).truncU32()
export partial fun fma64(a: U64, b: U64, c: U64): U64 = fmaBits(a, b, c, 52i64, 11i64)
"

def usesFma (m : Flow.Module) : Bool :=
  m.funcs.any fun f => (GpuKernel.flat f.body).any fun
    | .prim _ (.float p) _ => (p.exact matches .fma _)
    | _ => false

/-- The exports every module of `clever wasm` has. -/
def wasmReserved : List String := ["memory", "__heap_base", "__data_end"]

/-- The export `name` of `f` (as it was before `prepare`), which calls `g`, what `prepare` made of
it: the host's `i32` pointers and narrow integers become the types of `g`. -/
def wasmExport (name : String) (f g : Func) : Emit String := do
  if (f.paramTys ++ f.results).any (· matches .vec ..) then
    throw s!"the exported function {name} takes or returns a `Vec`, which a wasm host cannot pass"
  let flat (ts : List VTy) : List VTy := ts.flatMap fun
    | .bv .w128 => [.bv .w64, .bv .w64]
    | t => [t]
  let ps := flat f.paramTys
  let rs := flat f.results
  let sym ← symbol g.name
  function name (ps.map hostTy) (rs.map hostTy) " export mayalias" do
    let mut args := #[]
    for ((t, u), k) in (ps.zip g.paramTys).zipIdx do
      let v ← valOf s!"param {hostTy t} #{k}"
      let v ← match Legalize.HostFix.of t with
        | some fix => checkHost fix v
        | none => pure v
      args := args.push (← cast (if t == .ptr then "zext" else "trunc") (hostTy t) (ty u) v)
    let vs ← results sym args.toList (g.results.map ty)
    let out ← ((rs.zip g.results).zip vs).mapM fun ((t, u), v) =>
      cast (if t == .ptr then "trunc" else "zext") (ty u) (hostTy t) v
    term ("ret " ++ ", ".intercalate out)

/-- The NatIR of `input` for `natwasm`, and the end of its static data. `fma` is `softFma`, for
an `input` that needs it. `spill` keeps the mutable locals of large functions in memory: slower
code, for a module that has more locals than an engine takes otherwise (a `when` over hundreds of
variants, say). -/
def emitWasm (input : Flow.Module) (fma : Option Flow.Module := none) (spill := false) : Except String (String × Nat) := do
  let exports := input.exports
  for (n, _) in exports do
    if wasmReserved.contains n || n.startsWith "__rt_" || n.startsWith "__wasm_" then
      throw s!"the export name {n} is the wasm module's own"
  let live := reachable input (exports.map (·.2.name))
  let (m, wide) ← prepare live true
  let mut host : Std.HashMap String HostImport := {}
  let used : Std.HashSet String := m.funcs.foldl (fun s f => (GpuKernel.flat f.body).foldl (fun s i =>
    match i with
    | .call .extern _ n _ => s.insert n
    | _ => s) s) {}
  for i in m.imports do
    unless used.contains i.name do continue
    unless i.module == "env" do throw s!"host function {i.name}: only imports of `env` are supported"
    if (i.params ++ i.results).any (· matches .vec ..) then
      throw s!"host function {i.name}: a wasm host cannot take or return a `Vec`"
    let orig := (input.findImport? i.name).getD i
    host := host.insert i.name { params := i.params, results := i.results, fixes := Legalize.importFixes .wasm orig }
  let code : Emit String := do
    let rt := (← get).globals.size
    let word (n : Nat) := "".intercalate ((List.range 8).map fun k => hex #[(n >>> (8*k)).toUInt8])
    modify fun s => { s with
      globals := s.globals.push s!"global mut #{rt} align 16 hex \"{word 0}{word m.limits.heap}{"".pushn '0' (2 * 304)}\""
      dataEnd := Core.alignUp s.dataEnd 16 + 320 }
    for d in m.datas do
      let i ← global d.bytes false d.align
      modify fun s => { s with segments := s.segments.insert d.name i }
    -- a name with a dot is no export's
    for (f, k) in m.funcs.zipIdx do
      modify fun s => { s with names := s.names.insert f.name s!"clv.{k}" }
    let mut fs := #[]
    if let some lib := fma then
      let (lib, wide) ← prepare lib
      let program ← get
      let names := Std.HashMap.ofList (lib.funcs.zipIdx.map fun (f, k) => (f.name, s!"clv.fma.{k}"))
      modify fun s => { s with names, wide }
      for f in lib.funcs do fs := fs.push (← emitFunc f false false)
      let entry (w : W) := (lib.exports.lookup s!"fma{w.bits}").bind (names[·.name]?)
      modify fun s => { s with names := program.names, wide := program.wide, fma := entry }
    for f in m.funcs do
      -- (the engine and `natwasm`'s frame guard bound the stack)
      try fs := fs.push (← emitFunc f false false)
      catch e => throw s!"NatIR in {f.name}: {e}"
    for (n, f) in exports do
      let some g := m.findFunc? f.name | throw s!"no function {f.name}"
      fs := fs.push (← wasmExport n f g)
    let decls := host.toList.map fun (n, i) =>
      let rs := i.results.map hostTy
      let ret := match rs with
        | [] => "void" | [r] => r | _ => "(" ++ ", ".intercalate rs ++ ")"
      s!"fun @{n}({", ".intercalate (i.params.map hostTy)}): {ret}"
    let mut need := (← get).called
    -- (callees come first in the table)
    for (n, deps, _) in wasmRuntime.reverse do
      if need.contains n then need := deps.foldl (·.insert ·) need
    for n in need do
      unless wasmRuntime.any (·.1 == n) do throw s!"no wasm runtime function {n}"
    let runtime := wasmRuntime.filterMap fun (n, _, text) =>
      if need.contains n then some (text.replace "$G" (toString rt)) else none
    return "\n".intercalate ((← get).globals.toList ++ decls ++ fs.toList ++ runtime)
  let (text, st) ← code.run { wide, spill, host := some host }
  return (text, st.dataEnd)

end Clever.Backend.NatIR
