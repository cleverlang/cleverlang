/-!
# Clever.Backend.WasmSem — the Wasm 2.0 subset the direct emitter writes, and its semantics

`Clever/Backend/WasmDirect.lean` (`clever wasm --direct`) does not write bytes straight from
Flow. It selects instructions into the abstract syntax below (`Instr`), runs two Wasm-to-Wasm
passes on it (stackification and local coalescing), and only then encodes bytes. This file
is that syntax and a total semantics of it, written from the WebAssembly 2.0 specification
(§4 Execution) for the instructions the emitter uses:

* numeric `i32` / `i64` instructions (`NumOp`), the sign-extension operators, and the
  `simd128` operations the emitter maps Flow vectors to (`VOp`), all as functions of the
  values they pop (`NumOp.eval`; `none` is a trap, e.g. `i64.div_u` by 0);
* `local.get/set/tee`, `global.get/set`, `drop`, `select`;
* loads and stores with a static `offset` (the effective address is `addr + offset`
  computed **without** wrapping, so an access past the end traps), `memory.copy`,
  `memory.fill` (bulk memory), `memory.size`, `memory.grow`;
* structured control with the empty block type (`block`, `loop`, `if`), `br`, `br_if`,
  `return`, `unreachable`, and `call`.

Choices, all on the safe side of the specification:

* **Values are naturals.** A well-typed module only ever holds `i32` values `< 2^32`,
  `i64` values `< 2^64` and `v128` values `< 2^128`; every operation reduces its inputs
  modulo the width it reads, so it is defined on every natural. Typing is a separate
  matter (`wasm-validate` checks every module the emitter writes, `tools/difftest.py`).
* **Popping from an empty stack is `err`** ("not described"): validation rules it out.
* **Calls go to an oracle** (`Ctx.call`), any function of the callee, the arguments, the
  memory and the globals, as in `Clever/Flow/SchedSem.lean`. `modCall` closes the loop for
  a module: a call runs the callee's body with one unit of fuel less. Every theorem about a
  function body holds for every oracle.
* **Fuel** bounds loop iterations (`loopIter`) and call depth only, so straight-line
  rewrites (stackification) need the same fuel before and after.
* A run that branches out of the function body (`br` past the outermost block) is `err`:
  the emitter never writes one.

`Clever/Backend/WasmSound.lean` proves the emitter's passes and its instruction selection
for the scalar fragment correct against this semantics.
-/

namespace Clever.Backend.Wasm

/-! ## Syntax -/

/-- Value types. -/
inductive VT where
  | i32 | i64 | v128
  deriving Repr, BEq, Inhabited, DecidableEq, Hashable

def VT.bits : VT → Nat
  | .i32 => 32 | .i64 => 64 | .v128 => 128

def VT.code : VT → UInt8
  | .i32 => 0x7F | .i64 => 0x7E | .v128 => 0x7B

instance : ToString VT := ⟨fun | .i32 => "i32" | .i64 => "i64" | .v128 => "v128"⟩

/-- Integer widths of the scalar instructions. -/
inductive IW where
  | w32 | w64
  deriving Repr, BEq, Inhabited, DecidableEq

def IW.bits : IW → Nat
  | .w32 => 32 | .w64 => 64

def IW.vt : IW → VT
  | .w32 => .i32 | .w64 => .i64

/-- `iN.binop`. -/
inductive IOp where
  | add | sub | mul | divU | divS | remU | remS
  | and | or | xor | shl | shrU | shrS | rotl | rotr
  deriving Repr, BEq, Inhabited, DecidableEq

/-- `iN.relop`. -/
inductive ROp where
  | eq | ne | ltU | ltS | gtU | gtS | leU | leS | geU | geS
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Lane shapes of the integer `simd128` instructions. -/
inductive Shape where
  | i8x16 | i16x8 | i32x4 | i64x2
  deriving Repr, BEq, Inhabited, DecidableEq

def Shape.bits : Shape → Nat
  | .i8x16 => 8 | .i16x8 => 16 | .i32x4 => 32 | .i64x2 => 64

def Shape.lanes : Shape → Nat
  | .i8x16 => 16 | .i16x8 => 8 | .i32x4 => 4 | .i64x2 => 2

/-- The `simd128` operations the emitter uses. -/
inductive VOp where
  | not | and | or | xor | andnot | bitselect
  | add (s : Shape) | sub (s : Shape) | mul (s : Shape)
  | eq (s : Shape) | ltU (s : Shape) | ltS (s : Shape)
  | minU (s : Shape) | maxU (s : Shape) | minS (s : Shape) | maxS (s : Shape)
  | addSatU (s : Shape) | subSatU (s : Shape) | addSatS (s : Shape) | subSatS (s : Shape)
  | shl (s : Shape) | shrU (s : Shape) | shrS (s : Shape)
  | splat (s : Shape)
  /-- `extract_lane` (`_u` for 8 and 16 bits). -/
  | extract (s : Shape) (i : Nat)
  | replace (s : Shape) (i : Nat)
  /-- `i8x16.shuffle`: byte `j` of the result is byte `idx[j]` of `a ++ b` (`idx[j] < 32`). -/
  | shuffle (idx : List Nat)
  | swizzle
  | popcnt8
  | q15MulRSat
  | anyTrue
  | allTrue (s : Shape)
  | bitmask (s : Shape)
  /-- `extmul_low/high_*`: `s` is the shape of the operands (8, 16 or 32 bits). -/
  | extmulU (high : Bool) (s : Shape)
  | extmulS (high : Bool) (s : Shape)
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Numeric instructions: pop `arity` values, push one. -/
inductive NumOp where
  | ibin (w : IW) (op : IOp)
  | irel (w : IW) (op : ROp)
  | eqz (w : IW)
  | wrap
  | extendU
  | extendS
  /-- The sign-extension operators: `iN.extendK_s` (`K < N`). -/
  | extS (w : IW) (k : Nat)
  | v (op : VOp)
  deriving Repr, BEq, Inhabited, DecidableEq

/-- What a load reads: `bytes` bytes, zero- or sign-extended to `vt`. -/
structure LoadK where
  vt : VT
  bytes : Nat
  signed : Bool := false
  deriving Repr, BEq, Inhabited, DecidableEq

/-- What a store writes: the low `bytes` bytes of a `vt` value. -/
structure StoreK where
  vt : VT
  bytes : Nat
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Instructions. Blocks have the empty block type. -/
inductive Instr where
  | const (t : VT) (n : Nat)
  | num (op : NumOp)
  /-- `select` (typed `select v128` when `t = v128`). -/
  | select (t : VT)
  | drop
  | get (i : Nat)
  | set (i : Nat)
  | tee (i : Nat)
  | gget (i : Nat)
  | gset (i : Nat)
  | load (k : LoadK) (off : Nat)
  | store (k : StoreK) (off : Nat)
  | memCopy
  | memFill
  | memSize
  | memGrow
  | block (body : List Instr)
  | loop (body : List Instr)
  | ite (thenB elseB : List Instr)
  | br (d : Nat)
  | brIf (d : Nat)
  | ret
  | unreachable
  | call (f : Nat)
  deriving Repr, BEq, Inhabited

/-- The local an instruction reads, writes or tees (top level). -/
def Instr.local? : Instr → Option Nat
  | .get i | .set i | .tee i => some i
  | _ => none

/-- The local an instruction writes (`local.set`, `local.tee`). -/
def Instr.writes? : Instr → Option Nat
  | .set i | .tee i => some i
  | _ => none

/-- The local an instruction reads (`local.get`). -/
def Instr.reads? : Instr → Option Nat
  | .get i => some i
  | _ => none

/-! ## Values -/

def pow2 (k : Nat) : Nat := 2 ^ k

/-- The two's-complement reading of the low `k` bits of `n`. -/
def sval (k n : Nat) : Int :=
  let v := n % 2 ^ k
  if v < 2 ^ (k - 1) then (v : Int) else (v : Int) - ((2 ^ k : Nat) : Int)

/-- The bits of `i` modulo `2^k`. -/
def ofInt (k : Nat) (i : Int) : Nat := (i % ((2 ^ k : Nat) : Int)).toNat

def bool (b : Bool) : Nat := if b then 1 else 0

/-- Lane `i` of `v` at `b` bits. -/
def lane (b : Nat) (v i : Nat) : Nat := (v / 2 ^ (b * i)) % 2 ^ b

def lanesOf (s : Shape) (v : Nat) : List Nat := (List.range s.lanes).map (lane s.bits v)

/-- Lanes to a vector, lane 0 lowest (each lane reduced to `b` bits). -/
def ofLanes (b : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x % 2 ^ b + 2 ^ b * ofLanes b xs

def lanewise (s : Shape) (f : Nat → Nat → Nat) (a c : Nat) : Nat :=
  ofLanes s.bits ((lanesOf s a).zipWith f (lanesOf s c))

def lanemap (s : Shape) (f : Nat → Nat) (a : Nat) : Nat :=
  ofLanes s.bits ((lanesOf s a).map f)

def allOnes (k : Nat) : Nat := 2 ^ k - 1

def satU (k : Nat) (i : Int) : Nat := if i < 0 then 0 else if i ≥ 2 ^ k then 2 ^ k - 1 else i.toNat

def satS (k : Nat) (i : Int) : Nat :=
  if i < -((2 ^ (k - 1) : Nat) : Int) then 2 ^ (k - 1)
  else if i ≥ ((2 ^ (k - 1) : Nat) : Int) then 2 ^ (k - 1) - 1
  else ofInt k i

/-- Number of set bits among the low `k` bits. -/
def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => n % 2 + popcount k (n / 2)

/-! ## Numeric semantics -/

def IOp.eval (k : Nat) (op : IOp) (a b : Nat) : Option Nat :=
  let m := 2 ^ k
  let a := a % m
  let b := b % m
  match op with
  | .add => some ((a + b) % m)
  | .sub => some ((a + (m - b)) % m)
  | .mul => some (a * b % m)
  | .divU => if b = 0 then none else some (a / b)
  | .remU => if b = 0 then none else some (a % b)
  | .divS =>
    if b = 0 then none
    else if sval k a = -((2 ^ (k - 1) : Nat) : Int) ∧ sval k b = -1 then none
    else some (ofInt k ((sval k a).tdiv (sval k b)))
  | .remS => if b = 0 then none else some (ofInt k ((sval k a).tmod (sval k b)))
  | .and => some (a &&& b)
  | .or => some (a ||| b)
  | .xor => some (a ^^^ b)
  | .shl => some ((a <<< (b % k)) % m)
  | .shrU => some (a >>> (b % k))
  | .shrS => some (ofInt k (sval k a >>> (b % k)))
  | .rotl => let s := b % k; some (((a <<< s) ||| (a >>> (k - s))) % m)
  | .rotr => let s := b % k; some (((a >>> s) ||| (a <<< (k - s))) % m)

def ROp.eval (k : Nat) (op : ROp) (a b : Nat) : Nat :=
  let a := a % 2 ^ k
  let b := b % 2 ^ k
  bool <| match op with
  | .eq => a == b | .ne => a != b
  | .ltU => decide (a < b) | .gtU => decide (a > b)
  | .leU => decide (a ≤ b) | .geU => decide (a ≥ b)
  | .ltS => decide (sval k a < sval k b) | .gtS => decide (sval k a > sval k b)
  | .leS => decide (sval k a ≤ sval k b) | .geS => decide (sval k a ≥ sval k b)

def VOp.arity : VOp → Nat
  | .not | .splat _ | .extract .. | .popcnt8 | .anyTrue | .allTrue _ | .bitmask _ => 1
  | .bitselect => 3
  | _ => 2

def VOp.eval : VOp → List Nat → Nat
  | .not, [a] => allOnes 128 - a % 2 ^ 128
  | .and, [a, b] => (a % 2 ^ 128) &&& (b % 2 ^ 128)
  | .or, [a, b] => (a % 2 ^ 128) ||| (b % 2 ^ 128)
  | .xor, [a, b] => (a % 2 ^ 128) ^^^ (b % 2 ^ 128)
  | .andnot, [a, b] => (a % 2 ^ 128) &&& (allOnes 128 - b % 2 ^ 128)
  | .bitselect, [a, b, c] =>
    ((a % 2 ^ 128) &&& (c % 2 ^ 128)) ||| ((b % 2 ^ 128) &&& (allOnes 128 - c % 2 ^ 128))
  | .add s, [a, b] => lanewise s (· + ·) a b
  | .sub s, [a, b] => lanewise s (fun x y => x + (2 ^ s.bits - y)) a b
  | .mul s, [a, b] => lanewise s (· * ·) a b
  | .eq s, [a, b] => lanewise s (fun x y => if x = y then allOnes s.bits else 0) a b
  | .ltU s, [a, b] => lanewise s (fun x y => if x < y then allOnes s.bits else 0) a b
  | .ltS s, [a, b] =>
    lanewise s (fun x y => if sval s.bits x < sval s.bits y then allOnes s.bits else 0) a b
  | .minU s, [a, b] => lanewise s min a b
  | .maxU s, [a, b] => lanewise s max a b
  | .minS s, [a, b] => lanewise s (fun x y => if sval s.bits x ≤ sval s.bits y then x else y) a b
  | .maxS s, [a, b] => lanewise s (fun x y => if sval s.bits x ≥ sval s.bits y then x else y) a b
  | .addSatU s, [a, b] => lanewise s (fun x y => satU s.bits ((x : Int) + y)) a b
  | .subSatU s, [a, b] => lanewise s (fun x y => satU s.bits ((x : Int) - y)) a b
  | .addSatS s, [a, b] => lanewise s (fun x y => satS s.bits (sval s.bits x + sval s.bits y)) a b
  | .subSatS s, [a, b] => lanewise s (fun x y => satS s.bits (sval s.bits x - sval s.bits y)) a b
  | .shl s, [a, k] => lanemap s (fun x => x * 2 ^ (k % s.bits)) a
  | .shrU s, [a, k] => lanemap s (fun x => x / 2 ^ (k % s.bits)) a
  | .shrS s, [a, k] => lanemap s (fun x => ofInt s.bits (sval s.bits x >>> (k % s.bits))) a
  | .splat s, [x] => ofLanes s.bits (List.replicate s.lanes x)
  | .extract s i, [a] => lane s.bits a i
  | .replace s i, [a, x] => ofLanes s.bits ((lanesOf s a).set i x)
  | .shuffle idx, [a, b] =>
    ofLanes 8 (idx.map fun j => lane 8 (a % 2 ^ 128 + 2 ^ 128 * (b % 2 ^ 128)) j)
  | .swizzle, [a, b] =>
    lanemap .i8x16 (fun j => if j < 16 then lane 8 a j else 0) b
  | .popcnt8, [a] => lanemap .i8x16 (popcount 8) a
  | .q15MulRSat, [a, b] =>
    lanewise .i16x8 (fun x y => satS 16 (Int.fdiv (sval 16 x * sval 16 y + 16384) 32768)) a b
  | .anyTrue, [a] => bool (a % 2 ^ 128 != 0)
  | .allTrue s, [a] => bool ((lanesOf s a).all (· != 0))
  | .bitmask s, [a] =>
    ofLanes 1 ((lanesOf s a).map fun x => x / 2 ^ (s.bits - 1))
  | .extmulU high s, [a, b] =>
    let h := s.lanes / 2
    let pick (v : Nat) : List Nat := ((lanesOf s v).drop (if high then h else 0)).take h
    ofLanes (2 * s.bits) ((pick a).zipWith (· * ·) (pick b))
  | .extmulS high s, [a, b] =>
    let h := s.lanes / 2
    let pick (v : Nat) := ((lanesOf s v).drop (if high then h else 0)).take h
    ofLanes (2 * s.bits) ((pick a).zipWith
      (fun x y => ofInt (2 * s.bits) (sval s.bits x * sval s.bits y)) (pick b))
  | _, _ => 0

def NumOp.arity : NumOp → Nat
  | .ibin .. | .irel .. => 2
  | .v op => op.arity
  | _ => 1

/-- The value a numeric instruction pushes, from the values it pops (first operand first);
`none`: the instruction traps. -/
def NumOp.eval : NumOp → List Nat → Option Nat
  | .ibin w op, [a, b] => op.eval w.bits a b
  | .irel w op, [a, b] => some (op.eval w.bits a b)
  | .eqz w, [a] => some (bool (a % 2 ^ w.bits == 0))
  | .wrap, [a] => some (a % 2 ^ 32)
  | .extendU, [a] => some (a % 2 ^ 32)
  | .extendS, [a] => some (ofInt 64 (sval 32 a))
  | .extS w k, [a] => some (ofInt w.bits (sval k a))
  | .v op, args => some (op.eval args)
  | _, _ => some 0

/-! ## Memory -/

def pageSize : Nat := 65536

/-- The linear memory: its size in bytes and its bytes (`byte j < 256` for `j < size`, and
0 beyond: `memory.grow` adds zero bytes). -/
structure Mem where
  size : Nat
  byte : Nat → Nat

/-- The little-endian number in the `n` bytes at `a`. -/
def Mem.read (m : Mem) (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => m.byte a % 256 + 256 * m.read (a + 1) n

/-- Write the low `n` bytes of `v` at `a`, little-endian. -/
def Mem.write (m : Mem) (a n v : Nat) : Mem :=
  { m with byte := fun j => if a ≤ j ∧ j < a + n then v / 256 ^ (j - a) % 256 else m.byte j }

/-- `memory.copy`: the `n` bytes at `s` to `d` (the source is read before anything is
written, so overlapping ranges move as by a temporary copy). -/
def Mem.copy (m : Mem) (d s n : Nat) : Mem :=
  { m with byte := fun j => if d ≤ j ∧ j < d + n then m.byte (s + (j - d)) else m.byte j }

def Mem.fill (m : Mem) (d v n : Nat) : Mem :=
  { m with byte := fun j => if d ≤ j ∧ j < d + n then v % 256 else m.byte j }

/-- The largest memory, 65536 pages of 64 KiB (memory32). -/
def maxMem : Nat := 2 ^ 32

/-! ## Machine -/

/-- Everything an instruction sees: the value stack (top first), the locals of the current
call, the globals and the memory. -/
structure Cfg where
  stack : List Nat
  locals : Nat → Nat
  globals : Nat → Nat
  mem : Mem

/-- How running a list of instructions ends. `br d`: a branch to the `d`-th enclosing
block, counting from 0. -/
inductive Out where
  | next (c : Cfg)
  | br (d : Nat) (c : Cfg)
  | ret (c : Cfg)
  | trap
  | err

/-- What a call does. -/
inductive COut where
  | ret (vals : List Nat) (mem : Mem) (globals : Nat → Nat)
  | trap
  | err

/-- The context of a function body: the callee oracle and every function's arity. -/
structure Ctx where
  call : Nat → List Nat → Mem → (Nat → Nat) → COut
  /-- Number of parameters and results of function `f`. -/
  arity : Nat → Nat × Nat

namespace Cfg

def push (c : Cfg) (v : Nat) : Cfg := { c with stack := v :: c.stack }

def setLocal (c : Cfg) (i v : Nat) : Cfg :=
  { c with locals := fun j => if j = i then v else c.locals j }

def setGlobal (c : Cfg) (i v : Nat) : Cfg :=
  { c with globals := fun j => if j = i then v else c.globals j }

end Cfg

/-- Pop `n` values: they come back first-pushed first. -/
def popN : Nat → List Nat → Option (List Nat × List Nat)
  | 0, s => some ([], s)
  | n + 1, s =>
    match popN n s with
    | some (vs, v :: s') => some (v :: vs, s')
    | _ => none

/-- Run one instruction that is not structured control. -/
def step (C : Ctx) (i : Instr) (c : Cfg) : Out :=
  match i with
  | .const t n => .next (c.push (n % 2 ^ t.bits))
  | .num op =>
    match popN op.arity c.stack with
    | some (args, s) =>
      match op.eval args with
      | some v => .next { c with stack := v :: s }
      | none => .trap
    | none => .err
  | .select _ =>
    match c.stack with
    | k :: b :: a :: s => .next { c with stack := (if k % 2 ^ 32 ≠ 0 then a else b) :: s }
    | _ => .err
  | .drop =>
    match c.stack with
    | _ :: s => .next { c with stack := s }
    | [] => .err
  | .get i => .next (c.push (c.locals i))
  | .set i =>
    match c.stack with
    | v :: s => .next ({ c with stack := s }.setLocal i v)
    | [] => .err
  | .tee i =>
    match c.stack with
    | v :: _ => .next (c.setLocal i v)
    | [] => .err
  | .gget i => .next (c.push (c.globals i))
  | .gset i =>
    match c.stack with
    | v :: s => .next ({ c with stack := s }.setGlobal i v)
    | [] => .err
  | .load k off =>
    match c.stack with
    | a :: s =>
      let ea := a % 2 ^ 32 + off
      if ea + k.bytes ≤ c.mem.size then
        let raw := c.mem.read ea k.bytes
        let v := if k.signed then ofInt k.vt.bits (sval (8 * k.bytes) raw) else raw
        .next { c with stack := v :: s }
      else .trap
    | [] => .err
  | .store k off =>
    match c.stack with
    | v :: a :: s =>
      let ea := a % 2 ^ 32 + off
      if ea + k.bytes ≤ c.mem.size then
        .next { c with stack := s, mem := c.mem.write ea k.bytes v }
      else .trap
    | _ => .err
  | .memCopy =>
    match c.stack with
    | n :: s :: d :: st =>
      let n := n % 2 ^ 32
      let s := s % 2 ^ 32
      let d := d % 2 ^ 32
      if s + n ≤ c.mem.size ∧ d + n ≤ c.mem.size then
        .next { c with stack := st, mem := c.mem.copy d s n }
      else .trap
    | _ => .err
  | .memFill =>
    match c.stack with
    | n :: v :: d :: st =>
      let n := n % 2 ^ 32
      let d := d % 2 ^ 32
      if d + n ≤ c.mem.size then .next { c with stack := st, mem := c.mem.fill d v n }
      else .trap
    | _ => .err
  | .memSize => .next (c.push (c.mem.size / pageSize))
  | .memGrow =>
    match c.stack with
    | k :: s =>
      let k := k % 2 ^ 32
      let m := c.mem
      if m.size + k * pageSize ≤ maxMem then
        .next { c with stack := m.size / pageSize :: s,
                       mem := { size := m.size + k * pageSize,
                                byte := fun j => if j < m.size then m.byte j else 0 } }
      else .next { c with stack := (2 ^ 32 - 1) :: s }
    | [] => .err
  | .br d => .br d c
  | .brIf d =>
    match c.stack with
    | v :: s => if v % 2 ^ 32 ≠ 0 then .br d { c with stack := s } else .next { c with stack := s }
    | [] => .err
  | .ret => .ret c
  | .unreachable => .trap
  | .call f =>
    let (np, _) := C.arity f
    match popN np c.stack with
    | some (args, s) =>
      match C.call f args c.mem c.globals with
      | .ret vs m g => .next { c with stack := vs.reverse ++ s, mem := m, globals := g }
      | .trap => .trap
      | .err => .err
    | none => .err
  | .block _ | .loop _ | .ite _ _ => .err

/-- Leaving a block: a branch to it (depth 0) continues after it; deeper ones go out. -/
def Out.exitBlock : Out → Out
  | .br 0 c => .next c
  | .br (d + 1) c => .br d c
  | o => o

/-- Run a loop body until it falls off the end or branches outward; a branch to the loop
(depth 0) starts the next iteration, which costs one unit of fuel. -/
def loopIter (body : Cfg → Out) : Nat → Cfg → Out
  | 0, _ => .err
  | n + 1, c =>
    match body c with
    | .br 0 c' => loopIter body n c'
    | .br (d + 1) c' => .br d c'
    | o => o

mutual
/-- Run one instruction. -/
def execI (C : Ctx) (fuel : Nat) : Instr → Cfg → Out
  | .block b, c => (execL C fuel b c).exitBlock
  | .loop b, c => loopIter (fun c => execL C fuel b c) fuel c
  | .ite t e, c =>
    match c.stack with
    | v :: s =>
      (if v % 2 ^ 32 ≠ 0 then execL C fuel t { c with stack := s }
       else execL C fuel e { c with stack := s }).exitBlock
    | [] => .err
  | .const t n, c => step C (.const t n) c
  | .num op, c => step C (.num op) c
  | .select t, c => step C (.select t) c
  | .drop, c => step C .drop c
  | .get i, c => step C (.get i) c
  | .set i, c => step C (.set i) c
  | .tee i, c => step C (.tee i) c
  | .gget i, c => step C (.gget i) c
  | .gset i, c => step C (.gset i) c
  | .load k o, c => step C (.load k o) c
  | .store k o, c => step C (.store k o) c
  | .memCopy, c => step C .memCopy c
  | .memFill, c => step C .memFill c
  | .memSize, c => step C .memSize c
  | .memGrow, c => step C .memGrow c
  | .br d, c => step C (.br d) c
  | .brIf d, c => step C (.brIf d) c
  | .ret, c => step C .ret c
  | .unreachable, c => step C .unreachable c
  | .call f, c => step C (.call f) c

/-- Run a list of instructions, first to last, until one does not fall through. -/
def execL (C : Ctx) (fuel : Nat) : List Instr → Cfg → Out
  | [], c => .next c
  | i :: is, c =>
    match execI C fuel i c with
    | .next c' => execL C fuel is c'
    | o => o
end

/-! ## Functions and modules -/

/-- A function: parameter, result and declared-local types, and the body. Locals are
numbered parameters first, then the declared locals. -/
structure Fn where
  params : List VT
  results : List VT
  locals : List VT
  body : List Instr
  deriving Repr, Inhabited

/-- The locals at entry: the arguments, then zeros. -/
def initLocals (args : List Nat) : Nat → Nat := fun j => args.getD j 0

/-- The values a function returns: the top `k` of the stack, the deepest first. -/
def results (k : Nat) (s : List Nat) : Option (List Nat) :=
  if s.length < k then none else some (s.take k).reverse

/-- Call `f` with `args` in context `C`. -/
def runFn (C : Ctx) (fuel : Nat) (f : Fn) (args : List Nat) (m : Mem) (g : Nat → Nat) : COut :=
  let c : Cfg := { stack := [], locals := initLocals args, globals := g, mem := m }
  match (execL C fuel f.body c).exitBlock with
  | .next c' | .ret c' =>
    match results f.results.length c'.stack with
    | some vs => .ret vs c'.mem c'.globals
    | none => .err
  | .trap => .trap
  | _ => .err

/-- A module's functions (imports first: `imports` answers calls to them). -/
structure Module where
  imports : Nat
  importArity : Nat → Nat × Nat
  funcs : List Fn

def Module.arity (M : Module) (f : Nat) : Nat × Nat :=
  if f < M.imports then M.importArity f
  else match M.funcs[f - M.imports]? with
    | some fn => (fn.params.length, fn.results.length)
    | none => (0, 0)

/-- The calls of a module: a call runs the callee's body with one unit of fuel less; an
import is the oracle `host`; a call with the wrong number of arguments is `err`. -/
def modCall (M : Module) (host : Nat → List Nat → Mem → (Nat → Nat) → COut) :
    Nat → Nat → List Nat → Mem → (Nat → Nat) → COut
  | 0, _, _, _, _ => .err
  | n + 1, f, args, m, g =>
    if f < M.imports then host f args m g
    else match M.funcs[f - M.imports]? with
      | some fn =>
        if args.length = fn.params.length then
          runFn { call := modCall M host n, arity := M.arity } n fn args m g
        else .err
      | none => .err

end Clever.Backend.Wasm
