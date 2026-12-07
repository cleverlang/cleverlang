import Clever.Backend.WasmSem

/-!
# Clever.Backend.WasmCheck — the validation algorithm for the direct emitter's functions

`WasmSem` gives instructions a meaning on naturals; that a module is *well-typed* is a
separate matter, and an engine refuses an ill-typed one. This file is the validation of
WebAssembly 2.0 (§3, "Validation Algorithm" of the appendix) for the syntax the emitter
writes: an operand stack of value types, with the polymorphic stack after `br`, `return` and
`unreachable`, and empty block types. `WasmDirect.emitWith` runs it on every function it is
about to encode, after all passes and with the heap helpers, so a module that the emitter
returns is well-typed (`emitWith_checked`): a wrong instruction selection is a compile error,
never a module that fails to load.

It also rejects what the encoder has no opcode for (a `mul` of `i8x16`, a 3-byte load): those
would be encoded as another instruction.
-/

namespace Clever.Backend.Wasm

/-- The operand stack: known types, top first, over a polymorphic bottom when the code here
cannot be reached (`dead`). -/
structure TSt where
  stack : List VT := []
  dead  : Bool := false
  deriving Repr, BEq, Inhabited

/-- What a function body is checked against. -/
structure TCtx where
  locals  : Array VT
  results : List VT
  /-- Parameter and result types of every function of the module, imports first. -/
  sigs    : Array (List VT × List VT)
  /-- The globals: type, and whether they can be written. -/
  globals : Array (VT × Bool)

abbrev TR := Except String

def TSt.push (s : TSt) (t : VT) : TSt := { s with stack := t :: s.stack }

/-- After an instruction that does not fall through. -/
def TSt.unreachable : TSt := { stack := [], dead := true }

/-- Pop a `t`. Below the known values of unreachable code there is a value of any type. -/
def TSt.pop (s : TSt) (t : VT) : TR TSt :=
  match s.stack with
  | t' :: rest =>
    if t' == t then pure { s with stack := rest }
    else throw s!"expected {t}, found {t'}"
  | [] => if s.dead then pure s else throw s!"expected {t}, found nothing on the stack"

/-- Pop values whose types are `ts`, the last one on top. -/
def TSt.popAll (s : TSt) (ts : List VT) : TR TSt := ts.reverse.foldlM TSt.pop s

def TSt.pushAll (s : TSt) (ts : List VT) : TSt := ts.foldl TSt.push s

/-- The type of a lane in a scalar local. -/
def Shape.scalar : Shape → VT
  | .i64x2 => .i64
  | _ => .i32

/-- Operand and result types of a vector operation; `none`: there is no such instruction. -/
def VOp.sig? : VOp → Option (List VT × VT)
  | .not | .popcnt8 => some ([.v128], .v128)
  | .and | .or | .xor | .andnot | .swizzle | .q15MulRSat => some ([.v128, .v128], .v128)
  | .bitselect => some ([.v128, .v128, .v128], .v128)
  | .add _ | .sub _ | .eq _ | .ltS _ => some ([.v128, .v128], .v128)
  | .mul s => if s == .i8x16 then none else some ([.v128, .v128], .v128)
  | .ltU s | .minU s | .maxU s | .minS s | .maxS s | .extmulU _ s | .extmulS _ s =>
    if s == .i64x2 then none else some ([.v128, .v128], .v128)
  | .addSatU s | .subSatU s | .addSatS s | .subSatS s =>
    if s == .i8x16 || s == .i16x8 then some ([.v128, .v128], .v128) else none
  | .shl _ | .shrU _ | .shrS _ => some ([.v128, .i32], .v128)
  | .splat s => some ([s.scalar], .v128)
  | .extract s i => if i < s.lanes then some ([.v128], s.scalar) else none
  | .replace s i => if i < s.lanes then some ([.v128, s.scalar], .v128) else none
  | .shuffle idx =>
    if idx.length == 16 && idx.all (· < 32) then some ([.v128, .v128], .v128) else none
  | .anyTrue | .allTrue _ | .bitmask _ => some ([.v128], .i32)

/-- Operand and result types of a numeric instruction. -/
def NumOp.sig? : NumOp → Option (List VT × VT)
  | .ibin w _ => some ([w.vt, w.vt], w.vt)
  | .irel w _ => some ([w.vt, w.vt], .i32)
  | .eqz w => some ([w.vt], .i32)
  | .wrap => some ([.i64], .i32)
  | .extendU | .extendS => some ([.i32], .i64)
  | .extS w k =>
    if k == 8 || k == 16 || (k == 32 && w == .w64) then some ([w.vt], w.vt) else none
  | .v op => op.sig?

/-- Is there such a load? -/
def LoadK.valid (k : LoadK) : Bool :=
  match k.vt with
  | .i32 => k.bytes == 1 || k.bytes == 2 || k.bytes == 4
  | .i64 => k.bytes == 1 || k.bytes == 2 || k.bytes == 4 || k.bytes == 8
  | .v128 => k.bytes == 16 && !k.signed

/-- Is there such a store? -/
def StoreK.valid (k : StoreK) : Bool :=
  match k.vt with
  | .i32 => k.bytes == 1 || k.bytes == 2 || k.bytes == 4
  | .i64 => k.bytes == 1 || k.bytes == 2 || k.bytes == 4 || k.bytes == 8
  | .v128 => k.bytes == 16

/-- The end of a block: nothing left on its own stack. -/
def TSt.blockEnd (s : TSt) (what : String) : TR Unit :=
  if s.stack.isEmpty then pure ()
  else throw s!"{s.stack.length} value(s) left on the stack at the end of a {what}"

mutual
/-- Check one instruction inside `depth` blocks. -/
def typeI (T : TCtx) (depth : Nat) : Instr → TSt → TR TSt
  | .const t _, s => pure (s.push t)
  | .num op, s =>
    match op.sig? with
    | some (args, r) => do pure ((← s.popAll args).push r)
    | none => throw s!"no instruction {repr op}"
  | .select t, s => do pure ((← s.popAll [t, t, .i32]).push t)
  | .drop, s =>
    match s.stack with
    | _ :: rest => pure { s with stack := rest }
    | [] => if s.dead then pure s else throw "drop: nothing on the stack"
  | .get i, s =>
    match T.locals[i]? with
    | some t => pure (s.push t)
    | none => throw s!"unknown local {i}"
  | .set i, s =>
    match T.locals[i]? with
    | some t => (s.pop t).mapError (s!"local.set {i}: " ++ ·)
    | none => throw s!"unknown local {i}"
  | .tee i, s =>
    match T.locals[i]? with
    | some t => do pure ((← (s.pop t).mapError (s!"local.tee {i}: " ++ ·)).push t)
    | none => throw s!"unknown local {i}"
  | .gget i, s =>
    match T.globals[i]? with
    | some (t, _) => pure (s.push t)
    | none => throw s!"unknown global {i}"
  | .gset i, s =>
    match T.globals[i]? with
    | some (t, true) => s.pop t
    | some (_, false) => throw s!"global {i} is immutable"
    | none => throw s!"unknown global {i}"
  | .load k off, s =>
    if k.valid && off < 2 ^ 32 then do pure ((← s.pop .i32).push k.vt)
    else throw s!"no load {repr k} at offset {off}"
  | .store k off, s =>
    if k.valid && off < 2 ^ 32 then s.popAll [.i32, k.vt]
    else throw s!"no store {repr k} at offset {off}"
  | .memCopy, s | .memFill, s => s.popAll [.i32, .i32, .i32]
  | .memSize, s => pure (s.push .i32)
  | .memGrow, s => do pure ((← s.pop .i32).push .i32)
  | .block b, s => do
    (← typeL T (depth + 1) b {}).blockEnd "block"
    pure s
  | .loop b, s => do
    (← typeL T (depth + 1) b {}).blockEnd "loop"
    pure s
  | .ite t e, s => do
    let s ← s.pop .i32
    (← typeL T (depth + 1) t {}).blockEnd "then branch"
    (← typeL T (depth + 1) e {}).blockEnd "else branch"
    pure s
  | .br d, _ => if d < depth then pure .unreachable else throw s!"branch to unknown label {d}"
  | .brIf d, s => if d < depth then s.pop .i32 else throw s!"branch to unknown label {d}"
  | .ret, s => do
    let _ ← (s.popAll T.results).mapError ("return: " ++ ·)
    pure .unreachable
  | .unreachable, _ => pure .unreachable
  | .call f, s =>
    match T.sigs[f]? with
    | some (ps, rs) => do
      pure ((← (s.popAll ps).mapError (s!"call of function {f}: " ++ ·)).pushAll rs)
    | none => throw s!"call of unknown function {f}"

/-- Check a list of instructions. -/
def typeL (T : TCtx) (depth : Nat) : List Instr → TSt → TR TSt
  | [], s => pure s
  | i :: is, s => do typeL T depth is (← typeI T depth i s)
end

/-- Check a function body against its signature. -/
def typeFn (sigs : Array (List VT × List VT)) (globals : Array (VT × Bool)) (f : Fn) : TR Unit := do
  let T : TCtx := { locals := (f.params ++ f.locals).toArray, results := f.results, sigs, globals }
  let s ← typeL T 0 f.body {}
  let s ← (s.popAll f.results).mapError ("at the end of the function: " ++ ·)
  s.blockEnd "function"

/-- Check the functions of a module: `names` (for the message) and `fns`, whose signatures
end `sigs` (the imports come first). -/
def typeModule (sigs : Array (List VT × List VT)) (globals : Array (VT × Bool))
    (fns : List (String × Fn)) : TR Unit :=
  fns.forM fun (n, f) =>
    (typeFn sigs globals f).mapError fun e => s!"internal: ill-typed wasm for `{n}`: {e}"

end Clever.Backend.Wasm
