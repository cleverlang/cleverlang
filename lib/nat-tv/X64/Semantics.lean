import X64.Decode
import NatIR.Soundness

namespace NatIR.X64

def argRegs : List Reg := [7, 6, 2, 1, 8, 9, 10, 11]
def resultRegs : List Reg := [0, 2, 1, 6, 7, 8, 9, 10, 11]
def preservedRegs : List Reg := [3, 5, 12, 13, 14, 15]

def supportedSignature (sig : Signature) : Bool :=
  sig.args.length ≤ argRegs.length && sig.results.length ≤ resultRegs.length &&
    (sig.args ++ sig.results).all (fun w => w == 32 || w == 64)

def argSubst (sig : Signature) : Subst := fun reg =>
  let i := argRegs.idxOf reg
  match sig.args[i]? with
  | some width => .param width i
  | none => .var (.incoming reg)

private def isDataReg (r : Reg) : Bool := r < 16 && r != 4 && r != 5

/-- RSP and the live frame pointer are modeled as signed offsets from the incoming RSP.
A frame slot is an aligned private eight-byte cell strictly below the return address. -/
structure Frame where
  sp : Int := 0
  fp : Option Int := none
  deriving Repr

def Frame.changeSP (frame : Frame) (sp : Int) : Option Frame :=
  if -4096 ≤ sp && sp ≤ 0 && sp % 8 == 0 then some { frame with sp } else none

def Frame.slot (frame : Frame) (offset : Int) : Option Reg :=
  if -4096 ≤ offset ∧ frame.sp ≤ offset ∧ offset ≤ -8 ∧ offset % 8 = 0 then
    some (16 + (-offset).toNat)
  else none

theorem Frame.slot_offset {frame : Frame} {offset : Int} {slot : Reg}
    (access : frame.slot offset = some slot) :
    -4096 ≤ offset ∧ offset ≤ -8 ∧ offset % 8 = 0 ∧ (slot : Int) = 16 - offset := by
  unfold Frame.slot at access
  split at access
  · rename_i bounds
    obtain ⟨low, _, high, aligned⟩ := bounds
    simp only [Option.some.injEq] at access
    refine ⟨low, high, aligned, ?_⟩
    rw [← access]
    simp only [Int.natCast_add, Int.toNat_of_nonneg (show 0 ≤ -offset by omega)]
    omega
  · contradiction

theorem Frame.slot_injective {a b : Frame} {left right : Int} {slot : Reg}
    (hl : a.slot left = some slot) (hr : b.slot right = some slot) : left = right := by
  have leftSlot := (Frame.slot_offset hl).2.2.2
  have rightSlot := (Frame.slot_offset hr).2.2.2
  omega

def Frame.addressSlot (frame : Frame) (addr : Address) : Option Reg := do
  if addr.index.isSome then none
  else
    let base ← match addr.base with
      | some 4 => some frame.sp
      | some 5 => frame.fp
      | _ => none
    frame.slot (base + addr.displacement)

private def dataExpr : Operand → Option (Expr Reg)
  | .reg r => if isDataReg r then some (.var r) else none
  | .imm x => some (.lit x)
  | .mem _ => none

private def castWidth (sz : Size) (e : Expr Reg) : Expr Reg :=
  if sz.width == 64 then e else .cast .unsigned 64 32 e

private abbrev Assignment := Reg × Expr Reg

private def addressExpr (addr : Address) (sz : Size) : Option (Expr Reg) := do
  let base ← addr.base.mapM (fun r => dataExpr (.reg r))
  let idx ← addr.index.mapM (fun (r, scale) => do
    let operand ← dataExpr (.reg r)
    if scale == 1 then pure operand
    else if scale == 2 || scale == 4 || scale == 8 then
      pure (.bin .mul sz.width operand (.lit (BitVec.ofNat 64 scale)))
    else none)
  let disp : Expr Reg := .lit (BitVec.ofInt 64 addr.displacement)
  let main := match base, idx with
    | some b, some i => some (.bin .add sz.width b i)
    | some v, none | none, some v => some v
    | none, none => none
  match main with
  | none => pure (castWidth sz disp)
  | some expr =>
    if addr.displacement == 0 then
      if base.isSome && idx.isSome then pure expr else pure (castWidth sz expr)
    else pure (.bin .add sz.width expr disp)

private def aluOps (op : Bin) : Bool :=
  match op with
  | .add | .sub | .bxor | .band | .bor | .shl | .lshr | .rotl | .rotr => true
  | _ => false

private def masksCount (op : Bin) : Bool :=
  match op with
  | .shl | .lshr | .rotl | .rotr => true
  | _ => false

/-- Check the frame transition and lower one scalar instruction to the shared
concrete register semantics. Frame-pointer and stack-pointer copies are tracked
by offset, while RBP's observable saved value is still stored and restored. -/
def Instr.step (frame : Frame) : Instr → Option (Frame × List Assignment)
  | .mov .qword (.reg 5) (.reg 4) =>
    let pointer := .bin .add 64 (.var 4) (.lit (BitVec.ofInt 64 frame.sp))
    some ({ frame with fp := some frame.sp }, [(5, pointer)])
  | .mov .qword (.reg 4) (.reg 5) => do
    pure (← frame.changeSP (← frame.fp), [])
  | .alu op .qword 4 (.imm amount) => do
    if op == .add || op == .sub then
      let delta := if op == .add then amount.toInt else -amount.toInt
      pure (← frame.changeSP (frame.sp + delta), [])
    else none
  | .push src => do
    if !(src == 5 || isDataReg src) then none
    else
      let next ← frame.changeSP (frame.sp - 8)
      let slot ← next.slot next.sp
      pure (next, [(slot, .var src)])
  | .pop dst => do
    if !(dst == 5 || isDataReg dst) then none
    else
      let slot ← frame.slot frame.sp
      let next ← frame.changeSP (frame.sp + 8)
      pure ((if dst == 5 then { next with fp := none } else next), [(dst, .var slot)])
  | .mov .qword (.mem addr) (.reg src) => do
    if !isDataReg src then none
    else pure (frame, [(← frame.addressSlot addr, .var src)])
  | .mov .qword (.reg dst) (.mem addr) => do
    if !isDataReg dst then none
    else pure (frame, [(dst, .var (← frame.addressSlot addr))])
  | .mov sz (.reg dst) src => do
    if !isDataReg dst then none
    else pure (frame, [(dst, castWidth sz (← dataExpr src))])
  | .alu op sz dst src => do
    if !isDataReg dst || !aluOps op then none
    else
      let operand ← dataExpr src
      let operand := if masksCount op then
        .bin .band sz.width operand (.lit (BitVec.ofNat 64 (sz.width - 1)))
        else operand
      pure (frame, [(dst, .bin op sz.width (.var dst) operand)])
  | .lea sz dst addr => do
    if !isDataReg dst then none
    else pure (frame, [(dst, ← addressExpr addr sz)])
  | _ => none

private def Program.codeFrom (regs : List Reg) (frame : Frame) : Program → Option Code
  | [.ret] =>
    if frame.sp == 0 then some (.exit (.ret (regs.map Expr.var))) else none
  | [] => none
  | instr :: rest => do
    let (next, assignments) ← instr.step frame
    let code ← codeFrom regs next rest
    pure (assignments.foldr (fun (dst, value) tail => .assign dst value tail) code)

def Program.code (program : Program) (sig : Signature) : Option Code :=
  program.codeFrom (resultRegs.take sig.results.length ++ preservedRegs) {}

def Program.runFull (program : Program) (sig : Signature) (input : Inputs)
    (scratch : Regs) (mem : Memory) : Outcome :=
  match program.code sig with
  | none => .failed .badCFG mem
  | some c =>
    let regs := (argSubst sig).eval input scratch
    (c.run input [] regs regs mem).resume (fun _ _ after => .failed .badCFG after)

def Program.run (program : Program) (sig : Signature) (input : Inputs)
    (scratch : Regs) (mem : Memory) : Outcome :=
  match program.runFull sig input scratch mem with
  | .returned values after =>
    if values.drop sig.results.length == preservedRegs.map scratch then
      .returned (values.take sig.results.length) after
    else .failed .badCFG after
  | other => other

end NatIR.X64
