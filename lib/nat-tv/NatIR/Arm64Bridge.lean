import NatIR.Arm64Step

/-! Agreement of machine execution with the register-only lowering `Instr.prepend`, on which
the existing byte validator is based. -/

namespace NatIR.Arm64.Machine

open NatIR.Machine

def Logic.validated : Logic → Option Alu
  | .and => some .and | .orr => some .orr | .eor => some .eor | .ands => none

def validatedShift : Shift → Option Alu
  | .lsl => some .lsl | .lsr => some .lsr | .ror => some .ror | .asr => none

/-- The byte validator's syntax for an instruction, where the two models overlap. -/
def Instr.validated : Instr → Option Arm64.Instr
  | .addSub op false size rd rn rm shift amount =>
    some (.alu (if op = .add then .add else .sub) size rd.toNat rn.toNat
      (.shifted shift rm.toNat amount.toNat))
  | .logic op size rd rn rm shift amount => op.validated.map fun op =>
    .alu op size rd.toNat rn.toNat (.shifted shift rm.toNat amount.toNat)
  | .shiftReg kind size rd rn rm => (validatedShift kind).map fun op =>
    .alu op size rd.toNat rn.toNat (.reg rm.toNat)
  | .wide .movn size rd imm hw => some (.movn size rd.toNat imm.toNat (16 * hw.toNat))
  | .wide .movz size rd imm hw => some (.movz size rd.toNat imm.toNat (16 * hw.toNat))
  | .wide .movk size rd imm hw => some (.movk size rd.toNat imm.toNat (16 * hw.toNat))
  | _ => none

theorem read_eq (r : RegId) : Arm64.read r.toNat = regX r := by
  revert r; decide

theorem write_eq {r : RegId} {value : Expr Reg} {next code : Code}
    (h : Arm64.write r.toNat value next = some code) : code = assignX r value next := by
  unfold Arm64.write at h
  unfold assignX
  by_cases zero : r = 31
  · subst r; simpa [usable] using h.symm
  · have : r.toNat ≠ 31 := fun e => zero (BitVec.eq_of_toNat_eq e)
    simp only [zero, beq_iff_eq, this, ite_false] at h ⊢
    split at h <;> simp_all

private theorem amount_literal (amount : BitVec 6) :
    BitVec.ofNat 64 amount.toNat = amount.setWidth 64 := by
  revert amount; decide

private theorem lane_literal (imm : BitVec 16) (shift : Nat) :
    BitVec.ofNat 64 (imm.toNat <<< shift) = imm.setWidth 64 <<< shift := by
  apply BitVec.eq_of_toNat_eq
  have := imm.isLt
  simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (show imm.toNat < 2 ^ 64 by omega)]

private theorem mask_literal (shift : Nat) :
    BitVec.ofNat 64 (65535 <<< shift) = 0xffff#64 <<< shift := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft]

private theorem shifted_code {op : Alu} {size : Size} {rd rn rm : RegId} {kind : Shift}
    {amount : BitVec 6} {next code : Code}
    (h : (Arm64.Instr.alu op size rd.toNat rn.toNat
      (.shifted kind rm.toNat amount.toNat)).prepend next = some code) :
    code = assignX rd (.bin op.bin size.width (regX rn) (shiftedExpr size.width kind rm amount))
      next := by
  unfold Arm64.Instr.prepend at h
  dsimp only at h
  split at h
  · contradiction
  · by_cases ok : (usable rm.toNat && decide (amount.toNat < size.width)) = true
    · have operand : Operand.expr size (.shifted kind rm.toNat amount.toNat) =
          some (shiftedExpr size.width kind rm amount) := by
        rw [Operand.expr, ite_eq_left ok, read_eq, amount_literal]; rfl
      replace h : ((Operand.expr size (.shifted kind rm.toNat amount.toNat)).bind some).bind
        (fun e => Arm64.write rd.toNat (.bin op.bin size.width (Arm64.read rn.toNat) e) next) =
          some code := h
      rw [operand, read_eq] at h
      exact write_eq h
    · have operand : Operand.expr size (.shifted kind rm.toNat amount.toNat) = none := by
        rw [Operand.expr, ite_eq_right ok]
      replace h : ((Operand.expr size (.shifted kind rm.toNat amount.toNat)).bind some).bind
        (fun e => Arm64.write rd.toNat (.bin op.bin size.width (Arm64.read rn.toNat) e) next) =
          some code := h
      rw [operand] at h
      contradiction

private theorem register_code {op : Alu} {size : Size} {rd rn rm : RegId} {next code : Code}
    (shift : op.isShift = true)
    (h : (Arm64.Instr.alu op size rd.toNat rn.toNat (.reg rm.toNat)).prepend next = some code) :
    code = assignX rd (.bin op.bin size.width (regX rn)
      (.bin .band size.width (regX rm) (.lit (BitVec.ofNat 64 (size.width - 1))))) next := by
  unfold Arm64.Instr.prepend at h
  dsimp only at h
  split at h
  · contradiction
  · replace h : ((Operand.expr size (.reg rm.toNat)).bind fun x => if op.isShift then
        some (.bin .band size.width x (.lit (BitVec.ofNat 64 (size.width - 1)))) else some x).bind
        (fun e => Arm64.write rd.toNat (.bin op.bin size.width (Arm64.read rn.toNat) e) next) =
          some code := h
    rw [Operand.expr] at h
    split at h
    · simp only [Option.bind_some, read_eq] at h
      exact write_eq h
    · contradiction

/-- Prefixing validated code with an instruction has the effect of executing its machine form. -/
theorem prepend_sound (i : Instr) (s : State) (input : Inputs) (mem : Memory)
    {j : Arm64.Instr} {next code : Code}
    (overlap : i.validated = some j) (lowered : j.prepend next = some code) :
    ∃ t, exec i s = .ok t ∧ t.mem = s.mem ∧ t.pc = s.pc + 4 ∧
      code.run input machineRegs s.view s.view mem =
        next.run input machineRegs t.view t.view mem := by
  have here : Agree s.view s := fun _ _ => rfl
  cases i with
  | addSub op setFlags size rd rn rm shift amount =>
    cases setFlags with
    | true => simp [Instr.validated] at overlap
    | false =>
      simp only [Instr.validated, Option.some.injEq] at overlap
      subst j
      refine ⟨_, rfl, rfl, rfl, ?_⟩
      rw [shifted_code lowered, run_assignX]
      simp only [shiftedExpr, Expr.eval, eval_regX here, shiftValue_eval]
      cases op <;> simp only [reduceCtorEq, ite_true, ite_false, Alu.bin, view_next]
      · rw [show Bin.add = AddSub.add.bin from rfl, ← AddSub.exec_value, trim_size]; rfl
      · rw [show Bin.sub = AddSub.sub.bin from rfl, ← AddSub.exec_value, trim_size]; rfl
  | logic op size rd rn rm shift amount =>
    cases op <;> simp only [Instr.validated, Logic.validated, Option.map_some, Option.map_none,
      Option.some.injEq, reduceCtorEq] at overlap
    all_goals
      subst j
      refine ⟨_, rfl, rfl, rfl, ?_⟩
      rw [shifted_code lowered, run_assignX]
      simp only [shiftedExpr, Expr.eval, eval_regX here, shiftValue_eval]
    · rw [show Alu.and.bin = Logic.and.bin from rfl, ← Logic.exec_value, trim_size]; rfl
    · rw [show Alu.orr.bin = Logic.orr.bin from rfl, ← Logic.exec_value, trim_size]; rfl
    · rw [show Alu.eor.bin = Logic.eor.bin from rfl, ← Logic.exec_value, trim_size]; rfl
  | shiftReg kind size rd rn rm =>
    cases kind <;> simp only [Instr.validated, validatedShift, Option.map_some, Option.map_none,
      Option.some.injEq, reduceCtorEq] at overlap
    all_goals
      subst j
      refine ⟨_, rfl, rfl, rfl, ?_⟩
      rw [register_code rfl lowered, run_assignX]
      simp only [Expr.eval, eval_regX here]
    · rw [show Alu.lsl.bin = Shift.lsl.bin from rfl, shiftReg_eval]; rfl
    · rw [show Alu.lsr.bin = Shift.lsr.bin from rfl, shiftReg_eval]; rfl
    · rw [show Alu.ror.bin = Shift.ror.bin from rfl, shiftReg_eval]; rfl
  | wide op size rd imm hw =>
    cases op <;> simp only [Instr.validated, Option.some.injEq] at overlap <;> subst j <;>
      refine ⟨_, rfl, rfl, rfl, ?_⟩ <;> simp only [Arm64.Instr.prepend] at lowered <;>
      split at lowered <;> try contradiction
    all_goals
      rw [write_eq lowered, run_assignX]
      simp only [Expr.eval, read_eq, eval_regX here, lane_literal, mask_literal, movk_eval]
      rfl
  | _ => simp [Instr.validated] at overlap

end NatIR.Arm64.Machine
