import NatIR.Arm64Bridge
import NatIR.CodeRegion
import ARM64.ControlValidation

/-! Machine execution of the programs accepted by the ARM64 control-flow validator.

`Instr.lowered` relates a machine instruction to the validator's syntax. `lowered_sound` shows that
executing the former matches one block of `Program.controlBlocks`, including flags and the next
program counter. `machineCheck` compares `Machine.decode` with the validator's decoder on every word
of a slice, so `control_machine_sound` speaks only about `Machine.step`. -/

namespace NatIR.Arm64.Machine

open NatIR.Machine

/-! ### Correspondence of the two instruction syntaxes -/

/-- The validator's decoder writes an unshifted register operand without a shift. -/
def operandOf (shift : Shift) (rm : RegId) (amount : BitVec 6) : Operand :=
  if amount = 0 then .reg rm.toNat else .shifted shift rm.toNat amount.toNat

def AddSub.alu : AddSub → Alu | .add => .add | .sub => .sub

/-- The NatIR comparison tested by a condition after `CMP`. -/
def Cond.compared : Cond → Option Cmp
  | .eq => some .eq | .ne => some .ne | .hs => some .uge | .lo => some .ult
  | .hi => some .ugt | .ls => some .ule | .ge => some .sge | .lt => some .slt
  | .gt => some .sgt | .le => some .sle | .mi | .pl | .vs | .vc => none

/-- The control validator's syntax for a machine instruction. -/
def Instr.lowered : Instr → Option Arm64.Instr
  | .addSub op false size rd rn rm shift amount =>
    some (.alu op.alu size rd.toNat rn.toNat (operandOf shift rm amount))
  | .addSub .sub true size rd rn rm shift amount =>
    if rd = 31 then some (.cmp size rn.toNat (operandOf shift rm amount)) else none
  | .addSubImm op false size rd rn imm shift12 =>
    if rd = 31 ∨ rn = 31 then none
    else some (.alu op.alu size rd.toNat rn.toNat (.imm (immValue imm shift12)))
  | .addSubImm .sub true size rd rn imm shift12 =>
    if rd = 31 ∧ rn ≠ 31 then some (.cmp size rn.toNat (.imm (immValue imm shift12))) else none
  | .logic op size rd rn rm shift amount =>
    op.validated.map (.alu · size rd.toNat rn.toNat (operandOf shift rm amount))
  | .logicImm op size rd rn n immr imms =>
    if rd = 31 then none
    else op.validated.map
      (.alu · size rd.toNat rn.toNat (.imm ((bitmask size n immr imms).getD 0)))
  | .extr size rd rn rm lsb =>
    if rn = rm then some (.alu .ror size rd.toNat rn.toNat (.imm (BitVec.ofNat 64 lsb.toNat)))
    else some (.extr size rd.toNat rn.toNat rm.toNat lsb.toNat)
  | .shiftReg kind size rd rn rm =>
    (validatedShift kind).map (.alu · size rd.toNat rn.toNat (.reg rm.toNat))
  | .shiftImm .lsl size rd rn amount =>
    some (.alu .lsl size rd.toNat rn.toNat (.imm (BitVec.ofNat 64 amount.toNat)))
  | .shiftImm .lsr size rd rn amount =>
    some (.alu .lsr size rd.toNat rn.toNat (.imm (BitVec.ofNat 64 amount.toNat)))
  | .wide .movn size rd imm hw => some (.movn size rd.toNat imm.toNat (16 * hw.toNat))
  | .wide .movz size rd imm hw => some (.movz size rd.toNat imm.toNat (16 * hw.toNat))
  | .wide .movk size rd imm hw => some (.movk size rd.toNat imm.toNat (16 * hw.toNat))
  | .b imm => some (.branch imm.toInt)
  | .bcond cond imm => cond.compared.map (.bcond · imm.toInt)
  | .cbz size nonzero rt imm => some (.cbz size rt.toNat nonzero imm.toInt)
  | .ret rn => if rn = 30 then some .ret else none
  | _ => none

/-! ### The state relation -/

/-- The validator's registers X0..X17 are the machine's, and its five comparison slots hold the
predicates that the machine derives from NZCV. -/
structure Tracks (regs : Regs) (s : State) : Prop where
  low : ∀ r < 18, regs r = s.view r
  flags : ∀ cc slot, (cc, slot) ∈ comparisonSlots →
    (regs slot != 0) = (condition cc).holds s.flags

/-- Everything the validated fragment must leave alone: X18..X30, SP, and memory. -/
structure Preserves (s t : State) : Prop where
  high : ∀ r : Fin 31, 18 ≤ r.val → t.x r = s.x r
  sp : t.sp = s.sp
  mem : t.mem = s.mem

theorem Preserves.refl (s : State) : Preserves s s := ⟨fun _ _ => rfl, rfl, rfl⟩
theorem Preserves.trans {s t u : State} (a : Preserves s t) (b : Preserves t u) :
    Preserves s u :=
  ⟨fun r h => (b.high r h).trans (a.high r h), b.sp.trans a.sp, b.mem.trans a.mem⟩

theorem usable_cases {r : RegId} (h : usable r.toNat = true) : r = 31 ∨ r.toNat < 18 := by
  revert r; decide

/-- Agreement on X0..X17 alone, which writes to the comparison slots preserve. -/
abbrev Low (regs : Regs) (s : State) : Prop := ∀ r < 18, regs r = s.view r

theorem eval_read {regs : Regs} {s : State} (h : Low regs s) (r : RegId)
    (ok : usable r.toNat = true) (input : Inputs) :
    (Arm64.read r.toNat).eval input regs = s.readX r := by
  rcases usable_cases ok with rfl | small
  · rfl
  · have ne : (r.toNat == 31) = false := by simp; omega
    simp only [Arm64.read, ne, Bool.false_eq_true, ite_false, Expr.eval, h _ small, State.view,
      State.readX, show r.toNat < 31 by omega, dite_true]

theorem slot_high {cc : Cmp} {slot : Reg} (h : (cc, slot) ∈ comparisonSlots) : 32 ≤ slot := by
  simp only [comparisonSlots, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide

/-- A validated register write, on both sides. -/
theorem write_tracks {regs : Regs} {s : State} (h : Tracks regs s) (rd : RegId) {value : Expr Reg}
    {next code : Code} (lowered : Arm64.write rd.toNat value next = some code) (input : Inputs)
    {v : Word} (same : value.eval input regs = v) :
    Preserves s (s.writeX rd v) ∧ ∃ regs', Tracks regs' (s.writeX rd v) ∧
      ∀ mem, code.run input controlCarry regs regs mem =
        next.run input controlCarry regs' regs' mem := by
  unfold Arm64.write at lowered
  split at lowered
  · contradiction
  · rename_i ok
    rcases usable_cases (by simpa using ok) with rfl | small
    · have : code = next := by simpa using lowered.symm
      subst code
      rw [writeX_zero]
      exact ⟨.refl s, regs, h, fun _ => rfl⟩
    · have ne : (rd.toNat == 31) = false := by simp; omega
      simp only [ne, Bool.false_eq_true, ite_false, Option.some.injEq] at lowered
      subst code v
      have ne31 : rd ≠ 31 := by intro e; subst e; exact absurd small (by decide)
      refine ⟨⟨fun r high => ?_, rfl, rfl⟩, regs.set rd.toNat (value.eval input regs), ⟨?_, ?_⟩,
        fun mem => ?_⟩
      · exact ite_eq_right (show ¬ r.val = rd.toNat by omega)
      · intro r hr
        rw [view_writeX _ _ _ ne31]
        simp only [Regs.set, h.low r hr]
      · intro cc slot member
        have := slot_high member
        rw [set_other _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le small
          (Nat.le_trans (by decide) this)))]
        exact h.flags cc slot member
      · refine run_assign _ _ _ _ _ _ _ ?_
        have : List.contains (List.range 18) rd.toNat = true := range_contains small
        simp only [controlCarry, List.contains_eq_mem, List.mem_append, decide_eq_true_eq] at this ⊢
        exact Or.inl this

theorem Tracks.next {regs : Regs} {s : State} (h : Tracks regs s) : Tracks regs s.next :=
  ⟨h.low, h.flags⟩
theorem Preserves.next {s t : State} (h : Preserves s t) : Preserves s t.next :=
  ⟨h.high, h.sp, h.mem⟩

/-! ### Data processing -/

theorem bin_congr (op : Bin) {w : Nat} {x y y' : Word} (h : y.setWidth w = y'.setWidth w) :
    op.eval w x y = op.eval w x y' := by
  cases op <;> simp only [Bin.eval, h]

private theorem alu_code {op : Alu} {size : Size} {rd : Nat} {rn : RegId} {rhs : Operand}
    {next code : Code}
    (h : (Arm64.Instr.alu op size rd rn.toNat rhs).prepend next = some code) :
    usable rn.toNat = true ∧ op.checkRhs size rhs = true ∧ ∃ e, op.rhsExpr size rhs = some e ∧
      Arm64.write rd (.bin op.bin size.width (Arm64.read rn.toNat) e) next = some code := by
  unfold Arm64.Instr.prepend at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i ok
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at ok
    refine ⟨ok.1, ok.2, ?_⟩
    cases he : op.rhsExpr size rhs with
    | none => rw [he] at h; contradiction
    | some e => rw [he] at h; exact ⟨e, rfl, h⟩

private theorem amount_word (amount : BitVec 6) :
    BitVec.ofNat 64 amount.toNat = amount.setWidth 64 := by
  revert amount; decide

private theorem operand_expr {size : Size} {shift : Shift} {rm : RegId} {amount : BitVec 6}
    {e : Expr Reg} (h : (operandOf shift rm amount).expr size = some e) {regs : Regs} {s : State}
    (tracks : Low regs s) (input : Inputs) :
    (e.eval input regs).setWidth size.width =
      shiftValue shift ((s.readX rm).setWidth size.width) amount.toNat := by
  unfold operandOf at h
  split at h
  · subst amount
    simp only [Operand.expr] at h
    split at h
    · rename_i ok
      cases h
      rw [eval_read tracks rm ok]
      cases shift <;> simp [shiftValue, BitVec.rotateRight_def]
    · contradiction
  · simp only [Operand.expr] at h
    split at h
    · rename_i ok
      cases h
      have ok := (Bool.and_eq_true_iff.mp ok).1
      rw [Expr.eval, eval_read tracks rm ok, Expr.eval, amount_word, shiftValue_eval, trim_size]
    · contradiction

private theorem rhs_plain {op : Alu} (plain : op.isShift = false) (size : Size) (rhs : Operand) :
    op.rhsExpr size rhs = rhs.expr size := by
  unfold Alu.rhsExpr
  cases rhs.expr size <;> cases rhs <;> simp [plain]

/-- A data-processing instruction whose result is `v` agrees with the prefixed block. -/
private theorem alu_tracks {op : Alu} {size : Size} {rd rn : RegId} {rhs : Operand}
    {next code : Code} {regs : Regs} {s : State} (input : Inputs)
    (h : (Arm64.Instr.alu op size rd.toNat rn.toNat rhs).prepend next = some code)
    (tracks : Tracks regs s) (y v : Word)
    (rhs_eval : ∀ e, op.rhsExpr size rhs = some e →
      (e.eval input regs).setWidth size.width = y.setWidth size.width)
    (value : op.bin.eval size.width (s.readX rn) y = v) :
    Preserves s (s.writeX rd v) ∧ ∃ regs', Tracks regs' (s.writeX rd v) ∧
      ∀ mem, code.run input controlCarry regs regs mem =
        next.run input controlCarry regs' regs' mem := by
  obtain ⟨okn, _, e, he, written⟩ := alu_code h
  refine write_tracks tracks rd written input ?_
  rw [Expr.eval, eval_read tracks.low rn okn, bin_congr _ (rhs_eval e he), value]

private theorem rotate_window {w : Nat} (a : BitVec w) (k : Nat) (h : k < w) :
    a.rotateRight k = bits (a ++ a) k w := by
  rw [← extr_value a a k h, BitVec.rotateRight_def, Nat.mod_eq_of_lt h, BitVec.or_comm]

/-- Validated data processing matches machine execution, up to the program counter. -/
theorem data_sound (i : Instr) (s : State) (input : Inputs) {regs : Regs} {j : Arm64.Instr}
    {next code : Code} (tracks : Tracks regs s) (overlap : i.lowered = some j)
    (lowered : j.prepend next = some code) :
    ∃ t, exec i s = .ok t ∧ Preserves s t ∧ t.pc = s.pc + 4 ∧ ∃ regs', Tracks regs' t ∧
      ∀ mem, code.run input controlCarry regs regs mem =
        next.run input controlCarry regs' regs' mem := by
  have finish (rd : RegId) (v : Word) (h : Preserves s (s.writeX rd v) ∧
      ∃ regs', Tracks regs' (s.writeX rd v) ∧ ∀ mem, code.run input controlCarry regs regs mem =
        next.run input controlCarry regs' regs' mem) :
      Preserves s (s.writeX rd v).next ∧ (s.writeX rd v).next.pc = s.pc + 4 ∧
        ∃ regs', Tracks regs' (s.writeX rd v).next ∧
          ∀ mem, code.run input controlCarry regs regs mem =
            next.run input controlCarry regs' regs' mem :=
    ⟨h.1.next, rfl, h.2.elim fun r p => ⟨r, p.1.next, p.2⟩⟩
  cases i with
  | addSub op setFlags size rd rn rm shift amount =>
    cases setFlags with
    | true =>
      cases op <;> simp only [Instr.lowered] at overlap
      · contradiction
      · split at overlap <;> cases overlap
        contradiction
    | false =>
      cases overlap
      refine ⟨_, rfl, finish rd _ ?_⟩
      refine alu_tracks input lowered tracks
        ((shiftValue shift ((s.readX rm).setWidth size.width) amount.toNat).setWidth 64) _
        (fun e he => ?_) ?_
      · rw [rhs_plain (by cases op <;> rfl)] at he
        rw [operand_expr he tracks.low, trim_size]
      · rw [show op.alu.bin = op.bin by cases op <;> rfl, ← AddSub.exec_value, trim_size]; rfl
  | addSubImm op setFlags size rd rn imm shift12 =>
    cases setFlags with
    | true =>
      cases op <;> simp only [Instr.lowered] at overlap
      · contradiction
      · split at overlap <;> cases overlap
        contradiction
    | false =>
      simp only [Instr.lowered] at overlap
      split at overlap
      · contradiction
      · rename_i general
        cases overlap
        have rd31 : rd ≠ 31 := fun e => general (.inl e)
        have rn31 : rn ≠ 31 := fun e => general (.inr e)
        have source : s.readSP rn = s.readX rn := by
          have := rn.isLt
          have : rn.toNat ≠ 31 := fun e => rn31 (BitVec.eq_of_toNat_eq e)
          simp only [State.readSP, State.readX, show rn.toNat < 31 by omega, dite_true]
        refine ⟨(s.writeX rd ((op.exec ((s.readSP rn).setWidth size.width)
          ((immValue imm shift12).setWidth size.width)).1.setWidth 64)).next, ?_, finish rd _ ?_⟩
        · simp only [exec, Bool.false_eq_true, ite_false, State.writeSP, rd31]
        · refine alu_tracks input lowered tracks (immValue imm shift12) _ (fun e he => ?_) ?_
          · rw [rhs_plain (by cases op <;> rfl)] at he
            cases he; rfl
          · rw [show op.alu.bin = op.bin by cases op <;> rfl, ← AddSub.exec_value, source]
  | logic op size rd rn rm shift amount =>
    cases op <;> simp only [Instr.lowered, Logic.validated, Option.map_some, Option.map_none,
      Option.some.injEq, reduceCtorEq] at overlap
    all_goals
      subst j
      refine ⟨_, rfl, finish rd _ ?_⟩
      refine alu_tracks input lowered tracks
        ((shiftValue shift ((s.readX rm).setWidth size.width) amount.toNat).setWidth 64) _
        (fun e he => ?_) ?_
    · rw [rhs_plain rfl] at he; rw [operand_expr he tracks.low, trim_size]
    · rw [show Alu.and.bin = Logic.and.bin from rfl, ← Logic.exec_value, trim_size]
    · rw [rhs_plain rfl] at he; rw [operand_expr he tracks.low, trim_size]
    · rw [show Alu.orr.bin = Logic.orr.bin from rfl, ← Logic.exec_value, trim_size]
    · rw [rhs_plain rfl] at he; rw [operand_expr he tracks.low, trim_size]
    · rw [show Alu.eor.bin = Logic.eor.bin from rfl, ← Logic.exec_value, trim_size]
  | logicImm op size rd rn n immr imms =>
    simp only [Instr.lowered] at overlap
    split at overlap
    · contradiction
    · rename_i rd31
      cases validated : op.validated with
      | none => simp [validated] at overlap
      | some op' =>
        simp only [validated, Option.map_some, Option.some.injEq] at overlap
        subst j
        have general : op ≠ .ands := by rintro rfl; contradiction
        have plain : op'.isShift = false ∧ op'.bin = op.bin := by
          cases op <;> cases validated <;> exact ⟨rfl, rfl⟩
        refine ⟨(s.writeX rd ((op.exec ((s.readX rn).setWidth size.width)
          (((bitmask size n immr imms).getD 0).setWidth size.width)).setWidth 64)).next, ?_,
          finish rd _ ?_⟩
        · simp only [exec, general, ite_false, State.writeSP, rd31]
        · refine alu_tracks input lowered tracks ((bitmask size n immr imms).getD 0) _
            (fun e he => ?_) ?_
          · rw [rhs_plain plain.1] at he; cases he; rfl
          · rw [plain.2, ← Logic.exec_value]
  | extr size rd rn rm lsb =>
    simp only [Instr.lowered] at overlap
    split at overlap
    · subst rm
      cases overlap
      refine ⟨_, rfl, finish rd _ ?_⟩
      have small : lsb.toNat < size.width := by
        have := (alu_code lowered).2.1
        simp only [Alu.checkRhs, Alu.isShift, ite_true, decide_eq_true_eq, BitVec.toNat_ofNat] at this
        have := lsb.isLt
        omega
      refine alu_tracks input lowered tracks (BitVec.ofNat 64 lsb.toNat) _ (fun e he => ?_) ?_
      · cases he; rfl
      · simp only [Alu.bin, Bin.eval, small_literal size _ (Nat.le_of_lt small),
          rotate_window _ _ small, Nat.mod_eq_of_lt small]
    · cases overlap
      simp only [Arm64.Instr.prepend] at lowered
      split at lowered
      · rename_i ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨⟨okn, okm⟩, small⟩ := ok
        refine ⟨_, rfl, finish rd _ (write_tracks tracks rd lowered input ?_)⟩
        simp only [Expr.eval, eval_read tracks.low _ okn, eval_read tracks.low _ okm,
          extr_eval _ _ _ _ small, Nat.mod_eq_of_lt small]
      · contradiction
  | shiftReg kind size rd rn rm =>
    cases kind <;> simp only [Instr.lowered, validatedShift, Option.map_some, Option.map_none,
      Option.some.injEq, reduceCtorEq] at overlap
    all_goals
      subst j
      refine ⟨_, rfl, finish rd _ ?_⟩
      refine alu_tracks input lowered tracks
        (Bin.eval .band size.width (s.readX rm) (BitVec.ofNat 64 (size.width - 1))) _
        (fun e he => ?_) (by
          first
          | exact shiftReg_eval .lsl size _ _
          | exact shiftReg_eval .lsr size _ _
          | exact shiftReg_eval .ror size _ _)
      simp only [Alu.rhsExpr, Operand.expr] at he
      split at he
      · rename_i ok
        cases he
        rw [Expr.eval, eval_read tracks.low rm ok]
        rfl
      · contradiction
  | shiftImm kind size rd rn amount =>
    cases kind <;> simp only [Instr.lowered, Option.some.injEq, reduceCtorEq] at overlap
    all_goals
      subst j
      refine ⟨_, rfl, finish rd _ ?_⟩
      refine alu_tracks input lowered tracks (amount.setWidth 64) _
        (fun e he => ?_) (by
          first
          | exact shiftValue_eval .lsl size _ _
          | exact shiftValue_eval .lsr size _ _)
      rw [amount_word] at he
      cases he; rfl
  | wide op size rd imm hw =>
    have lane (shift : Nat) : BitVec.ofNat 64 (imm.toNat <<< shift) = imm.setWidth 64 <<< shift := by
      apply BitVec.eq_of_toNat_eq
      have := imm.isLt
      simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (show imm.toNat < 2 ^ 64 by omega)]
    have mask (shift : Nat) : BitVec.ofNat 64 (65535 <<< shift) = 0xffff#64 <<< shift := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft]
    cases op <;> cases overlap <;> refine ⟨_, rfl, finish rd _ ?_⟩ <;>
      simp only [Arm64.Instr.prepend] at lowered <;> split at lowered <;> try contradiction
    · exact write_tracks tracks rd lowered input (by simp only [Expr.eval, lane])
    · exact write_tracks tracks rd lowered input (by simp only [Expr.eval, lane])
    · have ok : usable rd.toNat = true := by
        unfold Arm64.write at lowered
        split at lowered
        · contradiction
        · rename_i ok; simpa using ok
      exact write_tracks tracks rd lowered input
        (by simp only [Expr.eval, lane, mask, eval_read tracks.low rd ok, movk_eval])
  | b | cbz => cases overlap; contradiction
  | bcond cond => cases cond <;> cases overlap <;> contradiction
  | ret => simp only [Instr.lowered] at overlap; split at overlap <;> cases overlap; contradiction
  | _ => contradiction

/-! ### Control flow -/

theorem target_spec {pc length dest : Nat} {displacement : Int}
    (h : target pc length displacement = some dest) :
    dest < length ∧ (dest : Int) = pc + displacement := by
  unfold target at h
  dsimp only at h
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    cases h
    exact ⟨ok.2, Int.toNat_of_nonneg ok.1⟩
  · contradiction

/-- The address of instruction `index` of a slice at `base`. -/
def pcOf (base : Word) (index : Nat) : Word := base + BitVec.ofNat 64 (4 * index)

theorem pcOf_branch (base : Word) {pc dest n : Nat} (imm : BitVec n)
    (h : (dest : Int) = pc + imm.toInt) : branchTarget (pcOf base pc) imm = pcOf base dest := by
  have shifted : imm.signExtend 64 <<< 2 = BitVec.ofInt 64 (imm.toInt * 4) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofInt_mul]; rfl
  unfold branchTarget pcOf
  rw [shifted, BitVec.add_assoc, ← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast,
    ← BitVec.ofInt_add]
  congr 2
  omega

theorem pcOf_next (base : Word) {pc dest : Nat} (h : (dest : Int) = pc + 1) :
    pcOf base pc + 4 = pcOf base dest := by
  have : dest = pc + 1 := by omega
  subst dest
  unfold pcOf
  rw [BitVec.add_assoc, Nat.mul_add, BitVec.ofNat_add]; rfl

theorem Tracks.jump {regs : Regs} {s : State} (h : Tracks regs s) (pc : Word) :
    Tracks regs { s with pc } := ⟨h.low, h.flags⟩
theorem Preserves.jump (s : State) (pc : Word) : Preserves s { s with pc } :=
  ⟨fun _ _ => rfl, rfl, rfl⟩

private theorem cmp_congr (cc : Cmp) {w : Nat} {x y y' : Word}
    (h : y.setWidth w = y'.setWidth w) : cc.eval w x y = cc.eval w x y' := by
  cases cc <;> simp only [Cmp.eval, h]

/-- `CMP` writes the validator's five predicates and the machine's NZCV consistently. -/
private theorem compare_tracks {size : Size} {rn : RegId} {rhs : Operand} {next code : Code}
    {regs : Regs} {s : State} (input : Inputs)
    (h : compareCode size rn.toNat rhs next = some code) (tracks : Tracks regs s) (y : Word)
    (rhs_eval : ∀ e, rhs.expr size = some e → ∀ regs, Low regs s →
      (e.eval input regs).setWidth size.width = y.setWidth size.width) :
    ∃ regs', Tracks regs' { s with flags := (AddSub.sub.exec ((s.readX rn).setWidth size.width)
        (y.setWidth size.width)).2 } ∧ ∀ mem,
      code.run input controlCarry regs regs mem =
        next.run input controlCarry regs' regs' mem := by
  unfold compareCode at h
  split at h
  · contradiction
  · rename_i ok
    have ok : usable rn.toNat = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at ok
      exact ok.1
    cases he : rhs.expr size with
    | none => rw [he] at h; contradiction
    | some e =>
      rw [he] at h
      cases h
      have value (cc : Cmp) (regs : Regs) (low : Low regs s) :
          (Expr.cmp cc size.width (Arm64.read rn.toNat) e).eval input regs =
            cc.eval size.width (s.readX rn) y := by
        rw [Expr.eval, eval_read low rn ok, cmp_congr _ (rhs_eval e he _ low)]
      have keep {regs : Regs} (low : Low regs s) (slot : Reg) (v : Word) (high : 18 ≤ slot) :
          Low (regs.set slot v) s := fun r hr => by
        rw [set_other _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hr high))]; exact low r hr
      have l1 := keep tracks.low 32 (Cmp.eq.eval size.width (s.readX rn) y) (by decide)
      have l2 := keep l1 33 (Cmp.uge.eval size.width (s.readX rn) y) (by decide)
      have l3 := keep l2 34 (Cmp.ule.eval size.width (s.readX rn) y) (by decide)
      have l4 := keep l3 35 (Cmp.slt.eval size.width (s.readX rn) y) (by decide)
      have l5 := keep l4 36 (Cmp.sle.eval size.width (s.readX rn) y) (by decide)
      refine ⟨_, ⟨fun r hr => (l5 r hr).trans (agree_flags s _ r (Nat.lt_trans hr (by decide))).symm,
        ?_⟩, fun mem => ?_⟩
      · intro cc slot member
        rw [condition_sound]
        simp only [comparisonSlots, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
          at member
        rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      · simp only [comparisonSlots, List.foldr]
        rw [run_assign _ _ _ _ _ _ _ (by decide), value _ _ tracks.low,
          run_assign _ _ _ _ _ _ _ (by decide), value _ _ l1,
          run_assign _ _ _ _ _ _ _ (by decide), value _ _ l2,
          run_assign _ _ _ _ _ _ _ (by decide), value _ _ l3,
          run_assign _ _ _ _ _ _ _ (by decide), value _ _ l4]

/-- What one validated block and one machine step have in common. -/
inductive Matched (base : Word) (length : Nat) (sig : Signature) (code : Code) (input : Inputs)
    (regs : Regs) (s t : State) : Prop where
  | jump (dest : Nat) (regs' : Regs) (inside : dest < length) (tracks : Tracks regs' t)
      (pc : t.pc = pcOf base dest)
      (run : ∀ mem, code.run input controlCarry regs regs mem = .jump dest regs' mem)
  | ret (pc : t.pc = s.x 30)
      (run : ∀ mem, code.run input controlCarry regs regs mem = .stop (.returned
        ((List.range sig.results.length).map fun r => t.readX (BitVec.ofNat 5 r)) mem))

/-- One machine instruction executes one block of the ARM64 control validator. -/
theorem lowered_sound (i : Instr) (s : State) (input : Inputs) {regs : Regs} {j : Arm64.Instr}
    {code : Code} {base : Word} {pc length : Nat} {sig : Signature}
    (arity : sig.results.length ≤ 18) (tracks : Tracks regs s) (here : s.pc = pcOf base pc)
    (overlap : i.lowered = some j) (lowered : j.controlCode pc length sig = some code) :
    ∃ t, exec i s = .ok t ∧ Preserves s t ∧ Matched base length sig code input regs s t := by
  have data (known : j.controlCode pc length sig =
      (target pc length 1).bind fun next => j.prepend (.exit (.br next))) :
      ∃ t, exec i s = .ok t ∧ Preserves s t ∧ Matched base length sig code input regs s t := by
    rw [known] at lowered
    cases ht : target pc length 1 with
    | none => rw [ht] at lowered; contradiction
    | some dest =>
      rw [ht] at lowered
      obtain ⟨inside, eq⟩ := target_spec ht
      obtain ⟨t, ran, kept, tpc, regs', tr, run⟩ := data_sound i s input tracks overlap lowered
      exact ⟨t, ran, kept, .jump dest regs' inside tr (by rw [tpc, here, pcOf_next base eq]) run⟩
  have compare (size : Size) (rn : RegId) (rhs : Operand) (y : Word) (t : State)
      (known : j = .cmp size rn.toNat rhs) (ran : exec i s = .ok t)
      (result : t = { s with flags := (AddSub.sub.exec ((s.readX rn).setWidth size.width)
        (y.setWidth size.width)).2, pc := s.pc + 4 })
      (rhs_eval : ∀ e, rhs.expr size = some e → ∀ regs, Low regs s →
        (e.eval input regs).setWidth size.width = y.setWidth size.width) :
      ∃ t, exec i s = .ok t ∧ Preserves s t ∧ Matched base length sig code input regs s t := by
    subst j
    simp only [Arm64.Instr.controlCode] at lowered
    cases ht : target pc length 1 with
    | none => rw [ht] at lowered; contradiction
    | some dest =>
      rw [ht] at lowered
      obtain ⟨inside, eq⟩ := target_spec ht
      obtain ⟨regs', tr, run⟩ := compare_tracks input lowered tracks y rhs_eval
      refine ⟨t, ran, ?_, .jump dest regs' inside ?_ ?_ run⟩ <;> subst t
      · exact ⟨fun _ _ => rfl, rfl, rfl⟩
      · exact tr.jump _
      · rw [here, pcOf_next base eq]
  cases i with
  | addSub op setFlags size rd rn rm shift amount =>
    cases setFlags with
    | false => cases overlap; exact data rfl
    | true =>
      cases op <;> simp only [Instr.lowered] at overlap
      · contradiction
      · split at overlap <;> cases overlap
        subst rd
        refine compare size rn _
          ((shiftValue shift ((s.readX rm).setWidth size.width) amount.toNat).setWidth 64) _ rfl rfl
          ?_ fun e he regs low => by rw [operand_expr he low, trim_size]
        rw [writeX_zero, trim_size]; rfl
  | addSubImm op setFlags size rd rn imm shift12 =>
    cases setFlags with
    | false =>
      have plain := overlap
      simp only [Instr.lowered] at plain
      split at plain <;> cases plain
      exact data rfl
    | true =>
      cases op <;> simp only [Instr.lowered] at overlap
      · contradiction
      · split at overlap <;> cases overlap
        rename_i special
        obtain ⟨rfl, rn31⟩ := special
        have source : s.readSP rn = s.readX rn := by
          have := rn.isLt
          have : rn.toNat ≠ 31 := fun e => rn31 (BitVec.eq_of_toNat_eq e)
          simp only [State.readSP, State.readX, show rn.toNat < 31 by omega, dite_true]
        refine compare size rn _ (immValue imm shift12) _ rfl rfl ?_ fun e he regs _ => by
          cases he; rfl
        rw [writeX_zero, ← source]; rfl
  | logic op =>
    have plain := overlap
    cases op <;> cases plain <;> exact data rfl
  | logicImm op =>
    have plain := overlap
    simp only [Instr.lowered] at plain
    split at plain
    · contradiction
    · cases op <;> cases plain <;> exact data rfl
  | extr =>
    have plain := overlap
    simp only [Instr.lowered] at plain
    split at plain <;> cases plain <;> exact data rfl
  | shiftReg kind | shiftImm kind =>
    have plain := overlap
    cases kind <;> cases plain <;> exact data rfl
  | wide op =>
    have plain := overlap
    cases op <;> cases plain <;> exact data rfl
  | b imm =>
    cases overlap
    simp only [Arm64.Instr.controlCode, Option.map_eq_some_iff] at lowered
    obtain ⟨dest, ht, rfl⟩ := lowered
    obtain ⟨inside, eq⟩ := target_spec ht
    exact ⟨_, rfl, .jump s _, .jump dest regs inside (tracks.jump _)
      (by simp only [here, pcOf_branch base imm eq]) fun _ => rfl⟩
  | bcond cond imm =>
    simp only [Instr.lowered, Option.map_eq_some_iff] at overlap
    obtain ⟨cc, known, rfl⟩ := overlap
    simp only [Arm64.Instr.controlCode] at lowered
    cases ht : target pc length imm.toInt with
    | none => rw [ht] at lowered; contradiction
    | some taken =>
      cases hf : target pc length 1 with
      | none => rw [ht, hf] at lowered; contradiction
      | some through =>
        rw [ht, hf] at lowered
        obtain ⟨insideT, eqT⟩ := target_spec ht
        obtain ⟨insideF, eqF⟩ := target_spec hf
        have run (mem : Memory) : code.run input controlCarry regs regs mem =
            .jump (if cond.holds s.flags then taken else through) regs mem := by
          have e := tracks.flags .eq 32 (by decide)
          have hs := tracks.flags .uge 33 (by decide)
          have ls := tracks.flags .ule 34 (by decide)
          have lt := tracks.flags .slt 35 (by decide)
          have le := tracks.flags .sle 36 (by decide)
          simp only [condition] at e hs ls lt le
          cases cond <;> cases known <;> cases lowered <;>
            simp only [branchPredicate, Bool.false_eq_true, ite_true, ite_false, Code.run, Exit.run, Expr.eval, e, hs, ls, lt, le, Cond.holds] <;>
            rcases Bool.eq_false_or_eq_true s.flags.n with hn | hn <;>
            rcases Bool.eq_false_or_eq_true s.flags.z with hz | hz <;>
            rcases Bool.eq_false_or_eq_true s.flags.c with hc | hc <;>
            rcases Bool.eq_false_or_eq_true s.flags.v with hv | hv <;>
            simp only [hn, hz, hc, hv] <;> rfl
        refine ⟨_, rfl, .jump s _, .jump _ regs ?_ (tracks.jump _) ?_ run⟩
        · split <;> assumption
        · simp only [here, pcOf_branch base imm eqT, pcOf_next base eqF]
          split <;> rfl
  | cbz size nonzero rt imm =>
    cases overlap
    simp only [Arm64.Instr.controlCode] at lowered
    split at lowered
    · contradiction
    · rename_i ok
      have ok : usable rt.toNat = true := by simpa using ok
      cases ht : target pc length imm.toInt with
      | none => rw [ht] at lowered; contradiction
      | some taken =>
        cases hf : target pc length 1 with
        | none => rw [ht, hf] at lowered; contradiction
        | some through =>
          rw [ht, hf] at lowered
          cases lowered
          obtain ⟨insideT, eqT⟩ := target_spec ht
          obtain ⟨insideF, eqF⟩ := target_spec hf
          refine ⟨_, rfl, .jump s _, .jump (if ((s.readX rt).setWidth size.width == 0) != nonzero
            then taken else through) regs ?_ (tracks.jump _) ?_ fun mem => ?_⟩
          · split <;> assumption
          · simp only [here, pcOf_branch base imm eqT, pcOf_next base eqF]
            split <;> rfl
          · have tested : ((Expr.cmp .eq size.width (Arm64.read rt.toNat) (.lit 0)).eval input
                regs != 0) = ((s.readX rt).setWidth size.width == 0) := by
              rw [Expr.eval, eval_read tracks.low rt ok]
              simp only [Expr.eval, eval_eq, zero_trim, bit_ne_zero]; rfl
            cases nonzero <;> simp only [Bool.false_eq_true, ite_true, ite_false, Code.run,
              Exit.run, tested] <;>
              cases ((s.readX rt).setWidth size.width == 0) <;> rfl
  | ret rn =>
    simp only [Instr.lowered] at overlap
    split at overlap <;> cases overlap
    subst rn
    cases lowered
    refine ⟨_, rfl, .jump s _, .ret rfl fun mem => ?_⟩
    simp only [Code.run, Exit.run, List.map_map]
    refine congrArg (fun values => Step.stop (.returned values mem)) ?_
    apply List.map_congr_left
    intro (r : Nat) member
    have small : r < 18 := Nat.lt_of_lt_of_le (List.mem_range.mp member) arity
    have same : (BitVec.ofNat 5 r).toNat = r := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have read := eval_read (tracks.jump (s.x 30)).low (BitVec.ofNat 5 r)
      (by rw [same]; simp [usable, small]) input
    rw [same] at read
    exact read
  | _ => contradiction

/-! ### Whole programs -/

/-- Run `n` machine steps. A fault or an undecodable word has no result. -/
def steps : Nat → State → Option State
  | 0, s => some s
  | n + 1, s => match step s with
    | some (.ok t) => steps n t
    | _ => none

/-- `Machine.decode` reads the same instructions as the validator's decoder. -/
def agreesFrom : Program → List (BitVec 8) → Bool
  | [], [] => true
  | j :: rest, b0 :: b1 :: b2 :: b3 :: code =>
    decide ((decode (b3 ++ (b2 ++ (b1 ++ b0)))).bind Instr.lowered = some j) &&
      agreesFrom rest code
  | _, _ => false

theorem agreesFrom_at {p : Program} {code : List (BitVec 8)} (h : agreesFrom p code = true) :
    code.length = 4 * p.length ∧ ∀ k (inside : k < p.length), ∃ b0 b1 b2 b3 rest i,
      code.drop (4 * k) = b0 :: b1 :: b2 :: b3 :: rest ∧
      decode (b3 ++ (b2 ++ (b1 ++ b0))) = some i ∧ i.lowered = some p[k] := by
  induction p generalizing code with
  | nil =>
    cases code with
    | nil => exact ⟨rfl, fun k inside => absurd inside (Nat.not_lt_zero k)⟩
    | cons => simp [agreesFrom] at h
  | cons j p ih =>
    match code, h with
    | b0 :: b1 :: b2 :: b3 :: code, h =>
      simp only [agreesFrom, Bool.and_eq_true, decide_eq_true_eq, Option.bind_eq_some_iff] at h
      obtain ⟨⟨i, known, same⟩, tail⟩ := h
      obtain ⟨length, at_⟩ := ih tail
      refine ⟨by simp only [List.length_cons, length]; omega, fun k inside => ?_⟩
      cases k with
      | zero => exact ⟨b0, b1, b2, b3, code, i, rfl, known, same⟩
      | succ k =>
        have := at_ k (Nat.lt_of_succ_lt_succ inside)
        simpa only [Nat.mul_succ, List.drop_succ_cons, List.getElem_cons_succ] using this

/-- Decoder agreement on a complete slice, together with a well-formed control-flow graph. -/
def machineCheck (sig : Signature) (bytes : ByteArray) : Bool :=
  match decodeBytes bytes with
  | some p => supportedSignature sig && decide (0 < p.length) && (p.controlBlocks sig).isSome &&
      agreesFrom p (codeBytes bytes)
  | none => false

private theorem blocks_lookup (f : Arm64.Instr → Nat → Option Code) (l : List Arm64.Instr)
    (n : Nat) {blocks : ControlBlocks}
    (h : (l.zipIdx n).mapM (fun (instr, pc) => do
      let code ← f instr pc
      pure (pc, ([] : List Phi), code)) = some blocks) (k : Nat) (inside : k < l.length) :
    ∃ code, f l[k] (n + k) = some code ∧
      blocks.find? (fun (b, _) => b == n + k) = some (n + k, [], code) := by
  induction l generalizing n blocks k with
  | nil => exact absurd inside (Nat.not_lt_zero k)
  | cons j l ih =>
    rw [List.zipIdx_cons, List.mapM_cons] at h
    cases first : f j n with
    | none => simp [first] at h
    | some code =>
      simp only [first, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨tail, rest, rfl⟩ := h
      cases k with
      | zero => exact ⟨code, first, by simp⟩
      | succ k =>
        obtain ⟨code', known, found⟩ := ih (n + 1) rest k (Nat.lt_of_succ_lt_succ inside)
        rw [show n + (k + 1) = n + 1 + k by omega]
        refine ⟨code', known, ?_⟩
        rw [List.find?_cons_of_neg (by
          simp only [beq_iff_eq]
          exact Nat.ne_of_lt (by omega))]
        exact found

/-- The results that the internal ABI returns in X0 upward. -/
def State.results (s : State) (sig : Signature) : List Word :=
  (List.range sig.results.length).map fun r => s.readX (BitVec.ofNat 5 r)

/-- From any instruction boundary, machine steps follow the validator's control-flow graph: either
both are still running, or the machine has returned the same values to X30. -/
theorem run_sound {p : Program} {sig : Signature} {blocks : ControlBlocks}
    {code : List (BitVec 8)} (arity : sig.results.length ≤ 18)
    (graph : p.controlBlocks sig = some blocks) (agree : agreesFrom p code = true)
    (base : Word) (input : Inputs) (mem : Memory) (fuel : Nat) :
    ∀ (s : State) (regs : Regs) (pc : Nat) (pred : Option Label), CodeAt s.mem base code →
      Tracks regs s → s.pc = pcOf base pc → pc < p.length →
      (runCFG blocks (fun code regs => code.run input controlCarry regs regs)
          fuel pc pred regs mem = .outOfFuel mem ∧ ∃ t, steps fuel s = some t ∧ Preserves s t) ∨
      ∃ n t, steps n s = some t ∧ Preserves s t ∧ t.pc = s.x 30 ∧
        runCFG blocks (fun code regs => code.run input controlCarry regs regs)
          fuel pc pred regs mem = .returned (t.results sig) mem := by
  induction fuel with
  | zero => exact fun s _ _ _ _ _ _ _ => .inl ⟨rfl, s, rfl, .refl s⟩
  | succ fuel ih =>
    intro s regs pc pred resident tracks here inside
    obtain ⟨size, at_⟩ := agreesFrom_at agree
    obtain ⟨b0, b1, b2, b3, rest, i, dropped, known, overlap⟩ := at_ pc inside
    obtain ⟨back, fetches⟩ := resident.fetch
    have fetched : fetch s.mem s.pc = some (b3 ++ (b2 ++ (b1 ++ b0))) := by
      rw [here, pcOf, fetch, fetches (4 * pc) (by omega) 4, dropped]
      rfl
    obtain ⟨block, lowered, found⟩ := blocks_lookup
      (fun instr pc => instr.controlCode pc p.length sig) p 0 graph pc inside
    rw [Nat.zero_add] at lowered found
    obtain ⟨t, ran, kept, matched⟩ := lowered_sound i s input arity tracks here overlap lowered
    have stepped : step s = some (.ok t) := by
      simp only [step, fetched, Option.bind_eq_bind, Option.bind_some, known, ran, Option.pure_def]
    have entry : runCFG blocks (fun code regs => code.run input controlCarry regs regs)
        (fuel + 1) pc pred regs mem = (block.run input controlCarry regs regs mem).resume
          (fun dest out after => runCFG blocks
            (fun code regs => code.run input controlCarry regs regs) fuel dest (some pc) out after) := by
      rw [runCFG, found]
      rfl
    rw [entry]
    cases matched with
    | ret pc run => exact .inr ⟨1, t, by rw [steps, stepped]; rfl, kept, pc, by rw [run]; rfl⟩
    | jump dest regs' inside' tr tpc run =>
      rw [run]
      rcases ih t regs' dest (some pc) (kept.mem ▸ resident) tr tpc inside' with
        ⟨out, u, more, kept'⟩ | ⟨n, u, more, kept', upc, out⟩
      · exact .inl ⟨out, u, by rw [steps, stepped]; exact more, kept.trans kept'⟩
      · exact .inr ⟨n + 1, u, by rw [steps, stepped]; exact more, kept.trans kept',
          upc.trans (kept.high 30 (by decide)), out⟩

/-- A machine state about to execute `bytes` as a function with these arguments. The return address
is X30, and every other register, all flags, and all other memory are arbitrary. -/
structure Entry (sig : Signature) (input : Inputs) (bytes : ByteArray) (s : State) : Prop where
  resident : CodeAt s.mem s.pc (codeBytes bytes)
  args : ∀ (i : Fin 31) w, sig.args[i.val]? = some w → s.x i = narrow w (input.args i)

/-- Execution of `bytes` by `Machine.step` refines `f`. A terminating source run is a
machine run that returns the same values to X30. While the source diverges, the machine keeps
stepping without a fault. X18..X30, SP, and memory are preserved throughout. -/
def MachineRefines (f : Function) (bytes : ByteArray) : Prop :=
  ∀ input mem s, Entry f.signature input bytes s →
    (∀ outcome, f.observes input mem outcome → ∃ n t, steps n s = some t ∧ Preserves s t ∧
      t.pc = s.x 30 ∧ outcome = .returned (t.results f.signature) mem) ∧
    ((∀ outcome, ¬ f.observes input mem outcome) →
      ∀ n, ∃ t, steps n s = some t ∧ Preserves s t)

/-- Initial validator registers for a machine state. The comparison slots hold its flags. -/
private def entryRegs (s : State) : Regs := fun r =>
  if r < 18 then s.view r
  else match comparisonSlots.find? (fun p => p.2 == r) with
    | some (cc, _) => bit ((condition cc).holds s.flags)
    | none => 0

/-- The end-to-end bridge: a control-flow certificate for the bytes, whichever checker produced it,
is a statement about the fetch-decode-execute machine. -/
theorem control_machine_sound {f : Function} {bytes : ByteArray}
    (checked : machineCheck f.signature bytes = true) (equiv : ControlTranslationEquiv f bytes) :
    MachineRefines f bytes := by
  unfold machineCheck at checked
  cases decoded : decodeBytes bytes with
  | none => simp [decoded] at checked
  | some p =>
    simp only [decoded, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨supported, nonempty⟩, wellFormed⟩, agree⟩ := checked
    simp only [supportedSignature, Bool.and_eq_true, decide_eq_true_eq] at supported
    obtain ⟨⟨few, arity⟩, _⟩ := supported
    obtain ⟨blocks, graph⟩ := Option.isSome_iff_exists.mp wellFormed
    intro input mem s entry
    have tracks : Tracks ((argSubst f.signature).eval input (entryRegs s)) s := by
      constructor
      · intro r hr
        simp only [Subst.eval, argSubst]
        cases arg : f.signature.args[r]? with
        | none => simp only [Expr.eval, Symbol.eval, entryRegs, hr, ite_true]
        | some w =>
          have := entry.args ⟨r, Nat.lt_trans hr (by decide)⟩ w arg
          simp only [Expr.eval, State.view, Nat.lt_trans hr (show 18 < 31 by decide), dite_true, this]
      · intro cc slot member
        have := slot_high member
        have none : f.signature.args[slot]? = none :=
          List.getElem?_eq_none (Nat.le_trans few (Nat.le_trans (by decide) this))
        simp only [Subst.eval, argSubst, none, Expr.eval, Symbol.eval, entryRegs]
        simp only [comparisonSlots, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
          at member
        rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact bit_ne_zero _
    have base : s.pc = pcOf s.pc 0 := by simp [pcOf]
    have ran (fuel : Nat) : runControlBytes bytes f.signature fuel input (entryRegs s) mem =
        some (runCFG blocks (fun code regs => code.run input controlCarry regs regs) fuel 0 none
          ((argSubst f.signature).eval input (entryRegs s)) mem) := by
      simp only [runControlBytes, decoded, Option.map_some, Program.controlRun, graph,
        runControlBlocks]
    have follow (fuel : Nat) := run_sound (Nat.le_trans arity (by decide)) graph agree s.pc input mem
      fuel s _ 0 none entry.resident tracks base nonempty
    refine ⟨fun outcome observed => ?_, fun diverges n => ?_⟩
    · obtain ⟨final, fuel, run⟩ := (equiv input (entryRegs s) mem outcome).mp observed
      rw [ran, Option.some.injEq] at run
      rcases follow fuel with ⟨out, _⟩ | ⟨n, t, stepped, kept, pc, out⟩
      · rw [← run, out] at final; exact final.elim
      · exact ⟨n, t, stepped, kept, pc, run.symm.trans out⟩
    · rcases follow n with ⟨_, running⟩ | ⟨_, t, _, _, _, out⟩
      · exact running
      · exact absurd ((equiv input (entryRegs s) mem (.returned (t.results f.signature) mem)).mpr
          ⟨trivial, n, (ran n).trans (congrArg some out)⟩) (diverges _)

end NatIR.Arm64.Machine
