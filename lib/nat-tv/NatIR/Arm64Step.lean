import NatIR.Arm64Encoding

/-! Step soundness: machine execution and the symbolic NatIR step compute the same state. -/

namespace NatIR.Arm64.Machine

open NatIR.Machine

theorem addWithCarry_add {w : Nat} (hw : Scalar w) (a b : BitVec w) :
    addWithCarry a b false = (a + b, ⟨(a + b).slt 0#w, a + b == 0#w, (a + b).ult a,
      (a + b).slt a ^^ b.slt 0#w⟩) := by
  have sum : BitVec.ofNat w (a.toNat + b.toNat) = a + b := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [← addOverflow_eq hw, ← add_carry_eq]
  simp only [addWithCarry, Bool.toNat_false, Nat.add_zero, Int.add_zero, Int.natCast_zero, sum,
    addOverflow, BitVec.msb_eq_toInt, BitVec.slt, BitVec.toInt_zero]
  congr 2
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, BitVec.toNat_add]
  have := Nat.mod_eq_iff_lt (m := a.toNat + b.toNat) (n := 2 ^ w) (by simp)
  omega

theorem addWithCarry_sub {w : Nat} (hw : Scalar w) (a b : BitVec w) :
    addWithCarry a (~~~b) true = (a - b, ⟨(a - b).slt 0#w, a - b == 0#w, b.ule a,
      a.slt b ^^ (a - b).slt 0#w⟩) := by
  have ha := a.isLt
  have hb := b.isLt
  have inv : (~~~b).toNat = 2 ^ w - 1 - b.toNat := by simp
  have invInt : (~~~b).toInt = -b.toInt - 1 := by
    rw [BitVec.toInt_not]
    rcases hw with rfl | rfl <;> simp only [BitVec.toInt_eq_toNat_cond, Int.bmod] <;> omega
  have difference : BitVec.ofNat w (a.toNat + (~~~b).toNat + 1) = a - b := by
    apply BitVec.eq_of_toNat_eq
    rw [inv, BitVec.toNat_ofNat, BitVec.toNat_sub]
    congr 1
    omega
  rw [← subOverflow_eq hw]
  simp only [addWithCarry, Bool.toNat_true, difference, subOverflow, BitVec.msb_eq_toInt,
    BitVec.slt, BitVec.toInt_zero, invInt]
  congr 2
  · rw [inv, Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, BitVec.ule, decide_eq_true_eq, BitVec.toNat_sub]
    rcases hw with rfl | rfl <;> omega
  · congr 1
    simp only [Int.natCast_one]
    omega

theorem size_scalar (size : Size) : Scalar size.width := by cases size <;> simp [Scalar, Size.width]

/-! ### Machine registers as NatIR variables -/

private theorem toNat_lt (r : RegId) (h : r ≠ 31) : r.toNat < 31 := by
  have := r.isLt
  have : r.toNat ≠ 31 := fun e => h (BitVec.eq_of_toNat_eq e)
  omega

/-- Agreement on X0..X30 and SP, which flag assignments preserve. -/
def Agree (regs : Regs) (s : State) : Prop := ∀ r < 32, regs r = s.view r

theorem Agree.set {regs : Regs} {s : State} (h : Agree regs s) (r : Reg) (v : Word)
    (high : 32 ≤ r) : Agree (regs.set r v) s := by
  intro q hq
  rw [set_other _ _ (show q ≠ r by intro e; subst e; exact absurd hq (Nat.not_lt.mpr high))]
  exact h q hq

theorem eval_regX {regs : Regs} {s : State} (agree : Agree regs s) (r : RegId) (input : Inputs) :
    (regX r).eval input regs = s.readX r := by
  unfold regX State.readX
  split
  · subst r; rfl
  · rename_i h
    have small := toNat_lt r h
    simp [Expr.eval, agree _ (Nat.lt_succ_of_lt small), State.view, small]

theorem eval_regSP {regs : Regs} {s : State} (agree : Agree regs s) (r : RegId) (input : Inputs) :
    (regSP r).eval input regs = s.readSP r := by
  simp only [regSP, Expr.eval, agree _ r.isLt]
  by_cases h : r = 31
  · subst r; rfl
  · simp [State.view, State.readSP, toNat_lt r h]

theorem view_pc (s : State) (pc : Word) : { s with pc }.view = s.view := rfl
theorem view_mem (s : State) (mem : Memory) : { s with mem }.view = s.view := rfl
theorem view_next (s : State) : s.next.view = s.view := rfl

theorem view_writeX (s : State) (r : RegId) (v : Word) (h : r ≠ 31) :
    (s.writeX r v).view = s.view.set r.toNat v := by
  refine funext fun (q : Nat) => ?_
  have := toNat_lt r h
  simp only [State.view, State.writeX, Regs.set, beq_iff_eq]
  by_cases hq : q < 31
  · simp [hq]
  · simp only [hq, dite_false]
    rw [ite_eq_right (show ¬q = r.toNat by omega)]

theorem writeX_zero (s : State) (v : Word) : s.writeX 31 v = s := by
  cases s
  simp only [State.writeX, State.mk.injEq, and_true]
  funext q
  have := q.isLt
  exact ite_eq_right (show ¬q.val = 31 by omega)

theorem view_writeSP (s : State) (r : RegId) (v : Word) :
    (s.writeSP r v).view = s.view.set r.toNat v := by
  unfold State.writeSP
  split
  · subst r
    refine funext fun (q : Nat) => ?_
    simp only [State.view, Regs.set, beq_iff_eq]
    by_cases hq : q < 31
    · simp [hq, show ¬q = 31 by omega]
    · by_cases h31 : q = 31 <;> simp [hq, h31]
  · exact view_writeX s r v ‹_›

theorem writeSP_pc (s : State) (r : RegId) (v : Word) : (s.writeSP r v).pc = s.pc := by
  unfold State.writeSP; split <;> rfl

theorem writeSP_mem (s : State) (r : RegId) (v : Word) : (s.writeSP r v).mem = s.mem := by
  unfold State.writeSP; split <;> rfl

theorem view_flags (s : State) (f : Flags) :
    (((s.view.set 32 (bit f.n)).set 33 (bit f.z)).set 34 (bit f.c)).set 35 (bit f.v) =
      { s with flags := f }.view := by
  refine funext fun (q : Nat) => ?_
  simp only [State.view, Regs.set, beq_iff_eq]
  by_cases hq : q < 31
  · simp [hq, show ¬q = 35 by omega, show ¬q = 34 by omega, show ¬q = 33 by omega,
      show ¬q = 32 by omega]
  · by_cases h32 : q = 32
    · subst q; rfl
    · by_cases h33 : q = 33
      · subst q; rfl
      · by_cases h34 : q = 34
        · subst q; rfl
        · by_cases h35 : q = 35
          · subst q; rfl
          · simp [hq, h32, h33, h34, h35]

/-- Every machine register is published at the end of the symbolic block. -/
theorem run_assignX (input : Inputs) (s : State) (mem : Memory) (r : RegId) (value : Expr Reg)
    (next : Code) :
    (assignX r value next).run input machineRegs s.view s.view mem =
      next.run input machineRegs (s.writeX r (value.eval input s.view)).view
        (s.writeX r (value.eval input s.view)).view mem := by
  unfold assignX
  split
  · subst r; rw [writeX_zero]
  · rename_i h
    have := toNat_lt r h
    rw [run_assign _ _ _ _ _ _ _ (show machineRegs.contains _ = true from range_contains (by omega)),
      view_writeX _ _ _ h]

theorem run_assignSP (input : Inputs) (s : State) (mem : Memory) (r : RegId) (value : Expr Reg)
    (next : Code) :
    (Code.assign r.toNat value next).run input machineRegs s.view s.view mem =
      next.run input machineRegs (s.writeSP r (value.eval input s.view)).view
        (s.writeSP r (value.eval input s.view)).view mem := by
  have := r.isLt
  rw [run_assign _ _ _ _ _ _ _ (show machineRegs.contains _ = true from range_contains (by omega)),
      view_writeSP]

/-- Flag expressions are evaluated sequentially but read only general registers. -/
theorem run_assignFlags (input : Inputs) (s : State) (mem : Memory) (f : Flags)
    (n z c v : Expr Reg) (next : Code)
    (hn : ∀ regs, Agree regs s → n.eval input regs = bit f.n)
    (hz : ∀ regs, Agree regs s → z.eval input regs = bit f.z)
    (hc : ∀ regs, Agree regs s → c.eval input regs = bit f.c)
    (hv : ∀ regs, Agree regs s → v.eval input regs = bit f.v) :
    (assignFlags n z c v next).run input machineRegs s.view s.view mem =
      next.run input machineRegs { s with flags := f }.view { s with flags := f }.view mem := by
  have a0 : Agree s.view s := fun _ _ => rfl
  have a1 := a0.set 32 (bit f.n) (by decide)
  have a2 := a1.set 33 (bit f.z) (by decide)
  have a3 := a2.set 34 (bit f.c) (by decide)
  unfold assignFlags
  rw [run_assign _ _ _ _ _ _ _ (by decide), hn _ a0,
    run_assign _ _ _ _ _ _ _ (by decide), hz _ a1,
    run_assign _ _ _ _ _ _ _ (by decide), hc _ a2,
    run_assign _ _ _ _ _ _ _ (by decide), hv _ a3, view_flags]

theorem Bin.eval_add (w : Nat) (x y : Word) :
    Bin.eval .add w x y = (x.setWidth w + y.setWidth w).setWidth 64 := rfl
theorem Bin.eval_sub (w : Nat) (x y : Word) :
    Bin.eval .sub w x y = (x.setWidth w - y.setWidth w).setWidth 64 := rfl

theorem AddSub.run_assignFlags (op : AddSub) (size : Size) (input : Inputs) (s : State)
    (mem : Memory) (a b : Expr Reg) (x y : Word) (next : Code)
    (ha : ∀ regs, Agree regs s → a.eval input regs = x)
    (hb : ∀ regs, Agree regs s → b.eval input regs = y) :
    let f := (op.exec (x.setWidth size.width) (y.setWidth size.width)).2
    (op.assignFlags size.width a b next).run input machineRegs s.view s.view mem =
      next.run input machineRegs { s with flags := f }.view { s with flags := f }.view mem := by
  have hw := size_scalar size
  cases op with
  | add =>
    simp only [AddSub.exec, addWithCarry_add hw]
    apply Machine.run_assignFlags <;> intro regs agree <;>
      simp only [Expr.eval, eval_slt, eval_ult, eval_eq, eval_xor_bit, Bin.eval_add,
        AddSub.bin, ha regs agree, hb regs agree, trim hw, zero_trim]
  | sub =>
    simp only [AddSub.exec, addWithCarry_sub hw]
    apply Machine.run_assignFlags <;> intro regs agree <;>
      simp only [Expr.eval, eval_slt, eval_uge, eval_eq, eval_xor_bit, Bin.eval_sub,
        AddSub.bin, ha regs agree, hb regs agree, trim hw, zero_trim]

theorem AddSub.exec_value (op : AddSub) (size : Size) (x y : Word) :
    (op.exec (x.setWidth size.width) (y.setWidth size.width)).1.setWidth 64 =
      op.bin.eval size.width x y := by
  cases op
  · simp only [AddSub.exec, addWithCarry_add (size_scalar size)]; rfl
  · simp only [AddSub.exec, addWithCarry_sub (size_scalar size)]; rfl

theorem shiftValue_eval (kind : Shift) (size : Size) (x : Word) (amount : BitVec 6) :
    kind.bin.eval size.width x (amount.setWidth 64) =
      (shiftValue kind (x.setWidth size.width) amount.toNat).setWidth 64 := by
  have := amount.isLt
  have count : ((amount.setWidth 64).setWidth size.width).toNat = amount.toNat := by
    cases size <;> simp [Size.width] <;> omega
  cases kind <;> simp only [Shift.bin, Bin.eval, shiftValue, count]

theorem trim_size (size : Size) (v : BitVec size.width) :
    (v.setWidth 64).setWidth size.width = v := trim (size_scalar size) v

theorem agree_flags (s : State) (f : Flags) : Agree { s with flags := f }.view s := by
  intro r hr
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with h | h
  · simp only [State.view, h, dite_true]
  · subst h; rfl

theorem Logic.exec_value (op : Logic) (size : Size) (x y : Word) :
    (op.exec (x.setWidth size.width) (y.setWidth size.width)).setWidth 64 =
      op.bin.eval size.width x y := by cases op <;> rfl

theorem msb_slt (v : BitVec w) : v.msb = v.slt 0#w := by
  rw [BitVec.msb_eq_toInt, BitVec.slt, BitVec.toInt_zero]

theorem shiftReg_eval (kind : Shift) (size : Size) (x y : Word) :
    kind.bin.eval size.width x
        (Bin.eval .band size.width y (BitVec.ofNat 64 (size.width - 1))) =
      (shiftValue kind (x.setWidth size.width)
        ((y.setWidth size.width).toNat % size.width)).setWidth 64 := by
  have count := masked_count (size_scalar size) y
  cases kind <;> simp only [Shift.bin, Bin.eval, shiftValue, count]

/-- The two shifted halves of `EXTR` select the window of the concatenated operands. -/
theorem extr_value {w : Nat} (a b : BitVec w) (lsb : Nat) (small : lsb < w) :
    (a <<< (w - lsb)) ||| (b >>> lsb) = bits (a ++ b) lsb w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [bits, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  by_cases h : lsb + i < w
  · simp [h, show i < w - lsb by omega]
  · have : b.getLsbD (lsb + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp only [h, this, show ¬ i < w - lsb by omega, decide_false, Bool.not_false, Bool.true_and,
      Bool.or_false, ite_false, show i - (w - lsb) = lsb + i - w by omega]

theorem small_literal (size : Size) (n : Nat) (h : n ≤ size.width) :
    ((BitVec.ofNat 64 n).setWidth size.width).toNat = n := by
  cases size <;> simp only [Size.width] at h ⊢ <;> simp <;> omega

theorem extr_eval (size : Size) (x y : Word) (lsb : Nat) (small : lsb < size.width) :
    Bin.eval .bor size.width
        (Bin.eval .shl size.width x (BitVec.ofNat 64 (size.width - lsb)))
        (Bin.eval .lshr size.width y (BitVec.ofNat 64 lsb)) =
      (bits (x.setWidth size.width ++ y.setWidth size.width) lsb size.width).setWidth 64 := by
  simp only [Bin.eval, trim_size, small_literal size _ (Nat.sub_le _ _),
    small_literal size _ (Nat.le_of_lt small), extr_value _ _ _ small]

theorem movk_eval (size : Size) (x mask lane : Word) :
    Bin.eval .bor size.width (Bin.eval .band size.width x mask) lane =
      narrow size.width ((x &&& mask) ||| lane) := by
  simp only [Bin.eval, narrow, trim_size, BitVec.setWidth_or, BitVec.setWidth_and]

theorem Cond.expr_eval (cond : Cond) (s : State) (input : Inputs) :
    (cond.expr.eval input s.view != 0) = cond.holds s.flags := by
  obtain ⟨x, sp, pc, ⟨n, z, c, v⟩, mem⟩ := s
  have vn : State.view ⟨x, sp, pc, ⟨n, z, c, v⟩, mem⟩ 32 = bit n := rfl
  have vz : State.view ⟨x, sp, pc, ⟨n, z, c, v⟩, mem⟩ 33 = bit z := rfl
  have vc : State.view ⟨x, sp, pc, ⟨n, z, c, v⟩, mem⟩ 34 = bit c := rfl
  have vv : State.view ⟨x, sp, pc, ⟨n, z, c, v⟩, mem⟩ 35 = bit v := rfl
  cases cond <;> simp only [Cond.expr, flagSet, flagClear, Expr.eval, vn, vz, vc, vv, Cond.holds] <;>
    cases n <;> cases z <;> cases c <;> cases v <;> decide

/-- For every instruction and machine state, running its NatIR lowering observes exactly the
machine transition: all registers, SP, flags, the next program counter, memory, and faults. -/
theorem step_sound (i : Instr) (s : State) (input : Inputs) :
    (i.code s.pc).run input machineRegs s.view s.view s.mem = i.observe s (exec i s) := by
  have here : Agree s.view s := fun _ _ => rfl
  cases i with
  | addSub op setFlags size rd rn rm shift amount =>
    have hb (regs : Regs) (agree : Agree regs s) :
        (shiftedExpr size.width shift rm amount).eval input regs =
          (shiftValue shift ((s.readX rm).setWidth size.width) amount.toNat).setWidth 64 := by
      simp only [shiftedExpr, Expr.eval, eval_regX agree, shiftValue_eval]
    cases setFlags with
    | false =>
      simp only [Instr.code, Bool.false_eq_true, ite_false, run_assignX, Expr.eval,
        eval_regX here, hb _ here, ← AddSub.exec_value, trim_size]
      rfl
    | true =>
      have flags := AddSub.run_assignFlags op size input s s.mem _ _ _ _
        (assignX rd (.bin op.bin size.width (regX rn) (shiftedExpr size.width shift rm amount))
          (.exit (.br (s.pc + 4).toNat))) (fun _ agree => eval_regX agree rn input) hb
      simp only [Instr.code, ite_true]
      refine flags.trans ?_
      rw [trim_size, run_assignX]
      simp only [Expr.eval, eval_regX (agree_flags _ _), hb _ (agree_flags _ _),
        ← AddSub.exec_value, trim_size]
      rfl
  | addSubImm op setFlags size rd rn imm shift12 =>
    cases setFlags with
    | false =>
      simp only [Instr.code, Bool.false_eq_true, ite_false, run_assignSP, Expr.eval,
        eval_regSP here, ← AddSub.exec_value, exec, Instr.observe, State.next,
        writeSP_pc, writeSP_mem]
      rfl
    | true =>
      have flags := AddSub.run_assignFlags op size input s s.mem (regSP rn)
        (.lit (immValue imm shift12)) (s.readSP rn)
        (immValue imm shift12) (assignX rd (.bin op.bin size.width (regSP rn) (.lit (immValue imm shift12)))
          (.exit (.br (s.pc + 4).toNat))) (fun _ agree => eval_regSP agree rn input)
        (fun _ _ => rfl)
      simp only [Instr.code, ite_true]
      refine flags.trans ?_
      rw [run_assignX]
      simp only [Expr.eval, eval_regSP (agree_flags _ _), ← AddSub.exec_value]
      rfl
  | logic op size rd rn rm shift amount =>
    have value (regs : Regs) (agree : Agree regs s) :
        (Expr.bin op.bin size.width (regX rn)
          (shiftedExpr size.width shift rm amount)).eval input regs =
        (op.exec ((s.readX rn).setWidth size.width)
          (shiftValue shift ((s.readX rm).setWidth size.width) amount.toNat)).setWidth 64 := by
      simp only [shiftedExpr, Expr.eval, eval_regX agree, shiftValue_eval, ← Logic.exec_value,
        trim_size]
    simp only [Instr.code, exec]
    split
    · rw [Machine.run_assignFlags input s s.mem ⟨(op.exec ((s.readX rn).setWidth size.width)
          (shiftValue shift ((s.readX rm).setWidth size.width) amount.toNat)).msb, _, false, false⟩]
      · rw [run_assignX, value _ (agree_flags _ _)]
        rfl
      · intro regs agree
        rw [Expr.eval, value regs agree]
        simp only [Expr.eval, eval_slt, trim_size, zero_trim, msb_slt]
      · intro regs agree
        rw [Expr.eval, value regs agree]
        simp only [Expr.eval, eval_eq, trim_size, zero_trim]
        rfl
      · intro _ _; rfl
      · intro _ _; rfl
    · rw [run_assignX, value _ here]
      rfl
  | logicImm op size rd rn n immr imms =>
    have value (regs : Regs) (agree : Agree regs s) :
        (Expr.bin op.bin size.width (regX rn)
          (.lit ((bitmask size n immr imms).getD 0))).eval input regs =
        (op.exec ((s.readX rn).setWidth size.width)
          (((bitmask size n immr imms).getD 0).setWidth size.width)).setWidth 64 := by
      simp only [Expr.eval, eval_regX agree, ← Logic.exec_value]
    simp only [Instr.code, exec]
    split
    · rw [Machine.run_assignFlags input s s.mem ⟨(op.exec ((s.readX rn).setWidth size.width)
          (((bitmask size n immr imms).getD 0).setWidth size.width)).msb, _, false, false⟩]
      · rw [run_assignX, value _ (agree_flags _ _)]
        rfl
      · intro regs agree
        rw [Expr.eval, value regs agree]
        simp only [Expr.eval, eval_slt, trim_size, zero_trim, msb_slt]
      · intro regs agree
        rw [Expr.eval, value regs agree]
        simp only [Expr.eval, eval_eq, trim_size, zero_trim]
        rfl
      · intro _ _; rfl
      · intro _ _; rfl
    · rw [run_assignSP, value _ here]
      simp only [Instr.observe, State.next, writeSP_pc, writeSP_mem]
      rfl
  | extr size rd rn rm lsb =>
    have small : lsb.toNat % size.width < size.width :=
      Nat.mod_lt _ (by cases size <;> decide)
    simp only [Instr.code, run_assignX, Expr.eval, eval_regX here, extr_eval _ _ _ _ small]
    rfl
  | shiftReg kind size rd rn rm =>
    simp only [Instr.code, run_assignX, Expr.eval, eval_regX here, shiftReg_eval]
    rfl
  | shiftImm kind size rd rn amount =>
    simp only [Instr.code, run_assignX, shiftedExpr, Expr.eval, eval_regX here, shiftValue_eval]
    rfl
  | madd size rd rn rm ra =>
    simp only [Instr.code, run_assignX, Expr.eval, eval_regX here, Bin.eval, trim_size]
    rfl
  | wide op size rd imm hw =>
    cases op <;> simp only [Instr.code, run_assignX, Expr.eval, eval_regX here, movk_eval] <;> rfl
  | ldr access rt rn imm =>
    have addr : (addressExpr rn imm access).eval input s.view = address s rn imm access := by
      simp only [addressExpr, Expr.eval, eval_regSP here, Bin.eval, address, BitVec.setWidth_eq]
    simp only [Instr.code, Code.run, addr, exec]
    cases s.mem.load access.width (address s rn imm access) with
    | none => rfl
    | some value =>
      simp only [Exit.run, Instr.observe]
      by_cases h : rt = 31
      · subst h
        rw [writeX_zero]
        rfl
      · have small := toNat_lt rt h
        have published : machineRegs.contains rt.toNat = true := range_contains (by omega)
        simp only [h, ite_false, Regs.publish, published, ite_true, view_next, view_writeX _ _ _ h]
        rfl
  | str access rt rn imm =>
    have addr : (addressExpr rn imm access).eval input s.view = address s rn imm access := by
      simp only [addressExpr, Expr.eval, eval_regSP here, Bin.eval, address, BitVec.setWidth_eq]
    simp only [Instr.code, Code.run, addr, eval_regX here, exec]
    cases s.mem.store access.width (address s rn imm access) (s.readX rt) <;> rfl
  | b imm => rfl
  | bl imm =>
    simp only [Instr.code]
    rw [run_assign _ _ _ _ _ _ _ (by decide)]
    simp only [Code.run, Exit.run, Expr.eval, exec, Instr.observe, view_pc]
    rw [view_writeX _ _ _ (by decide)]
    rfl
  | bcond cond imm =>
    simp only [Instr.code, Code.run, Exit.run, Cond.expr_eval, exec, Instr.observe, view_pc]
    split <;> rfl
  | cbz size nonzero rt imm =>
    have tested : ((Expr.cmp (if nonzero then .ne else .eq) size.width (regX rt) (.lit 0)).eval
        input s.view != 0) = (((s.readX rt).setWidth size.width == 0) != nonzero) := by
      cases nonzero <;>
        simp only [Expr.eval, eval_regX here, Bool.false_eq_true, ite_true, ite_false, eval_eq,
          eval_ne, zero_trim, bne] <;>
        cases ((s.readX rt).setWidth size.width == 0#size.width) <;> rfl
    simp only [Instr.code, Code.run, Exit.run, exec, Instr.observe, view_pc, tested]
    split <;> rfl
  | ret rn =>
    simp only [Instr.code, Code.run, Exit.run, exec, Instr.observe, view_pc, List.map_cons,
      eval_regX here, List.map_map]
    rfl

/-! ### Fetched machine code -/

/-- A fetched encoding of `i` executes exactly `i`. -/
theorem step_encoded (i : Instr) (valid : i.Valid) (s : State)
    (fetched : fetch s.mem s.pc = some (encode i)) : step s = some (exec i s) := by
  simp only [step, fetched, Option.bind_eq_bind, Option.bind_some, decode_encode i valid]
  rfl

/-- Any successful machine step is matched by the NatIR lowering of its decoded word. -/
theorem step_decoded_sound (s : State) (input : Inputs) (result : Except Fault State)
    (stepped : step s = some result) :
    ∃ word i, fetch s.mem s.pc = some word ∧ decode word = some i ∧
      (i.code s.pc).run input machineRegs s.view s.view s.mem = i.observe s result := by
  unfold step at stepped
  cases fetched : fetch s.mem s.pc with
  | none => simp [fetched] at stepped
  | some word =>
    cases decoded : decode word with
    | none => simp [fetched, decoded] at stepped
    | some i =>
      simp only [fetched, decoded, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq] at stepped
      exact ⟨word, i, rfl, decoded, stepped ▸ step_sound i s input⟩

/-! ### Comparisons -/

/-- The A64 condition testing a NatIR comparison after `CMP`. -/
def condition : Cmp → Cond
  | .eq => .eq | .ne => .ne | .ult => .lo | .ule => .ls | .ugt => .hi | .uge => .hs
  | .slt => .lt | .sle => .le | .sgt => .gt | .sge => .ge

/-- NZCV after a subtraction decides every signed and unsigned NatIR comparison. -/
theorem condition_sound (cc : Cmp) (size : Size) (x y : Word) :
    (condition cc).holds
        (AddSub.sub.exec (x.setWidth size.width) (y.setWidth size.width)).2 =
      (cc.eval size.width x y != 0) := by
  have value (b : Bool) : ((BitVec.ofBool b).setWidth 64 != (0 : Word)) = b := bit_ne_zero b
  simp only [AddSub.exec, addWithCarry_sub (size_scalar size), sub_eq_zero_iff]
  cases cc <;> simp only [condition, Cond.holds, Cmp.eval, value, ule_not, sle_not]
  all_goals
    generalize (x.setWidth size.width - y.setWidth size.width).slt 0#size.width = sign
  case ule | ugt =>
    have order := ule_iff (x.setWidth size.width) (y.setWidth size.width)
    rw [ule_not] at order
    revert order
    generalize (y.setWidth size.width).ult (x.setWidth size.width) = p
    generalize (x.setWidth size.width).ult (y.setWidth size.width) = q
    generalize (x.setWidth size.width == y.setWidth size.width) = r
    revert p q r; decide
  case sle | sgt =>
    have order := sle_iff (x.setWidth size.width) (y.setWidth size.width)
    rw [sle_not] at order
    revert order
    generalize (y.setWidth size.width).slt (x.setWidth size.width) = p
    generalize (x.setWidth size.width).slt (y.setWidth size.width) = q
    generalize (x.setWidth size.width == y.setWidth size.width) = r
    revert p q r sign; decide
  case slt | sge =>
    generalize (x.setWidth size.width).slt (y.setWidth size.width) = q
    revert q sign; decide
  all_goals simp [bne]

/-- `CMP Rn, Rm; B.cond` branches exactly when the NatIR comparison is nonzero. -/
theorem compare_branch_sound (cc : Cmp) (size : Size) (rn rm : RegId) (imm : BitVec 19)
    (s : State) :
    ∃ t, exec (cmpReg size rn rm) s = .ok t ∧
      exec (.bcond (condition cc) imm) t = .ok { t with
        pc := if cc.eval size.width (s.readX rn) (s.readX rm) != 0
          then branchTarget (s.pc + 4) imm else s.pc + 4 + 4 } := by
  have zero : shiftValue .lsl ((s.readX rm).setWidth size.width) (0 : BitVec 6).toNat =
      (s.readX rm).setWidth size.width := by simp [shiftValue]
  have holds := condition_sound cc size (s.readX rn) (s.readX rm)
  rw [← zero] at holds
  refine ⟨_, rfl, ?_⟩
  rw [← holds]
  rfl

end NatIR.Arm64.Machine
