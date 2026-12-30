import NatIR.X64Encoding

/-! Step soundness: x86-64 execution and the symbolic NatIR step compute the same state. -/

namespace NatIR.X64.Machine

open NatIR.Machine

theorem size_scalar (size : Size) : Scalar size.width := by cases size <;> simp [Scalar, Size.width]

theorem trim_size (size : Size) (v : BitVec size.width) :
    (v.setWidth 64).setWidth size.width = v := trim (size_scalar size) v

theorem msb_slt (v : BitVec w) : v.msb = v.slt 0#w := by
  rw [BitVec.msb_eq_toInt, BitVec.slt, BitVec.toInt_zero]

/-! ### Machine registers as NatIR variables -/

/-- Agreement on the general registers, which flag assignments preserve. -/
def Agree (regs : Regs) (s : State) : Prop := ∀ r < 16, regs r = s.view r

theorem Agree.set {regs : Regs} {s : State} (h : Agree regs s) (r : Reg) (v : Word)
    (high : 16 ≤ r) : Agree (regs.set r v) s := by
  intro q hq
  rw [set_other _ _ (show q ≠ r by intro e; subst e; exact absurd hq (Nat.not_lt.mpr high))]
  exact h q hq

theorem eval_var {regs : Regs} {s : State} (agree : Agree regs s) (r : RegId) (input : Inputs) :
    (var r).eval input regs = s.r r := by
  simp only [var, Expr.eval, agree _ r.isLt, State.view, r.isLt, ite_true, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

theorem agree_flags (s : State) (f : Flags) : Agree { s with flags := f }.view s := by
  intro r hr
  simp only [State.view, hr, ite_true]

theorem view_rip (s : State) (rip : Word) : { s with rip }.view = s.view := rfl
theorem view_mem (s : State) (mem : Memory) : { s with mem }.view = s.view := rfl

theorem view_write (s : State) (r : RegId) (v : Word) :
    (s.write r v).view = s.view.set r.toNat v := by
  refine funext fun (q : Nat) => ?_
  have := r.isLt
  simp only [State.view, State.write, Regs.set, beq_iff_eq]
  by_cases hq : q < 16
  · simp only [hq, ite_true]
    by_cases same : q = r.toNat
    · subst q; simp
    · have : BitVec.ofNat 4 q ≠ r := by
        intro e
        apply same
        rw [← e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]
      simp only [same, this, ite_false]
  · simp only [hq, ite_false, show ¬q = r.toNat by omega]

theorem view_flags (s : State) (f : Flags) :
    (((s.view.set 16 (flagWord f.cf)).set 17 (flagWord f.zf)).set 18 (flagWord f.sf)).set 19
      (flagWord f.of) = { s with flags := f }.view := by
  refine funext fun (q : Nat) => ?_
  simp only [State.view, Regs.set, beq_iff_eq]
  by_cases hq : q < 16
  · simp [hq, show ¬q = 19 by omega, show ¬q = 18 by omega, show ¬q = 17 by omega,
      show ¬q = 16 by omega]
  · by_cases h16 : q = 16
    · subst q; rfl
    · by_cases h17 : q = 17
      · subst q; rfl
      · by_cases h18 : q = 18
        · subst q; rfl
        · by_cases h19 : q = 19
          · subst q; rfl
          · simp [hq, h16, h17, h18, h19]

theorem published (r : RegId) : machineRegs.contains r.toNat = true := by
  have := r.isLt
  exact range_contains (by omega)

theorem run_write (input : Inputs) (s : State) (mem : Memory) (r : RegId) (value : Expr Reg)
    (next : Code) :
    (Code.assign r.toNat value next).run input machineRegs s.view s.view mem =
      next.run input machineRegs (s.write r (value.eval input s.view)).view
        (s.write r (value.eval input s.view)).view mem := by
  rw [run_assign _ _ _ _ _ _ _ (published r), view_write]

/-- Flag expressions may read general registers and their own previous value. -/
theorem run_assignFlags (input : Inputs) (s : State) (mem : Memory) (f : Flags)
    (cf zf sf of : Expr Reg) (next : Code)
    (hc : ∀ regs, Agree regs s → regs 16 = s.view 16 → cf.eval input regs = flagWord f.cf)
    (hz : ∀ regs, Agree regs s → regs 17 = s.view 17 → zf.eval input regs = flagWord f.zf)
    (hs : ∀ regs, Agree regs s → regs 18 = s.view 18 → sf.eval input regs = flagWord f.sf)
    (ho : ∀ regs, Agree regs s → regs 19 = s.view 19 → of.eval input regs = flagWord f.of) :
    (assignFlags cf zf sf of next).run input machineRegs s.view s.view mem =
      next.run input machineRegs { s with flags := f }.view { s with flags := f }.view mem := by
  have a0 : Agree s.view s := fun _ _ => rfl
  have a1 := a0.set 16 (flagWord f.cf) (by decide)
  have a2 := a1.set 17 (flagWord f.zf) (by decide)
  have a3 := a2.set 18 (flagWord f.sf) (by decide)
  unfold assignFlags
  rw [run_assign _ _ _ _ _ _ _ (by decide), hc _ a0 rfl,
    run_assign _ _ _ _ _ _ _ (by decide), hz _ a1 rfl,
    run_assign _ _ _ _ _ _ _ (by decide), hs _ a2 rfl,
    run_assign _ _ _ _ _ _ _ (by decide), ho _ a3 rfl, view_flags]

/-! ### Arithmetic -/

theorem Alu.exec_value (op : Alu) (size : Size) (x y : Word) :
    op.bin.eval size.width x y =
      (op.exec (x.setWidth size.width) (y.setWidth size.width)).1.setWidth 64 := by
  cases op <;> rfl

theorem Alu.run_assignFlags (op : Alu) (size : Size) (input : Inputs) (s : State) (mem : Memory)
    (a b : Expr Reg) (x y : Word) (next : Code)
    (ha : ∀ regs, Agree regs s → a.eval input regs = x)
    (hb : ∀ regs, Agree regs s → b.eval input regs = y) :
    let f := (op.exec (x.setWidth size.width) (y.setWidth size.width)).2
    (op.assignFlags size.width a b next).run input machineRegs s.view s.view mem =
      next.run input machineRegs { s with flags := f }.view { s with flags := f }.view mem := by
  have hw := size_scalar size
  cases op <;> simp only [Alu.exec, addFlags, subFlags, logicFlags, addOverflow_eq hw,
      subOverflow_eq hw, add_carry_eq, msb_slt] <;>
    apply Machine.run_assignFlags <;> intro regs agree _ <;>
    simp only [Expr.eval, zero, negative, Alu.exec_value, Alu.exec, eval_slt, eval_ult, eval_eq,
      eval_xor_bit, ha regs agree, hb regs agree, trim hw, zero_trim] <;> rfl

theorem Alu.run_code (op : Alu) (size : Size) (input : Inputs) (s : State) (mem : Memory)
    (dst : RegId) (b : Expr Reg) (y : Word) (next : Code)
    (hb : ∀ regs, Agree regs s → b.eval input regs = y) :
    let r := op.exec ((s.r dst).setWidth size.width) (y.setWidth size.width)
    let t := { (if op = .cmp then s else s.write dst (r.1.setWidth 64)) with flags := r.2 }
    (op.code size.width dst b next).run input machineRegs s.view s.view mem =
      next.run input machineRegs t.view t.view mem := by
  have flags := Alu.run_assignFlags op size input s mem (var dst) b (s.r dst) y
    (if op = .cmp then next else .assign dst.toNat (.bin op.bin size.width (var dst) b) next)
    (fun _ agree => eval_var agree dst input) hb
  refine flags.trans ?_
  split
  · rfl
  · rw [run_write]
    simp only [Expr.eval, eval_var (agree_flags _ _), hb _ (agree_flags _ _), Alu.exec_value]
    rfl

private theorem product_bound {a b : Int} {m : Nat} (ha : a.natAbs ≤ m) (hb : b.natAbs ≤ m) :
    (a * b).natAbs ≤ m * m := by
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul ha hb

/-- The signed product fits exactly when its high half is the sign extension of its low half. -/
theorem imul_overflow {w : Nat} (hw : Scalar w) (a b : BitVec w) :
    ((a * b).toInt != a.toInt * b.toInt) =
      (BitVec.ofInt w (a.toInt * b.toInt / (2 : Int) ^ w) != (a * b).sshiftRight (w - 1)) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, not_congr]
  rw [← BitVec.toInt_inj, BitVec.toInt_sshiftRight, BitVec.toInt_mul, BitVec.toInt_ofInt]
  have ha1 := a.toInt_lt; have ha2 := a.le_toInt
  have hb1 := b.toInt_lt; have hb2 := b.le_toInt
  rcases hw with rfl | rfl
  · have bound := product_bound (a := a.toInt) (b := b.toInt) (m := 2 ^ 31) (by omega) (by omega)
    generalize a.toInt * b.toInt = p at *
    simp only [Int.bmod, Int.shiftRight_eq_div_pow]
    omega
  · have bound := product_bound (a := a.toInt) (b := b.toInt) (m := 2 ^ 63) (by omega) (by omega)
    generalize a.toInt * b.toInt = p at *
    simp only [Int.bmod, Int.shiftRight_eq_div_pow]
    omega

private theorem last_bit {w : Nat} (hw : Scalar w) (a : BitVec w) (k : Nat) :
    ((a >>> k) &&& 1#w).setWidth 64 = bit (a.getLsbD k) := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD, BitVec.getLsbD_ushiftRight, Nat.add_zero]
  generalize a.getLsbD k = b
  rcases hw with rfl | rfl <;> cases b <;> decide

/-- The masked count as an operand-width value. -/
def masked (size : Size) (count : Word) : BitVec size.width :=
  BitVec.ofNat size.width ((count.setWidth size.width).toNat % size.width)

theorem masked_toNat (size : Size) (count : Word) :
    (masked size count).toNat = (count.setWidth size.width).toNat % size.width := by
  cases size <;> simp only [masked, Size.width, BitVec.toNat_ofNat] <;> omega

theorem mask_eval (size : Size) (count : Word) :
    Bin.eval .band size.width count (BitVec.ofNat 64 (size.width - 1)) =
      (masked size count).setWidth 64 := by
  have h := masked_count (size_scalar size) count
  rw [← masked_toNat] at h
  have := BitVec.eq_of_toNat_eq h
  rw [trim_size] at this
  simp only [Bin.eval, this]

private theorem mask_zero (size : Size) (count : Word) :
    (masked size count == 0#size.width) = decide ((masked size count).toNat = 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    Nat.zero_mod]

theorem Shift.run_code (op : Shift) (size : Size) (input : Inputs) (s : State) (mem : Memory)
    (dst : RegId) (count : Expr Reg) (y : Word) (next : Code)
    (hc : ∀ regs, Agree regs s → count.eval input regs = y) :
    let a := (s.r dst).setWidth size.width
    let n := (y.setWidth size.width).toNat % size.width
    let t := { s.write dst ((op.exec a n).setWidth 64) with flags := op.flags a n s.flags }
    (op.code size.width dst count next).run input machineRegs s.view s.view mem =
      next.run input machineRegs t.view t.view mem := by
  have hw := size_scalar size
  have count_eval (regs : Regs) (agree : Agree regs s) :
      (Expr.bin .band size.width count (.lit (BitVec.ofNat 64 (size.width - 1)))).eval input regs =
        (masked size y).setWidth 64 := by
    simp only [Expr.eval, hc regs agree, mask_eval]
  have result_eval (regs : Regs) (agree : Agree regs s) :
      (Expr.bin op.bin size.width (var dst)
        (.bin .band size.width count (.lit (BitVec.ofNat 64 (size.width - 1))))).eval input regs =
        (op.exec ((s.r dst).setWidth size.width)
          ((y.setWidth size.width).toNat % size.width)).setWidth 64 := by
    rw [Expr.eval, count_eval regs agree, eval_var agree]
    cases op <;> simp only [Shift.bin, Bin.eval, Shift.exec, trim_size, masked_toNat]
  have keep (regs : Regs) (agree : Agree regs s) (old : Reg) (new : Expr Reg) :
      (Expr.select (zero size.width
        (.bin .band size.width count (.lit (BitVec.ofNat 64 (size.width - 1))))) (.var old)
          new).eval input regs =
        if (y.setWidth size.width).toNat % size.width = 0 then regs old
        else new.eval input regs := by
    have tested : ((zero size.width (.bin .band size.width count
        (.lit (BitVec.ofNat 64 (size.width - 1))))).eval input regs != 0) =
          decide ((y.setWidth size.width).toNat % size.width = 0) := by
      rw [zero, Expr.eval, count_eval regs agree]
      simp only [Expr.eval, eval_eq, trim_size, zero_trim, bit_ne_zero, mask_zero, masked_toNat]
    rw [Expr.eval, tested]
    simp only [decide_eq_true_eq, Expr.eval]
  simp only [Shift.code]
  rw [run_assignFlags input s mem
    (op.flags ((s.r dst).setWidth size.width) ((y.setWidth size.width).toNat % size.width) s.flags)]
  · rw [run_write, result_eval _ (agree_flags _ _)]
    rfl
  all_goals
    intro regs agree old
    rw [keep regs agree, Shift.flags]
    split
  · exact old
  · rename_i nonzero
    have small : (y.setWidth size.width).toNat % size.width < size.width :=
      Nat.mod_lt _ (by cases size <;> decide)
    have index : (((if op = .shl then
          Expr.bin .sub size.width (.lit (BitVec.ofNat 64 size.width))
            (.bin .band size.width count (.lit (BitVec.ofNat 64 (size.width - 1))))
        else .bin .sub size.width
          (.bin .band size.width count (.lit (BitVec.ofNat 64 (size.width - 1))))
          (.lit 1)).eval input regs).setWidth size.width).toNat =
        if op = .shl then size.width - (y.setWidth size.width).toNat % size.width
        else (y.setWidth size.width).toNat % size.width - 1 := by
      split <;> rw [Expr.eval, count_eval regs agree] <;>
        simp only [Expr.eval, Bin.eval, trim_size, BitVec.toNat_sub, masked_toNat] <;>
        generalize (y.setWidth size.width).toNat % size.width = n at * <;>
        cases size <;> simp only [Size.width] at * <;> simp <;> omega
    generalize (if op = .shl then _ else _ : Expr Reg) = amount at index ⊢
    simp only [Expr.eval, eval_var agree, Bin.eval, trim_size, index]
    rw [show ((1 : Word).setWidth size.width) = 1#size.width by cases size <;> rfl, last_bit hw]
    rfl
  · exact old
  · rw [zero, Expr.eval, result_eval regs agree]
    simp only [Expr.eval, eval_eq, trim_size, zero_trim]; rfl
  · exact old
  · rw [negative, Expr.eval, result_eval regs agree]
    simp only [Expr.eval, eval_slt, trim_size, zero_trim, msb_slt]; rfl
  · exact old
  · rfl

theorem Rot.run_code (op : Rot) (size : Size) (input : Inputs) (s : State) (mem : Memory)
    (dst : RegId) (count : Expr Reg) (y : Word) (next : Code)
    (hc : ∀ regs, Agree regs s → count.eval input regs = y) :
    let n := (y.setWidth size.width).toNat % size.width
    let result := op.exec ((s.r dst).setWidth size.width) n
    let t := { s.write dst (result.setWidth 64) with flags := op.flags result n s.flags }
    (op.code size.width dst count next).run input machineRegs s.view s.view mem =
      next.run input machineRegs t.view t.view mem := by
  have count_eval (regs : Regs) (agree : Agree regs s) :
      (Expr.bin .band size.width count (.lit (BitVec.ofNat 64 (size.width - 1)))).eval input regs =
        (masked size y).setWidth 64 := by
    simp only [Expr.eval, hc regs agree, mask_eval]
  have result_eval (regs : Regs) (agree : Agree regs s) :
      (Expr.bin op.bin size.width (var dst)
        (.bin .band size.width count (.lit (BitVec.ofNat 64 (size.width - 1))))).eval input regs =
        (op.exec ((s.r dst).setWidth size.width)
          ((y.setWidth size.width).toNat % size.width)).setWidth 64 := by
    rw [Expr.eval, count_eval regs agree, eval_var agree]
    cases op <;> simp only [Rot.bin, Bin.eval, Rot.exec, trim_size, masked_toNat]
  have keep (regs : Regs) (agree : Agree regs s) (old : Reg) (new : Expr Reg) :
      (Expr.select (zero size.width
        (.bin .band size.width count (.lit (BitVec.ofNat 64 (size.width - 1))))) (.var old)
          new).eval input regs =
        if (y.setWidth size.width).toNat % size.width = 0 then regs old
        else new.eval input regs := by
    have tested : ((zero size.width (.bin .band size.width count
        (.lit (BitVec.ofNat 64 (size.width - 1))))).eval input regs != 0) =
          decide ((y.setWidth size.width).toNat % size.width = 0) := by
      rw [zero, Expr.eval, count_eval regs agree]
      simp only [Expr.eval, eval_eq, trim_size, zero_trim, bit_ne_zero, mask_zero, masked_toNat]
    rw [Expr.eval, tested]
    simp only [decide_eq_true_eq, Expr.eval]
  simp only [Rot.code]
  rw [run_assignFlags input s mem
    (op.flags (op.exec ((s.r dst).setWidth size.width)
      ((y.setWidth size.width).toNat % size.width))
      ((y.setWidth size.width).toNat % size.width) s.flags)]
  · rw [run_write, result_eval _ (agree_flags _ _)]
    rfl
  · intro regs agree old
    rw [keep regs agree]; unfold Rot.flags
    split
    · exact old
    · cases op with
      | rol =>
        have low := last_bit (size_scalar size) (Rot.rol.exec ((s.r dst).setWidth size.width)
          ((y.setWidth size.width).toNat % size.width)) 0
        rw [BitVec.ushiftRight_zero] at low
        simp only []
        rw [Expr.eval, result_eval regs agree]
        simp only [Expr.eval, Bin.eval, trim_size]
        rw [show ((1 : Word).setWidth size.width) = 1#size.width by cases size <;> rfl, low]
        rfl
      | ror =>
        simp only []
        rw [negative, Expr.eval, result_eval regs agree]
        simp only [Expr.eval, eval_slt, trim_size, zero_trim, msb_slt]; rfl
  · intro regs _ old
    rw [Expr.eval, old]; unfold Rot.flags
    split <;> rfl
  · intro regs _ old
    rw [Expr.eval, old]; unfold Rot.flags
    split <;> rfl
  · intro regs agree old
    rw [keep regs agree]; unfold Rot.flags
    split
    · exact old
    · rfl

theorem eval_ea (ea : Ea) (s : State) (input : Inputs) {regs : Regs} (agree : Agree regs s) :
    ea.expr.eval input regs = ea.value s := by
  obtain ⟨base, index, scale, disp⟩ := ea
  have count : (scale.setWidth 64).toNat = scale.toNat := by
    have := scale.isLt
    simp; omega
  have offset : (if index = 4 then Expr.lit 0 else
      .bin .shl 64 (var index) (.lit (scale.setWidth 64))).eval input regs =
      if index = 4 then 0 else s.r index <<< scale.toNat := by
    split
    · rfl
    · simp only [Expr.eval, eval_var agree, Bin.eval, BitVec.setWidth_eq, count]
  cases base <;>
    simp only [Ea.expr, Ea.value, Expr.eval, offset, eval_var agree, Bin.eval, BitVec.setWidth_eq]

/-! ### Conditions -/

private theorem guard_undefined (input : Inputs) (regs out : Regs) (mem : Memory) (r : Reg)
    (f : Option Bool) (next : Code) (h : regs r = flagWord f) :
    (Code.guard (.cmp .eq 64 (.var r) (.lit 2)) .undefinedArithmetic next).run input machineRegs
      regs out mem = if f.isNone then .stop (.failed .undefinedArithmetic mem)
        else next.run input machineRegs regs out mem := by
  simp only [Code.run, Expr.eval, h]
  rcases f with _ | _ | _ <;> rfl

theorem run_jcc (cond : Cond) (input : Inputs) (s : State) (mem : Memory) (yes no : Label) :
    (guardDefined cond.reads (.exit (.cbr cond.expr yes no))).run input machineRegs s.view s.view
      mem = match cond.holds s.flags with
        | some taken => .jump (if taken then yes else no) s.view mem
        | none => .stop (.failed .undefinedArithmetic mem) := by
  have vc : s.view 16 = flagWord s.flags.cf := rfl
  have vz : s.view 17 = flagWord s.flags.zf := rfl
  have vs : s.view 18 = flagWord s.flags.sf := rfl
  have vo : s.view 19 = flagWord s.flags.of := rfl
  cases cond <;> simp only [guardDefined, Cond.reads, List.foldr,
    guard_undefined _ _ _ _ _ _ _ vc, guard_undefined _ _ _ _ _ _ _ vz,
    guard_undefined _ _ _ _ _ _ _ vs, guard_undefined _ _ _ _ _ _ _ vo,
    Code.run, Exit.run, Cond.expr, flagSet, flagClear, Expr.eval, vc, vz, vs, vo, Cond.holds]
  all_goals
    generalize s.flags.cf = c
    generalize s.flags.zf = z
    generalize s.flags.sf = n
    generalize s.flags.of = v
  case o | no => rcases v with _ | _ | _ <;> rfl
  case b | ae => rcases c with _ | _ | _ <;> rfl
  case e | ne => rcases z with _ | _ | _ <;> rfl
  case s | ns => rcases n with _ | _ | _ <;> rfl
  case be | a => rcases c with _ | _ | _ <;> rcases z with _ | _ | _ <;> rfl
  case l | ge => rcases n with _ | _ | _ <;> rcases v with _ | _ | _ <;> rfl
  case le | g =>
    rcases z with _ | _ | _ <;> rcases n with _ | _ | _ <;> rcases v with _ | _ | _ <;> rfl

/-! ### Step soundness -/

private theorem run_load (input : Inputs) (s : State) (mem : Memory) (dst : RegId) (w : Width)
    (addr : Expr Reg) (next : Code) :
    (Code.load dst.toNat w addr next).run input machineRegs s.view s.view mem =
      match mem.load w (addr.eval input s.view) with
      | some v => next.run input machineRegs (s.write dst v).view (s.write dst v).view mem
      | none => .stop (.failed .bounds mem) := by
  simp only [Code.run, Regs.publish, published, ite_true, view_write]
  cases mem.load w (addr.eval input s.view) <;> rfl

private theorem write_comm (s : State) (a b : RegId) (x y : Word) (h : a ≠ b) :
    (s.write a x).write b y = (s.write b y).write a x := by
  simp only [State.write]
  congr 1
  funext q
  by_cases qa : q = a <;> by_cases qb : q = b <;> simp_all

private theorem write_twice (s : State) (a : RegId) (x y : Word) :
    (s.write a x).write a y = s.write a y := by
  simp only [State.write]
  congr 1
  funext q
  by_cases qa : q = a <;> simp [qa]

/-- For every instruction and machine state, running its NatIR lowering observes exactly the
machine transition: all registers, flags, the next instruction pointer, memory, and faults. -/
theorem step_sound (i : Instr) (next : Word) (s : State) (input : Inputs) :
    (i.code next).run input machineRegs s.view s.view s.mem = i.observe s (exec i next s) := by
  have here : Agree s.view s := fun _ _ => rfl
  have below : (Expr.bin .sub 64 (var rsp) (.lit 8)).eval input s.view = s.r rsp - 8 := by
    simp only [Expr.eval, eval_var here, Bin.eval, BitVec.setWidth_eq]
  have above : (Expr.bin .add 64 (var rsp) (.lit 8)).eval input s.view = s.r rsp + 8 := by
    simp only [Expr.eval, eval_var here, Bin.eval, BitVec.setWidth_eq]
  cases i with
  | mov size dst src =>
    simp only [Instr.code, run_write, Expr.eval, eval_var here, Cast.eval, narrow]
    cases size <;> simp only [Size.width, BitVec.setWidth_eq] <;> rfl
  | movImm32 | movImm64 | movImmS => simp only [Instr.code, run_write, Expr.eval]; rfl
  | alu op size dst src =>
    simp only [Instr.code]
    refine (Alu.run_code op size input s s.mem dst _ (s.r src) _
      (fun _ agree => eval_var agree src input)).trans ?_
    cases op <;> rfl
  | aluImm op size dst imm =>
    simp only [Instr.code]
    refine (Alu.run_code op size input s s.mem dst (.lit (imm.signExtend 64)) (imm.signExtend 64) _
      (fun _ _ => rfl)).trans ?_
    cases op <;> rfl
  | test size lhs rhs =>
    simp only [Instr.code]
    exact Alu.run_assignFlags .and size input s s.mem _ _ (s.r lhs) (s.r rhs) _
      (fun _ agree => eval_var agree lhs input) (fun _ agree => eval_var agree rhs input)
  | imul size dst src =>
    have over (regs : Regs) (agree : Agree regs s) :
        (Expr.cmp .ne size.width (.bin .smulh size.width (var dst) (var src))
          (.bin .ashr size.width (.bin .mul size.width (var dst) (var src))
            (.lit (BitVec.ofNat 64 (size.width - 1))))).eval input regs =
        flagWord (imulFlags ((s.r dst).setWidth size.width) ((s.r src).setWidth size.width)).cf := by
      have count : ((BitVec.ofNat 64 (size.width - 1)).setWidth size.width).toNat =
          size.width - 1 := by cases size <;> decide
      simp only [Expr.eval, eval_var agree, eval_ne, Bin.eval, trim_size, imulFlags, flagWord,
        imul_overflow (size_scalar size), count]
    simp only [Instr.code]
    rw [run_assignFlags input s s.mem
      (imulFlags ((s.r dst).setWidth size.width) ((s.r src).setWidth size.width))
      _ _ _ _ _ (fun regs agree _ => over regs agree) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun regs agree _ => over regs agree), run_write]
    simp only [Expr.eval, eval_var (agree_flags _ _)]
    rfl
  | shiftImm op size dst count =>
    have same : ((count.setWidth 64).setWidth size.width).toNat = count.toNat := by
      have := count.isLt
      cases size <;> simp [Size.width] <;> omega
    simp only [Instr.code]
    refine (Shift.run_code op size input s s.mem dst (.lit (count.setWidth 64))
      (count.setWidth 64) _ (fun _ _ => rfl)).trans ?_
    simp only [same]
    rfl
  | shiftCL op size dst =>
    have same : ((s.r rcx).setWidth size.width).toNat % size.width =
        (bits (s.r rcx) 0 8).toNat % size.width := by
      cases size <;> simp [Size.width] <;> omega
    simp only [Instr.code]
    refine (Shift.run_code op size input s s.mem dst (var rcx) (s.r rcx) _
      (fun _ agree => eval_var agree rcx input)).trans ?_
    simp only [same]
    rfl
  | rotImm op size dst count =>
    have same : ((count.setWidth 64).setWidth size.width).toNat = count.toNat := by
      have := count.isLt
      cases size <;> simp [Size.width] <;> omega
    simp only [Instr.code]
    refine (Rot.run_code op size input s s.mem dst (.lit (count.setWidth 64))
      (count.setWidth 64) _ (fun _ _ => rfl)).trans ?_
    simp only [same]
    rfl
  | rotCL op size dst =>
    have same : ((s.r rcx).setWidth size.width).toNat % size.width =
        (bits (s.r rcx) 0 8).toNat % size.width := by
      cases size <;> simp [Size.width] <;> omega
    simp only [Instr.code]
    refine (Rot.run_code op size input s s.mem dst (var rcx) (s.r rcx) _
      (fun _ agree => eval_var agree rcx input)).trans ?_
    simp only [same]
    rfl
  | lea size dst ea =>
    simp only [Instr.code, run_write, Expr.eval, eval_ea ea s input here, Cast.eval, narrow]
    cases size <;> simp only [Size.width, BitVec.setWidth_eq] <;> rfl
  | load size dst base disp =>
    have addr : (addressExpr base disp).eval input s.view = address s base disp := by
      simp only [addressExpr, Expr.eval, eval_var here, Bin.eval, address, BitVec.setWidth_eq]
    simp only [Instr.code, run_load, addr, exec]
    cases s.mem.load size.width (address s base disp) <;> rfl
  | store size base disp src =>
    have addr : (addressExpr base disp).eval input s.view = address s base disp := by
      simp only [addressExpr, Expr.eval, eval_var here, Bin.eval, address, BitVec.setWidth_eq]
    simp only [Instr.code, Code.run, addr, eval_var here, exec]
    cases s.mem.store size.width (address s base disp) (s.r src) <;> rfl
  | push src =>
    simp only [Instr.code, exec]
    rw [Code.run, below, eval_var here]
    cases s.mem.store 64 (s.r rsp - 8) (s.r src) with
    | none => rfl
    | some mem =>
      simp only []
      rw [show (4 : Reg) = rsp.toNat from rfl, run_write, below]
      rfl
  | pop dst =>
    simp only [Instr.code, exec]
    split
    · subst dst
      rw [show (4 : Reg) = rsp.toNat from rfl, run_load, eval_var here]
      cases s.mem.load 64 (s.r rsp) with
      | none => rfl
      | some v => simp only [write_twice]; rfl
    · rename_i other
      rw [run_load, eval_var here]
      cases s.mem.load 64 (s.r rsp) with
      | none => rfl
      | some v =>
        have kept : (s.write dst v).r rsp = s.r rsp := by
          simp only [State.write, ite_eq_right (fun e : rsp = dst => other e.symm)]
        have at_new : Agree (s.write dst v).view (s.write dst v) := fun _ _ => rfl
        simp only []
        rw [show (4 : Reg) = rsp.toNat from rfl, run_write, write_comm s rsp dst _ _ (Ne.symm other)]
        simp only [Expr.eval, eval_var at_new, kept, Bin.eval, BitVec.setWidth_eq]
        rfl
  | jcc cond rel =>
    simp only [Instr.code, run_jcc, exec]
    cases cond.holds s.flags with
    | none => rfl
    | some taken => cases taken <;> rfl
  | jmp rel => rfl
  | call rel =>
    simp only [Instr.code, exec]
    rw [Code.run, below]
    simp only [Expr.eval]
    cases s.mem.store 64 (s.r rsp - 8) next with
    | none => rfl
    | some mem =>
      simp only []
      rw [show (4 : Reg) = rsp.toNat from rfl, run_write, below]
      rfl
  | ret =>
    simp only [Instr.code, exec, Code.run, eval_var here]
    cases s.mem.load 64 (s.r rsp) with
    | none => rfl
    | some v =>
      have at_scratch : Agree (s.view.set scratch v) s :=
        Agree.set (fun _ _ => rfl) scratch v (by decide)
      simp only [Exit.run, Expr.eval, eval_var at_scratch, Bin.eval, BitVec.setWidth_eq,
        List.map_cons, List.map_map, Instr.observe]
      refine congrArg (fun values => Step.stop (.returned (v :: values) s.mem)) ?_
      apply List.map_congr_left
      intro (r : Nat) member
      have small : r < 20 := List.mem_range.mp member
      have distinct : r ≠ scratch := by unfold scratch; omega
      simp only [Function.comp, Expr.eval, view_rip, view_write]
      simp only [Regs.set, beq_iff_eq, distinct, ite_false]
      rfl

/-! ### Fetched machine code -/

/-- Fetched bytes beginning with an encoding of `i` execute exactly `i`, and its successor is
the address after the encoding. -/
theorem step_encoded (i : Instr) (s : State) (rest : List Byte)
    (fetched : fetchBytes s.mem s.rip 15 = encode i ++ rest) :
    step s = some (exec i (s.rip + BitVec.ofNat 64 (encode i).length) s) := by
  simp only [step, fetched, decode_encode, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    successor, List.length_append, Nat.add_sub_cancel]

/-- Any successful machine step is matched by the NatIR lowering of its decoded bytes. -/
theorem step_decoded_sound (s : State) (input : Inputs) (result : Except Fault State)
    (stepped : step s = some result) :
    ∃ i rest, decode (fetchBytes s.mem s.rip 15) = some (i, rest) ∧
      (i.code (successor s.rip (fetchBytes s.mem s.rip 15) rest)).run input machineRegs
        s.view s.view s.mem = i.observe s result := by
  unfold step at stepped
  cases decoded : decode (fetchBytes s.mem s.rip 15) with
  | none => simp [decoded] at stepped
  | some pair =>
    obtain ⟨i, rest⟩ := pair
    simp only [decoded, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq] at stepped
    exact ⟨i, rest, rfl, stepped ▸ step_sound i _ s input⟩

/-! ### Comparisons -/

/-- The x86-64 condition testing a NatIR comparison after `CMP`. -/
def condition : Cmp → Cond
  | .eq => .e | .ne => .ne | .ult => .b | .ule => .be | .ugt => .a | .uge => .ae
  | .slt => .l | .sle => .le | .sgt => .g | .sge => .ge

/-- The flags of a subtraction decide every signed and unsigned NatIR comparison. -/
theorem condition_sound (cc : Cmp) (size : Size) (x y : Word) :
    (condition cc).holds (subFlags (x.setWidth size.width) (y.setWidth size.width)) =
      some (cc.eval size.width x y != 0) := by
  have value (b : Bool) : ((BitVec.ofBool b).setWidth 64 != (0 : Word)) = b := bit_ne_zero b
  have equal : (x.setWidth size.width - y.setWidth size.width == 0) =
      (x.setWidth size.width == y.setWidth size.width) := sub_eq_zero_iff _ _
  simp only [subFlags, subOverflow_eq (size_scalar size), msb_slt, equal]
  cases cc <;> simp only [condition, Cond.holds, Cmp.eval, value, ule_not, sle_not, Option.map_some,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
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

/-- `CMP lhs, rhs; Jcc` branches exactly when the NatIR comparison is nonzero. The addresses
after the two instructions are `mid` and `next`. -/
theorem compare_branch_sound (cc : Cmp) (size : Size) (lhs rhs : RegId) (rel : BitVec 32)
    (mid next : Word) (s : State) :
    ∃ t, exec (.alu .cmp size lhs rhs) mid s = .ok t ∧
      exec (.jcc (condition cc) rel) next t = .ok { t with
        rip := if cc.eval size.width (s.r lhs) (s.r rhs) != 0
          then branchTarget next rel else next } := by
  refine ⟨_, rfl, ?_⟩
  simp only [exec, condition_sound]

end NatIR.X64.Machine
