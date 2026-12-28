import NatIR.X64Step
import NatIR.CodeRegion
import X64.Validator

/-! Machine execution of the programs accepted by the x86-64 byte validator.

The validator tracks RSP and RBP as offsets from the entry RSP and keeps frame slots in private
registers. `lowered_sound` shows that each of its steps matches `Machine.exec` on real stack memory.
`machineCheck` compares `Machine.decode` with the validator's decoder on every instruction of a
slice, so `x64_machine_sound` speaks only about `Machine.step`. -/

namespace NatIR.X64.Machine

open NatIR.Machine

/-! ### Correspondence of the two instruction syntaxes -/

def Size.other : Size → X64.Size | .dword => .dword | .qword => .qword

theorem Size.other_width (size : Size) : size.other.width = size.width := by cases size <;> rfl

def Ea.address (ea : Ea) : Address :=
  ⟨ea.base.map BitVec.toNat,
    if ea.index = 4 then none else some (ea.index.toNat, 1 <<< ea.scale.toNat), ea.disp.toInt⟩

def Shift.bin? : Shift → Option Bin | .shl => some .shl | .shr => some .lshr | .sar => none
def Alu.bin? : Alu → Option Bin | .cmp => none | op => some op.bin

/-- The validator's syntax for a machine instruction, up to the spelling of a 32-bit immediate. -/
def Instr.lowered : Instr → Option X64.Instr
  | .mov size dst src => some (.mov size.other (.reg dst.toNat) (.reg src.toNat))
  | .movImm64 dst imm => some (.mov .qword (.reg dst.toNat) (.imm imm))
  | .movImmS dst imm => some (.mov .qword (.reg dst.toNat) (.imm (imm.signExtend 64)))
  | .alu op size dst src => op.bin?.map (.alu · size.other dst.toNat (.reg src.toNat))
  | .aluImm op size dst imm => op.bin?.map (.alu · size.other dst.toNat (.imm (imm.signExtend 64)))
  | .shiftImm op size dst count =>
    op.bin?.map (.alu · size.other dst.toNat (.imm (count.setWidth 64)))
  | .shiftCL op size dst => op.bin?.map (.alu · size.other dst.toNat (.reg 1))
  | .rotImm op size dst count => some (.alu op.bin size.other dst.toNat (.imm (count.setWidth 64)))
  | .rotCL op size dst => some (.alu op.bin size.other dst.toNat (.reg 1))
  | .lea size dst ea => some (.lea size.other dst.toNat ea.address)
  | .load .qword dst base disp =>
    some (.mov .qword (.reg dst.toNat) (.mem ⟨some base.toNat, none, disp.toInt⟩))
  | .store .qword base disp src =>
    some (.mov .qword (.mem ⟨some base.toNat, none, disp.toInt⟩) (.reg src.toNat))
  | .push src => some (.push src.toNat)
  | .pop dst => some (.pop dst.toNat)
  | .ret => some .ret
  | _ => none

/-- `MOV r32, imm32` zero-extends, so the validator may record any extension of the immediate. -/
def Instr.matches (i : Instr) (j : X64.Instr) : Bool :=
  match i, j with
  | .movImm32 dst imm, .mov .dword (.reg r) (.imm v) =>
    decide (r = dst.toNat) && decide (v.setWidth 32 = imm)
  | _, _ => decide (i.lowered = some j)

/-! ### The state relation -/

/-- The address `offset` bytes from the entry stack pointer. -/
def at_ (entry : Word) (offset : Int) : Word := entry + BitVec.ofInt 64 offset

theorem at_add (entry : Word) (a b : Int) : at_ entry a + BitVec.ofInt 64 b = at_ entry (a + b) := by
  rw [at_, at_, BitVec.add_assoc, BitVec.ofInt_add]

theorem at_toNat {entry : Word} (low : 4096 ≤ entry.toNat) {offset : Int} (h : -4096 ≤ offset)
    (h' : offset ≤ 0) : ((at_ entry offset).toNat : Int) = entry.toNat + offset := by
  have := entry.isLt
  have eq : at_ entry offset = BitVec.ofNat 64 (entry.toNat + offset).toNat := by
    rw [at_, ← BitVec.ofInt_natCast, Int.toNat_of_nonneg (by omega), BitVec.ofInt_add,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg (by omega)]

/-- 4 KiB of frame below the entry RSP and the return address at it are inside memory. -/
structure Room (entry : Word) (mem : Memory) : Prop where
  low : 4096 ≤ entry.toNat
  high : entry.toNat + 8 ≤ mem.size

/-- Only the frame below the entry RSP may differ. -/
structure Outside (entry : Word) (mem mem' : Memory) : Prop where
  size : mem'.size = mem.size
  same : ∀ j, j < entry.toNat - 4096 ∨ entry.toNat ≤ j → mem'[j]! = mem[j]!

/-- The validator's registers and frame describe the machine state. Its register 4 is the entry RSP,
and register `16 - offset` is the frame slot at `offset`. -/
structure Tracks (entry : Word) (mem : Memory) (frame : Frame) (regs : Regs) (s : State) :
    Prop where
  data : ∀ r : RegId, r ≠ 4 → regs r.toNat = s.r r
  base : regs 4 = entry
  sp : s.r 4 = at_ entry frame.sp
  bounds : -4096 ≤ frame.sp ∧ frame.sp ≤ 0
  fp : ∀ offset, frame.fp = some offset → s.r 5 = at_ entry offset
  slots : ∀ offset : Int, -4096 ≤ offset → offset ≤ -8 → offset % 8 = 0 →
    s.mem.load 64 (at_ entry offset) = some (regs (16 + (-offset).toNat))
  outside : Outside entry mem s.mem

theorem data_reg {r : RegId} (h : isDataReg r.toNat = true) : r ≠ 4 ∧ r ≠ 5 := by
  revert r; decide

theorem changeSP_spec {frame next : Frame} {sp : Int} (h : frame.changeSP sp = some next) :
    next = { frame with sp } ∧ -4096 ≤ sp ∧ sp ≤ 0 := by
  unfold Frame.changeSP at h
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    cases h
    exact ⟨rfl, ok.1.1, ok.1.2⟩
  · contradiction

/-- Apply the validator's assignments to its register file. -/
def assignAll (input : Inputs) (regs : Regs) (assignments : List Assignment) : Regs :=
  assignments.foldl (fun regs (dst, value) => regs.set dst (value.eval input regs)) regs

variable {entry : Word} {mem : Memory} {frame : Frame} {regs : Regs} {s : State}

/-- A write to a data register, with any new flags and instruction pointer. -/
theorem Tracks.write (h : Tracks entry mem frame regs s) (dst : RegId) (ne4 : dst ≠ 4)
    (ne5 : dst ≠ 5 ∨ frame.fp = none) (v : Word) (rip : Word) (flags : Flags) :
    Tracks entry mem frame (regs.set dst.toNat v) { s.write dst v with rip, flags } where
  data r ne := by
    simp only [Regs.set, State.write, beq_iff_eq, BitVec.toNat_inj]
    split
    · rfl
    · exact h.data r ne
  base := by
    have : (4 : Reg) ≠ dst.toNat := fun e => ne4 (BitVec.eq_of_toNat_eq e.symm)
    rw [set_other _ _ this]; exact h.base
  sp := (ite_eq_right (fun e : (4 : RegId) = dst => ne4 e.symm)).trans h.sp
  bounds := h.bounds
  fp offset known := by
    rcases ne5 with ne | none
    · exact (ite_eq_right (fun e : (5 : RegId) = dst => ne e.symm)).trans (h.fp offset known)
    · rw [none] at known; contradiction
  slots offset low high aligned := by
    have := dst.isLt
    rw [set_other _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le this (Nat.le_add_right 16 _)))]
    exact h.slots offset low high aligned
  outside := h.outside

/-- Moving RSP leaves the validator's registers alone. -/
theorem Tracks.moveSP (h : Tracks entry mem frame regs s) (sp : Int) (low : -4096 ≤ sp)
    (high : sp ≤ 0) (rip : Word) (flags : Flags) :
    Tracks entry mem { frame with sp } regs { s.write 4 (at_ entry sp) with rip, flags } where
  data r ne := (h.data r ne).trans (ite_eq_right ne).symm
  base := h.base
  sp := rfl
  bounds := ⟨low, high⟩
  fp offset known := h.fp offset known
  slots := h.slots
  outside := h.outside

/-- A store to an aligned frame slot succeeds and updates exactly that slot. -/
theorem Tracks.store (h : Tracks entry mem frame regs s) (room : Room entry mem) (offset : Int)
    (low : -4096 ≤ offset) (high : offset ≤ -8) (aligned : offset % 8 = 0) (v : Word) :
    ∃ after, s.mem.store 64 (at_ entry offset) v = some after ∧
      Tracks entry mem frame (regs.set (16 + (-offset).toNat) v) { s with mem := after } := by
  have place := at_toNat room.low low (by omega)
  have size := h.outside.size
  have top := room.high
  obtain ⟨after, stored, sameSize, back, others⟩ :=
    store_spec s.mem (at_ entry offset) v (by omega)
  refine ⟨after, stored, ⟨fun r ne => ?_, ?_, h.sp, h.bounds, h.fp, ?_, ?_, ?_⟩⟩
  · rw [set_other _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right 16 _)))]
    exact h.data r ne
  · rw [set_other _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 16 _)))]
    exact h.base
  · intro other low' high' aligned'
    by_cases same : other = offset
    · subst other
      rw [set_same]; exact back
    · have place' := at_toNat room.low low' (by omega)
      have ne : 16 + (-other).toNat ≠ 16 + (-offset).toNat := by omega
      rw [set_other _ _ ne, ← h.slots other low' high' aligned']
      exact load_congr sameSize fun i hi => others _ (by omega)
  · exact sameSize.trans size
  · intro j out
    exact (others j (by omega)).trans (h.outside.same j out)

/-! ### Operands -/

theorem data_eval (h : Tracks entry mem frame regs s) (input : Inputs) {r : RegId}
    {e : Expr Reg} (known : dataExpr (.reg r.toNat) = some e) : e.eval input regs = s.r r := by
  simp only [dataExpr] at known
  split at known
  · rename_i ok
    cases known
    exact h.data r (data_reg ok).1
  · contradiction

theorem castWidth_eval (size : Size) (e : Expr Reg) (input : Inputs) :
    (castWidth size.other e).eval input regs =
      ((e.eval input regs).setWidth size.width).setWidth 64 := by
  cases size <;> simp [castWidth, Size.other, X64.Size.width, Size.width, Expr.eval, Cast.eval,
    narrow]

theorem slot_address (h : Tracks entry mem frame regs s) {base : RegId} {disp : BitVec 32}
    {slot : Reg} (known : frame.addressSlot ⟨some base.toNat, none, disp.toInt⟩ = some slot) :
    ∃ offset, address s base disp = at_ entry offset ∧ slot = 16 + (-offset).toNat ∧
      -4096 ≤ offset ∧ offset ≤ -8 ∧ offset % 8 = 0 := by
  have sext : disp.signExtend 64 = BitVec.ofInt 64 disp.toInt := rfl
  have finish (o : Int) (at_base : s.r base = at_ entry o)
      (known : frame.slot (o + disp.toInt) = some slot) :
      ∃ offset, address s base disp = at_ entry offset ∧ slot = 16 + (-offset).toNat ∧
        -4096 ≤ offset ∧ offset ≤ -8 ∧ offset % 8 = 0 := by
    obtain ⟨low, high, aligned, eq⟩ := Frame.slot_offset known
    refine ⟨o + disp.toInt, by rw [address, at_base, sext, at_add], ?_, low, high, aligned⟩
    have : (slot : Int) = ((16 + (-(o + disp.toInt)).toNat : Nat) : Int) := by omega
    exact Int.ofNat.inj this
  by_cases four : base = 4
  · subst base
    exact finish frame.sp h.sp known
  · by_cases five : base = 5
    · subst base
      cases fp : frame.fp with
      | none => simp [Frame.addressSlot, fp] at known
      | some o => exact finish o (h.fp o fp) (by simpa [Frame.addressSlot, fp] using known)
    · have n4 : base.toNat ≠ 4 := fun e => four (BitVec.eq_of_toNat_eq e)
      have n5 : base.toNat ≠ 5 := fun e => five (BitVec.eq_of_toNat_eq e)
      simp only [Frame.addressSlot] at known
      split at known
      · contradiction
      · split at known
        · rename_i e; exact absurd (Option.some.inj e) n4
        · rename_i e; exact absurd (Option.some.inj e) n5
        · contradiction

/-! ### Inversion of the validator's step -/

theorem step_mov_reg {size : X64.Size} {dst : Reg} {src : X64.Operand} {frame : Frame}
    {out : Frame × List Assignment} (reg : ∀ a, src ≠ .mem a)
    (known : (X64.Instr.mov size (.reg dst) src).step frame = some out) :
    (size = .qword ∧ dst = 5 ∧ src = .reg 4 ∧ out = ({ frame with fp := some frame.sp },
        [(5, .bin .add 64 (.var 4) (.lit (BitVec.ofInt 64 frame.sp)))])) ∨
    (size = .qword ∧ dst = 4 ∧ src = .reg 5 ∧ ∃ fp next, frame.fp = some fp ∧
        frame.changeSP fp = some next ∧ out = (next, [])) ∨
    (isDataReg dst = true ∧ ∃ e, dataExpr src = some e ∧
        out = (frame, [(dst, castWidth size e)])) := by
  unfold X64.Instr.step at known
  split at known <;> rename_i eq
  all_goals first
    | contradiction
    | (cases eq; done)
    | (cases eq; exact .inl ⟨rfl, rfl, rfl, (Option.some.inj known).symm⟩)
    | (cases eq
       simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
         Option.some.injEq] at known
       obtain ⟨fp, h, next, h', rfl⟩ := known
       exact .inr (.inl ⟨rfl, rfl, rfl, fp, next, h, h', rfl⟩))
    | (cases eq; exact absurd rfl (reg _))
    | (cases eq
       split at known
       · contradiction
       · rename_i ok
         simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
           Option.some.injEq] at known
         obtain ⟨e, h, rfl⟩ := known
         exact .inr (.inr ⟨by simpa using ok, e, h, rfl⟩))

theorem step_alu {op : Bin} {size : X64.Size} {dst : Reg} {src : X64.Operand} {frame : Frame}
    {out : Frame × List Assignment}
    (known : (X64.Instr.alu op size dst src).step frame = some out) :
    (size = .qword ∧ dst = 4 ∧ ∃ amount next, src = .imm amount ∧ (op = .add ∨ op = .sub) ∧
      frame.changeSP (frame.sp + if op = .add then amount.toInt else -amount.toInt) = some next ∧
        out = (next, [])) ∨
    (isDataReg dst = true ∧ aluOps op = true ∧ ∃ e, dataExpr src = some e ∧
      out = (frame, [(dst, .bin op size.width (.var dst) (if masksCount op then
        .bin .band size.width e (.lit (BitVec.ofNat 64 (size.width - 1))) else e))])) := by
  unfold X64.Instr.step at known
  split at known <;> rename_i eq
  all_goals first
    | contradiction
    | (cases eq; done)
    | (cases eq
       split at known
       · rename_i ok
         simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
           Option.some.injEq] at known
         obtain ⟨next, h, rfl⟩ := known
         refine .inl ⟨rfl, rfl, _, next, rfl, by simpa using ok, ?_, rfl⟩
         simpa only [beq_iff_eq] using h
       · contradiction)
    | (cases eq
       split at known
       · contradiction
       · rename_i ok
         simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
           Option.some.injEq] at known
         obtain ⟨e, h, rfl⟩ := known
         simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at ok
         exact .inr ⟨ok.1, ok.2, e, h, rfl⟩)

/-! ### One instruction -/

theorem Tracks.assign (h : Tracks entry mem frame regs s) (input : Inputs) (dst : RegId)
    (ok : isDataReg dst.toNat = true) (e : Expr Reg) (v : Word) (same : e.eval input regs = v)
    (rip : Word) (flags : Flags) :
    Tracks entry mem frame (assignAll input regs [(dst.toNat, e)])
      { s.write dst v with rip, flags } := by
  subst v
  exact h.write dst (data_reg ok).1 (.inl (data_reg ok).2) _ rip flags

private theorem bin_congr (op : Bin) {w : Nat} {x y y' : Word} (h : y.setWidth w = y'.setWidth w) :
    op.eval w x y = op.eval w x y' := by
  cases op <;> simp only [Bin.eval, h]

/-- The outcome shared by the data-processing cases. -/
private abbrev Simulates (entry : Word) (mem : Memory) (input : Inputs) (regs : Regs) (i : Instr)
    (next : Word) (s : State) (out : Frame × List Assignment) : Prop :=
  ∃ t, exec i next s = .ok t ∧ t.rip = next ∧
    Tracks entry mem out.1 (assignAll input regs out.2) t

/-- ALU, shift, and rotate instructions. `y` is the operand after count masking. -/
private theorem alu_sim (h : Tracks entry mem frame regs s) (input : Inputs) (i : Instr)
    (next : Word) {op : Bin} {size : Size} {dst : RegId} {src : X64.Operand}
    {out : Frame × List Assignment}
    (known : (X64.Instr.alu op size.other dst.toNat src).step frame = some out)
    (flags : Flags) (v : Word)
    (ran : exec i next s = .ok { s.write dst v with rip := next, flags })
    (value : ∀ e, dataExpr src = some e → aluOps op = true → op.eval size.width (s.r dst)
      ((if masksCount op then .bin .band size.width e (.lit (BitVec.ofNat 64 (size.width - 1)))
        else e : Expr Reg).eval input regs) = v)
    (pointer : ∀ amount, size = .qword → dst = 4 → src = .imm amount → op = .add ∨ op = .sub →
      v = s.r 4 + BitVec.ofInt 64 (if op = .add then amount.toInt else -amount.toInt)) :
    Simulates entry mem input regs i next s out := by
  rcases step_alu known with ⟨hs, hd, amount, after, rfl, kind, moved, rfl⟩ | ⟨ok, hop, e, he, rfl⟩
  · have hs : size = .qword := by cases size <;> first | rfl | contradiction
    have hd : dst = 4 := BitVec.eq_of_toNat_eq hd
    have eq := pointer amount hs hd rfl kind
    subst dst
    obtain ⟨rfl, low, high⟩ := changeSP_spec moved
    rw [h.sp, at_add] at eq
    exact ⟨_, ran, rfl, eq ▸ h.moveSP _ low high next flags⟩
  · refine ⟨_, ran, rfl, h.assign input dst ok _ v ?_ next flags⟩
    rw [← value e he hop, Size.other_width]
    simp only [Expr.eval, h.data dst (data_reg ok).1]

private theorem shift_value (op : Shift) {bin : Bin} (known : op.bin? = some bin) (size : Size)
    (x y : Word) : bin.eval size.width x (Bin.eval .band size.width y
      (BitVec.ofNat 64 (size.width - 1))) =
      (op.exec (x.setWidth size.width) ((y.setWidth size.width).toNat % size.width)).setWidth 64 := by
  rw [mask_eval]
  cases op <;> cases known <;> simp only [Bin.eval, Shift.exec, trim_size, masked_toNat]

private theorem rot_value (op : Rot) (size : Size) (x y : Word) :
    op.bin.eval size.width x (Bin.eval .band size.width y (BitVec.ofNat 64 (size.width - 1))) =
      (op.exec (x.setWidth size.width) ((y.setWidth size.width).toNat % size.width)).setWidth 64 := by
  rw [mask_eval]
  cases op <;> simp only [Rot.bin, Bin.eval, Rot.exec, trim_size, masked_toNat]

private theorem count_imm (size : Size) (count : BitVec 8) :
    ((count.setWidth 64).setWidth size.width).toNat = count.toNat := by
  have := count.isLt
  cases size <;> simp [Size.width] <;> omega

private theorem count_cl (size : Size) (x : Word) :
    (x.setWidth size.width).toNat % size.width = (bits x 0 8).toNat % size.width := by
  cases size <;> simp [Size.width] <;> omega

/-- The validator's address arithmetic at the operand width is the truncated effective address. -/
private theorem lea_value (h : Tracks entry mem frame regs s) (input : Inputs) (size : Size)
    (ea : Ea) {e : Expr Reg} (known : X64.addressExpr ea.address size.other = some e) :
    e.eval input regs = ((ea.value s).setWidth size.width).setWidth 64 := by
  obtain ⟨base, index, scale, disp⟩ := ea
  have wide : size.width ≤ 64 := by cases size <;> decide
  have scales : scale = 0 ∨ scale = 1 ∨ scale = 2 ∨ scale = 3 := by
    clear known; revert scale; decide
  have reg {r : Reg} {e : Expr Reg} (he : dataExpr (.reg r) = some e) : e = .var r := by
    simp only [dataExpr] at he; split at he <;> cases he; rfl
  have value {r : RegId} {e : Expr Reg} (he : dataExpr (.reg r.toNat) = some e) :
      regs r.toNat = s.r r := by have := data_eval h input he; rwa [reg he] at this
  have add (x y : Word) : Bin.eval .add size.width x y = ((x + y).setWidth size.width).setWidth 64 := by
    rw [BitVec.setWidth_add _ _ wide]; rfl
  have scaled {e : Expr Reg} (he : ((dataExpr (.reg index.toNat)).bind fun operand =>
      if (1 <<< scale.toNat == 1) = true then some operand
      else if (1 <<< scale.toNat == 2 || 1 <<< scale.toNat == 4 || 1 <<< scale.toNat == 8) = true then
        some (.bin .mul size.other.width operand (.lit (BitVec.ofNat 64 (1 <<< scale.toNat))))
      else none) = some e) :
      (e.eval input regs).setWidth size.width =
        (s.r index <<< scale.toNat).setWidth size.width := by
    obtain ⟨operand, ho, he⟩ := Option.bind_eq_some_iff.mp he
    have same := reg ho
    subst operand
    rcases scales with rfl | rfl | rfl | rfl
    · cases he
      simp [Expr.eval, value ho]
    all_goals
      cases he
      simp only [Expr.eval, value ho, Size.other_width]
      simp only [Bin.eval, trim_size, BitVec.shiftLeft_eq_mul_twoPow, BitVec.setWidth_mul _ _ wide]
      rfl
  have direct {e : Expr Reg} (r : RegId) (he : dataExpr (.reg r.toNat) = some e) :
      e.eval input regs = s.r r := data_eval h input he
  have shape (b i : Option (Expr Reg)) (B I : Word)
      (hb : ∀ e, b = some e → (e.eval input regs).setWidth size.width = B.setWidth size.width)
      (hb' : b = none → B = 0)
      (hi : ∀ e, i = some e → (e.eval input regs).setWidth size.width = I.setWidth size.width)
      (hi' : i = none → I = 0)
      (known : (match (match b, i with
          | some b, some i => some (Expr.bin .add size.other.width b i)
          | some v, none | none, some v => some v
          | none, none => none) with
        | none => some (castWidth size.other (.lit (BitVec.ofInt 64 disp.toInt)))
        | some expr =>
          if (disp.toInt == 0) = true then
            if (b.isSome && i.isSome) = true then some expr else some (castWidth size.other expr)
          else some (Expr.bin .add size.other.width expr (.lit (BitVec.ofInt 64 disp.toInt)))) =
        some e) :
      e.eval input regs = ((B + I + disp.signExtend 64).setWidth size.width).setWidth 64 := by
    rw [show disp.signExtend 64 = BitVec.ofInt 64 disp.toInt from rfl]
    cases b with
    | none =>
      rw [hb' rfl]
      cases i with
      | none =>
        rw [hi' rfl]
        cases known
        rw [castWidth_eval]
        simp only [Expr.eval, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.zero_add]
      | some i =>
        have hi := hi i rfl
        dsimp only at known
        split at known
        · rename_i zero
          cases known
          rw [castWidth_eval, eq_of_beq zero, hi]
          simp
        · cases known
          simp only [Expr.eval, Size.other_width, add, BitVec.setWidth_add _ _ wide, hi,
            BitVec.ofNat_eq_ofNat, BitVec.zero_add]
    | some b =>
      have hb := hb b rfl
      cases i with
      | none =>
        rw [hi' rfl]
        dsimp only at known
        split at known
        · rename_i zero
          cases known
          rw [castWidth_eval, eq_of_beq zero, hb]
          simp
        · cases known
          simp only [Expr.eval, Size.other_width, add, BitVec.setWidth_add _ _ wide, hb,
            BitVec.ofNat_eq_ofNat, BitVec.add_zero]
      | some i =>
        have hi := hi i rfl
        dsimp only at known
        split at known
        · rename_i zero
          cases known
          rw [eq_of_beq zero]
          simp only [Expr.eval, Size.other_width, add, BitVec.setWidth_add _ _ wide, hb, hi,
            show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        · cases known
          simp only [Expr.eval, Size.other_width, add, BitVec.setWidth_add _ _ wide, trim_size, hb,
            hi]
  simp only [X64.addressExpr, Ea.address, Option.bind_eq_bind, Option.bind_eq_some_iff] at known
  obtain ⟨b, hb, i, hi, known⟩ := known
  refine shape b i (match (generalizing := false) base with | some base => s.r base | none => 0)
    (if index = 4 then 0 else s.r index <<< scale.toNat) ?_ ?_ ?_ ?_ ?_
  · rintro e rfl
    cases base with
    | none => cases hb
    | some base =>
      simp only [Option.map_some, Option.mapM_some, Option.map_eq_map, Option.map_eq_some_iff,
        Option.some.injEq, exists_eq_right] at hb
      rw [direct base hb]
  · rintro rfl
    cases base with
    | none => rfl
    | some base => simp at hb
  · rintro e rfl
    by_cases four : index = 4
    · rw [ite_eq_left four] at hi; cases hi
    · rw [ite_eq_right four] at hi ⊢
      simp only [Option.mapM_some, Option.map_eq_map, Option.map_eq_some_iff,
        Option.some.injEq, exists_eq_right] at hi
      exact scaled hi
  · rintro rfl
    by_cases four : index = 4
    · rw [ite_eq_left four]
    · rw [ite_eq_right four] at hi
      simp only [Option.mapM_some, Option.map_eq_map, Option.map_eq_some_iff] at hi
      obtain ⟨_, _, e⟩ := hi
      cases e
  · exact known

/-- One validated instruction executes on the machine with the same effect, including the stack. -/
theorem lowered_sound (i : Instr) {j : X64.Instr} (input : Inputs) {out : Frame × List Assignment}
    (matched : i.matches j = true) (known : j.step frame = some out)
    (h : Tracks entry mem frame regs s) (room : Room entry mem) (next : Word) :
    Simulates entry mem input regs i next s out := by
  have plain (e : i.lowered = some j) : Simulates entry mem input regs i next s out := by
    cases i with
    | mov size dst src =>
      cases e
      rcases step_mov_reg (fun _ e => by cases e) known with
        ⟨hs, hd, hr, rfl⟩ | ⟨hs, hd, hr, fp, after, hfp, moved, rfl⟩ | ⟨ok, e, he, rfl⟩
      · have hs : size = .qword := by cases size <;> first | rfl | contradiction
        have hd : dst = 5 := BitVec.eq_of_toNat_eq hd
        have hr : src = 4 := BitVec.eq_of_toNat_eq (X64.Operand.reg.inj hr)
        subst size dst src
        have pointer : (Expr.bin .add 64 (.var 4) (.lit (BitVec.ofInt 64 frame.sp))).eval input
            regs = s.r 4 := by
          simp only [Expr.eval, Bin.eval, BitVec.setWidth_eq, h.base, h.sp]; rfl
        have written := (show Tracks entry mem { frame with fp := none } regs s from
          ⟨h.data, h.base, h.sp, h.bounds, fun _ e => (by cases e), h.slots, h.outside⟩).write 5
          (by decide) (.inr rfl) (s.r 4) next s.flags
        refine ⟨{ s.write 5 (s.r 4) with rip := next }, by
          simp only [exec, Size.width, BitVec.setWidth_eq], rfl, ?_⟩
        simp only [assignAll, List.foldl, pointer]
        exact ⟨written.data, written.base, written.sp, written.bounds,
          fun o eq => by cases eq; exact h.sp, written.slots, written.outside⟩
      · have hs : size = .qword := by cases size <;> first | rfl | contradiction
        have hd : dst = 4 := BitVec.eq_of_toNat_eq hd
        have hr : src = 5 := BitVec.eq_of_toNat_eq (X64.Operand.reg.inj hr)
        subst size dst src
        obtain ⟨rfl, low, high⟩ := changeSP_spec moved
        refine ⟨{ s.write 4 (s.r 5) with rip := next }, by
          simp only [exec, Size.width, BitVec.setWidth_eq], rfl, ?_⟩
        rw [h.fp fp hfp]
        exact h.moveSP fp low high next s.flags
      · exact ⟨_, rfl, rfl, h.assign input dst ok _ _
          (by rw [castWidth_eval, data_eval h input he]) next s.flags⟩
    | movImm64 dst imm =>
      cases e
      rcases step_mov_reg (fun _ e => by cases e) known with
        ⟨_, _, hr, _⟩ | ⟨_, _, hr, _⟩ | ⟨ok, e, he, rfl⟩
      · cases hr
      · cases hr
      · cases he
        exact ⟨_, rfl, rfl, h.assign input dst ok _ _ rfl next s.flags⟩
    | movImmS dst imm =>
      cases e
      rcases step_mov_reg (fun _ e => by cases e) known with
        ⟨_, _, hr, _⟩ | ⟨_, _, hr, _⟩ | ⟨ok, e, he, rfl⟩
      · cases hr
      · cases hr
      · cases he
        exact ⟨_, rfl, rfl, h.assign input dst ok _ _ rfl next s.flags⟩
    | alu op size dst src =>
      obtain ⟨bin, hb, rfl⟩ := Option.map_eq_some_iff.mp (show op.bin?.map
        (.alu · size.other dst.toNat (.reg src.toNat)) = some j from e)
      have ne : op ≠ .cmp := by rintro rfl; cases hb
      have eq : bin = op.bin ∧ masksCount bin = false := by
        cases op <;> cases hb <;> exact ⟨rfl, rfl⟩
      refine alu_sim h input _ next known (op.exec ((s.r dst).setWidth size.width)
        ((s.r src).setWidth size.width)).2 ((op.exec ((s.r dst).setWidth size.width)
        ((s.r src).setWidth size.width)).1.setWidth 64) (by simp only [exec, ne, ite_false])
        (fun e he _ => ?_) (fun _ _ _ e => by cases e)
      rw [eq.2]
      simp only [Bool.false_eq_true, ite_false, data_eval h input he, eq.1, Alu.exec_value]
    | aluImm op size dst imm =>
      obtain ⟨bin, hb, rfl⟩ := Option.map_eq_some_iff.mp (show op.bin?.map
        (.alu · size.other dst.toNat (.imm (imm.signExtend 64))) = some j from e)
      have ne : op ≠ .cmp := by rintro rfl; cases hb
      have eq : bin = op.bin ∧ masksCount bin = false := by
        cases op <;> cases hb <;> exact ⟨rfl, rfl⟩
      refine alu_sim h input _ next known (op.exec ((s.r dst).setWidth size.width)
        ((imm.signExtend 64).setWidth size.width)).2 ((op.exec ((s.r dst).setWidth size.width)
        ((imm.signExtend 64).setWidth size.width)).1.setWidth 64)
        (by simp only [exec, ne, ite_false]) (fun e he _ => ?_) (fun amount hs hd ha kind => ?_)
      · cases he
        rw [eq.2]
        simp only [Bool.false_eq_true, ite_false, Expr.eval, eq.1, Alu.exec_value]
      · subst size dst
        cases ha
        have extended (x : Word) : BitVec.ofInt 64 x.toInt = x := BitVec.ofInt_toInt
        rcases kind with k | k <;> cases op <;> cases hb <;>
          first
          | exact absurd k (by decide)
          | simp only [Alu.bin, Alu.exec, Size.width, BitVec.setWidth_eq, reduceCtorEq, ite_true,
              ite_false, BitVec.ofInt_neg, extended]
            first
            | rfl
            | exact BitVec.sub_eq_add_neg ..
    | shiftImm op size dst count =>
      obtain ⟨bin, hb, rfl⟩ := Option.map_eq_some_iff.mp (show op.bin?.map
        (.alu · size.other dst.toNat (.imm (count.setWidth 64))) = some j from e)
      refine alu_sim h input _ next known _ _ rfl (fun e he _ => ?_) (fun _ _ _ _ kind => ?_)
      · cases he
        have masks : masksCount bin = true := by cases op <;> cases hb <;> rfl
        simp only [masks, ite_true, Expr.eval, shift_value op hb, count_imm]
      · cases op <;> cases hb <;> simp at kind
    | shiftCL op size dst =>
      obtain ⟨bin, hb, rfl⟩ := Option.map_eq_some_iff.mp (show op.bin?.map
        (.alu · size.other dst.toNat (.reg 1)) = some j from e)
      refine alu_sim h input _ next known _ _ rfl (fun e he _ => ?_) (fun _ _ _ e => by cases e)
      have masks : masksCount bin = true := by cases op <;> cases hb <;> rfl
      simp only [masks, ite_true, Expr.eval, data_eval (r := rcx) h input he, shift_value op hb,
        count_cl]
    | rotImm op size dst count =>
      cases e
      refine alu_sim h input _ next known _ _ rfl (fun e he _ => ?_) (fun _ _ _ _ kind => ?_)
      · cases he
        have masks : masksCount op.bin = true := by cases op <;> rfl
        simp only [masks, ite_true, Expr.eval, rot_value, count_imm]
      · cases op <;> simp [Rot.bin] at kind
    | rotCL op size dst =>
      cases e
      refine alu_sim h input _ next known _ _ rfl (fun e he _ => ?_) (fun _ _ _ e => by cases e)
      have masks : masksCount op.bin = true := by cases op <;> rfl
      simp only [masks, ite_true, Expr.eval, data_eval (r := rcx) h input he, rot_value, count_cl]
    | lea size dst ea =>
      cases e
      simp only [X64.Instr.step] at known
      split at known
      · contradiction
      · rename_i ok
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at known
        obtain ⟨e, he, rfl⟩ := known
        exact ⟨_, rfl, rfl, h.assign input dst (by simpa using ok) e _
          (lea_value h input size ea he) next s.flags⟩
    | load size dst base disp =>
      cases size
      · cases e
      · cases e
        simp only [X64.Instr.step] at known
        split at known
        · contradiction
        · rename_i ok
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at known
          obtain ⟨slot, hs, rfl⟩ := known
          obtain ⟨offset, addr, rfl, low, high, aligned⟩ := slot_address h hs
          refine ⟨{ s.write dst (regs (16 + (-offset).toNat)) with rip := next }, ?_, rfl,
            h.assign input dst (by simpa using ok) _ _ rfl next s.flags⟩
          simp only [exec, addr, Size.width, h.slots offset low high aligned]
    | store size base disp src =>
      cases size
      · cases e
      · cases e
        simp only [X64.Instr.step] at known
        split at known
        · contradiction
        · rename_i ok
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at known
          obtain ⟨slot, hs, rfl⟩ := known
          obtain ⟨offset, addr, rfl, low, high, aligned⟩ := slot_address h hs
          obtain ⟨after, stored, tr⟩ := h.store room offset low high aligned (s.r src)
          refine ⟨{ s with rip := next, mem := after }, ?_, rfl, ?_⟩
          · simp only [exec, addr, Size.width, stored]
          · have value := h.data src (data_reg (by simpa using ok)).1
            simp only [assignAll, List.foldl, Expr.eval, value]
            exact ⟨tr.data, tr.base, tr.sp, tr.bounds, tr.fp, tr.slots, tr.outside⟩
    | push src =>
      cases e
      simp only [X64.Instr.step] at known
      split at known
      · contradiction
      · rename_i ok
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at known
        obtain ⟨after, moved, slot, hs, rfl⟩ := known
        obtain ⟨rfl, lowSP, highSP⟩ := changeSP_spec moved
        obtain ⟨low, high, aligned, eq⟩ := Frame.slot_offset hs
        have source : src ≠ 4 := by
          rintro rfl; exact ok (by decide)
        have slotEq : slot = 16 + (-(frame.sp - 8)).toNat := by
          have : (slot : Int) = ((16 + (-(frame.sp - 8)).toNat : Nat) : Int) := by
            dsimp only at eq; omega
          exact Int.ofNat.inj this
        have below : s.r rsp - 8 = at_ entry (frame.sp - 8) := by
          rw [show s.r rsp = _ from h.sp, Int.sub_eq_add_neg, ← at_add, BitVec.sub_eq_add_neg]; rfl
        obtain ⟨m, stored, tr⟩ := h.store room (frame.sp - 8) low high aligned (s.r src)
        refine ⟨{ s.write rsp (s.r rsp - 8) with rip := next, mem := m }, ?_, rfl, ?_⟩
        · simp only [exec, below, stored]
        · have moved := tr.moveSP (frame.sp - 8) lowSP highSP next s.flags
          simp only [assignAll, List.foldl, Expr.eval, h.data src source, slotEq, below]
          exact ⟨moved.data, moved.base, moved.sp, moved.bounds, moved.fp, moved.slots,
            moved.outside⟩
    | pop dst =>
      cases e
      simp only [X64.Instr.step] at known
      split at known
      · contradiction
      · rename_i ok
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at known
        obtain ⟨slot, hs, after, moved, rfl⟩ := known
        obtain ⟨rfl, lowSP, highSP⟩ := changeSP_spec moved
        obtain ⟨low, high, aligned, eq⟩ := Frame.slot_offset hs
        have dest : dst ≠ 4 := by
          rintro rfl; exact ok (by decide)
        have slotEq : slot = 16 + (-frame.sp).toNat := by
          have : (slot : Int) = ((16 + (-frame.sp).toNat : Nat) : Int) := by omega
          exact Int.ofNat.inj this
        have above : s.r rsp + 8 = at_ entry (frame.sp + 8) := by
          rw [show s.r rsp = _ from h.sp, ← at_add]; rfl
        have loaded : s.mem.load 64 (s.r rsp) = some (regs slot) := by
          rw [show s.r rsp = _ from h.sp, slotEq]; exact h.slots _ low high aligned
        refine ⟨{ (s.write rsp (s.r rsp + 8)).write dst (regs slot) with rip := next }, ?_, rfl, ?_⟩
        · simp only [exec, loaded]
        · have moved := h.moveSP (frame.sp + 8) lowSP highSP next s.flags
          rw [above]
          simp only [assignAll, List.foldl, Expr.eval]
          by_cases five : dst = 5
          · subst dst
            exact (show Tracks entry mem { { frame with sp := frame.sp + 8 } with fp := none } regs _
              from ⟨moved.data, moved.base, moved.sp, moved.bounds, fun _ e => (by cases e),
                moved.slots, moved.outside⟩).write 5 dest (.inr rfl) _ next s.flags
          · have : (dst.toNat == 5) = false := by
              simp only [beq_eq_false_iff_ne]
              exact fun e => five (BitVec.eq_of_toNat_eq e)
            simp only [this, Bool.false_eq_true, ite_false]
            exact moved.write dst dest (.inl five) _ next s.flags
    | ret => cases e; simp [X64.Instr.step] at known
    | _ => cases e
  unfold Instr.matches at matched
  split at matched
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at matched
    obtain ⟨rfl, rfl⟩ := matched
    rcases step_mov_reg (fun _ e => by cases e) known with
      ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨ok, e, he, rfl⟩
    · cases hs
    · cases hs
    · cases he
      exact ⟨_, rfl, rfl, h.assign input _ ok _ _ (castWidth_eval .dword _ input) next s.flags⟩
  · exact plain (of_decide_eq_true matched)

/-! ### Whole programs -/

private theorem read8_append {l r : List Byte} {v : BitVec 32} (h : read8 l = some (v, r))
    (m : List Byte) : read8 (l ++ m) = some (v, r ++ m) := by
  cases l with
  | nil => cases h
  | cons => cases h; rfl

private theorem read32_append {l r : List Byte} {v : BitVec 32} (h : read32 l = some (v, r))
    (m : List Byte) : read32 (l ++ m) = some (v, r ++ m) := by
  unfold read32 at h
  split at h
  · cases h; rfl
  · cases h

private theorem read64_append {l r : List Byte} {v : BitVec 64} (h : read64 l = some (v, r))
    (m : List Byte) : read64 (l ++ m) = some (v, r ++ m) := by
  simp only [read64, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨low, r1⟩, h1, ⟨high, r2⟩, h2, rfl, rfl⟩ := h
  simp only [read64, read32_append h1, read32_append h2, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def]

private theorem map_append {α β : Type} {f : List Byte → Option (α × List Byte)}
    (ext : ∀ {l r v}, f l = some (v, r) → ∀ m, f (l ++ m) = some (v, r ++ m)) (g : α → β)
    {l r : List Byte} {b : β} (h : (f l).map (fun (v, tail) => (g v, tail)) = some (b, r))
    (m : List Byte) : (f (l ++ m)).map (fun (v, tail) => (g v, tail)) = some (b, r ++ m) := by
  obtain ⟨⟨v, tail⟩, found, eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  rw [ext found]; rfl

private theorem decodeDisp_append {mode : BitVec 2} {base : RegId} {l r : List Byte} {v : RM}
    (h : decodeDisp mode base l = some (v, r)) (m : List Byte) :
    decodeDisp mode base (l ++ m) = some (v, r ++ m) := by
  unfold decodeDisp at h ⊢
  by_cases c0 : mode = 0
  · rw [ite_eq_left c0] at h ⊢; cases h; rfl
  rw [ite_eq_right c0] at h ⊢
  by_cases c1 : mode = 1
  · rw [ite_eq_left c1] at h ⊢; exact map_append read8_append (RM.mem base) h m
  rw [ite_eq_right c1] at h ⊢
  exact map_append read32_append (RM.mem base) h m

private theorem decodeRM_append {mode : BitVec 2} {b : BitVec 1} {rm : BitVec 3}
    {l r : List Byte} {v : RM} (h : decodeRM mode b rm l = some (v, r)) (m : List Byte) :
    decodeRM mode b rm (l ++ m) = some (v, r ++ m) := by
  unfold decodeRM at h ⊢
  by_cases c3 : mode = 3
  · rw [ite_eq_left c3] at h ⊢; cases h; rfl
  rw [ite_eq_right c3] at h ⊢
  by_cases c4 : rm = 4
  · rw [ite_eq_left c4] at h ⊢
    cases l with
    | nil => cases h
    | cons sib l =>
      simp only [List.cons_append] at h ⊢
      split at h
      · rename_i ok; rw [ite_eq_left ok]; exact decodeDisp_append h m
      · cases h
  rw [ite_eq_right c4] at h ⊢
  split at h
  · cases h
  · rename_i ok; rw [ite_eq_right ok]; exact decodeDisp_append h m

private theorem decodeModRM_append {b : BitVec 1} {l r : List Byte} {reg : BitVec 3} {v : RM}
    (h : decodeModRM b l = some (reg, v, r)) (m : List Byte) :
    decodeModRM b (l ++ m) = some (reg, v, r ++ m) := by
  cases l with
  | nil => cases h
  | cons byte l =>
    obtain ⟨⟨rm, tail⟩, found, eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    simp only [List.cons_append, decodeModRM, decodeRM_append found, Option.map_some]

private theorem decodeEa_append {x b : BitVec 1} {l r : List Byte} {reg : BitVec 3} {ea : Ea}
    (h : decodeEa x b l = some (reg, ea, r)) (m : List Byte) :
    decodeEa x b (l ++ m) = some (reg, ea, r ++ m) := by
  cases l with
  | nil => cases h
  | cons byte l =>
    have disp {f : BitVec 32 → Ea} {wide : Bool} {l : List Byte}
        (h : (if wide = true then (read32 l).map fun (disp, tail) => (bits byte 3 3, f disp, tail)
          else if bits byte 6 2 = 1 then
            (read8 l).map fun (disp, tail) => (bits byte 3 3, f disp, tail)
          else some (bits byte 3 3, f 0, l)) = some (reg, ea, r)) :
        (if wide = true then (read32 (l ++ m)).map fun (disp, tail) => (bits byte 3 3, f disp, tail)
          else if bits byte 6 2 = 1 then
            (read8 (l ++ m)).map fun (disp, tail) => (bits byte 3 3, f disp, tail)
          else some (bits byte 3 3, f 0, l ++ m)) = some (reg, ea, r ++ m) := by
      split at h
      · rename_i c
        rw [ite_eq_left c]
        obtain ⟨⟨v, tail⟩, found, eq⟩ := Option.map_eq_some_iff.mp h
        cases eq
        rw [read32_append found]; rfl
      · rename_i c
        rw [ite_eq_right c]
        split at h
        · rename_i c
          rw [ite_eq_left c]
          obtain ⟨⟨v, tail⟩, found, eq⟩ := Option.map_eq_some_iff.mp h
          cases eq
          rw [read8_append found]; rfl
        · rename_i c
          rw [ite_eq_right c]
          cases h; rfl
    simp only [List.cons_append, decodeEa] at h ⊢
    by_cases c3 : bits byte 6 2 = 3
    · rw [ite_eq_left c3] at h; cases h
    rw [ite_eq_right c3] at h ⊢
    by_cases c4 : bits byte 0 3 = 4
    · rw [ite_eq_left c4] at h ⊢
      cases l with
      | nil => cases h
      | cons sib l =>
        simp only [List.cons_append] at h ⊢
        split at h
        · rename_i c; rw [ite_eq_left c]; exact disp (wide := true) h
        · rename_i c; rw [ite_eq_right c]; exact disp h
    rw [ite_eq_right c4] at h ⊢
    split at h
    · cases h
    · rename_i c; rw [ite_eq_right c]; exact disp h

private theorem decodeLea_append {w r x b : BitVec 1} {l rest : List Byte} {i : Instr}
    (h : decodeLea w r x b l = some (i, rest)) (m : List Byte) :
    decodeLea w r x b (l ++ m) = some (i, rest ++ m) := by
  obtain ⟨⟨reg, ea, tail⟩, found, eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  simp only [decodeLea, decodeEa_append found, Option.map_some]

/-- Follow the branch of a decoder that a hypothesis takes, on the hypothesis and the goal. -/
local macro "follow" h:ident c:term : tactic => `(tactic|
  (by_cases taken : $c
   first
   | rw [ite_eq_left taken] at $h:ident ⊢
   | skip
   rotate_left
   rw [ite_eq_right taken] at $h:ident ⊢
   rotate_right))

private theorem decodeOpcode_append {w r b : BitVec 1} {l rest : List Byte} {i : Instr}
    (h : decodeOpcode w r b l = some (i, rest)) (m : List Byte) :
    decodeOpcode w r b (l ++ m) = some (i, rest ++ m) := by
  cases l with
  | nil => cases h
  | cons op l =>
    simp only [List.cons_append, decodeOpcode] at h ⊢
    follow h (bits op 3 5 = 0b10111)
    · follow h (w = 1)
      · exact map_append read64_append _ h m
      · exact map_append read32_append _ h m
    follow h (bits op 3 5 = 0b01010)
    · cases h; rfl
    follow h (bits op 3 5 = 0b01011)
    · cases h; rfl
    follow h (op = 0xc3)
    · cases h; rfl
    follow h (op = 0xe8)
    · exact map_append read32_append _ h m
    follow h (op = 0xe9)
    · exact map_append read32_append _ h m
    follow h (op = 0xeb)
    · exact map_append read8_append _ h m
    follow h (bits op 4 4 = 0b0111)
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
      obtain ⟨cond, hc, ⟨rel, tail⟩, hr, eq⟩ := h
      cases eq
      simp only [hc, read8_append hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    follow h (op = 0x0f)
    · cases l with
      | nil => cases h
      | cons second l =>
        simp only [List.cons_append] at h ⊢
        follow h (bits second 4 4 = 0b1000)
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
          obtain ⟨cond, hc, ⟨rel, tail⟩, hr, eq⟩ := h
          cases eq
          simp only [hc, read32_append hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        follow h (second = 0xaf)
        · split at h
          · rename_i found
            cases h
            rw [decodeModRM_append found]
          · cases h
        cases h
    follow h (op = 0x8d)
    · exact decodeLea_append h m
    split at h
    · cases h
    · rename_i found
      rw [decodeModRM_append found]
      dsimp only
      follow h (op = 0x89)
      · cases h; rfl
      follow h (op = 0x8b)
      · cases h; rfl
      cases h
    · rename_i reg rm tail found
      rw [decodeModRM_append found]
      dsimp only
      follow h (op = 0x89)
      · cases h; rfl
      follow h (op = 0x8b)
      · cases h; rfl
      follow h (op = 0x85)
      · cases h; rfl
      follow h (op = 0xc7)
      · follow h (reg = 0)
        · obtain ⟨⟨v, tail⟩, hr, eq⟩ := Option.map_eq_some_iff.mp h
          cases eq
          rw [read32_append hr]; rfl
        · cases h
      follow h (op = 0x81)
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
        obtain ⟨alu, ha, ⟨imm, tail⟩, hr, eq⟩ := h
        cases eq
        simp only [ha, read32_append hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      follow h (op = 0x83)
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
        obtain ⟨alu, ha, ⟨imm, tail⟩, hr, eq⟩ := h
        cases eq
        simp only [ha, read8_append hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      follow h (op = 0xc1)
      · cases tail with
        | nil => cases h
        | cons count tail =>
          simp only [List.cons_append] at h ⊢
          split at h
          · cases h; rfl
          · obtain ⟨rot, hr, eq⟩ := Option.map_eq_some_iff.mp h
            cases eq
            rw [hr]; rfl
      follow h (op = 0xd3)
      · split at h
        · cases h; rfl
        · obtain ⟨rot, hr, eq⟩ := Option.map_eq_some_iff.mp h
          cases eq
          rw [hr]; rfl
      follow h (bits op 6 2 = 0 ∧ bits op 0 3 = 1)
      · obtain ⟨alu, ha, eq⟩ := Option.map_eq_some_iff.mp h
        cases eq
        rw [ha]; rfl
      follow h (bits op 6 2 = 0 ∧ bits op 0 3 = 3)
      · obtain ⟨alu, ha, eq⟩ := Option.map_eq_some_iff.mp h
        cases eq
        rw [ha]; rfl
      cases h

/-- Decoding a prefix is unaffected by the bytes after it. -/
theorem decode_append {code rest : List Byte} {i : Instr} (h : decode code = some (i, rest))
    (more : List Byte) : decode (code ++ more) = some (i, rest ++ more) := by
  cases code with
  | nil => cases h
  | cons first code =>
    rw [List.cons_append, decode.eq_def] at *
    dsimp only at h ⊢
    follow h (bits first 4 4 = 0b0100)
    · follow h (bits first 1 1 = 0)
      · exact decodeOpcode_append h more
      cases code with
      | nil => cases h
      | cons op code =>
        simp only [List.cons_append] at h ⊢
        follow h (op = 0x8d)
        · exact decodeLea_append h more
        cases h
    exact decodeOpcode_append h more

/-- Run `n` machine steps. A fault or an undecodable instruction has no result. -/
def steps : Nat → State → Option State
  | 0, s => some s
  | n + 1, s => match step s with
    | some (.ok t) => steps n t
    | _ => none

/-- `Machine.decode` reads the same instructions as the validator's decoder. -/
def agreesFrom : X64.Program → List Byte → Bool
  | [], _ => true
  | j :: program, code => match decode (code.take 15) with
    | some (i, rest) => i.matches j &&
        agreesFrom program (code.drop ((code.take 15).length - rest.length))
    | none => false

/-- Decoder agreement on a complete slice. -/
def machineCheck (bytes : ByteArray) : Bool :=
  match decodeBytes bytes with
  | some p => agreesFrom p (codeBytes bytes)
  | none => false

theorem Outside.refl (entry : Word) (mem : Memory) : Outside entry mem mem :=
  ⟨rfl, fun _ _ => rfl⟩

/-- The code does not overlap the 4 KiB frame. -/
def Separate (entry base : Word) (length : Nat) : Prop :=
  base.toNat + length ≤ entry.toNat - 4096 ∨ entry.toNat ≤ base.toNat

private theorem assignments_run (input : Inputs) (assignments : List Assignment) (code : Code) :
    ∀ (regs out : Regs) (m : Memory),
      (assignments.foldr (fun (dst, value) tail => Code.assign dst value tail) code).run input []
        regs out m = code.run input [] (assignAll input regs assignments) out m := by
  induction assignments with
  | nil => exact fun _ _ _ => rfl
  | cons a rest ih =>
    intro regs out m
    simp only [List.foldr, Code.run, Regs.publish, List.contains_nil, Bool.false_eq_true, ite_false]
    exact ih _ _ _

private theorem matches_ret {i : Instr} (h : i.matches .ret = true) : i = .ret := by
  have plain : i.matches .ret = decide (i.lowered = some .ret) := by cases i <;> rfl
  have e := of_decide_eq_true (plain.symm.trans h)
  cases i with
  | ret => rfl
  | load size | store size => cases size <;> cases e
  | alu | aluImm | shiftImm | shiftCL =>
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp e
    cases e
  | _ => cases e

/-- The machine executes a validated straight-line program through its `RET`. -/
private theorem run_sound {program : X64.Program} (input : Inputs) (results : List Reg)
    (room : Room entry mem) {base : Word} {code : List Byte} (resident : CodeAt mem base code)
    (separate : Separate entry base code.length) (m : Memory) :
    ∀ (k : Nat) (frame : Frame) (regs out : Regs) (s : State) (body : Code),
      Tracks entry mem frame regs s → s.rip = base + BitVec.ofNat 64 k → k ≤ code.length →
      agreesFrom program (code.drop k) = true → program.codeFrom results frame = some body →
      ∃ n t regs', steps n s = some t ∧ mem.load 64 entry = some t.rip ∧
        t.r 4 = entry + 8 ∧ (∀ r : RegId, r ≠ 4 → regs' r.toNat = t.r r) ∧
        Outside entry mem t.mem ∧
        body.run input [] regs out m = .stop (.returned (results.map regs') m) := by
  induction program with
  | nil => intro _ _ _ _ _ _ _ _ _ _ h; simp [X64.Program.codeFrom] at h
  | cons j program ih =>
    intro k frame regs out s body tracks rip inside agree lowered
    simp only [agreesFrom] at agree
    split at agree
    · rename_i i rest known
      obtain ⟨matched, agree⟩ := Bool.and_eq_true_iff.mp agree
      have here : k < code.length := by
        rcases Nat.lt_or_ge k code.length with h | h
        · exact h
        · rw [List.drop_of_length_le h] at known; cases known
      have resident' : CodeAt s.mem base code :=
        resident.transport tracks.outside.size fun k hk => tracks.outside.same _ (by
          have low := room.low
          rcases separate with h | h
          · exact .inl (by omega)
          · exact .inr (by omega))
      obtain ⟨back, fetches⟩ := resident'.fetch
      have fetched : fetchBytes s.mem s.rip 15 = (code.drop k).take 15 ++
          back.take (15 - (code.drop k).length) := by
        rw [rip, fetches k here, List.take_append]
      let size := ((code.drop k).take 15).length - rest.length
      have stepped : step s = some (exec i (base + BitVec.ofNat 64 (k + size)) s) := by
        rw [rip] at fetched
        simp only [step, fetched, decode_append known, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, successor, List.length_append, Nat.add_sub_add_right, rip,
          BitVec.add_assoc, BitVec.ofNat_add]
        rfl
      have fits : k + size ≤ code.length := by
        have : size ≤ (code.drop k).length := by
          simp only [size, List.length_take]; omega
        rw [List.length_drop] at this
        omega
      unfold X64.Program.codeFrom at lowered
      split at lowered
      · rename_i eq
        cases eq
        split at lowered
        · rename_i zero
          cases lowered
          have isRet := matches_ret matched
          subst i
          have top : s.r 4 = entry := by
            rw [tracks.sp, eq_of_beq zero]; simp [at_]
          have loaded : s.mem.load 64 entry = mem.load 64 entry :=
            load_congr tracks.outside.size fun i _ => tracks.outside.same _ (.inr (by omega))
          obtain ⟨target, ht⟩ := load_some room.high
          refine ⟨1, { s.write rsp (s.r rsp + 8) with rip := target }, regs, ?_, ht, ?_, ?_,
            tracks.outside, ?_⟩
          · simp only [steps, stepped, exec, show s.r rsp = entry from top, loaded, ht]
          · exact congrArg (· + 8) top
          · exact fun r ne => (tracks.data r ne).trans (ite_eq_right ne).symm
          · simp only [Code.run, Exit.run, List.map_map]; rfl
        · contradiction
      · contradiction
      · rename_i eq
        cases eq
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at lowered
        obtain ⟨⟨frame', assignments⟩, sim, tail, rec, rfl⟩ := lowered
        obtain ⟨t, ran, trip, tr⟩ :=
          lowered_sound i input matched sim tracks room (base + BitVec.ofNat 64 (k + size))
        rw [List.drop_drop] at agree
        obtain ⟨n, u, regs', more, target, sp, data, outside, value⟩ :=
          ih (k + size) frame' _ out t tail tr trip fits agree rec
        refine ⟨n + 1, u, regs', by rw [steps, stepped, ran]; exact more, target, sp, data, outside,
          ?_⟩
        rw [assignments_run]
        exact value
    · contradiction

/-- The results that the internal ABI returns, in `resultRegs` order. -/
def State.results (s : State) (sig : Signature) : List Word :=
  (resultRegs.take sig.results.length).map fun r => s.r (BitVec.ofNat 4 r)

/-- A machine state about to execute `bytes` as a function with these arguments, just after `CALL`.
RSP points at the return address, with 4 KiB of memory below it that does not hold the code. Every
other register, all flags, and all other memory are arbitrary. -/
structure Entry (sig : Signature) (input : Inputs) (bytes : ByteArray) (s : State) : Prop where
  resident : CodeAt s.mem s.rip (codeBytes bytes)
  room : Room (s.r rsp) s.mem
  separate : Separate (s.r rsp) s.rip (codeBytes bytes).length
  args : ∀ (r : RegId) w, sig.args[argRegs.idxOf r.toNat]? = some w →
    s.r r = narrow w (input.args (argRegs.idxOf r.toNat))

/-- The state after returning: the return address is popped, the callee-saved registers have their
entry values, and memory outside the callee's frame is unchanged. -/
structure Returned (s t : State) : Prop where
  rip : s.mem.load 64 (s.r rsp) = some t.rip
  rsp : t.r rsp = s.r rsp + 8
  saved : ∀ r : RegId, r.toNat ∈ preservedRegs → t.r r = s.r r
  outside : Outside (s.r Machine.rsp) s.mem t.mem

/-- Every execution of `bytes` by `Machine.step` returns, and the observations of `f` are exactly
the machine's results. -/
def MachineRefines (f : Function) (bytes : ByteArray) : Prop :=
  ∀ input mem s, Entry f.signature input bytes s → ∃ n t, steps n s = some t ∧ Returned s t ∧
    ∀ outcome, f.observes input mem outcome ↔ outcome = .returned (t.results f.signature) mem

/-- Initial validator registers for a machine state. Frame slots hold what is in stack memory. -/
private def entryRegs (s : State) : Regs := fun (r : Nat) =>
  if r < 16 then s.r (BitVec.ofNat 4 r)
  else (s.mem.load 64 (at_ (s.r rsp) (16 - (r : Int)))).getD 0

/-- The end-to-end bridge for the x86-64 byte validator. -/
theorem x64_machine_sound {f : Function} {bytes : ByteArray} (checked : machineCheck bytes = true)
    (accepted : validateX64Bytes f bytes = true) : MachineRefines f bytes := by
  unfold machineCheck at checked
  unfold validateX64Bytes at accepted
  cases decoded : decodeBytes bytes with
  | none => simp [decoded] at checked
  | some p =>
    simp only [decoded] at checked accepted
    intro input mem s entry
    let sig := f.signature
    let scratch := entryRegs s
    let regs := (argSubst sig).eval input scratch
    obtain ⟨supported, certificate⟩ := Bool.and_eq_true_iff.mp accepted
    simp only [supportedSignature, Bool.and_eq_true, decide_eq_true_eq] at supported
    obtain ⟨⟨few, arity⟩, _⟩ := supported
    have tracks : Tracks (s.r rsp) s.mem {} regs s := by
      have high (r : Reg) (h : 16 ≤ r) : regs r = scratch r := by
        have index : argRegs.idxOf r = argRegs.length := by
          apply List.idxOf_eq_length
          intro member
          simp only [argRegs, List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact absurd h (by decide)
        have none : sig.args[argRegs.idxOf r]? = none := by
          rw [index]; exact List.getElem?_eq_none few
        simp only [regs, Subst.eval, argSubst, none, Expr.eval, Symbol.eval]
      have low (r : RegId) : regs r.toNat = s.r r := by
        simp only [regs, Subst.eval, argSubst]
        cases arg : sig.args[argRegs.idxOf r.toNat]? with
        | none =>
          simp only [Expr.eval, Symbol.eval, scratch, entryRegs, r.isLt, ite_true,
            BitVec.ofNat_toNat, BitVec.setWidth_eq]
        | some w => simp only [Expr.eval, entry.args r w arg]
      refine ⟨fun r _ => low r, low 4, ?_, ⟨by decide, by decide⟩, fun _ h => (by cases h), ?_,
        .refl _ _⟩
      · simp [at_, rsp]
      · intro offset lo hi _
        have place := at_toNat entry.room.low lo (by omega)
        have top := entry.room.high
        obtain ⟨v, loaded⟩ := load_some (mem := s.mem) (addr := at_ (s.r rsp) offset) (by omega)
        rw [high _ (Nat.le_add_right 16 _)]
        have big : ¬ 16 + (-offset).toNat < 16 := by omega
        have back : (16 : Int) - ((16 + (-offset).toNat : Nat) : Int) = offset := by omega
        simp only [scratch, entryRegs, big, ite_false, back, loaded, Option.getD_some]
    split at certificate
    · rename_i source target hs ht
      obtain ⟨size, eq⟩ := Bool.and_eq_true_iff.mp certificate
      have size : source.length = sig.results.length := eq_of_beq size
      have symbolic : p.symbolic sig = some (source ++ savedSymbols) :=
        ht.trans (congrArg some (of_decide_eq_true eq))
      have ran := p.run_of_certificate sig input scratch mem source size symbolic
      have run := (validate_x64_sound accepted input scratch mem).1
      cases body : p.code sig with
      | none => simp [X64.Program.symbolic, body] at symbolic
      | some code =>
        obtain ⟨n, t, final, stepped, target, sp, data, outside, value⟩ :=
          run_sound input (resultRegs.take sig.results.length ++ preservedRegs) entry.room
            entry.resident entry.separate mem 0 {} regs regs s code tracks (by simp)
            (Nat.zero_le _) (by simpa using checked) body
        have full : p.runFull sig input scratch mem = .returned
            ((resultRegs.take sig.results.length ++ preservedRegs).map final) mem := by
          simp only [X64.Program.runFull, body]
          change (code.run input [] regs regs mem).resume _ = _
          rw [value]; rfl
        have width : ((resultRegs.take sig.results.length).map final).length =
            sig.results.length := by
          rw [List.length_map, List.length_take]; exact Nat.min_eq_left arity
        have whole := ran
        simp only [X64.Program.run, full, List.map_append, List.drop_left' width,
          List.take_left' width] at whole
        have regular (r : Reg) (small : r < 16) (ne : r ≠ 4) :
            final r = t.r (BitVec.ofNat 4 r) := by
          have same : (BitVec.ofNat 4 r).toNat = r := by
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt small
          have := data (BitVec.ofNat 4 r) (fun e => ne (same.symm.trans (congrArg _ e)))
          rwa [same] at this
        have results : (resultRegs.take sig.results.length).map final = t.results sig := by
          refine List.map_congr_left fun r member => ?_
          have member := List.mem_of_mem_take member
          simp only [resultRegs, List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact regular _ (by decide) (by decide)
        split at whole
        · rename_i kept
          have kept := eq_of_beq kept
          refine ⟨n, t, stepped, ⟨target, sp, fun r member => ?_, outside⟩, fun outcome => ?_⟩
          · have eq := List.map_inj_left.mp kept r.toNat member
            have small : r ≠ 4 := by rintro rfl; revert member; decide
            rw [← data r small, eq]
            simp only [scratch, entryRegs, r.isLt, ite_true, BitVec.ofNat_toNat,
              BitVec.setWidth_eq]
          · have final : (p.run sig input scratch mem).final := by rw [ran]; trivial
            rw [f.observes_iff_terminal input mem 1 _ outcome run final, ran, ← whole, results]
            exact eq_comm
        · cases whole
    · contradiction

/-- `MachineRefines` depends on the source only through its observations. -/
theorem MachineRefines.of_equiv {pre post : Function} {bytes : ByteArray}
    (equiv : SemEquiv pre post) (h : MachineRefines post bytes) : MachineRefines pre bytes := by
  intro input mem s entry
  obtain ⟨n, t, stepped, returned, same⟩ := h input mem s (equiv.1 ▸ entry)
  refine ⟨n, t, stepped, returned, fun outcome => ?_⟩
  rw [equiv.2 input mem outcome, same, equiv.1]

/-- Compose with the NatIR optimizer proof. -/
theorem natir_pre_to_x64_machine_sound {pre post : Function} {bytes : ByteArray}
    (optimized : validate pre post = true) (accepted : validateX64Bytes post bytes = true)
    (checked : machineCheck bytes = true) : MachineRefines pre bytes :=
  .of_equiv (validate_sound optimized) (x64_machine_sound checked accepted)

end NatIR.X64.Machine
