import NatIR.Arm64Machine

/-! Decode-of-encode for the A64 instruction subset, for all register and immediate fields. -/

namespace NatIR.Arm64.Machine

open NatIR.Machine

private theorem lsl_fields (size : Size) (amount : BitVec 6) (small : amount.toNat < size.width)
    (nonzero : amount ≠ 0) :
    decodeShiftImm false size ((topBit size + 1#6 - amount) &&& topBit size)
      (topBit size - amount) = some (.lsl, amount) := by
  revert amount
  cases size <;> decide

private theorem right_fields (signed : Bool) (size : Size) (amount : BitVec 6)
    (small : amount.toNat < size.width) :
    decodeShiftImm signed size (amount &&& topBit size) (topBit size) =
      some (if signed then .asr else .lsr, amount) := by
  revert amount
  cases size <;> cases signed <;> decide

private theorem decodeFields_cast (w : BitVec n) (h : n = 32) :
    decode (w.cast h) = decodeFields w := by
  subst h
  rfl

/-- Evaluate the opcode head, then resolve every decoder field against the layout. -/
local macro "round_trip" : tactic => `(tactic|
  (simp only [layout, sizeBit, AddSub.bit, boolBit, shiftBits, Logic.bits, Wide.bits, Access.bits,
     Cond.bits, reduceCtorEq, ite_true, ite_false, BitVec.reduceAppend]
   resolve_fields [decodeFields, rdField, rnField, rmField, imm6Field, imm12Field, sizeField,
     opField]))

private theorem addSub_round (op : AddSub) (s : Bool) (size : Size) (rd rn rm : RegId)
    (shift : Shift) (amount : BitVec 6) (kind : shift ≠ .ror)
    (small : amount.toNat < size.width) :
    decodeFields (layout (.addSub op s size rd rn rm shift amount)).2 =
      some (.addSub op s size rd rn rm shift amount) := by
  have small := Nat.not_le.mpr small
  cases shift with
  | ror => exact absurd rfl kind
  | _ => cases op <;> cases s <;> cases size <;> round_trip <;>
      simp [decodeSize, decodeShift, small]

private theorem addSubImm_round (op : AddSub) (s : Bool) (size : Size) (rd rn : RegId)
    (imm : BitVec 12) (sh : Bool) :
    decodeFields (layout (.addSubImm op s size rd rn imm sh)).2 =
      some (.addSubImm op s size rd rn imm sh) := by
  cases op <;> cases s <;> cases size <;> cases sh <;> round_trip <;> simp [decodeSize]

private theorem logic_round (op : Logic) (size : Size) (rd rn rm : RegId) (shift : Shift)
    (amount : BitVec 6) (small : amount.toNat < size.width) :
    decodeFields (layout (.logic op size rd rn rm shift amount)).2 =
      some (.logic op size rd rn rm shift amount) := by
  have small := Nat.not_le.mpr small
  cases op <;> cases size <;> cases shift <;> round_trip <;>
    simp [decodeSize, decodeShift, decodeLogic, small]

private theorem logicImm_round (op : Logic) (size : Size) (rd rn : RegId) (n : BitVec 1)
    (immr imms : BitVec 6) (valid : (bitmask size n immr imms).isSome = true) :
    decodeFields (layout (.logicImm op size rd rn n immr imms)).2 =
      some (.logicImm op size rd rn n immr imms) := by
  cases op <;> cases size <;> round_trip <;> simp [decodeSize, decodeLogic, valid]

private theorem extr_round (size : Size) (rd rn rm : RegId) (lsb : BitVec 6)
    (small : lsb.toNat < size.width) :
    decodeFields (layout (.extr size rd rn rm lsb)).2 = some (.extr size rd rn rm lsb) := by
  have small := Nat.not_le.mpr small
  cases size <;> round_trip <;> simp [decodeSize, small]

private theorem shiftReg_round (kind : Shift) (size : Size) (rd rn rm : RegId) :
    decodeFields (layout (.shiftReg kind size rd rn rm)).2 =
      some (.shiftReg kind size rd rn rm) := by
  cases size <;> cases kind <;> round_trip <;> simp [decodeSize, decodeShift]

private theorem shiftImm_round (kind : Shift) (size : Size) (rd rn : RegId) (amount : BitVec 6)
    (valid : (Instr.shiftImm kind size rd rn amount).Valid) :
    decodeFields (layout (.shiftImm kind size rd rn amount)).2 =
      some (.shiftImm kind size rd rn amount) := by
  obtain ⟨kindOk, small, nonzero⟩ := valid
  cases kind with
  | ror => exact absurd rfl kindOk
  | lsl =>
    have fields := lsl_fields size amount small (nonzero rfl)
    cases size <;> round_trip <;> simp [decodeSize, fields]
  | lsr =>
    have fields := right_fields false size amount small
    cases size <;> round_trip <;> simp [decodeSize, fields]
  | asr =>
    have fields := right_fields true size amount small
    cases size <;> round_trip <;> simp [decodeSize, fields]

private theorem wide_round (op : Wide) (size : Size) (rd : RegId) (imm : BitVec 16)
    (hw : BitVec 2) (small : 16 * hw.toNat < size.width) :
    decodeFields (layout (.wide op size rd imm hw)).2 = some (.wide op size rd imm hw) := by
  have small := Nat.not_le.mpr small
  cases op <;> cases size <;> round_trip <;> simp [decodeWide, decodeSize, small]

private theorem branch_round (imm : BitVec 26) :
    decodeFields (0b000101#6 ++ imm) = some (.b imm) := by
  have head : bits (0b000101#6 ++ imm) 26 6 = 0b000101 := by resolve_fields [bits_all]
  have offset : bits (0b000101#6 ++ imm) 0 26 = imm := by resolve_fields [bits_all]
  rw [decodeFields, ite_eq_left head, offset]

private theorem call_round (imm : BitVec 26) :
    decodeFields (0b100101#6 ++ imm) = some (.bl imm) := by
  have head : bits (0b100101#6 ++ imm) 26 6 = 0b100101 := by resolve_fields [bits_all]
  have offset : bits (0b100101#6 ++ imm) 0 26 = imm := by resolve_fields [bits_all]
  rw [decodeFields, ite_eq_right (by rw [head]; decide), ite_eq_left head, offset]

private theorem bcond_round (cond : Cond) (imm : BitVec 19) :
    decodeFields (0b01010100#8 ++ (imm ++ (0#1 ++ cond.bits))) = some (.bcond cond imm) := by
  generalize hw : 0b01010100#8 ++ (imm ++ (0#1 ++ cond.bits)) = w
  have top : bits w 26 6 = 0b010101#6 := by subst w; resolve_fields [bits_all]
  have head : bits w 24 8 = 0b01010100 := by subst w; resolve_fields [bits_all]
  have zero : bits w 4 1 = 0 := by subst w; resolve_fields [bits_all]
  have offset : bits w 5 19 = imm := by subst w; resolve_fields [bits_all]
  have condition : bits w 0 4 = cond.bits := by subst w; resolve_fields [bits_all]
  have known : decodeCond cond.bits = some cond := by cases cond <;> decide
  rw [decodeFields, ite_eq_right (by rw [top]; decide), ite_eq_right (by rw [top]; decide),
    ite_eq_left head, ite_eq_left zero, offset, condition, known]
  rfl

private theorem cbz_round (size : Size) (nonzero : Bool) (rt : RegId) (imm : BitVec 19) :
    decodeFields (layout (.cbz size nonzero rt imm)).2 = some (.cbz size nonzero rt imm) := by
  generalize hw : (layout (.cbz size nonzero rt imm)).2 = w
  have top : bits w 24 8 = sizeBit size ++ 0b011010#6 ++ boolBit nonzero := by
    subst w; simp only [layout]; resolve_fields [bits_all]
  have head : bits w 25 6 = 0b011010 := by
    subst w; cases size <;> cases nonzero <;> simp only [layout, sizeBit, boolBit,
      BitVec.reduceAppend] <;> resolve_fields [bits_all]
  have opcode : bits w 26 6 = sizeBit size ++ 0b01101#5 := by
    subst w; cases size <;> cases nonzero <;> simp only [layout, sizeBit, boolBit,
      BitVec.reduceAppend] <;> resolve_fields [bits_all]
  have sf : bits w 31 1 = sizeBit size := by
    subst w; cases size <;> cases nonzero <;> simp only [layout, sizeBit, boolBit,
      BitVec.reduceAppend] <;> resolve_fields [bits_all]
  have sense : bits w 24 1 = boolBit nonzero := by
    subst w; cases size <;> cases nonzero <;> simp only [layout, sizeBit, boolBit,
      BitVec.reduceAppend] <;> resolve_fields [bits_all]
  have offset : bits w 5 19 = imm := by subst w; simp only [layout]; resolve_fields [bits_all]
  have tested : rdField w = rt := by
    subst w; simp only [layout, rdField]; resolve_fields [bits_all]
  rw [decodeFields, ite_eq_right (by rw [opcode]; cases size <;> decide),
    ite_eq_right (by rw [opcode]; cases size <;> decide),
    ite_eq_right (by rw [top]; cases size <;> cases nonzero <;> decide),
    ite_eq_left head, offset, tested, sizeField, sf, sense]
  cases size <;> cases nonzero <;> rfl

/-- Every valid instruction survives an encode/decode round trip. -/
theorem decode_encode (i : Instr) (valid : i.Valid) : decode (encode i) = some i := by
  rw [encode, decodeFields_cast]
  cases i with
  | addSub => exact addSub_round _ _ _ _ _ _ _ _ valid.1 valid.2
  | addSubImm => exact addSubImm_round ..
  | logic => exact logic_round _ _ _ _ _ _ _ valid
  | logicImm => exact logicImm_round _ _ _ _ _ _ _ valid
  | extr => exact extr_round _ _ _ _ _ valid
  | shiftReg => exact shiftReg_round ..
  | shiftImm => exact shiftImm_round _ _ _ _ _ valid
  | wide => exact wide_round _ _ _ _ _ valid
  | madd size => cases size <;> round_trip <;> simp [decodeSize]
  | ldr access | str access => cases access <;> round_trip <;> simp [decodeAccess]
  | b => exact branch_round _
  | bl => exact call_round _
  | bcond => exact bcond_round _ _
  | cbz => exact cbz_round ..
  | ret => round_trip

/-- Distinct valid instructions have distinct machine words. -/
theorem encode_injective {i j : Instr} (hi : i.Valid) (hj : j.Valid)
    (same : encode i = encode j) : i = j :=
  Option.some.inj ((decode_encode i hi).symm.trans ((congrArg decode same).trans
    (decode_encode j hj)))

end NatIR.Arm64.Machine
