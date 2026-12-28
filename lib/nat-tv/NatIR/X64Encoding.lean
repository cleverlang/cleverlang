import NatIR.X64

/-! Decode-of-encode for the x86-64 subset, for all registers, displacements, and immediates,
followed by arbitrary further bytes. -/

namespace NatIR.X64.Machine

open NatIR.Machine

private theorem hi_lo (r : RegId) : hi r ++ lo r = r := by
  revert r; decide

private theorem read32_le32 (v : BitVec 32) (rest : List Byte) :
    read32 (le32 v ++ rest) = some (v, rest) := by
  have join : bits v 24 8 ++ (bits v 16 8 ++ (bits v 8 8 ++ bits v 0 8)) = v := by
    rw [bits_join v 0 8 8, bits_join v 0 16 8, bits_join v 0 24 8]
    exact bits_all v 0 rfl
  simp only [le32, List.cons_append, List.nil_append, read32, join]

private theorem read64_le64 (v : BitVec 64) (rest : List Byte) :
    read64 (le64 v ++ rest) = some (v, rest) := by
  have join : bits v 32 32 ++ bits v 0 32 = v := by
    rw [bits_join v 0 32 32]
    exact bits_all v 0 rfl
  simp only [le64, List.append_assoc, read64, read32_le32, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, join]

/-- A REX prefix built by the encoder is consumed and its fields recovered. -/
private theorem decode_rex (w r b : BitVec 1) (rest : List Byte) :
    decode (rex w r b :: rest) = decodeOpcode w r b rest := by
  have h4 : bits (rex w r b) 4 4 = 0b0100 := by revert w r b; decide
  have h1 : bits (rex w r b) 1 1 = 0 := by revert w r b; decide
  have hw : bits (rex w r b) 3 1 = w := by revert w r b; decide
  have hr : bits (rex w r b) 2 1 = r := by revert w r b; decide
  have hb : bits (rex w r b) 0 1 = b := by revert w r b; decide
  rw [decode.eq_def]
  simp only [h4, h1, hw, hr, hb, ite_true]

/-- A set REX.X is accepted only by `LEA`, which reads its index through it. -/
private theorem decode_rexX (w r x b : BitVec 1) (rest : List Byte) :
    decode (rexX w r x b :: 0x8d :: rest) = decodeLea w r x b rest := by
  have cases_x : x = 0 ∨ x = 1 := by revert x; decide
  have h4 : bits (rexX w r x b) 4 4 = 0b0100 := by revert w r x b; decide
  have h1 : bits (rexX w r x b) 1 1 = x := by revert w r x b; decide
  have hw : bits (rexX w r x b) 3 1 = w := by revert w r x b; decide
  have hr : bits (rexX w r x b) 2 1 = r := by revert w r x b; decide
  have hb : bits (rexX w r x b) 0 1 = b := by revert w r x b; decide
  rw [decode.eq_def]
  simp only [h4, h1, hw, hr, hb, ite_true]
  rcases cases_x with rfl | rfl
  · simp [decodeOpcode, reduceBits]
  · simp

private theorem sib_fields (scale : BitVec 2) (index base : BitVec 3) :
    bits (sib scale index base) 6 2 = scale ∧ bits (sib scale index base) 3 3 = index ∧
      bits (sib scale index base) 0 3 = base := by revert scale index base; decide

private theorem modrm_mode (mode : BitVec 2) (reg rm : BitVec 3) :
    bits (modrm mode reg rm) 6 2 = mode := by revert mode reg rm; decide
private theorem modrm_reg (mode : BitVec 2) (reg rm : BitVec 3) :
    bits (modrm mode reg rm) 3 3 = reg := by revert mode reg rm; decide
private theorem modrm_rm (mode : BitVec 2) (reg rm : BitVec 3) :
    bits (modrm mode reg rm) 0 3 = rm := by revert mode reg rm; decide

private theorem decode_reg (b : BitVec 1) (reg rm : BitVec 3) (rest : List Byte) :
    decodeModRM b (modrm 3#2 reg rm :: rest) = some (reg, .reg (b ++ rm), rest) := by
  simp [decodeModRM, modrm_mode, modrm_reg, modrm_rm, decodeRM]

private theorem decode_mem (reg : BitVec 3) (base : RegId) (disp : BitVec 32) (rest : List Byte) :
    decodeModRM (hi base) (memOperand reg base disp ++ rest) =
      some (reg, .mem base disp, rest) := by
  have m3 : (2 : BitVec 2) ≠ 3 := by decide
  have m0 : (2 : BitVec 2) ≠ 0 := by decide
  have m1 : (2 : BitVec 2) ≠ 1 := by decide
  have at_disp : decodeDisp 2 base (le32 disp ++ rest) = some (.mem base disp, rest) := by
    simp only [decodeDisp, m0, m1, ite_false, read32_le32, Option.map_some]
  simp only [memOperand, List.cons_append, decodeModRM, modrm_mode, modrm_reg, modrm_rm,
    decodeRM, m3, ite_false]
  by_cases sib : lo base = 4
  · have index : bits (0x24 : Byte) 3 3 = 4 := by decide
    have field : bits (0x24 : Byte) 0 3 = 4 := by decide
    have joined : hi base ++ (4 : BitVec 3) = base := by rw [← sib, hi_lo]
    simp only [sib, ite_true, List.cons_append, List.nil_append, index, field, m0, false_and,
      not_false_eq_true, and_self, joined, at_disp, Option.map_some]
  · simp only [sib, ite_false, List.nil_append, m0, false_and, hi_lo, at_disp, Option.map_some]

private theorem head5 (a : BitVec 5) (r : BitVec 3) : bits (a ++ r) 3 5 = a := by
  revert a r; decide
private theorem tail5 (a : BitVec 5) (r : BitVec 3) : bits (a ++ r) 0 3 = r := by
  revert a r; decide

private theorem decodeAlu_bits (op : Alu) : decodeAlu op.bits = some op := by
  cases op <;> decide
private theorem decodeShift_bits (op : Shift) : decodeShift op.bits = some op := by
  cases op <;> decide
private theorem decodeRot_bits (op : Rot) :
    decodeShift op.bits = none ∧ decodeRot op.bits = some op := by
  cases op <;> decide
private theorem decodeCond_bits (c : Cond) : decodeCond c.bits = some c := by
  cases c <;> decide

private theorem size_bit (size : Size) : (if size.bit = 1#1 then Size.qword else .dword) = size := by
  cases size <;> decide

/-- Every encoded instruction decodes to itself and leaves the following bytes unread. -/
theorem decode_encode (i : Instr) (rest : List Byte) :
    decode (encode i ++ rest) = some (i, rest) := by
  cases i with
  | mov size | test size | imul size | shiftCL _ size | shiftImm _ size =>
    simp only [encode, List.cons_append, List.nil_append, decode_rex]
    simp [decodeOpcode, reduceBits, decode_reg, hi_lo, size_bit, decodeShift_bits]
  | rotCL op size | rotImm op size =>
    simp only [encode, List.cons_append, List.nil_append, decode_rex]
    simp [decodeOpcode, reduceBits, decode_reg, hi_lo, size_bit, decodeRot_bits]
  | lea size dst ea =>
    obtain ⟨base, index, scale, disp⟩ := ea
    cases base <;>
      simp only [encode, List.cons_append, decode_rexX, decodeLea, decodeEa, modrm_mode,
        modrm_reg, modrm_rm, sib_fields] <;>
      simp [read32_le32, hi_lo, size_bit]
  | movImm32 | movImm64 | push | pop =>
    simp only [encode, List.cons_append, List.nil_append, decode_rex]
    simp [decodeOpcode, head5, tail5, hi_lo, read32_le32, read64_le64]
  | movImmS | aluImm =>
    simp only [encode, List.cons_append, decode_rex]
    simp [decodeOpcode, reduceBits, decode_reg, hi_lo, size_bit, read32_le32, decodeAlu_bits]
  | alu op =>
    simp only [encode, List.cons_append, List.nil_append, decode_rex]
    cases op <;>
      simp [Alu.bits, decodeOpcode, reduceBits, decode_reg, hi_lo, size_bit, decodeAlu]
  | load | store =>
    simp only [encode, List.cons_append, decode_rex]
    simp [decodeOpcode, reduceBits, decode_mem, hi_lo, size_bit]
  | jcc cond rel =>
    cases cond <;>
      simp [encode, decode, decodeOpcode, reduceBits, Cond.bits, decodeCond, read32_le32]
  | jmp | call | ret =>
    simp [encode, decode, decodeOpcode, reduceBits, read32_le32]

end NatIR.X64.Machine
