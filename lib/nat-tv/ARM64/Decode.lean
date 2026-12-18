import NatIR.Arm64

namespace NatIR.Arm64

/-- Extract a field starting at bit `low`, where the least significant bit is bit zero. -/
private def field (word : UInt32) (low count : Nat) : Nat :=
  (word.toNat >>> low) &&& ((1 <<< count) - 1)

private def matchesOpcode (word : UInt32) (mask opcode : Nat) : Bool :=
  word.toNat &&& mask == opcode

private def shiftKind : Nat → Shift
  | 0 => .lsl
  | 1 => .lsr
  | 2 => .asr
  | _ => .ror

private def shifted (kind : Nat) (reg amount : Nat) : Operand :=
  if amount == 0 then .reg reg else .shifted (shiftKind kind) reg amount

private def logicalOp : Nat → Option Alu
  | 0 => some .and
  | 1 => some .orr
  | 2 => some .eor
  | _ => none

/-- Arm's logical-immediate mask: rotate a run of ones in its element, then replicate it.
`N:NOT(imms)` selects the element width. Reserved encodings have no mask. -/
private def logicalMask (size : Size) (n immr imms : Nat) : Option Word := do
  let len := Nat.log2 ((n <<< 6) ||| (imms ^^^ 63))
  if len < 1 || (size == .w && n != 0) then none
  else
    let elementWidth := 1 <<< len
    let levels := elementWidth - 1
    let s := imms &&& levels
    let r := immr &&& levels
    if s == levels then none
    else
      let ones := (1 <<< (s + 1)) - 1
      let mask := (1 <<< elementWidth) - 1
      let element := ((ones >>> r) ||| (ones <<< (elementWidth - r))) &&& mask
      let repeated := (List.range (size.width / elementWidth)).foldl
        (fun bits i => bits ||| (element <<< (i * elementWidth))) 0
      some (BitVec.ofNat 64 repeated)

/-- Branch immediates are signed offsets in instruction words from the branch's PC. -/
private def signedOffset (bits value : Nat) : Int :=
  if value < 2 ^ (bits - 1) then Int.ofNat value else Int.ofNat value - Int.ofNat (2 ^ bits)

private def decodeCondition : Nat → Option Cmp
  | 0 => some .eq | 1 => some .ne
  | 2 => some .uge | 3 => some .ult
  | 8 => some .ugt | 9 => some .ule
  | 10 => some .sge | 11 => some .slt
  | 12 => some .sgt | 13 => some .sle
  | _ => none

/-- Decode a single A64 word. Opcode masks fix the instruction-class bits, including
the flag-setting and inverted-operand bits where those variants are outside this AST. -/
def decodeWord (word : UInt32) : Option Instr := do
  let sf := field word 31 1
  let size : Size := if sf == 0 then .w else .x
  let w := size.width
  let rd := field word 0 5
  let rn := field word 5 5
  let rm := field word 16 5
  let shift := field word 22 2
  let imm6 := field word 10 6
  let n := field word 22 1
  let immr := field word 16 6
  let opc := field word 29 2
  let addSub : Alu := if field word 30 1 == 0 then .add else .sub
  if word == 0xd65f03c0 then
    -- The leaf ABI returns through X30.
    some .ret
  else if matchesOpcode word 0xfc000000 0x14000000 then
    some (.branch (signedOffset 26 (field word 0 26)))
  else if matchesOpcode word 0xff000010 0x54000000 then
    some (.bcond (← decodeCondition (field word 0 4)) (signedOffset 19 (field word 5 19)))
  else if matchesOpcode word 0x7e000000 0x34000000 then
    some (.cbz size rd (field word 24 1 == 1) (signedOffset 19 (field word 5 19)))
  else if matchesOpcode word 0x7f80001f 0x7100001f then
    if rn == 31 then none
    else some (.cmp size rn (.imm (BitVec.ofNat 64 (field word 10 12 <<< (12 * n)))))
  else if matchesOpcode word 0x7f20001f 0x6b00001f then
    if shift == 3 || imm6 ≥ w then none
    else some (.cmp size rn (shifted shift rm imm6))
  else if matchesOpcode word 0x3f800000 0x11000000 then
    -- ADD/SUB (immediate) treats register 31 as SP for both fields.
    if rd == 31 || rn == 31 then none
    else
      let imm := field word 10 12 <<< (12 * n)
      some (.alu addSub size rd rn (.imm (BitVec.ofNat 64 imm)))
  else if matchesOpcode word 0x3f200000 0x0b000000 then
    if shift == 3 || imm6 ≥ w then none
    else some (.alu addSub size rd rn (shifted shift rm imm6))
  else if matchesOpcode word 0x1f200000 0x0a000000 then
    if imm6 ≥ w then none
    else some (.alu (← logicalOp opc) size rd rn (shifted shift rm imm6))
  else if matchesOpcode word 0x1f800000 0x12000000 then
    -- Non-flag-setting logical immediates write SP when Rd is 31.
    if rd == 31 then none
    else some (.alu (← logicalOp opc) size rd rn (.imm (← logicalMask size n immr imm6)))
  else if matchesOpcode word 0x7fa00000 0x13800000 then
    if n != sf || imm6 ≥ w then none
    else if rn == rm then some (.alu .ror size rd rn (.imm (BitVec.ofNat 64 imm6)))
    else some (.extr size rd rn rm imm6)
  else if matchesOpcode word 0x7f800000 0x53000000 then
    -- The LSL/LSR aliases of UBFM. Other bitfield moves are outside this subset.
    if n != sf || immr ≥ w || imm6 ≥ w then none
    else if imm6 == w - 1 then some (.alu .lsr size rd rn (.imm (BitVec.ofNat 64 immr)))
    else if immr == imm6 + 1 then some (.alu .lsl size rd rn (.imm (BitVec.ofNat 64 (w - immr))))
    else none
  else if matchesOpcode word 0x7fe0f000 0x1ac02000 then
    match field word 10 2 with
    | 0 => some (.alu .lsl size rd rn (.reg rm))
    | 1 => some (.alu .lsr size rd rn (.reg rm))
    | 3 => some (.alu .ror size rd rn (.reg rm))
    | _ => none
  else if matchesOpcode word 0x1f800000 0x12800000 then
    let imm := field word 5 16
    let amount := 16 * field word 21 2
    if amount ≥ w then none
    else match opc with
      | 0 => some (.movn size rd imm amount)
      | 2 => some (.movz size rd imm amount)
      | 3 => some (.movk size rd imm amount)
      | _ => none
  else none

/-- The first byte in instruction memory is the low byte of the decoded UInt32. -/
def wordLE (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofNat (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat)

theorem wordLE_toNat (b0 b1 b2 b3 : UInt8) :
    (wordLE b0 b1 b2 b3).toNat =
      b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat := by
  simp only [wordLE, UInt32.toNat_ofNat']
  apply Nat.mod_eq_of_lt
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  omega

def decodeLittleEndian : List UInt8 → Option Program
  | [] => some []
  | b0 :: b1 :: b2 :: b3 :: rest =>
    match decodeWord (wordLE b0 b1 b2 b3) with
    | none => none
    | some instr => (decodeLittleEndian rest).map (instr :: ·)
  | _ => none

theorem decodeLittleEndian_length (bytes : List UInt8) (program : Program)
    (decoded : decodeLittleEndian bytes = some program) :
    bytes.length = 4 * program.length := by
  match bytes with
  | [] =>
    cases decoded
    rfl
  | a :: b :: c :: d :: rest =>
    cases word : decodeWord (wordLE a b c d) with
    | none => simp [decodeLittleEndian, word] at decoded
    | some instr =>
      cases tail : decodeLittleEndian rest with
      | none => simp [decodeLittleEndian, word, tail] at decoded
      | some remaining =>
        simp only [decodeLittleEndian, word, tail, Option.map_some, Option.some.injEq] at decoded
        subst program
        simp [decodeLittleEndian_length rest remaining tail, Nat.mul_succ, Nat.add_assoc]
  | [_] | [_, _] | [_, _, _] => simp [decodeLittleEndian] at decoded
termination_by structural bytes

def decodeBytes (bytes : ByteArray) : Option Program :=
  decodeLittleEndian bytes.data.toList

theorem decodeBytes_size {bytes : ByteArray} {program : Program}
    (decoded : decodeBytes bytes = some program) :
    bytes.size = 4 * program.length := by
  simpa only [Array.length_toList, ByteArray.size_data] using
    decodeLittleEndian_length bytes.data.toList program decoded

end NatIR.Arm64
