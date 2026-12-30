import NatIR.Syntax

namespace NatIR.X64

inductive Size where
  | dword | qword
  deriving DecidableEq, Repr

def Size.width : Size → Width
  | .dword => 32
  | .qword => 64

/-- Address computation without an instruction-pointer base or address-size override. -/
structure Address where
  base : Option Reg
  index : Option (Reg × Nat)
  displacement : Int
  deriving DecidableEq, Repr

inductive Operand where
  | reg (id : Reg)
  | mem (address : Address)
  | imm (value : Word)
  deriving DecidableEq, Repr

inductive Instr where
  | mov (size : Size) (dst src : Operand)
  | alu (op : Bin) (size : Size) (dst : Reg) (src : Operand)
  | lea (size : Size) (dst : Reg) (address : Address)
  | push (src : Reg)
  | pop (dst : Reg)
  | ret
  deriving DecidableEq, Repr

abbrev Program := List Instr

structure Rex where
  w : Bool := false
  r : Bool := false
  x : Bool := false
  b : Bool := false

private def field (n low count : Nat) : Nat := (n >>> low) &&& ((1 <<< count) - 1)

private def addHigh (field : Nat) (high : Bool) : Reg := field + if high then 8 else 0

private def splitPrefix (bytes : List UInt8) : Rex × List UInt8 :=
  match bytes with
  | b :: rest =>
    if 0x40 ≤ b.toNat && b.toNat ≤ 0x4f then
      (⟨b.toNat.testBit 3, b.toNat.testBit 2, b.toNat.testBit 1, b.toNat.testBit 0⟩, rest)
    else ({}, bytes)
  | [] => ({}, [])

def signed (bits n : Nat) : Int :=
  if n < 2 ^ (bits - 1) then Int.ofNat n else Int.ofNat n - Int.ofNat (2 ^ bits)

private def readLE : Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, bytes => some (0, bytes)
  | _ + 1, [] => none
  | n + 1, byte :: rest => do
    let (high, tail) ← readLE n rest
    pure (byte.toNat + 256 * high, tail)

private def displacement (mode : Nat) (noBase : Bool) (bytes : List UInt8) :
    Option (Int × List UInt8) := do
  let count := if mode == 2 || noBase then 4 else if mode == 1 then 1 else 0
  if count == 0 then pure (0, bytes)
  else
    let (n, rest) ← readLE count bytes
    pure (signed (8 * count) n, rest)

private def decodeAddress (rex : Rex) (mode rm : Nat) (bytes : List UInt8) :
    Option (Address × List UInt8) := do
  if rm == 4 then
    let sib :: rest := bytes | none
    let bas := field sib.toNat 0 3
    let idx := field sib.toNat 3 3
    let noBase := mode == 0 && bas == 5
    let base := if noBase then none else some (addHigh bas rex.b)
    let index := if idx == 4 && !rex.x then none
      else some (addHigh idx rex.x, 1 <<< field sib.toNat 6 2)
    let (disp, tail) ← displacement mode noBase rest
    pure (⟨base, index, disp⟩, tail)
  else if rm == 5 && mode == 0 then
    none -- RIP-relative addressing is outside this slice.
  else
    let (disp, rest) ← displacement mode false bytes
    pure (⟨some (addHigh rm rex.b), none, disp⟩, rest)

private def decodeModRM (rex : Rex) (bytes : List UInt8) :
    Option (Nat × Reg × Operand × List UInt8) := do
  let modrm :: rest := bytes | none
  let mode := field modrm.toNat 6 2
  let rm := field modrm.toNat 0 3
  let opcodeExtension := field modrm.toNat 3 3
  let reg := addHigh opcodeExtension rex.r
  if mode == 3 then pure (opcodeExtension, reg, .reg (addHigh rm rex.b), rest)
  else
    let (addr, tail) ← decodeAddress rex mode rm rest
    pure (opcodeExtension, reg, .mem addr, tail)

private def registerAlu : Nat → Option (Bin × Bool)
  | 0x01 => some (.add, false) | 0x03 => some (.add, true)
  | 0x09 => some (.bor, false) | 0x0b => some (.bor, true)
  | 0x21 => some (.band, false) | 0x23 => some (.band, true)
  | 0x29 => some (.sub, false) | 0x2b => some (.sub, true)
  | 0x31 => some (.bxor, false) | 0x33 => some (.bxor, true)
  | _ => none

private def groupAlu : Nat → Option Bin
  | 0 => some .add | 1 => some .bor | 4 => some .band | 5 => some .sub | 6 => some .bxor
  | _ => none

private def accumulatorAlu : Nat → Option Bin
  | 0x05 => some .add | 0x0d => some .bor | 0x25 => some .band
  | 0x2d => some .sub | 0x35 => some .bxor
  | _ => none

private def groupShift : Nat → Option Bin
  | 0 => some .rotl | 1 => some .rotr | 4 => some .shl | 5 => some .lshr
  | _ => none

private def immWord (n : Nat) (count : Nat) : Operand :=
  .imm (BitVec.ofInt 64 (signed (8 * count) n))

/-- Decode one non-legacy-prefixed instruction and return the unconsumed bytes.
Register-direct ALU and shifts, stack MOV, and address-only LEA are supported. -/
def decodeOne (bytes : List UInt8) : Option (Instr × List UInt8) := do
  let (rex, encoded) := splitPrefix bytes
  let op :: rest := encoded | none
  let v := op.toNat
  let sz : Size := if rex.w then .qword else .dword
  if v == 0xc3 then
    pure (.ret, rest)
  else if 0x50 ≤ v && v ≤ 0x57 then
    pure (.push (addHigh (v - 0x50) rex.b), rest)
  else if 0x58 ≤ v && v ≤ 0x5f then
    pure (.pop (addHigh (v - 0x58) rex.b), rest)
  else if 0xb8 ≤ v && v ≤ 0xbf then
    let (value, tail) ← readLE (if rex.w then 8 else 4) rest
    pure (.mov sz (.reg (addHigh (v - 0xb8) rex.b)) (.imm (BitVec.ofNat 64 value)), tail)
  else if v == 0x89 || v == 0x8b then
    let (_, reg, rm, tail) ← decodeModRM rex rest
    pure (if v == 0x89 then .mov sz rm (.reg reg) else .mov sz (.reg reg) rm, tail)
  else if v == 0xc7 then
    let (0, _, .reg dst, tail) ← decodeModRM rex rest | none
    let (n, tail) ← readLE 4 tail
    pure (.mov sz (.reg dst) (immWord n 4), tail)
  else if v == 0x8d then
    let (_, reg, .mem addr, tail) ← decodeModRM rex rest | none
    pure (.lea sz reg addr, tail)
  else if v == 0x81 || v == 0x83 then
    let (ext, _, .reg dst, tail) ← decodeModRM rex rest | none
    let alu ← groupAlu ext
    let count := if v == 0x83 then 1 else 4
    let (n, tail) ← readLE count tail
    pure (.alu alu sz dst (immWord n count), tail)
  else if v == 0xc1 || v == 0xd1 || v == 0xd3 then
    let (ext, _, .reg dst, tail) ← decodeModRM rex rest | none
    let shift ← groupShift ext
    if v == 0xd3 then pure (.alu shift sz dst (.reg 1), tail)
    else if v == 0xd1 then pure (.alu shift sz dst (.imm 1), tail)
    else
      let imm :: tail := tail | none
      pure (.alu shift sz dst (.imm (BitVec.ofNat 64 imm.toNat)), tail)
  else if let some (alu, regDst) := registerAlu v then
    let (_, reg, .reg rm, tail) ← decodeModRM rex rest | none
    pure (if regDst then .alu alu sz reg (.reg rm) else .alu alu sz rm (.reg reg), tail)
  else if let some alu := accumulatorAlu v then
    let (n, tail) ← readLE 4 rest
    pure (.alu alu sz 0 (immWord n 4), tail)
  else
    none

private def decodeWithin : Nat → List UInt8 → Option Program
  | 0, _ => none
  | fuel + 1, bytes =>
    match decodeOne bytes with
    | none => none
    | some (.ret, rest) =>
      if rest.all (· == 0xcc) then some [.ret] else none
    | some (instr, rest) => (decodeWithin fuel rest).map (instr :: ·)

/-- Alignment INT3 bytes after the final decoded RET are accepted as padding only. -/
def decodeBytes (bytes : ByteArray) : Option Program :=
  decodeWithin bytes.size bytes.data.toList

end NatIR.X64
