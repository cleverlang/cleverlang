import NatIR.Machine

/-! Executable x86-64 machine-state semantics for the integer subset emitted by `lib/isa`.

Encodings follow `lib/isa/src/x64.clvr`, which always emits a REX prefix. The decoder also
accepts the REX-free, short-displacement, and short-immediate spellings read by
`lib/weave/src/replay_decode.clvr`. `Instr.code` is the symbolic NatIR step, and `step_sound`
proves that it computes the same registers, flags, instruction pointer, memory, and faults.

CF, ZF, SF, and OF are modeled. A flag left undefined by an instruction is `none`, and branching
on it is a fault. OF after a nonzero shift is conservatively undefined, including the one-bit
case. PF and AF are not modeled, and conditions reading PF are not decoded. -/

namespace NatIR.X64.Machine

open NatIR.Machine

abbrev RegId := BitVec 4
abbrev Byte := BitVec 8

def rcx : RegId := 1
def rsp : RegId := 4

inductive Size where
  | dword | qword
  deriving DecidableEq, Repr

def Size.width : Size → Width | .dword => 32 | .qword => 64

inductive Alu where
  | add | or | and | sub | xor | cmp
  deriving DecidableEq, Repr

inductive Shift where
  | shl | shr | sar
  deriving DecidableEq, Repr

inductive Rot where
  | rol | ror
  deriving DecidableEq, Repr

inductive Cond where
  | o | no | b | ae | e | ne | be | a | s | ns | l | ge | le | g
  deriving DecidableEq, Repr

/-- An address with an optional base. As in the SIB byte, index 4 (RSP) means no index. -/
structure Ea where
  base : Option RegId
  index : RegId
  scale : BitVec 2
  disp : BitVec 32
  deriving DecidableEq, Repr

inductive Instr where
  | mov (size : Size) (dst src : RegId)
  /-- `MOV r32, imm32`, which zero-extends. -/
  | movImm32 (dst : RegId) (imm : BitVec 32)
  /-- `MOV r64, imm64`. -/
  | movImm64 (dst : RegId) (imm : BitVec 64)
  /-- `MOV r64, imm32`, which sign-extends. -/
  | movImmS (dst : RegId) (imm : BitVec 32)
  | alu (op : Alu) (size : Size) (dst src : RegId)
  | aluImm (op : Alu) (size : Size) (dst : RegId) (imm : BitVec 32)
  | test (size : Size) (lhs rhs : RegId)
  | imul (size : Size) (dst src : RegId)
  | shiftImm (op : Shift) (size : Size) (dst : RegId) (count : BitVec 8)
  | shiftCL (op : Shift) (size : Size) (dst : RegId)
  | rotImm (op : Rot) (size : Size) (dst : RegId) (count : BitVec 8)
  | rotCL (op : Rot) (size : Size) (dst : RegId)
  | lea (size : Size) (dst : RegId) (ea : Ea)
  | load (size : Size) (dst base : RegId) (disp : BitVec 32)
  | store (size : Size) (base : RegId) (disp : BitVec 32) (src : RegId)
  | push (src : RegId)
  | pop (dst : RegId)
  | jcc (cond : Cond) (rel : BitVec 32)
  | jmp (rel : BitVec 32)
  | call (rel : BitVec 32)
  | ret
  deriving DecidableEq, Repr

/-! ### Encoding -/

def lo (r : RegId) : BitVec 3 := bits r 0 3
def hi (r : RegId) : BitVec 1 := bits r 3 1
def Size.bit : Size → BitVec 1 | .dword => 0 | .qword => 1
def Alu.bits : Alu → BitVec 3
  | .add => 0 | .or => 1 | .and => 4 | .sub => 5 | .xor => 6 | .cmp => 7
def Shift.bits : Shift → BitVec 3 | .shl => 4 | .shr => 5 | .sar => 7
def Rot.bits : Rot → BitVec 3 | .rol => 0 | .ror => 1
def Cond.bits : Cond → BitVec 4
  | .o => 0 | .no => 1 | .b => 2 | .ae => 3 | .e => 4 | .ne => 5 | .be => 6 | .a => 7
  | .s => 8 | .ns => 9 | .l => 12 | .ge => 13 | .le => 14 | .g => 15

def rex (w r b : BitVec 1) : Byte := 0b0100#4 ++ (w ++ (r ++ (0#1 ++ b)))
def rexX (w r x b : BitVec 1) : Byte := 0b0100#4 ++ (w ++ (r ++ (x ++ b)))
def modrm (mode : BitVec 2) (reg rm : BitVec 3) : Byte := mode ++ (reg ++ rm)

def le32 (v : BitVec 32) : List Byte := [bits v 0 8, bits v 8 8, bits v 16 8, bits v 24 8]
def le64 (v : BitVec 64) : List Byte := le32 (bits v 0 32) ++ le32 (bits v 32 32)

/-- `[base + disp32]`. RSP and R12 need a SIB byte without an index. -/
def memOperand (reg : BitVec 3) (base : RegId) (disp : BitVec 32) : List Byte :=
  modrm 2 reg (lo base) :: ((if lo base = 4 then [0x24] else []) ++ le32 disp)

def sib (scale : BitVec 2) (index base : BitVec 3) : Byte := scale ++ (index ++ base)

def encode : Instr → List Byte
  | .mov size dst src => [rex size.bit (hi src) (hi dst), 0x89, modrm 3 (lo src) (lo dst)]
  | .movImm32 dst imm => rex 0 0 (hi dst) :: (0b10111#5 ++ lo dst) :: le32 imm
  | .movImm64 dst imm => rex 1 0 (hi dst) :: (0b10111#5 ++ lo dst) :: le64 imm
  | .movImmS dst imm => rex 1 0 (hi dst) :: 0xc7 :: modrm 3 0 (lo dst) :: le32 imm
  | .alu op size dst src =>
    [rex size.bit (hi src) (hi dst), 0#2 ++ op.bits ++ 1#3, modrm 3 (lo src) (lo dst)]
  | .aluImm op size dst imm =>
    rex size.bit 0 (hi dst) :: 0x81 :: modrm 3 op.bits (lo dst) :: le32 imm
  | .test size lhs rhs => [rex size.bit (hi rhs) (hi lhs), 0x85, modrm 3 (lo rhs) (lo lhs)]
  | .imul size dst src =>
    [rex size.bit (hi dst) (hi src), 0x0f, 0xaf, modrm 3 (lo dst) (lo src)]
  | .shiftImm op size dst count => [rex size.bit 0 (hi dst), 0xc1, modrm 3 op.bits (lo dst), count]
  | .shiftCL op size dst => [rex size.bit 0 (hi dst), 0xd3, modrm 3 op.bits (lo dst)]
  | .rotImm op size dst count => [rex size.bit 0 (hi dst), 0xc1, modrm 3 op.bits (lo dst), count]
  | .rotCL op size dst => [rex size.bit 0 (hi dst), 0xd3, modrm 3 op.bits (lo dst)]
  /- Always the SIB form with a 32-bit displacement, which can express every `Ea`. -/
  | .lea size dst ⟨some base, index, scale, disp⟩ =>
    rexX size.bit (hi dst) (hi index) (hi base) :: 0x8d :: modrm 2 (lo dst) 4 ::
      sib scale (lo index) (lo base) :: le32 disp
  | .lea size dst ⟨none, index, scale, disp⟩ =>
    rexX size.bit (hi dst) (hi index) 0 :: 0x8d :: modrm 0 (lo dst) 4 ::
      sib scale (lo index) 5 :: le32 disp
  | .load size dst base disp =>
    rex size.bit (hi dst) (hi base) :: 0x8b :: memOperand (lo dst) base disp
  | .store size base disp src =>
    rex size.bit (hi src) (hi base) :: 0x89 :: memOperand (lo src) base disp
  | .push src => [rex 0 0 (hi src), 0b01010#5 ++ lo src]
  | .pop dst => [rex 0 0 (hi dst), 0b01011#5 ++ lo dst]
  | .jcc cond rel => 0x0f :: (0b1000#4 ++ cond.bits) :: le32 rel
  | .jmp rel => 0xe9 :: le32 rel
  | .call rel => 0xe8 :: le32 rel
  | .ret => [0xc3]

/-! ### Decoding -/

def read8 : List Byte → Option (BitVec 32 × List Byte)
  | b :: rest => some (b.signExtend 32, rest)
  | [] => none

def read32 : List Byte → Option (BitVec 32 × List Byte)
  | b0 :: b1 :: b2 :: b3 :: rest => some (b3 ++ (b2 ++ (b1 ++ b0)), rest)
  | _ => none

def read64 (bytes : List Byte) : Option (BitVec 64 × List Byte) := do
  let (low, rest) ← read32 bytes
  let (high, rest) ← read32 rest
  pure (high ++ low, rest)

inductive RM where
  | reg (r : RegId)
  | mem (base : RegId) (disp : BitVec 32)

def decodeDisp (mode : BitVec 2) (base : RegId) (bytes : List Byte) :
    Option (RM × List Byte) :=
  if mode = 0 then some (.mem base 0, bytes)
  else if mode = 1 then (read8 bytes).map fun (disp, rest) => (.mem base disp, rest)
  else (read32 bytes).map fun (disp, rest) => (.mem base disp, rest)

/-- The `rm` operand. Index registers, absolute, and RIP-relative addresses are rejected. -/
def decodeRM (mode : BitVec 2) (b : BitVec 1) (rm : BitVec 3) (bytes : List Byte) :
    Option (RM × List Byte) :=
  if mode = 3 then some (.reg (b ++ rm), bytes)
  else if rm = 4 then match bytes with
    | sib :: rest =>
      if bits sib 3 3 = 4 ∧ ¬(mode = 0 ∧ bits sib 0 3 = 5) then
        decodeDisp mode (b ++ bits sib 0 3) rest
      else none
    | [] => none
  else if mode = 0 ∧ rm = 5 then none
  else decodeDisp mode (b ++ rm) bytes

def decodeModRM (b : BitVec 1) : List Byte → Option (BitVec 3 × RM × List Byte)
  | byte :: rest => (decodeRM (bits byte 6 2) b (bits byte 0 3) rest).map
      fun (rm, tail) => (bits byte 3 3, rm, tail)
  | [] => none

def decodeAlu (b : BitVec 3) : Option Alu :=
  if b = 0 then some .add else if b = 1 then some .or else if b = 4 then some .and
  else if b = 5 then some .sub else if b = 6 then some .xor else if b = 7 then some .cmp else none

def decodeShift (b : BitVec 3) : Option Shift :=
  if b = 4 then some .shl else if b = 5 then some .shr else if b = 7 then some .sar else none

def decodeRot (b : BitVec 3) : Option Rot :=
  if b = 0 then some .rol else if b = 1 then some .ror else none

/-- The address operand of `LEA`. The register form and RIP-relative addresses are rejected. -/
def decodeEa (x b : BitVec 1) : List Byte → Option (BitVec 3 × Ea × List Byte)
  | [] => none
  | byte :: rest =>
    let mode := bits byte 6 2
    let rm := bits byte 0 3
    let withDisp (ea : BitVec 32 → Ea) (wide : Bool) (bytes : List Byte) :=
      if wide then (read32 bytes).map fun (disp, tail) => (bits byte 3 3, ea disp, tail)
      else if mode = 1 then (read8 bytes).map fun (disp, tail) => (bits byte 3 3, ea disp, tail)
      else some (bits byte 3 3, ea 0, bytes)
    if mode = 3 then none
    else if rm = 4 then match rest with
      | [] => none
      | sib :: rest =>
        let index := x ++ bits sib 3 3
        if mode = 0 ∧ bits sib 0 3 = 5 then withDisp (⟨none, index, bits sib 6 2, ·⟩) true rest
        else withDisp (⟨some (b ++ bits sib 0 3), index, bits sib 6 2, ·⟩) (mode = 2) rest
    else if mode = 0 ∧ rm = 5 then none
    else withDisp (⟨some (b ++ rm), 4, 0, ·⟩) (mode = 2) rest

def decodeLea (w r x b : BitVec 1) (bytes : List Byte) : Option (Instr × List Byte) :=
  (decodeEa x b bytes).map fun (reg, ea, tail) =>
    (.lea (if w = 1 then .qword else .dword) (r ++ reg) ea, tail)

def decodeCond (b : BitVec 4) : Option Cond :=
  if b = 0 then some .o else if b = 1 then some .no else if b = 2 then some .b
  else if b = 3 then some .ae else if b = 4 then some .e else if b = 5 then some .ne
  else if b = 6 then some .be else if b = 7 then some .a else if b = 8 then some .s
  else if b = 9 then some .ns else if b = 12 then some .l else if b = 13 then some .ge
  else if b = 14 then some .le else if b = 15 then some .g else none

/-- Decode after an optional REX prefix with fields `w`, `r`, and `b`. -/
def decodeOpcode (w r b : BitVec 1) : List Byte → Option (Instr × List Byte)
  | [] => none
  | op :: rest =>
    let size : Size := if w = 1 then .qword else .dword
    if bits op 3 5 = 0b10111 then
      if w = 1 then (read64 rest).map fun (imm, tail) => (.movImm64 (b ++ bits op 0 3) imm, tail)
      else (read32 rest).map fun (imm, tail) => (.movImm32 (b ++ bits op 0 3) imm, tail)
    else if bits op 3 5 = 0b01010 then some (.push (b ++ bits op 0 3), rest)
    else if bits op 3 5 = 0b01011 then some (.pop (b ++ bits op 0 3), rest)
    else if op = 0xc3 then some (.ret, rest)
    else if op = 0xe8 then (read32 rest).map fun (rel, tail) => (.call rel, tail)
    else if op = 0xe9 then (read32 rest).map fun (rel, tail) => (.jmp rel, tail)
    else if op = 0xeb then (read8 rest).map fun (rel, tail) => (.jmp rel, tail)
    else if bits op 4 4 = 0b0111 then do
      let cond ← decodeCond (bits op 0 4)
      let (rel, tail) ← read8 rest
      pure (.jcc cond rel, tail)
    else if op = 0x0f then match rest with
      | second :: rest =>
        if bits second 4 4 = 0b1000 then do
          let cond ← decodeCond (bits second 0 4)
          let (rel, tail) ← read32 rest
          pure (.jcc cond rel, tail)
        else if second = 0xaf then match decodeModRM b rest with
          | some (reg, .reg src, tail) => some (.imul size (r ++ reg) src, tail)
          | _ => none
        else none
      | [] => none
    else if op = 0x8d then decodeLea w r 0 b rest
    else match decodeModRM b rest with
      | none => none
      | some (reg, .mem base disp, tail) =>
        if op = 0x89 then some (.store size base disp (r ++ reg), tail)
        else if op = 0x8b then some (.load size (r ++ reg) base disp, tail)
        else none
      | some (reg, .reg rm, tail) =>
        if op = 0x89 then some (.mov size rm (r ++ reg), tail)
        else if op = 0x8b then some (.mov size (r ++ reg) rm, tail)
        else if op = 0x85 then some (.test size rm (r ++ reg), tail)
        else if op = 0xc7 then
          if reg = 0 then (read32 tail).map fun (imm, tail) =>
            (if w = 1 then .movImmS rm imm else .movImm32 rm imm, tail)
          else none
        else if op = 0x81 then do
          let alu ← decodeAlu reg
          let (imm, tail) ← read32 tail
          pure (.aluImm alu size rm imm, tail)
        else if op = 0x83 then do
          let alu ← decodeAlu reg
          let (imm, tail) ← read8 tail
          pure (.aluImm alu size rm imm, tail)
        else if op = 0xc1 then match tail with
          | [] => none
          | count :: tail => match decodeShift reg with
            | some shift => some (.shiftImm shift size rm count, tail)
            | none => (decodeRot reg).map fun rot => (.rotImm rot size rm count, tail)
        else if op = 0xd3 then match decodeShift reg with
          | some shift => some (.shiftCL shift size rm, tail)
          | none => (decodeRot reg).map fun rot => (.rotCL rot size rm, tail)
        else if bits op 6 2 = 0 ∧ bits op 0 3 = 1 then
          (decodeAlu (bits op 3 3)).map fun alu => (.alu alu size rm (r ++ reg), tail)
        else if bits op 6 2 = 0 ∧ bits op 0 3 = 3 then
          (decodeAlu (bits op 3 3)).map fun alu => (.alu alu size (r ++ reg) rm, tail)
        else none

/-- Decode one instruction and return the unconsumed bytes. Only the `LEA` operand has an index
register, so REX.X is rejected for every other opcode. -/
def decode : List Byte → Option (Instr × List Byte)
  | [] => none
  | first :: rest =>
    if bits first 4 4 = 0b0100 then
      if bits first 1 1 = 0 then decodeOpcode (bits first 3 1) (bits first 2 1) (bits first 0 1) rest
      else match rest with
        | op :: rest =>
          if op = 0x8d then decodeLea (bits first 3 1) (bits first 2 1) 1 (bits first 0 1) rest
          else none
        | [] => none
    else decodeOpcode 0 0 0 (first :: rest)

/-! ### Machine state and execution -/

structure Flags where
  cf : Option Bool
  zf : Option Bool
  sf : Option Bool
  of : Option Bool
  deriving DecidableEq, Repr

structure State where
  r : RegId → Word
  rip : Word
  flags : Flags
  mem : Memory

def State.write (s : State) (dst : RegId) (v : Word) : State :=
  { s with r := fun q => if q = dst then v else s.r q }

def addFlags (a b : BitVec w) : Flags :=
  ⟨some (decide (2 ^ w ≤ a.toNat + b.toNat)), some (a + b == 0), some (a + b).msb,
    some (addOverflow a b)⟩

def subFlags (a b : BitVec w) : Flags :=
  ⟨some (a.ult b), some (a - b == 0), some (a - b).msb, some (subOverflow a b)⟩

def logicFlags (result : BitVec w) : Flags :=
  ⟨some false, some (result == 0), some result.msb, some false⟩

/-- The result and flags of an ALU operation. CMP's result is not written back. -/
def Alu.exec (op : Alu) (a b : BitVec w) : BitVec w × Flags :=
  match op with
  | .add => (a + b, addFlags a b)
  | .sub | .cmp => (a - b, subFlags a b)
  | .or => (a ||| b, logicFlags (a ||| b))
  | .and => (a &&& b, logicFlags (a &&& b))
  | .xor => (a ^^^ b, logicFlags (a ^^^ b))

/-- Signed multiplication. CF and OF report that the product does not fit; ZF and SF are
architecturally undefined. -/
def imulFlags (a b : BitVec w) : Flags :=
  let overflow := (a * b).toInt != a.toInt * b.toInt
  ⟨some overflow, none, none, some overflow⟩

def Shift.exec (op : Shift) (a : BitVec w) (count : Nat) : BitVec w :=
  match op with
  | .shl => a <<< count
  | .shr => a >>> count
  | .sar => a.sshiftRight count

/-- A zero count preserves every flag. Otherwise CF is the last bit shifted out. -/
def Shift.flags (op : Shift) (a : BitVec w) (count : Nat) (old : Flags) : Flags :=
  if count = 0 then old
  else
    let result := op.exec a count
    ⟨some (a.getLsbD (if op = .shl then w - count else count - 1)), some (result == 0),
      some result.msb, none⟩

def Rot.exec (op : Rot) (a : BitVec w) (count : Nat) : BitVec w :=
  match op with
  | .rol => a.rotateLeft count
  | .ror => a.rotateRight count

/-- A rotate preserves ZF and SF. CF is the bit rotated across the boundary. OF is conservatively
undefined for every nonzero count, including one. -/
def Rot.flags (op : Rot) (result : BitVec w) (count : Nat) (old : Flags) : Flags :=
  if count = 0 then old
  else { old with
    cf := some (match op with | .rol => result.getLsbD 0 | .ror => result.msb), of := none }

def Cond.holds (cond : Cond) (f : Flags) : Option Bool :=
  match cond with
  | .o => f.of | .no => f.of.map (!·)
  | .b => f.cf | .ae => f.cf.map (!·)
  | .e => f.zf | .ne => f.zf.map (!·)
  | .s => f.sf | .ns => f.sf.map (!·)
  | .be => do pure ((← f.cf) || (← f.zf))
  | .a => do pure !((← f.cf) || (← f.zf))
  | .l => do pure ((← f.sf) != (← f.of))
  | .ge => do pure !((← f.sf) != (← f.of))
  | .le => do pure ((← f.zf) || ((← f.sf) != (← f.of)))
  | .g => do pure !((← f.zf) || ((← f.sf) != (← f.of)))

/-- Relative targets are measured from the end of the branch. -/
def branchTarget (next : Word) (rel : BitVec 32) : Word := next + rel.signExtend 64

def address (s : State) (base : RegId) (disp : BitVec 32) : Word := s.r base + disp.signExtend 64

/-- The 64-bit effective address. -/
def Ea.value (ea : Ea) (s : State) : Word :=
  (match ea.base with | some base => s.r base | none => 0) +
    (if ea.index = 4 then 0 else s.r ea.index <<< ea.scale.toNat) + ea.disp.signExtend 64

/-- Execute a decoded instruction whose successor is at `next`. Faults are precise. -/
def exec (i : Instr) (next : Word) (s : State) : Except Fault State :=
  match i with
  | .mov size dst src =>
    .ok { s.write dst (((s.r src).setWidth size.width).setWidth 64) with rip := next }
  | .movImm32 dst imm => .ok { s.write dst (imm.setWidth 64) with rip := next }
  | .movImm64 dst imm => .ok { s.write dst imm with rip := next }
  | .movImmS dst imm => .ok { s.write dst (imm.signExtend 64) with rip := next }
  | .alu op size dst src =>
    let (result, flags) := op.exec ((s.r dst).setWidth size.width) ((s.r src).setWidth size.width)
    let s' := if op = .cmp then s else s.write dst (result.setWidth 64)
    .ok { s' with rip := next, flags }
  | .aluImm op size dst imm =>
    let (result, flags) := op.exec ((s.r dst).setWidth size.width)
      ((imm.signExtend 64).setWidth size.width)
    let s' := if op = .cmp then s else s.write dst (result.setWidth 64)
    .ok { s' with rip := next, flags }
  | .test size lhs rhs =>
    let result := (s.r lhs).setWidth size.width &&& (s.r rhs).setWidth size.width
    .ok { s with rip := next, flags := logicFlags result }
  | .imul size dst src =>
    let a := (s.r dst).setWidth size.width
    let b := (s.r src).setWidth size.width
    .ok { s.write dst ((a * b).setWidth 64) with rip := next, flags := imulFlags a b }
  | .shiftImm op size dst count =>
    let a := (s.r dst).setWidth size.width
    let count := count.toNat % size.width
    .ok { s.write dst ((op.exec a count).setWidth 64) with
      rip := next, flags := op.flags a count s.flags }
  | .shiftCL op size dst =>
    let a := (s.r dst).setWidth size.width
    let count := (bits (s.r rcx) 0 8).toNat % size.width
    .ok { s.write dst ((op.exec a count).setWidth 64) with
      rip := next, flags := op.flags a count s.flags }
  | .rotImm op size dst count =>
    let count := count.toNat % size.width
    let result := op.exec ((s.r dst).setWidth size.width) count
    .ok { s.write dst (result.setWidth 64) with
      rip := next, flags := op.flags result count s.flags }
  | .rotCL op size dst =>
    let count := (bits (s.r rcx) 0 8).toNat % size.width
    let result := op.exec ((s.r dst).setWidth size.width) count
    .ok { s.write dst (result.setWidth 64) with
      rip := next, flags := op.flags result count s.flags }
  | .lea size dst ea =>
    .ok { s.write dst (((ea.value s).setWidth size.width).setWidth 64) with rip := next }
  | .load size dst base disp =>
    match s.mem.load size.width (address s base disp) with
    | some v => .ok { s.write dst v with rip := next }
    | none => .error .bounds
  | .store size base disp src =>
    match s.mem.store size.width (address s base disp) (s.r src) with
    | some mem => .ok { s with rip := next, mem }
    | none => .error .bounds
  | .push src =>
    match s.mem.store 64 (s.r rsp - 8) (s.r src) with
    | some mem => .ok { s.write rsp (s.r rsp - 8) with rip := next, mem }
    | none => .error .bounds
  | .pop dst =>
    match s.mem.load 64 (s.r rsp) with
    | some v => .ok { (s.write rsp (s.r rsp + 8)).write dst v with rip := next }
    | none => .error .bounds
  | .jcc cond rel =>
    match cond.holds s.flags with
    | some taken => .ok { s with rip := if taken then branchTarget next rel else next }
    | none => .error .undefinedArithmetic
  | .jmp rel => .ok { s with rip := branchTarget next rel }
  | .call rel =>
    match s.mem.store 64 (s.r rsp - 8) next with
    | some mem => .ok { s.write rsp (s.r rsp - 8) with rip := branchTarget next rel, mem }
    | none => .error .bounds
  | .ret =>
    match s.mem.load 64 (s.r rsp) with
    | some v => .ok { s.write rsp (s.r rsp + 8) with rip := v }
    | none => .error .bounds

/-- The address after a decoded instruction, from the byte counts before and after decoding. -/
def successor (rip : Word) (bytes rest : List Byte) : Word :=
  rip + BitVec.ofNat 64 (bytes.length - rest.length)

/-- One machine step: fetch at most 15 bytes, decode, execute. Unmodeled bytes do not step. -/
def step (s : State) : Option (Except Fault State) := do
  let bytes := fetchBytes s.mem s.rip 15
  let (i, rest) ← decode bytes
  pure (exec i (successor s.rip bytes rest) s)

/-! ### The corresponding symbolic NatIR step -/

/-- An undefined flag is represented by 2, outside the range of every comparison. -/
def flagWord : Option Bool → Word
  | some b => bit b
  | none => 2

/-- NatIR registers 0..15 are RAX..R15, and 16..19 are CF, ZF, SF, and OF. -/
def State.view (s : State) : Regs := fun r =>
  if r < 16 then s.r (BitVec.ofNat 4 r)
  else if r = 16 then flagWord s.flags.cf
  else if r = 17 then flagWord s.flags.zf
  else if r = 18 then flagWord s.flags.sf
  else if r = 19 then flagWord s.flags.of
  else 0

def machineRegs : List Reg := List.range 20

/-- A block-local register for the return address. -/
def scratch : Reg := 20

def var (r : RegId) : Expr Reg := .var r.toNat

def assignFlags (cf zf sf of : Expr Reg) (next : Code) : Code :=
  .assign 16 cf (.assign 17 zf (.assign 18 sf (.assign 19 of next)))

def zero (w : Width) (e : Expr Reg) : Expr Reg := .cmp .eq w e (.lit 0)
def negative (w : Width) (e : Expr Reg) : Expr Reg := .cmp .slt w e (.lit 0)

def Alu.bin : Alu → Bin
  | .add => .add | .or => .bor | .and => .band | .sub | .cmp => .sub | .xor => .bxor

def Alu.assignFlags (op : Alu) (w : Width) (a b : Expr Reg) : Code → Code :=
  let result := .bin op.bin w a b
  let (carry, overflow) : Expr Reg × Expr Reg := match op with
    | .add => (.cmp .ult w result a, .bin .bxor 64 (.cmp .slt w result a) (negative w b))
    | .sub | .cmp => (.cmp .ult w a b, .bin .bxor 64 (.cmp .slt w a b) (negative w result))
    | _ => (.lit 0, .lit 0)
  Machine.assignFlags carry (zero w result) (negative w result) overflow

def Alu.code (op : Alu) (w : Width) (dst : RegId) (b : Expr Reg) (next : Code) : Code :=
  op.assignFlags w (var dst) b
    (if op = .cmp then next else .assign dst.toNat (.bin op.bin w (var dst) b) next)

def Shift.bin : Shift → Bin | .shl => .shl | .shr => .lshr | .sar => .ashr

def Shift.code (op : Shift) (w : Width) (dst : RegId) (count : Expr Reg) (next : Code) : Code :=
  let count := .bin .band w count (.lit (BitVec.ofNat 64 (w - 1)))
  let result := .bin op.bin w (var dst) count
  let keep (old : Reg) (new : Expr Reg) : Expr Reg := .select (zero w count) (.var old) new
  let lastOut := if op = .shl then .bin .sub w (.lit (BitVec.ofNat 64 w)) count
    else .bin .sub w count (.lit 1)
  let carry := .bin .band w (.bin .lshr w (var dst) lastOut) (.lit 1)
  Machine.assignFlags (keep 16 carry) (keep 17 (zero w result)) (keep 18 (negative w result))
    (keep 19 (.lit 2)) (.assign dst.toNat result next)

def Rot.bin : Rot → Bin | .rol => .rotl | .ror => .rotr

def Rot.code (op : Rot) (w : Width) (dst : RegId) (count : Expr Reg) (next : Code) : Code :=
  let count := .bin .band w count (.lit (BitVec.ofNat 64 (w - 1)))
  let result := .bin op.bin w (var dst) count
  let keep (old : Reg) (new : Expr Reg) : Expr Reg := .select (zero w count) (.var old) new
  let carry := match op with
    | .rol => .bin .band w result (.lit 1)
    | .ror => negative w result
  Machine.assignFlags (keep 16 carry) (.var 17) (.var 18) (keep 19 (.lit 2))
    (.assign dst.toNat result next)

def Ea.expr (ea : Ea) : Expr Reg :=
  .bin .add 64 (.bin .add 64
    (match ea.base with | some base => var base | none => .lit 0)
    (if ea.index = 4 then .lit 0 else .bin .shl 64 (var ea.index) (.lit (ea.scale.setWidth 64))))
    (.lit (ea.disp.signExtend 64))

def Cond.reads : Cond → List Reg
  | .o | .no => [19] | .b | .ae => [16] | .e | .ne => [17] | .s | .ns => [18]
  | .be | .a => [16, 17] | .l | .ge => [18, 19] | .le | .g => [17, 18, 19]

def flagSet (r : Reg) : Expr Reg := .cmp .ne 64 (.var r) (.lit 0)
def flagClear (r : Reg) : Expr Reg := .cmp .eq 64 (.var r) (.lit 0)

def Cond.expr : Cond → Expr Reg
  | .o => flagSet 19 | .no => flagClear 19
  | .b => flagSet 16 | .ae => flagClear 16
  | .e => flagSet 17 | .ne => flagClear 17
  | .s => flagSet 18 | .ns => flagClear 18
  | .be => .bin .bor 64 (.var 16) (.var 17)
  | .a => .cmp .eq 64 (.bin .bor 64 (.var 16) (.var 17)) (.lit 0)
  | .l => .cmp .ne 64 (.var 18) (.var 19)
  | .ge => .cmp .eq 64 (.var 18) (.var 19)
  | .le => .bin .bor 64 (.var 17) (.cmp .ne 64 (.var 18) (.var 19))
  | .g => .cmp .eq 64 (.bin .bor 64 (.var 17) (.cmp .ne 64 (.var 18) (.var 19))) (.lit 0)

def guardDefined (reads : List Reg) (next : Code) : Code :=
  reads.foldr (fun r tail => .guard (.cmp .eq 64 (.var r) (.lit 2)) .undefinedArithmetic tail) next

def addressExpr (base : RegId) (disp : BitVec 32) : Expr Reg :=
  .bin .add 64 (var base) (.lit (disp.signExtend 64))

/-- Lower one instruction to a NatIR block body. Labels are code addresses. A return publishes
its dynamic target followed by the complete register file. -/
def Instr.code (i : Instr) (next : Word) : Code :=
  let done : Code := .exit (.br next.toNat)
  let below : Expr Reg := .bin .sub 64 (var rsp) (.lit 8)
  let above : Expr Reg := .bin .add 64 (var rsp) (.lit 8)
  match i with
  | .mov size dst src => .assign dst.toNat (.cast .unsigned 64 size.width (var src)) done
  | .movImm32 dst imm => .assign dst.toNat (.lit (imm.setWidth 64)) done
  | .movImm64 dst imm => .assign dst.toNat (.lit imm) done
  | .movImmS dst imm => .assign dst.toNat (.lit (imm.signExtend 64)) done
  | .alu op size dst src => op.code size.width dst (var src) done
  | .aluImm op size dst imm => op.code size.width dst (.lit (imm.signExtend 64)) done
  | .test size lhs rhs => Alu.and.assignFlags size.width (var lhs) (var rhs) done
  | .imul size dst src =>
    let product := .bin .mul size.width (var dst) (var src)
    let overflow := .cmp .ne size.width (.bin .smulh size.width (var dst) (var src))
      (.bin .ashr size.width product (.lit (BitVec.ofNat 64 (size.width - 1))))
    Machine.assignFlags overflow (.lit 2) (.lit 2) overflow (.assign dst.toNat product done)
  | .shiftImm op size dst count => op.code size.width dst (.lit (count.setWidth 64)) done
  | .shiftCL op size dst => op.code size.width dst (var rcx) done
  | .rotImm op size dst count => op.code size.width dst (.lit (count.setWidth 64)) done
  | .rotCL op size dst => op.code size.width dst (var rcx) done
  | .lea size dst ea => .assign dst.toNat (.cast .unsigned 64 size.width ea.expr) done
  | .load size dst base disp => .load dst.toNat size.width (addressExpr base disp) done
  | .store size base disp src => .store size.width (addressExpr base disp) (var src) done
  | .push src => .store 64 below (var src) (.assign 4 below done)
  | .pop dst =>
    if dst = rsp then .load 4 64 (var rsp) done
    else .load dst.toNat 64 (var rsp) (.assign 4 above done)
  | .jcc cond rel => guardDefined cond.reads
      (.exit (.cbr cond.expr (branchTarget next rel).toNat next.toNat))
  | .jmp rel => .exit (.br (branchTarget next rel).toNat)
  | .call rel => .store 64 below (.lit next)
      (.assign 4 below (.exit (.br (branchTarget next rel).toNat)))
  | .ret => .load scratch 64 (var rsp)
      (.assign 4 above (.exit (.ret (.var scratch :: machineRegs.map .var))))

/-- The NatIR observation of a machine transition. -/
def Instr.observe (i : Instr) (before : State) : Except Fault State → Step
  | .error fault => .stop (.failed fault before.mem)
  | .ok s => match i with
    | .ret => .stop (.returned (s.rip :: machineRegs.map s.view) s.mem)
    | _ => .jump s.rip.toNat s.view s.mem

end NatIR.X64.Machine
