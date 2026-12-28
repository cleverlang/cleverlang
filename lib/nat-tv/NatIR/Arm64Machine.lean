import NatIR.Machine
import NatIR.Arm64

/-! Executable A64 machine-state semantics for the integer subset emitted by `lib/isa`.

Instruction words are 32-bit vectors whose layouts follow the encoders in
`lib/isa/src/arm64.clvr`. Execution follows the Arm pseudocode (`AddWithCarry`, `ShiftReg`,
`ConditionHolds`). `Instr.code` is the symbolic NatIR step, and `step_sound` proves that it
computes the same registers, stack pointer, flags, program counter, memory, and faults.

Alignment faults, permissions, and self-modifying-code visibility are outside the model. -/

namespace NatIR.Arm64.Machine

open NatIR.Machine

abbrev RegId := BitVec 5

inductive AddSub where
  | add | sub
  deriving DecidableEq, Repr

inductive Logic where
  | and | orr | eor | ands
  deriving DecidableEq, Repr

inductive Wide where
  | movn | movz | movk
  deriving DecidableEq, Repr

inductive Cond where
  | eq | ne | hs | lo | mi | pl | vs | vc | hi | ls | ge | lt | gt | le
  deriving DecidableEq, Repr

inductive Access where
  | byte | half | word | dword
  deriving DecidableEq, Repr

/-- `CMP`, `TST`, `MUL`, and register `MOV` are the `SUBS`, `ANDS`, `MADD`, and `ORR` forms
with a zero-register operand. Immediate shifts are the corresponding `UBFM`/`SBFM` aliases. -/
inductive Instr where
  | addSub (op : AddSub) (setFlags : Bool) (size : Size) (rd rn rm : RegId)
      (shift : Shift) (amount : BitVec 6)
  | addSubImm (op : AddSub) (setFlags : Bool) (size : Size) (rd rn : RegId)
      (imm12 : BitVec 12) (shift12 : Bool)
  | logic (op : Logic) (size : Size) (rd rn rm : RegId) (shift : Shift) (amount : BitVec 6)
  /-- `N:immr:imms` is kept as encoded. `bitmask` gives its value. -/
  | logicImm (op : Logic) (size : Size) (rd rn : RegId) (n : BitVec 1) (immr imms : BitVec 6)
  /-- `ROR Rd, Rs, #lsb` is the form with equal source registers. -/
  | extr (size : Size) (rd rn rm : RegId) (lsb : BitVec 6)
  | shiftReg (kind : Shift) (size : Size) (rd rn rm : RegId)
  | shiftImm (kind : Shift) (size : Size) (rd rn : RegId) (amount : BitVec 6)
  | madd (size : Size) (rd rn rm ra : RegId)
  | wide (op : Wide) (size : Size) (rd : RegId) (imm16 : BitVec 16) (hw : BitVec 2)
  | ldr (access : Access) (rt rn : RegId) (imm12 : BitVec 12)
  | str (access : Access) (rt rn : RegId) (imm12 : BitVec 12)
  | b (imm26 : BitVec 26)
  | bl (imm26 : BitVec 26)
  | bcond (cond : Cond) (imm19 : BitVec 19)
  | cbz (size : Size) (nonzero : Bool) (rt : RegId) (imm19 : BitVec 19)
  | ret (rn : RegId)
  deriving DecidableEq, Repr

def cmpReg (size : Size) (rn rm : RegId) : Instr := .addSub .sub true size 31 rn rm .lsl 0
def cmpImm (size : Size) (rn : RegId) (imm : BitVec 12) : Instr :=
  .addSubImm .sub true size 31 rn imm false
def mul (size : Size) (rd rn rm : RegId) : Instr := .madd size rd rn rm 31
def movReg (size : Size) (rd rm : RegId) : Instr := .logic .orr size rd 31 rm .lsl 0

/-! ### Encoding -/

def sizeBit : Size → BitVec 1 | .w => 0 | .x => 1
def boolBit : Bool → BitVec 1 | false => 0 | true => 1
def AddSub.bit : AddSub → BitVec 1 | .add => 0 | .sub => 1
def Logic.bits : Logic → BitVec 2 | .and => 0 | .orr => 1 | .eor => 2 | .ands => 3
def shiftBits : Shift → BitVec 2 | .lsl => 0 | .lsr => 1 | .asr => 2 | .ror => 3
def Wide.bits : Wide → BitVec 2 | .movn => 0 | .movz => 2 | .movk => 3
def Access.bits : Access → BitVec 2 | .byte => 0 | .half => 1 | .word => 2 | .dword => 3
def Access.width : Access → Width | .byte => 8 | .half => 16 | .word => 32 | .dword => 64
def Access.bytes : Access → Nat | .byte => 1 | .half => 2 | .word => 4 | .dword => 8
def Cond.bits : Cond → BitVec 4
  | .eq => 0 | .ne => 1 | .hs => 2 | .lo => 3 | .mi => 4 | .pl => 5 | .vs => 6 | .vc => 7
  | .hi => 8 | .ls => 9 | .ge => 10 | .lt => 11 | .gt => 12 | .le => 13

/-- Arm's `DecodeBitMasks` for a logical immediate. Bit `i` of the value is set when its position
in the element, rotated right by `R`, falls in the run of `S + 1` ones. -/
def bitmask (size : Size) (n : BitVec 1) (immr imms : BitVec 6) : Option Word :=
  let len := (n ++ ~~~imms).toNat.log2
  let esize := 2 ^ len
  let s := imms.toNat % esize
  let r := immr.toNat % esize
  if len = 0 ∨ s = esize - 1 ∨ (size = .w ∧ n = 1) then none
  else some ((List.range size.width).foldl
    (fun mask i => if (i + r) % esize ≤ s then mask ||| (1#64 <<< i) else mask) 0)

/-- Side conditions excluding reserved W-form fields and duplicate alias spellings. -/
def Instr.Valid : Instr → Prop
  | .addSub _ _ size _ _ _ shift amount => shift ≠ .ror ∧ amount.toNat < size.width
  | .logic _ size _ _ _ _ amount => amount.toNat < size.width
  | .logicImm _ size _ _ n immr imms => (bitmask size n immr imms).isSome = true
  | .extr size _ _ _ lsb => lsb.toNat < size.width
  | .shiftImm kind size _ _ amount =>
    kind ≠ .ror ∧ amount.toNat < size.width ∧ (kind = .lsl → amount ≠ 0)
  | .wide _ size _ _ hw => 16 * hw.toNat < size.width
  | _ => True

instance (i : Instr) : Decidable i.Valid := by
  cases i <;> unfold Instr.Valid <;> infer_instance

/-- The six-bit `imms` value selecting the top bit of the operand. -/
def topBit : Size → BitVec 6 | .w => 31 | .x => 63

/-- Instruction fields from the most significant bit down. -/
def layout : Instr → (n : Nat) × BitVec n
  | .addSub op s size rd rn rm shift amount =>
    ⟨_, (sizeBit size ++ op.bit ++ boolBit s ++ 0b01011#5 ++ shiftBits shift ++ 0#1) ++
      (rm ++ (amount ++ (rn ++ rd)))⟩
  | .addSubImm op s size rd rn imm sh =>
    ⟨_, (sizeBit size ++ op.bit ++ boolBit s ++ 0b100010#6 ++ boolBit sh) ++ (imm ++ (rn ++ rd))⟩
  | .logic op size rd rn rm shift amount =>
    ⟨_, (sizeBit size ++ op.bits ++ 0b01010#5 ++ shiftBits shift ++ 0#1) ++
      (rm ++ (amount ++ (rn ++ rd)))⟩
  | .logicImm op size rd rn n immr imms =>
    ⟨_, (sizeBit size ++ op.bits ++ 0b100100#6) ++ (n ++ (immr ++ (imms ++ (rn ++ rd))))⟩
  | .extr size rd rn rm lsb =>
    ⟨_, (sizeBit size ++ 0b00100111#8 ++ sizeBit size ++ 0#1) ++ (rm ++ (lsb ++ (rn ++ rd)))⟩
  | .shiftReg kind size rd rn rm =>
    ⟨_, (sizeBit size ++ 0b0011010110#10) ++ (rm ++ (0b0010#4 ++ (shiftBits kind ++ (rn ++ rd))))⟩
  | .shiftImm kind size rd rn amount =>
    let opc : BitVec 2 := if kind = .asr then 0 else 2
    let immr := if kind = .lsl then topBit size + 1 - amount else amount
    let imms := if kind = .lsl then topBit size - amount else topBit size
    ⟨_, (sizeBit size ++ opc ++ 0b100110#6 ++ sizeBit size) ++
      ((immr &&& topBit size) ++ (imms ++ (rn ++ rd)))⟩
  | .madd size rd rn rm ra =>
    ⟨_, (sizeBit size ++ 0b0011011000#10) ++ (rm ++ (0#1 ++ (ra ++ (rn ++ rd))))⟩
  | .wide op size rd imm hw =>
    ⟨_, (sizeBit size ++ op.bits ++ 0b100101#6) ++ (hw ++ (imm ++ rd))⟩
  | .ldr access rt rn imm => ⟨_, (access.bits ++ 0b11100101#8) ++ (imm ++ (rn ++ rt))⟩
  | .str access rt rn imm => ⟨_, (access.bits ++ 0b11100100#8) ++ (imm ++ (rn ++ rt))⟩
  | .b imm => ⟨_, 0b000101#6 ++ imm⟩
  | .bl imm => ⟨_, 0b100101#6 ++ imm⟩
  | .bcond cond imm => ⟨_, 0b01010100#8 ++ (imm ++ (0#1 ++ cond.bits))⟩
  | .cbz size nonzero rt imm =>
    ⟨_, (sizeBit size ++ 0b011010#6 ++ boolBit nonzero) ++ (imm ++ rt)⟩
  | .ret rn => ⟨_, 0b11010110#8 ++ (0b01011111000000#14 ++ (rn ++ 0#5))⟩

theorem layout_width (i : Instr) : (layout i).1 = 32 := by cases i <;> rfl

/-- The 32-bit instruction word. -/
def encode (i : Instr) : BitVec 32 := (layout i).2.cast (layout_width i)

/-! ### Decoding -/

def decodeSize (b : BitVec 1) : Size := if b = 0 then .w else .x
def decodeShift (b : BitVec 2) : Shift :=
  if b = 0 then .lsl else if b = 1 then .lsr else if b = 2 then .asr else .ror
def decodeLogic (b : BitVec 2) : Logic :=
  if b = 0 then .and else if b = 1 then .orr else if b = 2 then .eor else .ands
def decodeWide (b : BitVec 2) : Option Wide :=
  if b = 0 then some .movn else if b = 2 then some .movz else if b = 3 then some .movk else none
def decodeAccess (b : BitVec 2) : Access :=
  if b = 0 then .byte else if b = 1 then .half else if b = 2 then .word else .dword
def decodeCond (b : BitVec 4) : Option Cond :=
  if b = 0 then some .eq else if b = 1 then some .ne else if b = 2 then some .hs
  else if b = 3 then some .lo else if b = 4 then some .mi else if b = 5 then some .pl
  else if b = 6 then some .vs else if b = 7 then some .vc else if b = 8 then some .hi
  else if b = 9 then some .ls else if b = 10 then some .ge else if b = 11 then some .lt
  else if b = 12 then some .gt else if b = 13 then some .le else none

/-- The shift aliases of UBFM (`signed = false`) and SBFM. Other bitfield moves are rejected. -/
def decodeShiftImm (signed : Bool) (size : Size) (immr imms : BitVec 6) :
    Option (Shift × BitVec 6) :=
  if size.width ≤ immr.toNat ∨ size.width ≤ imms.toNat then none
  else if imms = topBit size then some (if signed then .asr else .lsr, immr)
  else if signed = false ∧ immr = imms + 1 then some (.lsl, topBit size - imms)
  else none

def rdField (w : BitVec n) : RegId := bits w 0 5
def rnField (w : BitVec n) : RegId := bits w 5 5
def rmField (w : BitVec n) : RegId := bits w 16 5
def imm6Field (w : BitVec n) : BitVec 6 := bits w 10 6
def imm12Field (w : BitVec n) : BitVec 12 := bits w 10 12
def sizeField (w : BitVec n) : Size := decodeSize (bits w 31 1)
def opField (w : BitVec n) : AddSub := if bits w 30 1 = 0 then .add else .sub

/-- Field decoding, stated for any width so that it applies directly to a `layout`. -/
def decodeFields {n : Nat} (w : BitVec n) : Option Instr :=
  if bits w 26 6 = 0b000101 then some (.b (bits w 0 26))
  else if bits w 26 6 = 0b100101 then some (.bl (bits w 0 26))
  else if bits w 24 8 = 0b01010100 then
    if bits w 4 1 = 0 then (decodeCond (bits w 0 4)).map (.bcond · (bits w 5 19)) else none
  else if bits w 25 6 = 0b011010 then
    some (.cbz (sizeField w) (bits w 24 1 = 1) (rdField w) (bits w 5 19))
  else if bits w 24 8 = 0b11010110 then
    if bits w 10 14 = 0b01011111000000 ∧ rdField w = 0 then some (.ret (rnField w)) else none
  else if bits w 24 6 = 0b111001 then
    if bits w 22 2 = 0 then
      some (.str (decodeAccess (bits w 30 2)) (rdField w) (rnField w) (imm12Field w))
    else if bits w 22 2 = 1 then
      some (.ldr (decodeAccess (bits w 30 2)) (rdField w) (rnField w) (imm12Field w))
    else none
  else if bits w 24 5 = 0b01011 then
    if bits w 21 1 = 1 ∨ bits w 22 2 = 3 ∨ (sizeField w).width ≤ (imm6Field w).toNat then none
    else some (.addSub (opField w) (bits w 29 1 = 1) (sizeField w) (rdField w) (rnField w)
      (rmField w) (decodeShift (bits w 22 2)) (imm6Field w))
  else if bits w 23 6 = 0b100010 then
    some (.addSubImm (opField w) (bits w 29 1 = 1) (sizeField w) (rdField w) (rnField w)
      (imm12Field w) (bits w 22 1 = 1))
  else if bits w 24 5 = 0b01010 then
    if bits w 21 1 = 1 ∨ (sizeField w).width ≤ (imm6Field w).toNat then none
    else some (.logic (decodeLogic (bits w 29 2)) (sizeField w) (rdField w) (rnField w)
      (rmField w) (decodeShift (bits w 22 2)) (imm6Field w))
  else if bits w 23 6 = 0b100100 then
    if (bitmask (sizeField w) (bits w 22 1) (bits w 16 6) (imm6Field w)).isSome then
      some (.logicImm (decodeLogic (bits w 29 2)) (sizeField w) (rdField w) (rnField w)
        (bits w 22 1) (bits w 16 6) (imm6Field w))
    else none
  else if bits w 23 8 = 0b00100111 then
    if bits w 22 1 ≠ bits w 31 1 ∨ bits w 21 1 = 1 ∨
        (sizeField w).width ≤ (imm6Field w).toNat then none
    else some (.extr (sizeField w) (rdField w) (rnField w) (rmField w) (imm6Field w))
  else if bits w 23 6 = 0b100101 then
    if (sizeField w).width ≤ 16 * (bits w 21 2).toNat then none
    else (decodeWide (bits w 29 2)).map
      (.wide · (sizeField w) (rdField w) (bits w 5 16) (bits w 21 2))
  else if bits w 23 6 = 0b100110 then
    if bits w 22 1 ≠ bits w 31 1 then none
    else if bits w 29 2 = 0 ∨ bits w 29 2 = 2 then
      (decodeShiftImm (bits w 29 2 = 0) (sizeField w) (bits w 16 6) (imm6Field w)).map
        fun (kind, amount) => .shiftImm kind (sizeField w) (rdField w) (rnField w) amount
    else none
  else if bits w 21 10 = 0b0011010110 then
    if bits w 12 4 = 0b0010 then
      some (.shiftReg (decodeShift (bits w 10 2)) (sizeField w) (rdField w) (rnField w) (rmField w))
    else none
  else if bits w 21 10 = 0b0011011000 then
    if bits w 15 1 = 0 then
      some (.madd (sizeField w) (rdField w) (rnField w) (rmField w) (bits w 10 5))
    else none
  else none

/-- Decode one A64 word. Every word outside the modeled subset yields `none`. -/
def decode (w : BitVec 32) : Option Instr := decodeFields w

/-! ### Machine state and execution -/

structure Flags where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving DecidableEq, Repr

structure State where
  x : Fin 31 → Word
  sp : Word
  pc : Word
  flags : Flags
  mem : Memory

/-- Register 31 reads as zero. -/
def State.readX (s : State) (r : RegId) : Word :=
  if h : r.toNat < 31 then s.x ⟨r.toNat, h⟩ else 0

/-- Register 31 denotes SP in address and ADD/SUB-immediate operands. -/
def State.readSP (s : State) (r : RegId) : Word :=
  if h : r.toNat < 31 then s.x ⟨r.toNat, h⟩ else s.sp

def State.writeX (s : State) (r : RegId) (v : Word) : State :=
  { s with x := fun q => if q.val = r.toNat then v else s.x q }

def State.writeSP (s : State) (r : RegId) (v : Word) : State :=
  if r = 31 then { s with sp := v } else s.writeX r v

/-- Arm's `AddWithCarry`, with flags computed from the unbounded integer sums. -/
def addWithCarry (a b : BitVec w) (carry : Bool) : BitVec w × Flags :=
  let unsignedSum := a.toNat + b.toNat + carry.toNat
  let signedSum := a.toInt + b.toInt + carry.toNat
  let result := BitVec.ofNat w unsignedSum
  (result, ⟨result.msb, result == 0, result.toNat != unsignedSum, result.toInt != signedSum⟩)

def AddSub.exec (op : AddSub) (a b : BitVec w) : BitVec w × Flags :=
  match op with
  | .add => addWithCarry a b false
  | .sub => addWithCarry a (~~~b) true

def Logic.exec (op : Logic) (a b : BitVec w) : BitVec w :=
  match op with
  | .and | .ands => a &&& b
  | .orr => a ||| b
  | .eor => a ^^^ b

def shiftValue (kind : Shift) (a : BitVec w) (amount : Nat) : BitVec w :=
  match kind with
  | .lsl => a <<< amount
  | .lsr => a >>> amount
  | .asr => a.sshiftRight amount
  | .ror => a.rotateRight amount

/-- Arm's `ConditionHolds`. -/
def Cond.holds (cond : Cond) (f : Flags) : Bool :=
  match cond with
  | .eq => f.z | .ne => !f.z | .hs => f.c | .lo => !f.c
  | .mi => f.n | .pl => !f.n | .vs => f.v | .vc => !f.v
  | .hi => f.c && !f.z | .ls => !(f.c && !f.z)
  | .ge => f.n == f.v | .lt => f.n != f.v
  | .gt => !f.z && f.n == f.v | .le => !(!f.z && f.n == f.v)

/-- Branch immediates are signed word offsets from the address of the branch. -/
def branchTarget (pc : Word) (imm : BitVec n) : Word := pc + (imm.signExtend 64 <<< 2)

def immValue (imm12 : BitVec 12) (shift12 : Bool) : Word :=
  if shift12 then imm12.setWidth 64 <<< 12 else imm12.setWidth 64

def address (s : State) (rn : RegId) (imm : BitVec 12) (access : Access) : Word :=
  s.readSP rn + BitVec.ofNat 64 (imm.toNat * access.bytes)

def State.next (s : State) : State := { s with pc := s.pc + 4 }

/-- Execute a decoded instruction. An out-of-bounds data access is precise. -/
def exec (i : Instr) (s : State) : Except Fault State :=
  match i with
  | .addSub op setFlags size rd rn rm shift amount =>
    let a := (s.readX rn).setWidth size.width
    let b := shiftValue shift ((s.readX rm).setWidth size.width) amount.toNat
    let (result, flags) := op.exec a b
    let s' := if setFlags then { s with flags } else s
    .ok (s'.writeX rd (result.setWidth 64)).next
  | .addSubImm op setFlags size rd rn imm shift12 =>
    let a := (s.readSP rn).setWidth size.width
    let (result, flags) := op.exec a ((immValue imm shift12).setWidth size.width)
    if setFlags then .ok ({ s with flags }.writeX rd (result.setWidth 64)).next
    else .ok (s.writeSP rd (result.setWidth 64)).next
  | .logic op size rd rn rm shift amount =>
    let a := (s.readX rn).setWidth size.width
    let b := shiftValue shift ((s.readX rm).setWidth size.width) amount.toNat
    let result := op.exec a b
    let s' := if op = .ands then
        { s with flags := ⟨result.msb, result == 0, false, false⟩ } else s
    .ok (s'.writeX rd (result.setWidth 64)).next
  | .logicImm op size rd rn n immr imms =>
    let mask := (bitmask size n immr imms).getD 0
    let result := op.exec ((s.readX rn).setWidth size.width) (mask.setWidth size.width)
    if op = .ands then
      .ok ({ s with flags := ⟨result.msb, result == 0, false, false⟩ }.writeX rd
        (result.setWidth 64)).next
    else .ok (s.writeSP rd (result.setWidth 64)).next
  | .extr size rd rn rm lsb =>
    let pair := (s.readX rn).setWidth size.width ++ (s.readX rm).setWidth size.width
    .ok (s.writeX rd ((bits pair (lsb.toNat % size.width) size.width).setWidth 64)).next
  | .shiftReg kind size rd rn rm =>
    let amount := ((s.readX rm).setWidth size.width).toNat % size.width
    let result := shiftValue kind ((s.readX rn).setWidth size.width) amount
    .ok (s.writeX rd (result.setWidth 64)).next
  | .shiftImm kind size rd rn amount =>
    let result := shiftValue kind ((s.readX rn).setWidth size.width) amount.toNat
    .ok (s.writeX rd (result.setWidth 64)).next
  | .madd size rd rn rm ra =>
    let product := (s.readX rn).setWidth size.width * (s.readX rm).setWidth size.width
    .ok (s.writeX rd (((s.readX ra).setWidth size.width + product).setWidth 64)).next
  | .wide op size rd imm hw =>
    let lane := imm.setWidth 64 <<< (16 * hw.toNat)
    let value := match op with
      | .movz => lane
      | .movn => ~~~lane
      | .movk => (s.readX rd &&& ~~~(0xffff#64 <<< (16 * hw.toNat))) ||| lane
    .ok (s.writeX rd (narrow size.width value)).next
  | .ldr access rt rn imm =>
    match s.mem.load access.width (address s rn imm access) with
    | some value => .ok (s.writeX rt value).next
    | none => .error .bounds
  | .str access rt rn imm =>
    match s.mem.store access.width (address s rn imm access) (s.readX rt) with
    | some mem => .ok { s with mem }.next
    | none => .error .bounds
  | .b imm => .ok { s with pc := branchTarget s.pc imm }
  | .bl imm => .ok { s.writeX 30 (s.pc + 4) with pc := branchTarget s.pc imm }
  | .bcond cond imm =>
    .ok { s with pc := if cond.holds s.flags then branchTarget s.pc imm else s.pc + 4 }
  | .cbz size nonzero rt imm =>
    let zero := (s.readX rt).setWidth size.width == 0
    .ok { s with pc := if zero != nonzero then branchTarget s.pc imm else s.pc + 4 }
  | .ret rn => .ok { s with pc := s.readX rn }

/-- Little-endian fetch from the same byte memory used by data accesses. -/
def fetch (mem : Memory) (pc : Word) : Option (BitVec 32) :=
  match fetchBytes mem pc 4 with
  | [b0, b1, b2, b3] => some (b3 ++ (b2 ++ (b1 ++ b0)))
  | _ => none

/-- One machine step: fetch, decode, execute. Unmodeled words do not step. -/
def step (s : State) : Option (Except Fault State) := do
  let word ← fetch s.mem s.pc
  let i ← decode word
  pure (exec i s)

/-! ### The corresponding symbolic NatIR step -/

/-- NatIR registers 0..30 are X0..X30, 31 is SP, and 32..35 are N, Z, C, and V. -/
def State.view (s : State) : Regs := fun r =>
  if h : r < 31 then s.x ⟨r, h⟩
  else if r = 31 then s.sp
  else if r = 32 then bit s.flags.n
  else if r = 33 then bit s.flags.z
  else if r = 34 then bit s.flags.c
  else if r = 35 then bit s.flags.v
  else 0

def machineRegs : List Reg := List.range 36

/-- A block-local register for load results targeting XZR. -/
def scratch : Reg := 36

def regX (r : RegId) : Expr Reg := if r = 31 then .lit 0 else .var r.toNat
def regSP (r : RegId) : Expr Reg := .var r.toNat
def assignX (r : RegId) (value : Expr Reg) (next : Code) : Code :=
  if r = 31 then next else .assign r.toNat value next

def AddSub.bin : AddSub → Bin | .add => .add | .sub => .sub
def Logic.bin : Logic → Bin | .and | .ands => .band | .orr => .bor | .eor => .bxor

def assignFlags (n z c v : Expr Reg) (next : Code) : Code :=
  .assign 32 n (.assign 33 z (.assign 34 c (.assign 35 v next)))

def AddSub.assignFlags (op : AddSub) (w : Width) (a b : Expr Reg) : Code → Code :=
  let result := .bin op.bin w a b
  let negative : Expr Reg := .cmp .slt w result (.lit 0)
  let (carry, overflow) : Expr Reg × Expr Reg := match op with
    | .add => (.cmp .ult w result a,
        .bin .bxor 64 (.cmp .slt w result a) (.cmp .slt w b (.lit 0)))
    | .sub => (.cmp .uge w a b, .bin .bxor 64 (.cmp .slt w a b) negative)
  Machine.assignFlags negative (.cmp .eq w result (.lit 0)) carry overflow

def shiftedExpr (w : Width) (kind : Shift) (r : RegId) (amount : BitVec 6) : Expr Reg :=
  .bin kind.bin w (regX r) (.lit (amount.setWidth 64))

def flagSet (r : Reg) : Expr Reg := .cmp .ne 64 (.var r) (.lit 0)
def flagClear (r : Reg) : Expr Reg := .cmp .eq 64 (.var r) (.lit 0)

def Cond.expr : Cond → Expr Reg
  | .eq => flagSet 33 | .ne => flagClear 33
  | .hs => flagSet 34 | .lo => flagClear 34
  | .mi => flagSet 32 | .pl => flagClear 32
  | .vs => flagSet 35 | .vc => flagClear 35
  | .hi => .bin .band 64 (flagSet 34) (flagClear 33)
  | .ls => .bin .bor 64 (flagClear 34) (flagSet 33)
  | .ge => .cmp .eq 64 (.var 32) (.var 35)
  | .lt => .cmp .ne 64 (.var 32) (.var 35)
  | .gt => .bin .band 64 (flagClear 33) (.cmp .eq 64 (.var 32) (.var 35))
  | .le => .bin .bor 64 (flagSet 33) (.cmp .ne 64 (.var 32) (.var 35))

def addressExpr (rn : RegId) (imm : BitVec 12) (access : Access) : Expr Reg :=
  .bin .add 64 (regSP rn) (.lit (BitVec.ofNat 64 (imm.toNat * access.bytes)))

/-- Lower one instruction at `pc` to a NatIR block body. Labels are code addresses. A return
publishes its dynamic target followed by the complete register file. -/
def Instr.code (i : Instr) (pc : Word) : Code :=
  let next : Code := .exit (.br (pc + 4).toNat)
  let target {n : Nat} (imm : BitVec n) := (branchTarget pc imm).toNat
  match i with
  | .addSub op setFlags size rd rn rm shift amount =>
    let a := regX rn
    let b := shiftedExpr size.width shift rm amount
    let write := assignX rd (.bin op.bin size.width a b) next
    if setFlags then op.assignFlags size.width a b write else write
  | .addSubImm op setFlags size rd rn imm shift12 =>
    let a := regSP rn
    let b := .lit (immValue imm shift12)
    let value := .bin op.bin size.width a b
    if setFlags then op.assignFlags size.width a b (assignX rd value next)
    else .assign rd.toNat value next
  | .logic op size rd rn rm shift amount =>
    let value := .bin op.bin size.width (regX rn) (shiftedExpr size.width shift rm amount)
    let write := assignX rd value next
    if op = .ands then
      Machine.assignFlags (.cmp .slt size.width value (.lit 0))
        (.cmp .eq size.width value (.lit 0)) (.lit 0) (.lit 0) write
    else write
  | .logicImm op size rd rn n immr imms =>
    let value := .bin op.bin size.width (regX rn) (.lit ((bitmask size n immr imms).getD 0))
    if op = .ands then
      Machine.assignFlags (.cmp .slt size.width value (.lit 0))
        (.cmp .eq size.width value (.lit 0)) (.lit 0) (.lit 0) (assignX rd value next)
    else .assign rd.toNat value next
  | .extr size rd rn rm lsb =>
    let amount := lsb.toNat % size.width
    assignX rd (.bin .bor size.width
      (.bin .shl size.width (regX rn) (.lit (BitVec.ofNat 64 (size.width - amount))))
      (.bin .lshr size.width (regX rm) (.lit (BitVec.ofNat 64 amount)))) next
  | .shiftReg kind size rd rn rm =>
    let amount := .bin .band size.width (regX rm) (.lit (BitVec.ofNat 64 (size.width - 1)))
    assignX rd (.bin kind.bin size.width (regX rn) amount) next
  | .shiftImm kind size rd rn amount => assignX rd (shiftedExpr size.width kind rn amount) next
  | .madd size rd rn rm ra =>
    assignX rd (.bin .add size.width (regX ra)
      (.bin .mul size.width (regX rn) (regX rm))) next
  | .wide op size rd imm hw =>
    let lane := imm.setWidth 64 <<< (16 * hw.toNat)
    let mask := ~~~(0xffff#64 <<< (16 * hw.toNat))
    assignX rd (match op with
      | .movz => .lit (narrow size.width lane)
      | .movn => .lit (narrow size.width (~~~lane))
      | .movk => .bin .bor size.width (.bin .band size.width (regX rd) (.lit mask)) (.lit lane))
      next
  | .ldr access rt rn imm =>
    .load (if rt = 31 then scratch else rt.toNat) access.width (addressExpr rn imm access) next
  | .str access rt rn imm =>
    .store access.width (addressExpr rn imm access) (regX rt) next
  | .b imm => .exit (.br (target imm))
  | .bl imm => .assign 30 (.lit (pc + 4)) (.exit (.br (target imm)))
  | .bcond cond imm => .exit (.cbr cond.expr (target imm) (pc + 4).toNat)
  | .cbz size nonzero rt imm =>
    .exit (.cbr (.cmp (if nonzero then .ne else .eq) size.width (regX rt) (.lit 0))
      (target imm) (pc + 4).toNat)
  | .ret rn => .exit (.ret (regX rn :: machineRegs.map .var))

/-- The NatIR observation of a machine transition. -/
def Instr.observe (i : Instr) (before : State) : Except Fault State → Step
  | .error fault => .stop (.failed fault before.mem)
  | .ok s => match i with
    | .ret _ => .stop (.returned (s.pc :: machineRegs.map s.view) s.mem)
    | _ => .jump s.pc.toNat s.view s.mem

end NatIR.Arm64.Machine
