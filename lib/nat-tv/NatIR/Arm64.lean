import NatIR.Soundness

namespace NatIR.Arm64

inductive Size where
  | w | x
  deriving DecidableEq, Repr

def Size.width : Size → Width
  | .w => 32
  | .x => 64

inductive Alu where
  | add | sub | eor | orr | and | lsl | lsr | ror
  deriving DecidableEq, Repr

def Alu.bin : Alu → Bin
  | .add => .add | .sub => .sub
  | .eor => .bxor | .orr => .bor | .and => .band
  | .lsl => .shl | .lsr => .lshr | .ror => .rotr

inductive Operand where
  | reg (index : Nat)
  | imm (value : Word)
  deriving DecidableEq, Repr

inductive Instr where
  | alu (op : Alu) (size : Size) (dst lhs : Nat) (rhs : Operand)
  | mov (size : Size) (dst : Nat) (src : Operand)
  | movz (size : Size) (dst imm16 shift : Nat)
  | movk (size : Size) (dst imm16 shift : Nat)
  | ret
  deriving DecidableEq, Repr

abbrev Program := List Instr

/-- This register-only ABI fragment permits the caller-saved registers x0..x17 and XZR/WZR. -/
def usable (reg : Nat) : Bool := reg < 18 || reg == 31

def read (reg : Nat) : Expr Reg := if reg == 31 then .lit 0 else .var reg

def Operand.expr : Operand → Option (Expr Reg)
  | .reg r => if usable r then some (read r) else none
  | .imm v => some (.lit v)

def Alu.checkRhs (op : Alu) (size : Size) (rhs : Operand) : Bool :=
  match op, rhs with
  | .lsl, .imm value | .lsr, .imm value | .ror, .imm value => value.toNat < size.width
  | .lsl, _ | .lsr, _ | .ror, _ => false
  | .add, .imm value | .sub, .imm value => value.toNat < 4096
  | _, _ => true

def write (dst : Nat) (value : Expr Reg) (next : Code) : Option Code :=
  if !usable dst then none
  else if dst == 31 then some next
  else some (.assign dst value next)

def wideLane (size : Size) (imm shift : Nat) : Bool :=
  imm < 65536 && shift % 16 == 0 && shift < size.width

/-- MOVK clears the destination halfword and inserts the new one. A W write clears
the upper 32 bits, including when the preceding instruction wrote an X register. -/
def Instr.prepend (next : Code) : Instr → Option Code
  | .alu op size dst lhs rhs => do
    if !usable lhs || !op.checkRhs size rhs then none
    else write dst (.bin op.bin size.width (read lhs) (← rhs.expr)) next
  | .mov size dst src => do
    let value ← src.expr
    write dst (if size.width == 64 then value else .cast .unsigned 64 32 value) next
  | .movz size dst imm shift =>
    if wideLane size imm shift then
      write dst (.lit (narrow size.width (BitVec.ofNat 64 (imm <<< shift)))) next
    else none
  | .movk size dst imm shift =>
    if wideLane size imm shift then
      let mask := ~~~(BitVec.ofNat 64 (65535 <<< shift))
      let part := BitVec.ofNat 64 (imm <<< shift)
      write dst (.bin .bor size.width (.bin .band size.width (read dst) (.lit mask)) (.lit part)) next
    else none
  | .ret => none

def Program.code (resultCount : Nat) : Program → Option Code
  | [.ret] => some (.exit (.ret ((List.range resultCount).map read)))
  | [] => none
  | instr :: rest => (code resultCount rest).bind instr.prepend

def supportedSignature (sig : Signature) : Bool :=
  sig.args.length ≤ 8 && sig.results.length ≤ 16 &&
    (sig.args ++ sig.results).all (fun w => w == 32 || w == 64)

/-- The NatIR internal scalar ABI uses x0..x7 for arguments, and x0..x15 for results.
The caller-saved scratch registers start with arbitrary values. -/
def argSubst (sig : Signature) : Subst := fun reg =>
  match sig.args[reg]? with
  | some width => .param width reg
  | none => .var (.incoming reg)

def Program.run (p : Program) (sig : Signature) (input : Inputs) (scratch : Regs)
    (mem : Memory) : Outcome :=
  match p.code sig.results.length with
  | none => .failed .badCFG mem
  | some code =>
    let initial := (argSubst sig).eval input scratch
    (code.run input [] initial initial mem).resume (fun _ _ after => .failed .badCFG after)

def Program.symbolic (p : Program) (sig : Signature) : Option Flow :=
  match p.code sig.results.length with
  | none => none
  | some code =>
    match code.symbolize [] (argSubst sig) with
    | .exit (.ret results) => some (.ret results)
    | _ => none

def LoweringEquiv (f : Function) (p : Program) : Prop :=
  ∀ extra input scratch mem, f.run (1 + extra) input mem = p.run f.signature input scratch mem

def validateArm64 (f : Function) (p : Program) : Bool :=
  supportedSignature f.signature &&
    match f.replay 1, p.symbolic f.signature with
    | some source, some target => decide (source = target)
    | _, _ => false

theorem arm64_symbolic_sound (p : Program) (sig : Signature) (input : Inputs)
    (scratch : Regs) (mem : Memory) {flow : Flow} (h : p.symbolic sig = some flow) :
    p.run sig input scratch mem = flow.run input scratch mem := by
  unfold Program.symbolic at h
  unfold Program.run
  cases hc : p.code sig.results.length with
  | none => simp [hc] at h
  | some code =>
    have hrun := code.run_symbolize input [] scratch ((argSubst sig).eval input scratch)
      ((argSubst sig).eval input scratch) (fun _ => 0) mem (argSubst sig) (fun _ => rfl)
    simp only [hc] at h
    change (code.run input [] _ _ mem).resume (fun _ _ after => .failed .badCFG after) = _
    split at h
    · rename_i values ht
      simp only [Option.some.injEq] at h
      subst flow
      rw [← hrun, ht]
      rfl
    · contradiction

theorem validate_arm64_sound {f : Function} {p : Program} (accepted : validateArm64 f p = true) :
    LoweringEquiv f p := by
  have h := (Bool.and_eq_true_iff.mp accepted).2
  split at h
  · rename_i source target hs ht
    have e := of_decide_eq_true h
    subst target
    intro extra input scratch mem
    have run := f.replay_sound input scratch mem 1 hs
    have terminal : (f.run 1 input mem).final := run.symm ▸ source.run_final input scratch mem
    have stable : f.run (1 + extra) input mem = f.run 1 input mem :=
      runCFG_stable _ _ 1 extra f.entry none (fun _ => 0) mem terminal
    exact stable.trans (run.trans (arm64_symbolic_sound p f.signature input scratch mem ht).symm)
  · contradiction

end NatIR.Arm64
