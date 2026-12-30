import NatIR.Syntax

namespace NatIR

def narrow (w : Width) (x : Word) : Word := (x.setWidth w).setWidth 64

def Bin.eval (op : Bin) (w : Width) (x y : Word) : Word :=
  let a := x.setWidth w
  let b := y.setWidth w
  let result : BitVec w := match op with
    | .add => a + b
    | .sub => a - b
    | .mul => a * b
    | .udiv => a / b
    | .sdiv => a.sdiv b
    | .urem => a % b
    | .srem => a.srem b
    | .band => a &&& b
    | .bor => a ||| b
    | .bxor => a ^^^ b
    | .shl => a <<< b.toNat
    | .lshr => a >>> b.toNat
    | .ashr => a.sshiftRight b.toNat
    | .rotr => a.rotateRight b.toNat
    | .rotl => a.rotateLeft b.toNat
    | .umulh => BitVec.ofNat w ((a.toNat * b.toNat) >>> w)
    | .smulh => BitVec.ofInt w (a.toInt * b.toInt / (2 : Int)^w)
    | .umin => if a.ult b then a else b
    | .umax => if a.ult b then b else a
  result.setWidth 64

def Cmp.eval (op : Cmp) (w : Width) (x y : Word) : Word :=
  let a := x.setWidth w
  let b := y.setWidth w
  (BitVec.ofBool (match op with
    | .eq => a == b
    | .ne => a != b
    | .ult => a.ult b
    | .ule => a.ule b
    | .ugt => b.ult a
    | .uge => b.ule a
    | .slt => a.slt b
    | .sle => a.sle b
    | .sgt => b.slt a
    | .sge => b.sle a)).setWidth 64

def Cast.eval (kind : Cast) (src dst : Width) (x : Word) : Word :=
  match kind with
  | .unsigned => narrow dst (narrow src x)
  | .signed => ((x.setWidth src).signExtend dst).setWidth 64

def byteCount (w : Width) : Nat := max 1 (w / 8)

def swapBytes (w : Width) (x : Word) : Word :=
  narrow w ((List.range (byteCount w)).foldl (fun acc i =>
    (acc <<< 8) ||| ((x >>> (i * 8)) &&& 255)) 0)

structure Inputs where
  args : Nat → Word
  globals : Nat → Word
  slots : Nat → Word

def Expr.eval (input : Inputs) (vars : α → Word) : Expr α → Word
  | .var v => vars v
  | .lit x => x
  | .param w i => narrow w (input.args i)
  | .global i => input.globals i
  | .slot i => input.slots i
  | .bin op w a b => op.eval w (a.eval input vars) (b.eval input vars)
  | .cmp op w a b => op.eval w (a.eval input vars) (b.eval input vars)
  | .bswap w a => swapBytes w (a.eval input vars)
  | .cast k s d a => k.eval s d (a.eval input vars)
  | .select c y n => if c.eval input vars != 0 then y.eval input vars else n.eval input vars

abbrev Memory := Array (BitVec 8)

/-- Little-endian scalar load from the flat, bounded byte memory. -/
def Memory.load (mem : Memory) (w : Width) (addr : Word) : Option Word :=
  let start := addr.toNat
  if start + byteCount w ≤ mem.size then
    some (narrow w ((List.range (byteCount w)).foldl (fun acc i =>
      acc ||| (mem[start + i]!.setWidth 64 <<< (8 * i))) 0))
  else none

/-- Bounds are checked before any bytes are written. -/
def Memory.store (mem : Memory) (w : Width) (addr value : Word) : Option Memory :=
  let start := addr.toNat
  if start + byteCount w ≤ mem.size then
    some ((List.range (byteCount w)).foldl (fun bytes i =>
      bytes.set! (start + i) ((value >>> (8 * i)).setWidth 8)) mem)
  else none

abbrev Regs := Reg → Word

def Regs.set (regs : Regs) (id : Reg) (v : Word) : Regs :=
  fun r => if r == id then v else regs r

def Regs.publish (regs : Regs) (carry : List Reg) (id : Reg) (v : Word) : Regs :=
  if carry.contains id then regs.set id v else regs

inductive Outcome where
  | returned (results : List Word) (memory : Memory)
  | failed (fault : Fault) (memory : Memory)
  | outOfFuel (memory : Memory)
  deriving DecidableEq, Repr

inductive Step where
  | stop (outcome : Outcome)
  | jump (target : Label) (outgoing : Regs) (memory : Memory)

def Exit.run (term : Exit α) (input : Inputs) (vars : α → Word)
    (outgoing : Regs) (mem : Memory) : Step :=
  match term with
  | .ret vs => .stop (.returned (vs.map (Expr.eval input vars)) mem)
  | .br target => .jump target outgoing mem
  | .cbr cond yes no => .jump (if cond.eval input vars != 0 then yes else no) outgoing mem
  | .trap code => .stop (.failed (.trap code) mem)

/-- One operational block step, with separate local and carried register files. -/
def Code.run (input : Inputs) (carry : List Reg) (localRegs outgoing : Regs)
    (mem : Memory) : Code → Step
  | .exit term => term.run input localRegs outgoing mem
  | .assign dst rhs next =>
    let v := rhs.eval input localRegs
    next.run input carry (localRegs.set dst v) (outgoing.publish carry dst v) mem
  | .load dst w addr next =>
    match mem.load w (addr.eval input localRegs) with
    | some v => next.run input carry (localRegs.set dst v) (outgoing.publish carry dst v) mem
    | none => .stop (.failed .bounds mem)
  | .store w addr val next =>
    match mem.store w (addr.eval input localRegs) (val.eval input localRegs) with
    | some mem' => next.run input carry localRegs outgoing mem'
    | none => .stop (.failed .bounds mem)
  | .guard cond fault next =>
    if cond.eval input localRegs != 0 then .stop (.failed fault mem)
    else next.run input carry localRegs outgoing mem

def applyPhisFrom (pred : Option Label) (incoming regs : Regs) : List Phi → Option Regs
  | [] => some regs
  | phi :: rest =>
    match pred with
    | none => none
    | some label =>
      match phi.incoming.find? (fun edge => edge.1 == label) with
      | none => none
      | some (_, value) =>
        applyPhisFrom pred incoming (regs.set phi.dst (narrow phi.width (incoming value))) rest

/-- The phi list is evaluated against the same predecessor register file. -/
def applyPhis (phis : List Phi) (pred : Option Label) (incoming : Regs) : Option Regs :=
  applyPhisFrom pred incoming incoming phis

/-- Fuel counts block entries, so equality at all fuel bounds also covers looping CFGs. -/
def runCFG (blocks : List (Label × (List Phi × α))) (step : α → Regs → Memory → Step) :
    Nat → Label → Option Label → Regs → Memory → Outcome
  | 0, _, _, _, mem => .outOfFuel mem
  | fuel + 1, label, pred, incoming, mem =>
    match blocks.find? (fun (b, _) => b == label) with
    | none => .failed .badCFG mem
    | some (_, phis, body) =>
      match applyPhis phis pred incoming with
      | none => .failed .badCFG mem
      | some regs =>
        match step body regs mem with
        | .stop result => result
        | .jump target outgoing mem' => runCFG blocks step fuel target (some label) outgoing mem'

def Function.run (f : Function) (fuel : Nat) (input : Inputs) (mem : Memory) : Outcome :=
  runCFG (f.blocks.map fun (label, block) => (label, block.phis, block.code))
    (fun code regs mem => code.run input f.carry regs regs mem)
    fuel f.entry none (fun _ => 0) mem

def PrefixEquiv (pre post : Function) : Prop :=
  pre.signature = post.signature ∧
  ∀ fuel input mem, pre.run fuel input mem = post.run fuel input mem

def Outcome.final : Outcome → Prop
  | .outOfFuel _ => False
  | _ => True

def Function.observes (f : Function) (input : Inputs) (mem : Memory) (outcome : Outcome) : Prop :=
  outcome.final ∧ ∃ fuel, f.run fuel input mem = outcome

/-- Matching terminal observations, allowing a different count of internal CFG steps. -/
def SemEquiv (pre post : Function) : Prop :=
  pre.signature = post.signature ∧
  ∀ input mem outcome, pre.observes input mem outcome ↔ post.observes input mem outcome

end NatIR
