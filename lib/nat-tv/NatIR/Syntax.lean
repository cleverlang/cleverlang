import Std

namespace NatIR

abbrev Word := BitVec 64
abbrev Width := Nat
abbrev Reg := Nat
abbrev Label := Nat

inductive Bin where
  | add | sub | mul | udiv | sdiv | urem | srem | band | bor | bxor
  | shl | lshr | ashr | rotr | rotl | umulh | smulh | umin | umax
  deriving DecidableEq, Repr

inductive Cmp where
  | eq | ne | ult | ule | ugt | uge | slt | sle | sgt | sge
  deriving DecidableEq, Repr

inductive Cast where
  | unsigned | signed
  deriving DecidableEq, Repr

/-- Pure expressions over SSA registers, or over symbolic inputs and load results. -/
inductive Expr (α : Type) where
  | var (reg : α)
  | lit (value : Word)
  | param (width : Width) (index : Nat)
  | global (index : Nat)
  | slot (index : Nat)
  | bin (op : Bin) (width : Width) (lhs rhs : Expr α)
  | cmp (op : Cmp) (operandWidth : Width) (lhs rhs : Expr α)
  | bswap (width : Width) (arg : Expr α)
  | cast (kind : Cast) (srcWidth dstWidth : Width) (arg : Expr α)
  | select (cond yes no : Expr α)
  deriving DecidableEq, Repr

inductive Fault where
  | trap (code : Nat)
  | undefinedArithmetic | bounds | badCFG
  deriving DecidableEq, Repr

inductive Exit (α : Type) where
  | ret (values : List (Expr α))
  | br (target : Label)
  | cbr (cond : Expr α) (yes no : Label)
  | trap (code : Nat)
  deriving DecidableEq, Repr

inductive Code where
  | exit (term : Exit Reg)
  | assign (dst : Reg) (rhs : Expr Reg) (next : Code)
  | load (dst : Reg) (width : Width) (address : Expr Reg) (next : Code)
  | store (width : Width) (address value : Expr Reg) (next : Code)
  /-- Continue if the condition is zero. Also used for unspecified arithmetic cases. -/
  | guard (cond : Expr Reg) (fault : Fault) (next : Code)
  deriving Repr

structure Phi where
  dst : Reg
  width : Width
  incoming : List (Label × Reg)
  deriving DecidableEq, Repr

structure Block where
  phis : List Phi
  code : Code
  deriving Repr

structure Signature where
  args : List Width
  results : List Width
  deriving DecidableEq, Repr

structure Function where
  signature : Signature
  entry : Label
  blocks : List (Label × Block)
  deriving Repr

namespace Expr

def regs : Expr Reg → List Reg
  | .var r => [r]
  | .lit _ | .param .. | .global _ | .slot _ => []
  | .bin _ _ a b | .cmp _ _ a b => a.regs ++ b.regs
  | .bswap _ a | .cast _ _ _ a => a.regs
  | .select c y n => c.regs ++ y.regs ++ n.regs

end Expr

def Exit.regs : Exit Reg → List Reg
  | .ret vs => vs.flatMap Expr.regs
  | .cbr c .. => c.regs
  | .br _ | .trap _ => []

def Code.external (locals : List Reg) : Code → List Reg
  | .exit term => term.regs.filter (!locals.contains ·)
  | .assign dst rhs next => rhs.regs.filter (!locals.contains ·) ++ next.external (dst :: locals)
  | .load dst _ addr next => addr.regs.filter (!locals.contains ·) ++ next.external (dst :: locals)
  | .store _ addr val next =>
    (addr.regs ++ val.regs).filter (!locals.contains ·) ++ next.external locals
  | .guard cond _ next => cond.regs.filter (!locals.contains ·) ++ next.external locals

/-- SSA registers whose value may be read across a block boundary. -/
def Function.carry (f : Function) : List Reg :=
  (f.blocks.flatMap fun (_, block) =>
    (block.phis.flatMap fun phi => phi.incoming.map Prod.snd) ++
    block.code.external (block.phis.map Phi.dst)).eraseDups

end NatIR
