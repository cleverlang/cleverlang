import NatIR.Semantics

namespace NatIR

def Bin.commutative : Bin → Bool
  | .add | .mul | .band | .bor | .bxor | .umulh | .smulh => true
  | _ => false

def Cmp.swap : Cmp → Cmp
  | .eq => .eq | .ne => .ne
  | .ult => .ugt | .ule => .uge | .ugt => .ult | .uge => .ule
  | .slt => .sgt | .sle => .sge | .sgt => .slt | .sge => .sle

def Expr.literal : Expr α → Option Word
  | .lit x => some x
  | _ => none

/-- Canonicalize operations with a literal on the right. -/
def normBinRight (op : Bin) (w : Width) (a : Expr α) (b : Word) : Expr α :=
  let shift := (b.setWidth w).toNat
  if op = .shl ∧ shift < 64 then .bin .mul w a (.lit (BitVec.ofNat 64 (2 ^ shift)))
  else if op = .rotr ∧ 0 < shift ∧ shift < w ∧ w ≤ 64 then
    .bin .rotl w a (.lit (BitVec.ofNat 64 (w - shift)))
  else if w = 64 ∧ ((op = .add ∨ op = .sub ∨ op = .bor ∨ op = .bxor) ∧ b = 0 ∨
                     op = .mul ∧ b = 1) then a
  else .bin op w a (.lit b)

def normBin (op : Bin) (w : Width) (a b : Expr α) : Expr α :=
  match a.literal, b.literal with
  | some x, some y => .lit (op.eval w x y)
  | none, some y => normBinRight op w a y
  | some x, none => if op.commutative then normBinRight op w b x else .bin op w a b
  | none, none => .bin op w a b

def normCmp (op : Cmp) (w : Width) (a b : Expr α) : Expr α :=
  match a.literal, b.literal with
  | some x, some y => .lit (op.eval w x y)
  | some x, none => .cmp op.swap w b (.lit x)
  | _, _ => .cmp op w a b

def normCast (kind : Cast) (src dst : Width) (arg : Expr α) : Expr α :=
  match arg.literal with
  | some x => .lit (kind.eval src dst x)
  | none => .cast kind src dst arg

def normSelect (cond yes no : Expr α) : Expr α :=
  match cond.literal with
  | some x => if x != 0 then yes else no
  | none => .select cond yes no

def Expr.subst (env : α → Expr β) : Expr α → Expr β
  | .var r => env r
  | .lit x => .lit x
  | .param w i => .param w i
  | .global i => .global i
  | .slot i => .slot i
  | .bin op w a b => normBin op w (a.subst env) (b.subst env)
  | .cmp op w a b => normCmp op w (a.subst env) (b.subst env)
  | .bswap w a => .bswap w (a.subst env)
  | .cast k s d a => normCast k s d (a.subst env)
  | .select c y n => normSelect (c.subst env) (y.subst env) (n.subst env)

inductive Symbol where
  | incoming (id : Reg)
  | loaded (index : Nat)
  deriving DecidableEq, Repr

abbrev SymExpr := Expr Symbol
abbrev Subst := Reg → SymExpr
abbrev LoadValues := Nat → Word

def Symbol.eval (incoming : Regs) (loaded : LoadValues) : Symbol → Word
  | .incoming id => incoming id
  | .loaded index => loaded index

def LoadValues.push (loaded : LoadValues) (value : Word) : LoadValues
  | 0 => value
  | n + 1 => loaded n

/-- Raise de Bruijn indices when a load introduces a new symbolic value. -/
def SymExpr.lift : SymExpr → SymExpr
  | .var (.incoming id) => .var (.incoming id)
  | .var (.loaded index) => .var (.loaded (index + 1))
  | .lit x => .lit x
  | .param w i => .param w i
  | .global i => .global i
  | .slot i => .slot i
  | .bin op w a b => .bin op w (SymExpr.lift a) (SymExpr.lift b)
  | .cmp op w a b => .cmp op w (SymExpr.lift a) (SymExpr.lift b)
  | .bswap w a => .bswap w (SymExpr.lift a)
  | .cast k s d a => .cast k s d (SymExpr.lift a)
  | .select c y n => .select (SymExpr.lift c) (SymExpr.lift y) (SymExpr.lift n)

def Subst.set (env : Subst) (id : Reg) (value : SymExpr) : Subst :=
  fun r => if r == id then value else env r

def Exit.symbolize (env : Subst) : Exit Reg → Exit Symbol
  | .ret vs => .ret (vs.map (Expr.subst env))
  | .br target => .br target
  | .cbr c y n => .cbr (c.subst env) y n
  | .trap code => .trap code

/-- Pure SSA definitions are substituted away. Memory effects and faults stay in order. -/
inductive Trace where
  | exit (term : Exit Symbol)
  | publish (id : Reg) (value : SymExpr) (next : Trace)
  | load (width : Width) (address : SymExpr) (next : Trace)
  | store (width : Width) (address value : SymExpr) (next : Trace)
  | guard (cond : SymExpr) (fault : Fault) (next : Trace)
  deriving DecidableEq, Repr

def Trace.keep (carry : List Reg) (id : Reg) (value : SymExpr) (next : Trace) : Trace :=
  if carry.contains id then .publish id value next else next

def Trace.check (cond : SymExpr) (fault : Fault) (next : Trace) : Trace :=
  if cond.literal == some 0 then next else .guard cond fault next

def Code.symbolize (carry : List Reg) (env : Subst) : Code → Trace
  | .exit term => .exit (term.symbolize env)
  | .assign dst rhs next =>
    let value := rhs.subst env
    .keep carry dst value (next.symbolize carry (env.set dst value))
  | .load dst w addr next =>
    let value : SymExpr := .var (.loaded 0)
    let lifted : Subst := fun r => SymExpr.lift (env r)
    .load w (addr.subst env) (.keep carry dst value (next.symbolize carry (lifted.set dst value)))
  | .store w addr val next =>
    .store w (addr.subst env) (val.subst env) (next.symbolize carry env)
  | .guard cond fault next =>
    .check (cond.subst env) fault (next.symbolize carry env)

def Trace.run (input : Inputs) (incoming : Regs) (loaded : LoadValues)
    (outgoing : Regs) (mem : Memory) : Trace → Step
  | .exit term => term.run input (Symbol.eval incoming loaded) outgoing mem
  | .publish dst rhs next =>
    let value := rhs.eval input (Symbol.eval incoming loaded)
    next.run input incoming loaded (outgoing.set dst value) mem
  | .load w addr next =>
    match mem.load w (addr.eval input (Symbol.eval incoming loaded)) with
    | some value => next.run input incoming (loaded.push value) outgoing mem
    | none => .stop (.failed .bounds mem)
  | .store w addr val next =>
    match mem.store w (addr.eval input (Symbol.eval incoming loaded))
        (val.eval input (Symbol.eval incoming loaded)) with
    | some mem' => next.run input incoming loaded outgoing mem'
    | none => .stop (.failed .bounds mem)
  | .guard cond fault next =>
    if cond.eval input (Symbol.eval incoming loaded) != 0 then .stop (.failed fault mem)
    else next.run input incoming loaded outgoing mem

def Function.symbolicBlocks (f : Function) : List (Label × (List Phi × Trace)) :=
  let carry := f.carry
  f.blocks.map fun (label, block) =>
    (label, block.phis, block.code.symbolize carry fun id => .var (.incoming id))

def Function.runSymbolic (f : Function) (fuel : Nat) (input : Inputs) (mem : Memory) : Outcome :=
  runCFG f.symbolicBlocks (fun trace regs => trace.run input regs (fun _ => 0) regs)
    fuel f.entry none (fun _ => 0) mem

/-- Equal signatures and matching normalized blocks constitute an equivalence certificate. -/
def validateBlocks (pre post : Function) : Bool :=
  decide (pre.signature = post.signature ∧ pre.entry = post.entry ∧
    pre.symbolicBlocks = post.symbolicBlocks)

end NatIR
