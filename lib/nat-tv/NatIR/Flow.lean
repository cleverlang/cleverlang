import NatIR.Trace

namespace NatIR

/-- Symbolic execution across block boundaries, for memory-free finite paths. -/
inductive Flow where
  | ret (results : List SymExpr)
  | fail (fault : Fault)
  | guard (cond : SymExpr) (fault : Fault) (next : Flow)
  | choose (cond : SymExpr) (yes no : Flow)
  deriving DecidableEq, Repr

def Flow.run (input : Inputs) (initial : Regs) (mem : Memory) : Flow → Outcome
  | .ret values => .returned (values.map (Expr.eval input (Symbol.eval initial fun _ => 0))) mem
  | .fail fault => .failed fault mem
  | .guard cond fault next =>
    if cond.eval input (Symbol.eval initial fun _ => 0) != 0 then .failed fault mem
    else next.run input initial mem
  | .choose cond yes no =>
    if cond.eval input (Symbol.eval initial fun _ => 0) != 0 then yes.run input initial mem
    else no.run input initial mem

abbrev PathFacts := List (SymExpr × Bool)

def Flow.merge (cond : SymExpr) (yes no : Flow) : Flow :=
  match yes, no with
  | .ret y, .ret n =>
    if y.length == n.length then .ret (y.zipWith (.select cond) n)
    else .choose cond yes no
  | _, _ => .choose cond yes no

/-- Repeated tests along a path have the same truth value because the operands are
immutable symbolic expressions. Returning arms can be joined as a select. -/
def Flow.simplify (facts : PathFacts) : Flow → Flow
  | .ret values => .ret values
  | .fail fault => .fail fault
  | .guard cond fault next => .guard cond fault (next.simplify facts)
  | .choose cond yes no =>
    match facts.find? (fun p => decide (p.1 = cond)) with
    | some (_, true) => yes.simplify facts
    | some (_, false) => no.simplify facts
    | none => Flow.merge cond
        (yes.simplify ((cond, true) :: facts)) (no.simplify ((cond, false) :: facts))

def Expr.isOneBit : Expr α → Bool
  | .cmp .. => true
  | .param w _ => w == 1
  | _ => false

def initialSubst : Subst := fun _ => .lit 0

def normNarrow (width : Width) (value : SymExpr) : SymExpr :=
  if width = 64 ∨ (width = 1 ∧ value.isOneBit = true) then value
  else normCast .unsigned 64 width value

def applySymbolicPhisFrom (pred : Option Label) (incoming env : Subst) :
    List Phi → Option Subst
  | [] => some env
  | phi :: rest =>
    match pred with
    | none => none
    | some label =>
      match phi.incoming.find? (fun edge => edge.1 == label) with
      | none => none
      | some (_, value) =>
        applySymbolicPhisFrom pred incoming
          (env.set phi.dst (normNarrow phi.width (incoming value))) rest

def applySymbolicPhis (phis : List Phi) (pred : Option Label) (incoming : Subst) : Option Subst :=
  applySymbolicPhisFrom pred incoming incoming phis

/-- The current block has no loads when replay succeeds, so its load namespace is empty. -/
def substIncoming (incoming : Subst) : Symbol → SymExpr
  | .incoming r => incoming r
  | .loaded _ => .lit 0

def Exit.replay (term : Exit Symbol) (incoming outgoing : Subst)
    (jump : Label → Subst → Option Flow) : Option Flow :=
  match term with
  | .ret values => some (.ret (values.map (Expr.subst (substIncoming incoming))))
  | .trap code => some (.fail (.trap code))
  | .br target => jump target outgoing
  | .cbr cond yes no => do
    let cond := cond.subst (substIncoming incoming)
    match cond.literal with
    | some value => jump (if value != 0 then yes else no) outgoing
    | none =>
      let y ← jump yes outgoing
      let n ← jump no outgoing
      pure (.choose cond y n)

def Trace.replay (incoming outgoing : Subst)
    (jump : Label → Subst → Option Flow) : Trace → Option Flow
  | .exit term => term.replay incoming outgoing jump
  | .publish id rhs next =>
    next.replay incoming (outgoing.set id (rhs.subst (substIncoming incoming))) jump
  | .guard cond fault next =>
    let value := cond.subst (substIncoming incoming)
    match value.literal with
    | some x => if x != 0 then some (.fail fault) else next.replay incoming outgoing jump
    | none => (next.replay incoming outgoing jump).map (.guard value fault)
  | .load .. | .store .. => none

def replayCFG (blocks : List (Label × (List Phi × Trace))) :
    Nat → Label → Option Label → Subst → Option Flow
  | 0, _, _, _ => none
  | budget + 1, label, pred, incoming =>
    match blocks.find? (fun (b, _) => b == label) with
    | none => some (.fail .badCFG)
    | some (_, phis, trace) =>
      match applySymbolicPhis phis pred incoming with
      | none => some (.fail .badCFG)
      | some regs =>
        trace.replay regs regs (fun target env => replayCFG blocks budget target (some label) env)

def Function.replay (f : Function) (budget : Nat) : Option Flow :=
  replayCFG f.symbolicBlocks budget f.entry none initialSubst

/-- The budget limits checker work. Successful replay excludes fuel exhaustion on every path. -/
def replayBudget (f : Function) : Nat := max 64 (f.blocks.length + 1)

/-- A caller can supply larger replay budgets for longer statically terminating loops. -/
def validateFlowAt (pre post : Function) (preBudget postBudget : Nat) : Bool :=
  if pre.signature != post.signature then false else
    match pre.replay preBudget, post.replay postBudget with
    | some p, some q => decide (p.simplify [] = q.simplify [])
    | _, _ => false

def validateFlow (pre post : Function) : Bool :=
  validateFlowAt pre post (replayBudget pre) (replayBudget post)

end NatIR
