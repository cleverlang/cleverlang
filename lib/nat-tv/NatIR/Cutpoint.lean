import NatIR.Soundness
import ARM64.ControlValidation

/-! Cutpoint-to-cutpoint validation of loops.

`cutpoint_sound` is the general argument: when every path from one cutpoint to the next is matched
on both sides, whole executions have the same observations, for any number of iterations and without
assuming termination. `validateCutpoints` discharges its premise for a NatIR function and an ARM64
slice. It executes each path between cutpoints once, symbolically, from arbitrary register values
that satisfy the certificate's relation. Loops are never unrolled. -/

namespace NatIR.Cutpoint

/-! ### The general theorem -/

/-- A deterministic machine observed through fuel. Enough fuel fixes the final outcome. -/
structure Runner (α : Type) where
  run : Nat → α → Outcome
  stable : ∀ fuel extra a, (run fuel a).final → run (fuel + extra) a = run fuel a

namespace Runner

def Halts (M : Runner α) (a : α) (outcome : Outcome) : Prop :=
  outcome.final ∧ ∃ fuel, M.run fuel a = outcome

/-- A nonempty path from `a` to `b` on which nothing is observed. -/
def Advances (M : Runner α) (a b : α) : Prop :=
  ∃ n, 0 < n ∧ (∀ fuel < n, ¬ (M.run fuel a).final) ∧ ∀ fuel, M.run (fuel + n) a = M.run fuel b

theorem Halts.unique {M : Runner α} {a : α} {x y : Outcome} (hx : M.Halts a x)
    (hy : M.Halts a y) : x = y := by
  obtain ⟨fx, m, rfl⟩ := hx
  obtain ⟨fy, n, rfl⟩ := hy
  rw [← M.stable m n a fx, ← M.stable n m a fy, Nat.add_comm]

end Runner

/-- One path between cutpoints: both sides stop with the same outcome, or both reach states that are
related again. -/
def Matches (M : Runner α) (N : Runner β) (R : α → β → Prop) (a : α) (b : β) : Prop :=
  (∃ outcome, M.Halts a outcome ∧ N.Halts b outcome) ∨
  ∃ a' b', M.Advances a a' ∧ N.Advances b b' ∧ R a' b'

private theorem transfer (M : Runner α) (N : Runner β) (R : α → β → Prop)
    (path : ∀ a b, R a b → Matches M N R a b) (outcome : Outcome) (fuel : Nat) :
    ∀ a b, R a b → outcome.final → M.run fuel a = outcome → N.Halts b outcome := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro a b related final ran
    rcases path a b related with ⟨other, left, right⟩ | ⟨a', b', ⟨n, pos, quiet, left⟩, right, next⟩
    · exact Runner.Halts.unique left ⟨final, fuel, ran⟩ ▸ right
    · have enough : n ≤ fuel := Nat.le_of_not_lt fun short => quiet fuel short (ran.symm ▸ final)
      have rest := left (fuel - n)
      rw [Nat.sub_add_cancel enough, ran] at rest
      obtain ⟨_, k, done⟩ := ih (fuel - n) (by omega) a' b' next final rest.symm
      obtain ⟨m, _, _, onward⟩ := right
      exact ⟨final, k + m, (onward k).trans done⟩

/-- **Cutpoint soundness.** If every cutpoint-to-cutpoint path from related states is matched, then
related states have exactly the same terminal observations. The two sides may take different numbers
of steps, and the number of iterations is unbounded. In particular one side diverges exactly when
the other does. -/
theorem cutpoint_sound (M : Runner α) (N : Runner β) (R : α → β → Prop)
    (path : ∀ a b, R a b → Matches M N R a b) {a : α} {b : β} (related : R a b)
    (outcome : Outcome) : M.Halts a outcome ↔ N.Halts b outcome := by
  constructor
  · rintro ⟨final, fuel, ran⟩
    exact transfer M N R path outcome fuel a b related final ran
  · rintro ⟨final, fuel, ran⟩
    refine transfer N M (fun b a => R a b) (fun b a h => ?_) outcome fuel b a related final ran
    rcases path a b h with ⟨out, left, right⟩ | ⟨a', b', left, right, next⟩
    · exact .inl ⟨out, right, left⟩
    · exact .inr ⟨b', a', right, left, next⟩

/-! ### Control-flow graphs as runners -/

/-- A point inside a CFG run: at the start of the body of `label`, with its phis resolved. -/
structure Point where
  label : Label
  regs : Regs

/-- Fuel counts blocks entered after this one, so that phis are resolved on arrival. -/
def runAt (blocks : List (Label × (List Phi × α))) (step : α → Regs → Memory → Step)
    (mem : Memory) (fuel : Nat) (at_ : Point) : Outcome :=
  match blocks.find? (fun (b, _) => b == at_.label) with
  | none => .failed .badCFG mem
  | some (_, _, body) => (step body at_.regs mem).resume
      fun target out after => runCFG blocks step fuel target (some at_.label) out after

theorem runCFG_enter (blocks : List (Label × (List Phi × α))) (step : α → Regs → Memory → Step)
    (fuel : Nat) (label : Label) (pred : Option Label) (incoming : Regs) (mem : Memory) :
    runCFG blocks step (fuel + 1) label pred incoming mem =
      match blocks.find? (fun (b, _) => b == label) with
      | none => .failed .badCFG mem
      | some (_, phis, _) => match applyPhis phis pred incoming with
        | none => .failed .badCFG mem
        | some regs => runAt blocks step mem fuel ⟨label, regs⟩ := by
  rw [runCFG]
  unfold runAt
  cases h : blocks.find? (fun (b, _) => b == label) with
  | none => rfl
  | some block =>
    obtain ⟨_, phis, body⟩ := block
    simp only [h]
    cases applyPhis phis pred incoming with
    | none => rfl
    | some regs => simp only []; cases step body regs mem <;> rfl

def cfgRunner (blocks : List (Label × (List Phi × α))) (step : α → Regs → Memory → Step)
    (mem : Memory) : Runner Point where
  run := runAt blocks step mem
  stable fuel extra at_ final := by
    unfold runAt at final ⊢
    split
    · rfl
    · rename_i body found
      simp only [found] at final
      cases ran : step body at_.regs mem with
      | stop => rfl
      | jump target out after =>
        simp only [ran, Step.resume] at final ⊢
        exact runCFG_stable blocks step fuel extra target _ out after final

/-! ### Symbolic paths -/

/-- The tree of paths from one cutpoint, ending at the next cutpoints or at an exit. -/
inductive Path where
  | ret (values : List SymExpr)
  | fail (fault : Fault)
  | guard (cond : SymExpr) (fault : Fault) (next : Path)
  | choose (cond : SymExpr) (yes no : Path)
  | cut (label : Label) (env : Subst)

abbrev value (input : Inputs) (init : Regs) (e : SymExpr) : Word :=
  e.eval input (Symbol.eval init fun _ => 0)

/-- Where the paths lead for concrete initial values. -/
inductive End where
  | stop (outcome : Outcome)
  | cut (at_ : Point)

def Path.follow (input : Inputs) (init : Regs) (mem : Memory) : Path → End
  | .ret values => .stop (.returned (values.map (value input init)) mem)
  | .fail fault => .stop (.failed fault mem)
  | .guard cond fault next =>
    if value input init cond != 0 then .stop (.failed fault mem) else next.follow input init mem
  | .choose cond yes no =>
    if value input init cond != 0 then yes.follow input init mem else no.follow input init mem
  | .cut label env => .cut ⟨label, env.eval input init⟩

abbrev Jump := Label → Subst → Option Path

def exitPath (term : Exit Symbol) (incoming outgoing : Subst) (jump : Jump) : Option Path :=
  match term with
  | .ret values => some (.ret (values.map (Expr.subst (substIncoming incoming))))
  | .trap code => some (.fail (.trap code))
  | .br target => jump target outgoing
  | .cbr cond yes no =>
    let cond := cond.subst (substIncoming incoming)
    match cond.literal with
    | some value => jump (if value != 0 then yes else no) outgoing
    | none => (jump yes outgoing).bind fun y => (jump no outgoing).map (.choose cond y)

def tracePath (incoming outgoing : Subst) (jump : Jump) : Trace → Option Path
  | .exit term => exitPath term incoming outgoing jump
  | .publish id rhs next =>
    tracePath incoming (outgoing.set id (rhs.subst (substIncoming incoming))) jump next
  | .guard cond fault next =>
    let cond := cond.subst (substIncoming incoming)
    match cond.literal with
    | some x => if x != 0 then some (.fail fault) else tracePath incoming outgoing jump next
    | none => (tracePath incoming outgoing jump next).map (.guard cond fault)
  | .load .. | .store .. => none

abbrev TraceBlocks := List (Label × (List Phi × Trace))

/-- Execute the body of `label`, then continue through blocks that are not cutpoints. The budget
bounds the length of one path, not the number of loop iterations. -/
def segment (blocks : TraceBlocks) (isCut : Label → Bool) :
    Nat → Label → Subst → Option Path
  | 0, _, _ => none
  | budget + 1, label, env =>
    match blocks.find? (fun (b, _) => b == label) with
    | none => none
    | some (_, _, body) => tracePath env env (fun target out =>
        match blocks.find? (fun (b, _) => b == target) with
        | none => none
        | some (_, phis, _) => match applySymbolicPhis phis (some label) out with
          | none => none
          | some next => if isCut target then some (.cut target next)
            else segment blocks isCut budget target next) body

abbrev traceStep (input : Inputs) : Trace → Regs → Memory → Step :=
  fun trace regs => trace.run input regs (fun _ => 0) regs

/-- Concrete execution reaches the end that symbolic execution predicts. -/
def Reaches (M : Runner Point) (a : Point) : End → Prop
  | .stop outcome => M.Halts a outcome
  | .cut b => M.Advances a b

/-- What `tracePath` guarantees of a block body, for any property `P` of step results that jumps
establish through the path of their target. -/
private theorem tracePath_sound (trace : Trace) (input : Inputs) (init : Regs) (mem : Memory)
    (P : Step → End → Prop) (stop : ∀ outcome, outcome.final → P (.stop outcome) (.stop outcome))
    (incoming outgoing : Subst) {jump : Jump}
    (jumps : ∀ label env path, jump label env = some path →
      P (.jump label (env.eval input init) mem) (path.follow input init mem))
    {path : Path} (accepted : tracePath incoming outgoing jump trace = some path) :
    P (trace.run input (incoming.eval input init) (fun _ => 0) (outgoing.eval input init) mem)
      (path.follow input init mem) := by
  induction trace generalizing outgoing path with
  | exit term =>
    cases term with
    | ret values =>
      cases accepted
      have same : (values.map (Expr.subst (substIncoming incoming))).map (value input init) =
          values.map (Expr.eval input (Symbol.eval (incoming.eval input init) fun _ => 0)) := by
        rw [List.map_map]
        exact List.map_congr_left fun e _ => eval_substIncoming e incoming input init
      simp only [Trace.run, Exit.run, Path.follow, same]
      exact stop _ trivial
    | trap code => cases accepted; exact stop _ trivial
    | br target => exact jumps target outgoing path accepted
    | cbr cond yes no =>
      have hv := eval_substIncoming cond incoming input init
      simp only [tracePath, exitPath] at accepted
      simp only [Trace.run, Exit.run, ← hv]
      split at accepted
      · rename_i word h
        rw [Expr.eq_lit_of_literal h]
        exact jumps _ outgoing path accepted
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at accepted
        obtain ⟨y, hy, n, hn, rfl⟩ := accepted
        simp only [Path.follow, value]
        split
        · exact jumps _ _ _ hy
        · exact jumps _ _ _ hn
  | publish id rhs next ih =>
    have := ih (outgoing.set id (rhs.subst (substIncoming incoming))) accepted
    simpa only [Trace.run, Subst.eval_set, eval_substIncoming] using this
  | load | store => simp [tracePath] at accepted
  | guard cond fault next ih =>
    have hv := eval_substIncoming cond incoming input init
    simp only [tracePath] at accepted
    simp only [Trace.run, ← hv]
    split at accepted
    · rename_i word h
      rw [Expr.eq_lit_of_literal h]
      change P (if (word != (0 : Word)) = true then .stop (.failed fault mem)
        else next.run input (incoming.eval input init) (fun _ => 0) (outgoing.eval input init) mem) _
      split at accepted
      · rename_i nz
        cases accepted
        rw [ite_eq_left nz]
        exact stop _ trivial
      · rename_i nz
        rw [ite_eq_right nz]
        exact ih outgoing accepted
    · simp only [Option.map_eq_some_iff] at accepted
      obtain ⟨p, hp, rfl⟩ := accepted
      simp only [Path.follow, value]
      split
      · exact stop _ trivial
      · exact ih outgoing hp

theorem segment_sound (blocks : TraceBlocks) (isCut : Label → Bool) (input : Inputs) (init : Regs)
    (mem : Memory) (budget : Nat) (label : Label) (env : Subst) {path : Path}
    (accepted : segment blocks isCut budget label env = some path) :
    Reaches (cfgRunner blocks (traceStep input) mem) ⟨label, env.eval input init⟩
      (path.follow input init mem) := by
  induction budget generalizing label env path with
  | zero => contradiction
  | succ budget ih =>
    simp only [segment] at accepted
    split at accepted
    · contradiction
    · rename_i phis body found
      have here (fuel : Nat) : (cfgRunner blocks (traceStep input) mem).run fuel
          ⟨label, env.eval input init⟩ =
          (body.run input (env.eval input init) (fun _ => 0) (env.eval input init) mem).resume
            fun target out after => runCFG blocks (traceStep input) fuel target (some label) out
              after := by
        simp only [cfgRunner, runAt, found]
      generalize ran : body.run input (env.eval input init) (fun _ => 0)
        (env.eval input init) mem = result at here
      have sound := tracePath_sound body input init mem
        (fun result ends => (∀ fuel, (cfgRunner blocks (traceStep input) mem).run fuel
          ⟨label, env.eval input init⟩ = result.resume fun target out after =>
            runCFG blocks (traceStep input) fuel target (some label) out after) →
          Reaches (cfgRunner blocks (traceStep input) mem) ⟨label, env.eval input init⟩ ends)
        (fun outcome final here => ⟨final, 0, here 0⟩) env env ?_ accepted
      · exact sound (ran ▸ here)
      · intro target out path jumped here
        split at jumped
        · contradiction
        · rename_i phis' body' found'
          have phi_sound := applySymbolicPhis_eval phis' (some label) input init out
          split at jumped
          · contradiction
          · rename_i next applied
            rw [applied] at phi_sound
            have enter (fuel : Nat) : (cfgRunner blocks (traceStep input) mem).run (fuel + 1)
                ⟨label, env.eval input init⟩ =
                (cfgRunner blocks (traceStep input) mem).run fuel
                  ⟨target, next.eval input init⟩ := by
              rw [here, Step.resume, runCFG_enter]
              simp only [found', ← phi_sound, Option.map_some]
              rfl
            have empty : ¬ ((cfgRunner blocks (traceStep input) mem).run 0
                ⟨label, env.eval input init⟩).final := by rw [here]; exact id
            split at jumped
            · cases jumped
              exact ⟨1, Nat.one_pos, fun fuel short => by
                rw [Nat.lt_one_iff.mp short]; exact empty, enter⟩
            · have rest := ih target next jumped
              cases ends : path.follow input init mem with
              | stop outcome =>
                rw [ends] at rest
                obtain ⟨final, fuel, done⟩ := rest
                exact ⟨final, fuel + 1, (enter fuel).trans done⟩
              | cut b =>
                rw [ends] at rest
                obtain ⟨n, pos, quiet, onward⟩ := rest
                refine ⟨n + 1, Nat.succ_pos n, fun fuel short => ?_, fun fuel => ?_⟩
                · cases fuel with
                  | zero => exact empty
                  | succ fuel => rw [enter]; exact quiet fuel (Nat.lt_of_succ_lt_succ short)
                · rw [← Nat.add_assoc, enter]; exact onward fuel

/-! ### Certificates -/

/-- A pair of matching program points with a loop invariant. Nothing in it is trusted.
`registers` gives the values that NatIR registers hold there, as expressions over the parameters and
the machine registers, for example `(i, x2)` or `(limit, 4)`. `machine` states facts about the
machine registers themselves, such as the value of an expression hoisted out of the loop. -/
structure Cut where
  label : Label
  pc : Nat
  registers : List (Reg × Expr Reg)
  machine : List (Reg × Expr Reg) := []
  deriving Repr

/-- The invariant at a cutpoint. -/
structure Cut.Holds (c : Cut) (input : Inputs) (source machine : Regs) : Prop where
  registers : ∀ r e, (r, e) ∈ c.registers → source r = e.eval input machine
  machine : ∀ r e, (r, e) ∈ c.machine → machine r = e.eval input machine

/-- Even symbols stand for machine registers and odd ones for NatIR registers. A NatIR register
that the invariant omits is thereby unknown, and a path that depends on it is rejected. -/
def joined (source machine : Regs) : Regs :=
  fun (s : Nat) => if s % 2 = 0 then machine (s / 2) else source (s / 2)

def machineSymbols : Subst := fun (r : Nat) => .var (.incoming (2 * r))

/-- Start from `known` facts where there are any. -/
def assume (facts : List (Reg × Expr Reg)) (env unknown : Subst) : Subst := fun r =>
  match facts.find? (fun p => p.1 == r) with
  | some (_, e) => e.subst env
  | none => unknown r

def Cut.machineSide (c : Cut) : Subst := assume c.machine machineSymbols machineSymbols

def Cut.sourceSide (c : Cut) : Subst :=
  assume c.registers c.machineSide fun (r : Nat) => .var (.incoming (2 * r + 1))

private theorem assume_eval {facts : List (Reg × Expr Reg)} {env unknown : Subst}
    {input : Inputs} {init regs values : Regs} (base : env.eval input init = regs)
    (holds : ∀ r e, (r, e) ∈ facts → values r = e.eval input regs)
    (rest : unknown.eval input init = values) :
    (assume facts env unknown).eval input init = values := by
  funext r
  simp only [Subst.eval, assume]
  split
  · rename_i r' e found
    have same : r' = r := eq_of_beq (List.find?_some (p := fun p : Reg × Expr Reg => p.1 == r) found)
    subst r'
    rw [Expr.eval_subst, holds r e (List.mem_of_find?_eq_some found)]
    exact congrArg (fun regs => e.eval input regs) base
  · exact congrFun rest r

private theorem machineSymbols_eval (input : Inputs) (source machine : Regs) :
    machineSymbols.eval input (joined source machine) = machine := by
  funext (r : Nat)
  simp only [Subst.eval, machineSymbols, Expr.eval, Symbol.eval, joined]
  rw [ite_eq_left (by omega)]
  exact congrArg machine (show (2 * r) / 2 = r by omega)

theorem Cut.machineSide_eval {c : Cut} {input : Inputs} {source machine : Regs}
    (h : c.Holds input source machine) :
    c.machineSide.eval input (joined source machine) = machine :=
  assume_eval (machineSymbols_eval ..) h.machine (machineSymbols_eval ..)

theorem Cut.sourceSide_eval {c : Cut} {input : Inputs} {source machine : Regs}
    (h : c.Holds input source machine) :
    c.sourceSide.eval input (joined source machine) = source := by
  refine assume_eval (machineSide_eval h) h.registers ?_
  funext (r : Nat)
  simp only [Subst.eval, Expr.eval, Symbol.eval, joined]
  rw [ite_eq_right (by omega)]
  exact congrArg source (show (2 * r + 1) / 2 = r by omega)

/-- The machine tests one of each complementary pair of comparisons. -/
def polarity : SymExpr → SymExpr × Bool
  | .cmp .ne w a b => (.cmp .eq w a b, false)
  | .cmp .ult w a b => (.cmp .uge w a b, false)
  | .cmp .ugt w a b => (.cmp .ule w a b, false)
  | .cmp .sge w a b => (.cmp .slt w a b, false)
  | .cmp .sgt w a b => (.cmp .sle w a b, false)
  | e => (e, true)

theorem polarity_sound (e : SymExpr) (input : Inputs) (init : Regs) :
    (value input init e != 0) = ((value input init (polarity e).1 != 0) == (polarity e).2) := by
  have word (b : Bool) : ((BitVec.ofBool b).setWidth 64 != (0 : Word)) = b := by cases b <;> decide
  have below {w : Nat} (x y : BitVec w) : x.ult y = !y.ule x := by
    rw [Bool.eq_iff_iff]; simp [BitVec.ule, BitVec.ult]
  unfold polarity
  split <;> simp only [value, Expr.eval, Cmp.eval, word, beq_false, beq_true]
  · rfl
  · exact below _ _
  · exact below _ _
  · rw [BitVec.sle_eq_not_slt]
  · rw [BitVec.sle_eq_not_slt, Bool.not_not]

/-- Compare two path trees. At a cutpoint the invariant must hold again, symbolically. -/
def agree (cuts : List Cut) : Path → Path → Bool
  | .ret a, .ret b => decide (a = b)
  | .fail a, .fail b => decide (a = b)
  | .guard c f p, .guard c' f' p' => decide (c = c') && decide (f = f') && agree cuts p p'
  | .choose c y n, .choose c' y' n' =>
    decide ((polarity c).1 = (polarity c').1) &&
      if (polarity c).2 = (polarity c').2 then agree cuts y y' && agree cuts n n'
      else agree cuts y n' && agree cuts n y'
  | .cut label env, .cut pc env' => cuts.any fun c => decide (c.label = label) &&
      decide (c.pc = pc) && (c.registers.all fun (r, e) => decide (env r = e.subst env')) &&
      c.machine.all fun (r, e) => decide (env' r = e.subst env')
  | _, _ => false

/-- The cutpoint relation defined by a certificate. -/
def Related (cuts : List Cut) (input : Inputs) (a b : Point) : Prop :=
  ∃ c ∈ cuts, a.label = c.label ∧ b.label = c.pc ∧ c.Holds input a.regs b.regs

def Joined (R : Point → Point → Prop) : End → End → Prop
  | .stop a, .stop b => a = b
  | .cut a, .cut b => R a b
  | _, _ => False

theorem agree_sound (cuts : List Cut) (input : Inputs) (init : Regs) (mem : Memory) (p : Path) :
    ∀ q, agree cuts p q = true →
      Joined (Related cuts input) (p.follow input init mem) (q.follow input init mem) := by
  induction p with
  | ret values =>
    intro q h
    cases q <;> simp [agree] at h
    subst h; rfl
  | fail fault =>
    intro q h
    cases q <;> simp [agree] at h
    subst h; rfl
  | guard c f p ih =>
    intro q h
    cases q <;> simp [agree] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    simp only [Path.follow]
    split
    · rfl
    · exact ih _ h
  | choose c y n iy ino =>
    intro q h
    cases q with
    | choose c' y' n' =>
      simp only [agree, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨same, h⟩ := h
      have left := polarity_sound c input init
      have right := polarity_sound c' input init
      rw [← same] at right
      simp only [Path.follow, left, right]
      split at h
      · rename_i sense
        obtain ⟨hy, hn⟩ := Bool.and_eq_true_iff.mp h
        rw [← sense]
        split
        · exact iy _ hy
        · exact ino _ hn
      · rename_i sense
        obtain ⟨hy, hn⟩ := Bool.and_eq_true_iff.mp h
        have flip : (polarity c').2 = !(polarity c).2 := by
          revert sense; cases (polarity c).2 <;> cases (polarity c').2 <;> simp
        rw [flip]
        cases (value input init (polarity c).1 != 0) <;> cases (polarity c).2 <;>
          first | exact iy _ hy | exact ino _ hn
    | _ => simp [agree] at h
  | cut label env =>
    intro q h
    cases q with
    | cut pc env' =>
      simp only [agree, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true] at h
      obtain ⟨c, member, ⟨⟨hl, hp⟩, registers⟩, machine⟩ := h
      refine ⟨c, member, hl.symm, hp.symm, fun r e inside => ?_, fun r e inside => ?_⟩
      · have := registers (r, e) inside
        simp only [Subst.eval, this, Expr.eval_subst]
        rfl
      · have := machine (r, e) inside
        simp only [Subst.eval]
        rw [this, Expr.eval_subst]
        rfl
    | _ => simp [agree] at h

/-! ### The validator -/

def sourceCut (cuts : List Cut) (label : Label) : Bool := cuts.any fun c => c.label == label
def machineCut (cuts : List Cut) (pc : Nat) : Bool := cuts.any fun c => c.pc == pc

/-- Match the paths leaving one pair of program points. -/
def checkPaths (source target : TraceBlocks) (cuts : List Cut) (budget : Nat) (label : Label)
    (env : Subst) (pc : Nat) (env' : Subst) : Bool :=
  match segment source (sourceCut cuts) budget label env,
      segment target (machineCut cuts) budget pc env' with
  | some p, some q => agree cuts p q
  | _, _ => false

private theorem checkPaths_sound {source target : TraceBlocks} {cuts : List Cut} {budget : Nat}
    {label pc : Nat} {env env' : Subst}
    (accepted : checkPaths source target cuts budget label env pc env' = true)
    (input : Inputs) (init : Regs) (mem : Memory) :
    Matches (cfgRunner source (traceStep input) mem) (cfgRunner target (traceStep input) mem)
      (Related cuts input) ⟨label, env.eval input init⟩ ⟨pc, env'.eval input init⟩ := by
  unfold checkPaths at accepted
  split at accepted
  · rename_i p q hp hq
    have left := segment_sound source _ input init mem budget label env hp
    have right := segment_sound target _ input init mem budget pc env' hq
    have ends := agree_sound cuts input init mem p q accepted
    revert left right ends
    cases p.follow input init mem <;> cases q.follow input init mem <;> intro left right ends
    · cases ends; exact .inl ⟨_, left, right⟩
    · exact ends.elim
    · exact ends.elim
    · exact .inr ⟨_, _, left, right, ends⟩
  · contradiction

def targetTraces (blocks : Arm64.ControlBlocks) : TraceBlocks :=
  blocks.map fun (pc, phis, code) =>
    (pc, phis, code.symbolize Arm64.controlCarry fun id => .var (.incoming id))

def hasPlainEntry (blocks : TraceBlocks) (label : Label) : Bool :=
  match blocks.find? (fun (b, _) => b == label) with
  | some (_, phis, _) => phis.isEmpty
  | none => false

/-- Check a certificate. The entry path and the paths from each cutpoint are executed once. An empty
certificate gives plain path replay for loop-free functions. -/
def validateCutpoints (f : Function) (bytes : ByteArray) (cuts : List Cut) : Bool :=
  Arm64.supportedSignature f.signature &&
  match Arm64.decodeBytes bytes with
  | none => false
  | some program => match program.controlBlocks f.signature with
    | none => false
    | some blocks =>
      let target := targetTraces blocks
      let source := f.symbolicBlocks
      let budget := max source.length target.length + 1
      hasPlainEntry source f.entry && hasPlainEntry target 0 &&
        checkPaths source target cuts budget f.entry initialSubst 0 (Arm64.argSubst f.signature) &&
        cuts.all fun c => checkPaths source target cuts budget c.label c.sourceSide c.pc c.machineSide

private theorem runCFG_plain {blocks : TraceBlocks} {label : Label}
    (plain : hasPlainEntry blocks label = true) (input : Inputs) (mem : Memory) (regs : Regs)
    (outcome : Outcome) :
    (outcome.final ∧ ∃ fuel, runCFG blocks (traceStep input) fuel label none regs mem = outcome) ↔
      (cfgRunner blocks (traceStep input) mem).Halts ⟨label, regs⟩ outcome := by
  have enter (fuel : Nat) : runCFG blocks (traceStep input) (fuel + 1) label none regs mem =
      (cfgRunner blocks (traceStep input) mem).run fuel ⟨label, regs⟩ := by
    unfold hasPlainEntry at plain
    split at plain
    · rename_i phis _ found
      rw [runCFG_enter]
      simp only [found, List.isEmpty_iff.mp plain, applyPhis, applyPhisFrom]
      rfl
    · contradiction
  constructor
  · rintro ⟨final, fuel, ran⟩
    cases fuel with
    | zero => subst ran; exact final.elim
    | succ fuel => exact ⟨final, fuel, (enter fuel).symm.trans ran⟩
  · rintro ⟨final, fuel, ran⟩
    exact ⟨final, fuel + 1, (enter fuel).trans ran⟩

/-- An accepted certificate gives full observational equivalence, including divergence. -/
theorem validate_cutpoints_sound {f : Function} {bytes : ByteArray} {cuts : List Cut}
    (accepted : validateCutpoints f bytes cuts = true) : Arm64.ControlTranslationEquiv f bytes := by
  unfold validateCutpoints at accepted
  replace accepted := (Bool.and_eq_true_iff.mp accepted).2
  split at accepted
  · contradiction
  · rename_i program decoded
    split at accepted
    · contradiction
    · rename_i blocks graph
      simp only [Bool.and_eq_true, List.all_eq_true] at accepted
      obtain ⟨⟨⟨plainS, plainT⟩, entry⟩, loops⟩ := accepted
      intro input scratch mem outcome
      let a : Point := ⟨f.entry, fun _ => 0⟩
      let b : Point := ⟨0, (Arm64.argSubst f.signature).eval input scratch⟩
      let R := fun x y => Related cuts input x y ∨ (x = a ∧ y = b)
      have widen {x y} (h : Matches (cfgRunner f.symbolicBlocks (traceStep input) mem)
          (cfgRunner (targetTraces blocks) (traceStep input) mem) (Related cuts input) x y) :
          Matches (cfgRunner f.symbolicBlocks (traceStep input) mem)
          (cfgRunner (targetTraces blocks) (traceStep input) mem) R x y :=
        h.imp id fun ⟨x', y', p, q, r⟩ => ⟨x', y', p, q, .inl r⟩
      have paths x y (h : R x y) : Matches (cfgRunner f.symbolicBlocks (traceStep input) mem)
          (cfgRunner (targetTraces blocks) (traceStep input) mem) R x y := by
        rcases h with ⟨c, member, hl, hp, holds⟩ | ⟨rfl, rfl⟩
        · have path := checkPaths_sound (loops c member) input (joined x.regs y.regs) mem
          rw [Cut.sourceSide_eval holds, Cut.machineSide_eval holds, ← hl, ← hp] at path
          exact widen path
        · exact widen (checkPaths_sound entry input scratch mem)
      have equal := cutpoint_sound _ _ R paths (.inr ⟨rfl, rfl⟩) outcome
      rw [← runCFG_plain plainS, ← runCFG_plain plainT] at equal
      have source (fuel : Nat) : runCFG f.symbolicBlocks (traceStep input) fuel f.entry none
          (fun _ => 0) mem = f.run fuel input mem := f.run_symbolic fuel input mem
      have target (fuel : Nat) : runCFG (targetTraces blocks) (traceStep input) fuel 0 none
          ((Arm64.argSubst f.signature).eval input scratch) mem =
          program.controlRun f.signature fuel input scratch mem := by
        simp only [Arm64.Program.controlRun, graph, Arm64.runControlBlocks]
        exact runCFG_map blocks
          (fun code => code.symbolize Arm64.controlCarry fun id => .var (.incoming id))
          (fun code regs mem => code.run input Arm64.controlCarry regs regs mem) (traceStep input)
          (fun code regs m => code.run_symbolize input Arm64.controlCarry regs regs regs
            (fun _ => 0) m _ fun _ => rfl) fuel 0 none _ mem
      simp only [source, target] at equal
      simpa only [Function.observes, Arm64.runControlBytes, decoded, Option.map_some,
        Option.some.injEq] using equal

/-- Compose with the NatIR optimizer proof. -/
theorem natir_pre_to_cutpoints_sound {pre post : Function} {bytes : ByteArray} {cuts : List Cut}
    (optimized : validate pre post = true) (lowered : validateCutpoints post bytes cuts = true) :
    Arm64.ControlTranslationEquiv pre bytes := by
  have equiv := validate_sound optimized
  intro input scratch mem outcome
  rw [equiv.2 input mem outcome, equiv.1]
  exact validate_cutpoints_sound lowered input scratch mem outcome

end NatIR.Cutpoint
