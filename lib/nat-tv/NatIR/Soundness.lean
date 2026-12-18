import NatIR.Validator
import NatIR.TraceSoundness

namespace NatIR

def Subst.eval (env : Subst) (input : Inputs) (initial : Regs) : Regs :=
  fun r => (env r).eval input (Symbol.eval initial fun _ => 0)

@[simp] theorem Subst.eval_set (env : Subst) (input : Inputs) (initial : Regs)
    (id : Reg) (value : SymExpr) :
    (env.set id value).eval input initial =
      (env.eval input initial).set id (value.eval input (Symbol.eval initial fun _ => 0)) := by
  funext r
  simp only [Subst.eval, Subst.set, Regs.set]
  split <;> rfl

private theorem eval_substIncoming (value : SymExpr) (env : Subst) (input : Inputs)
    (initial : Regs) :
    (value.subst (substIncoming env)).eval input (Symbol.eval initial fun _ => 0) =
      value.eval input (Symbol.eval (env.eval input initial) fun _ => 0) := by
  rw [Expr.eval_subst]
  congr
  funext x
  cases x <;> rfl

@[simp] theorem eval_normNarrow (value : SymExpr) (width : Width) (input : Inputs)
    (vars : Symbol → Word) :
    (normNarrow width value).eval input vars = narrow width (value.eval input vars) := by
  unfold normNarrow
  split
  · rename_i h
    rcases h with eq | ⟨eq, bit⟩
    · subst width
      simp [narrow]
    · subst width
      cases value <;> simp [Expr.isOneBit] at bit
      · rename_i w i
        subst w
        simp [Expr.eval, narrow]
      · simp [Expr.eval, Cmp.eval, narrow]
  · rw [eval_normCast]
    simp [Cast.eval, narrow]

private theorem applySymbolicPhisFrom_eval (phis : List Phi) (pred : Option Label)
    (input : Inputs) (init : Regs) (incoming env : Subst) :
    (applySymbolicPhisFrom pred incoming env phis).map (·.eval input init) =
      applyPhisFrom pred (incoming.eval input init) (env.eval input init) phis := by
  induction phis generalizing env with
  | nil => rfl
  | cons phi rest ih =>
    cases pred with
    | none => rfl
    | some label =>
      simp only [applySymbolicPhisFrom, applyPhisFrom]
      cases h : phi.incoming.find? (fun edge => edge.1 == label) with
      | none => rfl
      | some edge =>
        obtain ⟨_, r⟩ := edge
        simp only [ih, Subst.eval_set, eval_normNarrow, Subst.eval]

theorem applySymbolicPhis_eval (phis : List Phi) (pred : Option Label)
    (input : Inputs) (init : Regs) (incoming : Subst) :
    (applySymbolicPhis phis pred incoming).map (·.eval input init) =
      applyPhis phis pred (incoming.eval input init) :=
  applySymbolicPhisFrom_eval phis pred input init incoming incoming

def Step.resume (step : Step) (cont : Label → Regs → Memory → Outcome) : Outcome :=
  match step with
  | .stop result => result
  | .jump target env mem => cont target env mem

private theorem Exit.replay_sound (term : Exit Symbol) (input : Inputs) (init : Regs)
    (mem : Memory) (incoming outgoing : Subst) {jump : Label → Subst → Option Flow}
    {cont : Label → Regs → Memory → Outcome}
    (jump_sound : ∀ label env flow, jump label env = some flow →
      cont label (env.eval input init) mem = flow.run input init mem)
    {flow : Flow} (accepted : term.replay incoming outgoing jump = some flow) :
    (term.run input (Symbol.eval (incoming.eval input init) fun _ => 0)
      (outgoing.eval input init) mem).resume cont = flow.run input init mem := by
  cases term with
  | ret values =>
    simp only [Exit.replay, Option.some.injEq] at accepted
    subst flow
    simp [Exit.run, Step.resume, Flow.run, List.map_map, Function.comp_def]
    intro a _
    exact (eval_substIncoming a incoming input init).symm
  | trap code =>
    simp only [Exit.replay, Option.some.injEq] at accepted
    subst flow
    rfl
  | br target => exact jump_sound target outgoing flow accepted
  | cbr cond yes no =>
    let value := cond.subst (substIncoming incoming)
    have hv := eval_substIncoming cond incoming input init
    change value.eval input (Symbol.eval init fun _ => 0) = _ at hv
    unfold Exit.replay at accepted
    change (match value.literal with
      | some word => jump (if word != 0 then yes else no) outgoing
      | none => do
        let y ← jump yes outgoing
        let n ← jump no outgoing
        pure (.choose value y n)) = some flow at accepted
    simp only [Exit.run, Step.resume, ← hv]
    cases h : value.literal with
    | some word =>
      rw [Expr.eq_lit_of_literal h]
      have cert : jump (if word != 0 then yes else no) outgoing = some flow :=
        by simpa only [h] using accepted
      exact jump_sound (if word != 0 then yes else no) outgoing flow cert
    | none =>
      simp only [h] at accepted
      cases hy : jump yes outgoing <;> cases hn : jump no outgoing <;>
        simp [hy, hn] at accepted
      subst flow
      simp only [Flow.run]
      split <;> first | exact jump_sound _ _ _ hy | exact jump_sound _ _ _ hn

theorem Trace.replay_sound (trace : Trace) (input : Inputs) (init : Regs)
    (mem : Memory) (incoming outgoing : Subst) {jump : Label → Subst → Option Flow}
    {cont : Label → Regs → Memory → Outcome}
    (jump_sound : ∀ label env flow, jump label env = some flow →
      cont label (env.eval input init) mem = flow.run input init mem)
    {flow : Flow} (accepted : trace.replay incoming outgoing jump = some flow) :
    (trace.run input (incoming.eval input init) (fun _ => 0)
      (outgoing.eval input init) mem).resume cont = flow.run input init mem := by
  induction trace generalizing outgoing flow with
  | exit term =>
    exact term.replay_sound input init mem incoming outgoing jump_sound accepted
  | publish id rhs next ih =>
    simp only [Trace.replay] at accepted
    simpa only [Trace.run, Subst.eval_set, eval_substIncoming] using ih _ accepted
  | load | store => simp [Trace.replay] at accepted
  | guard cond fault next ih =>
    let value := cond.subst (substIncoming incoming)
    have hv := eval_substIncoming cond incoming input init
    change value.eval input (Symbol.eval init fun _ => 0) = _ at hv
    simp only [Trace.run, ← hv]
    change (match value.literal with
      | some x => if x != 0 then some (.fail fault) else next.replay incoming outgoing jump
      | none => (next.replay incoming outgoing jump).map (.guard value fault)) = some flow at accepted
    cases h : value.literal with
    | some word =>
      simp only [h] at accepted
      rw [Expr.eq_lit_of_literal h]
      change (if word != (0 : Word) then some (.fail fault)
        else next.replay incoming outgoing jump) = some flow at accepted
      change (if word != (0 : Word) then .stop (.failed fault mem) else
        next.run input (incoming.eval input init) (fun _ => 0) (outgoing.eval input init) mem).resume
        cont = _
      split at accepted
      · rename_i nz
        simp only [Option.some.injEq] at accepted
        subst flow
        rw [ite_eq_left nz]
        rfl
      · rename_i nz
        rw [ite_eq_right nz]
        exact ih outgoing accepted
    | none =>
      simp only [h] at accepted
      cases hn : next.replay incoming outgoing jump <;> simp [hn] at accepted
      subst flow
      simp only [Flow.run]
      split
      · rfl
      · exact ih outgoing hn

theorem replayCFG_sound (blocks : List (Label × (List Phi × Trace))) (input : Inputs)
    (init : Regs) (budget : Nat) (label : Label) (pred : Option Label)
    (env : Subst) (mem : Memory) {flow : Flow}
    (accepted : replayCFG blocks budget label pred env = some flow) :
    runCFG blocks (fun trace regs => trace.run input regs (fun _ => 0) regs)
        budget label pred (env.eval input init) mem = flow.run input init mem := by
  induction budget generalizing label pred env mem flow with
  | zero => simp [replayCFG] at accepted
  | succ budget ih =>
    simp only [replayCFG, runCFG] at accepted ⊢
    cases h : blocks.find? (fun (b, _) => b == label) with
    | none =>
      simp only [h, Option.some.injEq] at accepted
      subst flow
      rfl
    | some blk =>
      obtain ⟨_, phis, trace⟩ := blk
      simp only [h] at accepted
      change (match applyPhis phis pred (env.eval input init) with
        | none => Outcome.failed .badCFG mem
        | some regs => (trace.run input regs (fun _ => 0) regs mem).resume
          (fun target regs' mem' => runCFG blocks (fun t r => t.run input r (fun _ => 0) r)
            budget target (some label) regs' mem')) = _
      rw [← applySymbolicPhis_eval phis pred input init env]
      cases hp : applySymbolicPhis phis pred env with
      | none =>
        simp only [hp, Option.some.injEq] at accepted
        subst flow
        rfl
      | some regs =>
        simp only [hp] at accepted
        exact trace.replay_sound input init mem regs regs
          (fun target next result cert => ih target (some label) next mem cert) accepted

theorem Function.replay_sound (f : Function) (input : Inputs) (init : Regs) (mem : Memory)
    (budget : Nat) {flow : Flow} (accepted : f.replay budget = some flow) :
    f.run budget input mem = flow.run input init mem := by
  rw [← f.run_symbolic]
  exact replayCFG_sound f.symbolicBlocks input init budget f.entry none initialSubst mem accepted

theorem Flow.run_final (flow : Flow) (input : Inputs) (init : Regs) (mem : Memory) :
    (flow.run input init mem).final := by
  induction flow with
  | ret | fail => trivial
  | guard _ _ _ ih =>
    simp only [Flow.run]
    split
    · trivial
    · exact ih
  | choose _ _ _ iy ineg =>
    simp only [Flow.run]
    split
    · exact iy
    · exact ineg

private theorem eval_zipSelect (cond : SymExpr) (yes no : List SymExpr) (input : Inputs)
    (vars : Symbol → Word) (size : yes.length = no.length) :
    (yes.zipWith (.select cond) no).map (Expr.eval input vars) =
      if cond.eval input vars != 0 then yes.map (Expr.eval input vars)
      else no.map (Expr.eval input vars) := by
  induction yes generalizing no with
  | nil => cases no <;> simp_all
  | cons y ys ih =>
    cases no with
    | nil => simp at size
    | cons n ns =>
      simp only [List.length_cons, Nat.succ.injEq] at size
      simp only [List.zipWith_cons_cons, List.map_cons, Expr.eval, ih ns size]
      split <;> rfl

private theorem Flow.run_merge (cond : SymExpr) (yes no : Flow) (input : Inputs)
    (init : Regs) (mem : Memory) :
    (Flow.merge cond yes no).run input init mem = (Flow.choose cond yes no).run input init mem := by
  cases yes <;> cases no <;> simp only [Flow.merge]
  split
  · rename_i h
    simp only [beq_iff_eq] at h
    simp only [Flow.run, eval_zipSelect _ _ _ _ _ h]
    split <;> rfl
  · rfl

def PathFacts.valid (facts : PathFacts) (input : Inputs) (init : Regs) : Prop :=
  ∀ c truth, (c, truth) ∈ facts →
    (c.eval input (Symbol.eval init fun _ => 0) != 0) = truth

theorem Flow.run_simplify (flow : Flow) (facts : PathFacts) (input : Inputs)
    (init : Regs) (mem : Memory) (valid : facts.valid input init) :
    (flow.simplify facts).run input init mem = flow.run input init mem := by
  induction flow generalizing facts with
  | ret | fail => rfl
  | guard cond fault next ih =>
    simp only [Flow.simplify, Flow.run, ih facts valid]
  | choose cond yes no iy ino =>
    simp only [Flow.simplify]
    cases h : facts.find? (fun p => decide (p.1 = cond)) with
    | none =>
      simp only [Flow.run_merge, Flow.run]
      split
      · rename_i ht
        apply iy
        intro expr truth member
        rcases List.mem_cons.mp member with eq | member
        · cases eq
          exact ht
        · exact valid expr truth member
      · rename_i hn
        apply ino
        intro expr truth member
        rcases List.mem_cons.mp member with eq | member
        · cases eq
          simpa using hn
        · exact valid expr truth member
    | some fact =>
      obtain ⟨expr, truth⟩ := fact
      have same : expr = cond := of_decide_eq_true (List.find?_some (p := fun (p : SymExpr × Bool) => decide (p.1 = cond)) h)
      subst expr
      have branch := valid cond truth (List.mem_of_find?_eq_some h)
      cases truth with
      | false =>
        rw [Flow.run, branch]
        exact ino facts valid
      | true =>
        rw [Flow.run, branch]
        exact iy facts valid

theorem runCFG_stable (blocks : List (Label × (List Phi × α)))
    (step : α → Regs → Memory → Step) (fuel extra : Nat) (label : Label)
    (pred : Option Label) (regs : Regs) (mem : Memory)
    (final : (runCFG blocks step fuel label pred regs mem).final) :
    runCFG blocks step (fuel + extra) label pred regs mem =
      runCFG blocks step fuel label pred regs mem := by
  induction fuel generalizing label pred regs mem with
  | zero => exact False.elim final
  | succ fuel ih =>
    rw [Nat.succ_add]
    simp only [runCFG] at final ⊢
    cases lookup : blocks.find? (fun x => x.1 == label) with
    | none => rfl
    | some block =>
      obtain ⟨_, phis, body⟩ := block
      cases entry : applyPhis phis pred regs with
      | none => simp only [entry]
      | some start =>
        cases hstep : step body start mem with
        | stop out => simp only [entry, hstep]
        | jump target out after =>
          simpa only [entry, hstep] using ih target (some label) out after
            (by simpa only [lookup, entry, hstep] using final)

theorem Function.final_unique (f : Function) (input : Inputs) (mem : Memory)
    (a b : Nat) (ha : (f.run a input mem).final) (hb : (f.run b input mem).final) :
    f.run a input mem = f.run b input mem := by
  have stable (fuel extra : Nat) (h : (f.run fuel input mem).final) :
      f.run (fuel + extra) input mem = f.run fuel input mem :=
    runCFG_stable _ _ fuel extra f.entry none (fun _ => 0) mem h
  rw [← stable a b ha, ← stable b a hb, Nat.add_comm a b]

theorem Function.observes_iff_terminal (f : Function) (input : Inputs) (mem : Memory)
    (fuel : Nat) (result outcome : Outcome) (run : f.run fuel input mem = result)
    (final : result.final) : f.observes input mem outcome ↔ result = outcome := by
  constructor
  · rintro ⟨otherFinal, otherFuel, otherRun⟩
    have same := f.final_unique input mem fuel otherFuel (run.symm ▸ final)
      (otherRun.symm ▸ otherFinal)
    exact run.symm.trans (same.trans otherRun)
  · intro eq
    subst outcome
    exact ⟨final, fuel, run⟩

theorem PrefixEquiv.semEquiv {pre post : Function} (h : PrefixEquiv pre post) :
    SemEquiv pre post := by
  refine ⟨h.1, fun input mem outcome => ?_⟩
  constructor
  · rintro ⟨final, fuel, run⟩
    exact ⟨final, fuel, (h.2 fuel input mem).symm.trans run⟩
  · rintro ⟨final, fuel, run⟩
    exact ⟨final, fuel, (h.2 fuel input mem).trans run⟩

theorem validate_flow_at_sound {pre post : Function} {preBudget postBudget : Nat}
    (accepted : validateFlowAt pre post preBudget postBudget = true) : SemEquiv pre post := by
  unfold validateFlowAt at accepted
  split at accepted
  · contradiction
  · rename_i hs
    have sig : pre.signature = post.signature := by simpa using hs
    split at accepted
    · rename_i p q hp hq
      have eq := of_decide_eq_true accepted
      refine ⟨sig, fun input mem outcome => ?_⟩
      let init : Regs := fun _ => 0
      have runP := pre.replay_sound input init mem _ hp
      have runQ := post.replay_sound input init mem _ hq
      have valid : PathFacts.valid [] input init := by intro c t h; cases h
      have sameFlow : p.run input init mem = q.run input init mem := by
        rw [← p.run_simplify [] input init mem valid, eq, q.run_simplify [] input init mem valid]
      have finP : (pre.run preBudget input mem).final :=
        runP.symm ▸ p.run_final input init mem
      have finQ : (post.run postBudget input mem).final :=
        runQ.symm ▸ q.run_final input init mem
      constructor
      · rintro ⟨fin, fuel, ret⟩
        have same := pre.final_unique input mem _ fuel finP (ret.symm ▸ fin)
        exact ⟨fin, _, runQ.trans (sameFlow.symm.trans (runP.symm.trans (same.trans ret)))⟩
      · rintro ⟨fin, fuel, ret⟩
        have same := post.final_unique input mem _ fuel finQ (ret.symm ▸ fin)
        exact ⟨fin, _, runP.trans (sameFlow.trans (runQ.symm.trans (same.trans ret)))⟩
    · contradiction

theorem validate_flow_sound {pre post : Function} (accepted : validateFlow pre post = true) :
    SemEquiv pre post :=
  validate_flow_at_sound accepted

theorem validate_sound {pre post : Function} (accepted : validate pre post = true) :
    SemEquiv pre post := by
  rcases Bool.or_eq_true_iff.mp accepted with h | h
  · exact (validate_blocks_prefix h).semEquiv
  · exact validate_flow_sound h

end NatIR
