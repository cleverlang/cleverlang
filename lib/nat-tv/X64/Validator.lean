import X64.Semantics

namespace NatIR.X64

def Program.symbolic (p : Program) (sig : Signature) : Option (List SymExpr) :=
  match p.code sig with
  | some code =>
    match code.symbolize [] (argSubst sig) with
    | .exit (.ret values) => some values
    | _ => none
  | none => none

private def savedSymbols : List SymExpr :=
  preservedRegs.map (fun reg => .var (.incoming reg))

def validateX64 (f : Function) (p : Program) : Bool :=
  supportedSignature f.signature &&
    match f.replay 1, p.symbolic f.signature with
    | some (.ret source), some target =>
      source.length == f.signature.results.length && decide (target = source ++ savedSymbols)
    | _, _ => false

def validateX64Bytes (f : Function) (bytes : ByteArray) : Bool :=
  match decodeBytes bytes with
  | some p => validateX64 f p
  | none => false

def runBytes (bytes : ByteArray) (sig : Signature) (input : Inputs)
    (scratch : Regs) (mem : Memory) : Option Outcome :=
  (decodeBytes bytes).map (fun p => p.run sig input scratch mem)

def TranslationEquiv (pre : Function) (bytes : ByteArray) : Prop :=
  ∀ input scratch mem outcome,
    pre.observes input mem outcome ↔ runBytes bytes pre.signature input scratch mem = some outcome

theorem Program.runFull_symbolic (p : Program) (sig : Signature) (input : Inputs)
    (scratch : Regs) (mem : Memory) {values : List SymExpr} (h : p.symbolic sig = some values) :
    p.runFull sig input scratch mem = (Flow.ret values).run input scratch mem := by
  unfold Program.symbolic at h
  unfold Program.runFull
  cases hc : p.code sig with
  | none => simp [hc] at h
  | some code =>
    have hrun := code.run_symbolize input [] scratch ((argSubst sig).eval input scratch)
      ((argSubst sig).eval input scratch) (fun _ => 0) mem (argSubst sig) (fun _ => rfl)
    simp only [hc] at h
    change (code.run input [] _ _ mem).resume (fun _ _ after => .failed .badCFG after) = _
    split at h
    · rename_i xs ht
      simp only [Option.some.injEq] at h
      subst values
      rw [← hrun, ht]
      rfl
    · contradiction

private theorem Program.run_of_certificate (p : Program) (sig : Signature) (input : Inputs)
    (scratch : Regs) (mem : Memory) (source : List SymExpr)
    (arity : source.length = sig.results.length) (h : p.symbolic sig = some (source ++ savedSymbols)) :
    p.run sig input scratch mem = (Flow.ret source).run input scratch mem := by
  unfold Program.run
  rw [p.runFull_symbolic sig input scratch mem h]
  let eval := Expr.eval input (Symbol.eval scratch fun _ => 0)
  have saved : savedSymbols.map eval = preservedRegs.map scratch := by
    simp [savedSymbols, List.map_map, Function.comp_def, eval, Expr.eval, Symbol.eval]
  have len : (source.map eval).length = sig.results.length := by simpa [List.length_map] using arity
  change (if ((source ++ savedSymbols).map eval).drop sig.results.length ==
    preservedRegs.map scratch then Outcome.returned (((source ++ savedSymbols).map eval).take sig.results.length) mem
    else Outcome.failed .badCFG mem) = Outcome.returned (source.map eval) mem
  rw [List.map_append, saved, ← len]
  simp

theorem validate_x64_sound {f : Function} {p : Program} (accepted : validateX64 f p = true) :
    ∀ input scratch mem,
      f.run 1 input mem = p.run f.signature input scratch mem ∧
      (p.run f.signature input scratch mem).final := by
  have h := (Bool.and_eq_true_iff.mp accepted).2
  split at h
  · rename_i source target hs ht
    obtain ⟨arity, eq⟩ := Bool.and_eq_true_iff.mp h
    have arity' : source.length = f.signature.results.length := eq_of_beq arity
    have ht' : p.symbolic f.signature = some (source ++ savedSymbols) :=
      ht.trans (congrArg some (of_decide_eq_true eq))
    intro input scratch mem
    have res := p.run_of_certificate f.signature input scratch mem source arity' ht'
    exact ⟨(f.replay_sound input scratch mem 1 hs).trans res.symm,
      res.symm ▸ (Flow.ret source).run_final input scratch mem⟩
  · contradiction

theorem validate_x64_bytes_sound {f : Function} {bytes : ByteArray}
    (accepted : validateX64Bytes f bytes = true) : TranslationEquiv f bytes := by
  unfold validateX64Bytes at accepted
  cases decoded : decodeBytes bytes with
  | none => simp [decoded] at accepted
  | some p =>
    have h := validate_x64_sound (by simpa only [decoded] using accepted : validateX64 f p = true)
    intro input scratch mem outcome
    obtain ⟨run, final⟩ := h input scratch mem
    simpa only [runBytes, decoded, Option.map_some, Option.some.injEq] using
      f.observes_iff_terminal input mem 1 (p.run f.signature input scratch mem) outcome run final

theorem natir_pre_to_x64_bytes_sound {pre post : Function} {bytes : ByteArray}
    (optimized : validate pre post = true) (lowered : validateX64Bytes post bytes = true) :
    TranslationEquiv pre bytes := by
  have equiv := validate_sound optimized
  intro input scratch mem outcome
  rw [equiv.2 input mem outcome, equiv.1]
  exact validate_x64_bytes_sound lowered input scratch mem outcome

end NatIR.X64
