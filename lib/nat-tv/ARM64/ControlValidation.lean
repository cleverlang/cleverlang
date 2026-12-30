import ARM64.Semantics

namespace NatIR.Arm64

def controlBudget (program : Program) : Nat := max 128 (program.length + 1)

def validateControl (f : Function) (program : Program) : Bool :=
  supportedSignature f.signature &&
  match f.replay (replayBudget f), program.controlReplay f.signature (controlBudget program) with
  | some source, some target => decide (source.simplify [] = target.simplify [])
  | _, _ => false

def validateArm64ControlBytes (f : Function) (bytes : ByteArray) : Bool :=
  match decodeBytes bytes with
  | some p => validateControl f p
  | none => false

def runControlBytes (bytes : ByteArray) (sig : Signature) (fuel : Nat) (input : Inputs)
    (scratch : Regs) (mem : Memory) : Option Outcome :=
  (decodeBytes bytes).map (fun p => p.controlRun sig fuel input scratch mem)

def ControlTranslationEquiv (pre : Function) (bytes : ByteArray) : Prop :=
  ∀ input scratch mem outcome, pre.observes input mem outcome ↔
    outcome.final ∧ ∃ fuel, runControlBytes bytes pre.signature fuel input scratch mem = some outcome

private theorem Program.control_observes_iff (p : Program) (sig : Signature) (fuel : Nat)
    (input : Inputs) (scratch : Regs) (mem : Memory) (outcome : Outcome)
    (final : (p.controlRun sig fuel input scratch mem).final) :
    (outcome.final ∧ ∃ n, p.controlRun sig n input scratch mem = outcome) ↔
      p.controlRun sig fuel input scratch mem = outcome := by
  constructor
  · rintro ⟨otherFinal, n, eq⟩
    have l := p.controlRun_stable sig fuel n input scratch mem final
    have r := p.controlRun_stable sig n fuel input scratch mem (eq.symm ▸ otherFinal)
    rw [Nat.add_comm n fuel] at r
    exact l.symm.trans (r.trans eq)
  · intro h
    exact ⟨h ▸ final, fuel, h⟩

theorem validate_control_sound {f : Function} {p : Program} (accepted : validateControl f p = true) :
    ∀ input scratch mem outcome, f.observes input mem outcome ↔
      outcome.final ∧ ∃ fuel, p.controlRun f.signature fuel input scratch mem = outcome := by
  have h := (Bool.and_eq_true_iff.mp accepted).2
  split at h
  · rename_i source target hs ht
    have eq := of_decide_eq_true h
    intro input scratch mem outcome
    have empty : PathFacts.valid [] input scratch := by intro c t mempty; cases mempty
    have flowEq : source.run input scratch mem = target.run input scratch mem := by
      rw [← source.run_simplify [] input scratch mem empty, eq,
        target.run_simplify [] input scratch mem empty]
    have sourceRun := f.replay_sound input scratch mem _ hs
    have targetRun := p.controlReplay_sound f.signature _ input scratch mem ht
    have final := target.run_final input scratch mem
    exact (f.observes_iff_terminal input mem _ _ _ (sourceRun.trans (flowEq.trans targetRun.symm))
      (targetRun.symm ▸ final)).trans
      (p.control_observes_iff f.signature _ input scratch mem outcome (targetRun.symm ▸ final)).symm
  · contradiction

theorem validate_arm64_control_bytes_sound {f : Function} {bytes : ByteArray}
    (accepted : validateArm64ControlBytes f bytes = true) : ControlTranslationEquiv f bytes := by
  unfold validateArm64ControlBytes at accepted
  cases decoded : decodeBytes bytes with
  | none => simp [decoded] at accepted
  | some p =>
    have h := validate_control_sound (by simpa only [decoded] using accepted : validateControl f p = true)
    intro input scratch mem outcome
    simpa only [runControlBytes, decoded, Option.map_some, Option.some.injEq] using h input scratch mem outcome

theorem natir_pre_to_arm64_control_bytes_sound {pre post : Function} {bytes : ByteArray}
    (optimized : validate pre post = true) (lowered : validateArm64ControlBytes post bytes = true) :
    ControlTranslationEquiv pre bytes := by
  have equiv := validate_sound optimized
  intro input scratch mem outcome
  rw [equiv.2 input mem outcome, equiv.1]
  exact validate_arm64_control_bytes_sound lowered input scratch mem outcome

end NatIR.Arm64
