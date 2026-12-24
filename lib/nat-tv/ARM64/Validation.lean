import ARM64.Decode

namespace NatIR.Arm64

def validateArm64Bytes (f : Function) (bytes : ByteArray) : Bool :=
  match decodeBytes bytes with
  | some p => validateArm64 f p
  | none => false

def BytesLoweringEquiv (f : Function) (bytes : ByteArray) : Prop :=
  ∃ p, decodeBytes bytes = some p ∧ LoweringEquiv f p

theorem validate_arm64_bytes_sound {f : Function} {bytes : ByteArray}
    (accepted : validateArm64Bytes f bytes = true) : BytesLoweringEquiv f bytes := by
  unfold validateArm64Bytes at accepted
  cases decoded : decodeBytes bytes with
  | none => simp [decoded] at accepted
  | some program =>
    exact ⟨program, decoded, validate_arm64_sound (by simpa only [decoded] using accepted)⟩

def runBytes (bytes : ByteArray) (sig : Signature) (input : Inputs)
    (scratch : Regs) (mem : Memory) : Option Outcome :=
  (decodeBytes bytes).map (fun p => p.run sig input scratch mem)

/-- Every terminal observation of the original SSA is the decoded leaf's result.
The statement also guarantees that the original SSA reaches that observation. -/
def TranslationEquiv (pre : Function) (bytes : ByteArray) : Prop :=
  ∀ input scratch mem outcome,
    pre.observes input mem outcome ↔ runBytes bytes pre.signature input scratch mem = some outcome

private theorem code_run_final (code : Code) (input : Inputs) (localRegs outgoing : Regs)
    (mem : Memory) :
    ((code.run input [] localRegs outgoing mem).resume (fun _ _ after => .failed .badCFG after)).final := by
  induction code generalizing localRegs outgoing mem with
  | exit term => cases term <;> simp [Code.run, Exit.run, Step.resume, Outcome.final]
  | assign _ _ _ ih => exact ih _ _ _
  | load _ _ _ _ ih =>
    simp only [Code.run]
    split
    · exact ih _ _ _
    · trivial
  | store _ _ _ _ ih =>
    simp only [Code.run]
    split
    · exact ih _ _ _
    · trivial
  | guard _ _ _ ih =>
    simp only [Code.run]
    split
    · trivial
    · exact ih _ _ _

theorem Program.run_final (program : Program) (sig : Signature) (input : Inputs)
    (scratch : Regs) (mem : Memory) : (program.run sig input scratch mem).final := by
  unfold Program.run
  split
  · trivial
  · exact code_run_final _ input _ _ mem

theorem natir_pre_to_arm64_bytes_sound {pre post : Function} {bytes : ByteArray}
    (optimized : validate pre post = true) (lowered : validateArm64Bytes post bytes = true) :
    TranslationEquiv pre bytes := by
  have optimizer := validate_sound optimized
  obtain ⟨program, decoded, lower⟩ := validate_arm64_bytes_sound lowered
  intro input scratch mem outcome
  rw [optimizer.2 input mem outcome, optimizer.1]
  simp only [runBytes, decoded, Option.map_some, Option.some.injEq]
  constructor
  · rintro ⟨final, fuel, ran⟩
    cases fuel with
    | zero =>
      have exhausted : (post.run 0 input mem).final := ran.symm ▸ final
      exact False.elim exhausted
    | succ fuel =>
      have machine := lower fuel input scratch mem
      rw [Nat.add_comm 1 fuel] at machine
      exact machine.symm.trans ran
  · intro result
    subst outcome
    exact ⟨program.run_final post.signature input scratch mem, 1, lower 0 input scratch mem⟩

end NatIR.Arm64
