import NatIR.RealPasses
import NatIR.Arm64ControlBridge
import NatIR.Cutpoint
import NatIR.X64Bridge

/-! Compiled kernels proven down to the fetch-decode-execute machines.

These theorems do not mention the validators' decoders. `MachineRefines` runs `Machine.step` on a
memory that contains the captured bytes. -/

namespace NatIR.MachineKernels

open RealPasses Cutpoint Arm64.Machine

set_option maxRecDepth 8192

/-! ### ARM64 control flow, by path replay -/

theorem scalar_licm_arm64 : MachineRefines scalarLicmPre scalarLicmArm64Bytes :=
  control_machine_sound (by decide +kernel) scalar_licm_to_arm64_bytes

theorem redis_ascii_lower_arm64 : MachineRefines redisAsciiLowerPre redisAsciiLowerArm64Bytes :=
  control_machine_sound (by decide +kernel) redis_ascii_lower_to_arm64_bytes

/-! ### Straight-line ARM64 -/

theorem arithmetic_arm64 : MachineRefines arithmeticPre arithmeticBytes :=
  control_machine_sound (by decide +kernel)
    (Arm64.natir_pre_to_arm64_control_bytes_sound (post := arithmeticPost)
      (by decide +kernel) (by decide +kernel))

theorem chacha_quarter_round_arm64 : MachineRefines chachaPre chachaBytes :=
  control_machine_sound (by decide +kernel)
    (Arm64.natir_pre_to_arm64_control_bytes_sound (post := chachaPost)
      (by decide +kernel) (by decide +kernel))

theorem sha256_small_sigma1_arm64 : MachineRefines sha256SmallSigma1Pre sha256SmallSigma1Bytes :=
  control_machine_sound (by decide +kernel)
    (Arm64.natir_pre_to_arm64_control_bytes_sound (post := sha256SmallSigma1Post)
      (by decide +kernel) (by decide +kernel))

/-! ### Straight-line x86-64 -/

theorem arithmetic_x64 : X64.Machine.MachineRefines arithmeticPre arithmeticX64Bytes :=
  X64.Machine.natir_pre_to_x64_machine_sound (post := arithmeticPost)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem chacha_quarter_round_x64 : X64.Machine.MachineRefines chachaPre chachaX64Bytes :=
  X64.Machine.natir_pre_to_x64_machine_sound (post := chachaPost)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sha256_small_sigma1_x64 :
    X64.Machine.MachineRefines sha256SmallSigma1Pre sha256SmallSigma1X64Bytes :=
  X64.Machine.natir_pre_to_x64_machine_sound (post := sha256SmallSigma1Post)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Changing the ChaCha epilogue's `POP RBP` to `POP RBX` keeps the decoders in agreement, so the
validator is what rejects it. -/
example : X64.Machine.machineCheck ⟨chachaX64Bytes.data.set! 147 0x5b⟩ = true ∧
    X64.validateX64Bytes chachaPost ⟨chachaX64Bytes.data.set! 147 0x5b⟩ = false := by
  decide +kernel

/-! ### Both architectures from one source -/

theorem arithmetic_machines : MachineRefines arithmeticPre arithmeticBytes ∧
    X64.Machine.MachineRefines arithmeticPre arithmeticX64Bytes :=
  ⟨arithmetic_arm64, arithmetic_x64⟩

theorem chacha_quarter_round_machines : MachineRefines chachaPre chachaBytes ∧
    X64.Machine.MachineRefines chachaPre chachaX64Bytes :=
  ⟨chacha_quarter_round_arm64, chacha_quarter_round_x64⟩

theorem sha256_small_sigma1_machines : MachineRefines sha256SmallSigma1Pre sha256SmallSigma1Bytes ∧
    X64.Machine.MachineRefines sha256SmallSigma1Pre sha256SmallSigma1X64Bytes :=
  ⟨sha256_small_sigma1_arm64, sha256_small_sigma1_x64⟩

/-! ### Loops, by cutpoints -/

/-- The header of the optimized `invariantLoop`: `acc`, the counter, and the hoisted mask are in
X0, X2, and X1. The limit and the step are constants. -/
def scalarLicmCuts : List Cut :=
  [{ label := 15, pc := 3,
     registers := [(6, .var 0), (3, .var 1), (5, .var 2), (2, .lit 4), (4, .lit 1)] }]

theorem scalar_licm_cutpoints :
    Arm64.ControlTranslationEquiv scalarLicmPre scalarLicmArm64Bytes :=
  natir_pre_to_cutpoints_sound (post := scalarLicmPost) (cuts := scalarLicmCuts)
    (by decide +kernel) (by decide +kernel)

def countedLoopPre := natir_dump "../fixtures/counted-loop.pre.ssa"
def countedLoopPost := natir_dump "../fixtures/counted-loop.post.ssa"
def countedLoopArm64Bytes := byte_fixture "../fixtures/counted-loop.arm64.bin"

/-- The unoptimized source recomputes the mask in every iteration, while the compiled loop keeps it
in X1. The second part of the invariant says so. The trip count is the third argument. -/
def countedLoopCuts : List Cut :=
  [{ label := 1, pc := 3,
     registers := [(0, .param 64 0), (1, .param 64 1), (2, .var 2), (4, .var 3), (5, .var 0)]
     machine := [(1, .bin .band 64 (.bin .bxor 64 (.param 64 0) (.param 64 1)) (.lit 65535))] }]

theorem counted_loop_cutpoints :
    Arm64.ControlTranslationEquiv countedLoopPre countedLoopArm64Bytes :=
  validate_cutpoints_sound (cuts := countedLoopCuts) (by decide +kernel)

theorem scalar_licm_cutpoints_machine : MachineRefines scalarLicmPre scalarLicmArm64Bytes :=
  control_machine_sound (by decide +kernel) scalar_licm_cutpoints

/-- An unoptimized loop with an unbounded trip count, down to machine steps. -/
theorem counted_loop_arm64 : MachineRefines countedLoopPre countedLoopArm64Bytes :=
  control_machine_sound (by decide +kernel) counted_loop_cutpoints

/-- Path replay cannot certify this loop at its default budget. -/
example : Arm64.validateArm64ControlBytes countedLoopPost countedLoopArm64Bytes = false := by
  decide +kernel

/-- The invariant is checked, not trusted. -/
example : validateCutpoints countedLoopPre countedLoopArm64Bytes
    (countedLoopCuts.map fun c => { c with machine := [(1, .lit 0)] }) = false := by decide +kernel
example : validateCutpoints countedLoopPre countedLoopArm64Bytes
    (countedLoopCuts.map fun c => { c with machine := [] }) = false := by decide +kernel
example : validateCutpoints countedLoopPre countedLoopArm64Bytes [] = false := by decide +kernel

/-- Changing `ADD X3, X3, #1` to `#2`, or the exit test to `B.HI`, is rejected. -/
example : validateCutpoints countedLoopPre
    ⟨countedLoopArm64Bytes.data.set! 29 0x08⟩ countedLoopCuts = false := by decide +kernel
example : validateCutpoints countedLoopPre
    ⟨countedLoopArm64Bytes.data.set! 16 0xa8⟩ countedLoopCuts = false := by decide +kernel
example : (Arm64.decodeBytes ⟨countedLoopArm64Bytes.data.set! 29 0x08⟩).isSome = true ∧
    (Arm64.decodeBytes ⟨countedLoopArm64Bytes.data.set! 16 0xa8⟩).isSome = true := by
  decide +kernel

/-! ### The hypotheses are satisfiable

Concrete entry states, and runs of the captured bytes from them. -/

/-- `countedLoop(5, 70000, 3)` at address 0, returning to 0x1000. -/
def countedLoopStart : State :=
  ⟨fun r => if r = 0 then 5 else if r = 1 then 70000 else if r = 2 then 3
    else if r = 30 then 0x1000 else 0xdeadbeefdeadbeef, 0, 0, ⟨true, false, true, true⟩,
    (NatIR.Machine.codeBytes countedLoopArm64Bytes).toArray⟩

def countedLoopInputs : Inputs := ⟨fun i => ([5, 70000, 3] : List Word).getD i 0, fun _ => 0, fun _ => 0⟩

example : Entry countedLoopPre.signature countedLoopInputs countedLoopArm64Bytes
    countedLoopStart where
  resident := ⟨by decide +kernel, [], [], by simp [countedLoopStart], rfl⟩
  args i w h := by
    have all : ∀ i : Fin 31, (countedLoopPre.signature.args[i.val]?).all (fun w =>
        countedLoopStart.x i == narrow w (countedLoopInputs.args i)) = true := by decide +kernel
    have := all i
    rw [h] at this
    exact eq_of_beq this

example : countedLoopPre.run 20 countedLoopInputs #[] = .returned [13409] #[] ∧
    (steps 24 countedLoopStart).map (fun t => (t.pc, t.results countedLoopPre.signature)) =
      some (0x1000, [13409]) := by decide +kernel

/-- `mix` at address 0, with its return address 0x1000 above a 4 KiB frame. -/
def arithmeticX64Start : X64.Machine.State :=
  ⟨fun r => if r = X64.Machine.rsp then 4112 else if r = 7 then 1234567 else 0xdeadbeef, 0,
    ⟨none, none, none, none⟩, (NatIR.Machine.codeBytes arithmeticX64Bytes ++
      List.replicate 4096 0xff ++ X64.Machine.le64 0x1000).toArray⟩

def arithmeticInputs : Inputs :=
  ⟨fun i => ([1234567, 0xdeadbeef] : List Word).getD i 0, fun _ => 0, fun _ => 0⟩

example : X64.Machine.Entry arithmeticPre.signature arithmeticInputs arithmeticX64Bytes
    arithmeticX64Start where
  resident := ⟨by decide +kernel, [], List.replicate 4096 0xff ++ X64.Machine.le64 0x1000,
    by simp only [arithmeticX64Start, List.nil_append, List.append_assoc], rfl⟩
  room := ⟨by decide +kernel, by decide +kernel⟩
  separate := .inl (by decide +kernel)
  args r w h := by
    have all : ∀ r : X64.Machine.RegId,
        (arithmeticPre.signature.args[X64.argRegs.idxOf r.toNat]?).all (fun w =>
          arithmeticX64Start.r r == narrow w (arithmeticInputs.args (X64.argRegs.idxOf r.toNat))) =
          true := by decide +kernel
    have := all r
    rw [h] at this
    exact eq_of_beq this

example : arithmeticPre.run 5 arithmeticInputs #[] = .returned [32099784] #[] ∧
    (X64.Machine.steps 5 arithmeticX64Start).map (fun t =>
      (t.rip, t.r X64.Machine.rsp, t.results arithmeticPre.signature)) =
      some (0x1000, 4120, [32099784]) := by decide +kernel

end NatIR.MachineKernels
