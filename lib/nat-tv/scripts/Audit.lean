import NatIR

#print axioms NatIR.Expr.eval_subst
#print axioms NatIR.SymExpr.eval_lift
#print axioms NatIR.Code.run_symbolize
#print axioms NatIR.runCFG_map
#print axioms NatIR.Function.run_symbolic
#print axioms NatIR.validate_blocks_prefix
#print axioms NatIR.Trace.replay_sound
#print axioms NatIR.replayCFG_sound
#print axioms NatIR.Function.replay_sound
#print axioms NatIR.Flow.run_simplify
#print axioms NatIR.runCFG_stable
#print axioms NatIR.validate_flow_at_sound
#print axioms NatIR.validate_flow_sound
#print axioms NatIR.validate_sound
#print axioms NatIR.Arm64.arm64_symbolic_sound
#print axioms NatIR.Arm64.validate_arm64_sound
#print axioms NatIR.Arm64.wordLE_toNat
#print axioms NatIR.Arm64.decodeBytes_size
#print axioms NatIR.Arm64.validate_arm64_bytes_sound
#print axioms NatIR.Arm64.Program.controlReplay_sound
#print axioms NatIR.Arm64.Program.controlRun_stable
#print axioms NatIR.Arm64.validate_control_sound
#print axioms NatIR.Arm64.validate_arm64_control_bytes_sound
#print axioms NatIR.Arm64.natir_pre_to_arm64_control_bytes_sound
#print axioms NatIR.X64.Frame.slot_offset
#print axioms NatIR.X64.Frame.slot_injective
#print axioms NatIR.X64.Program.runFull_symbolic
#print axioms NatIR.X64.validate_x64_sound
#print axioms NatIR.X64.validate_x64_bytes_sound
#print axioms NatIR.X64.natir_pre_to_x64_bytes_sound
#print axioms NatIR.Arm64.natir_pre_to_arm64_bytes_sound
#print axioms NatIR.Arm64.Machine.decode_encode
#print axioms NatIR.Arm64.Machine.encode_injective
#print axioms NatIR.Arm64.Machine.step_sound
#print axioms NatIR.Arm64.Machine.step_encoded
#print axioms NatIR.Arm64.Machine.step_decoded_sound
#print axioms NatIR.Arm64.Machine.condition_sound
#print axioms NatIR.Arm64.Machine.compare_branch_sound
#print axioms NatIR.Arm64.Machine.prepend_sound
#print axioms NatIR.X64.Machine.decode_encode
#print axioms NatIR.X64.Machine.step_sound
#print axioms NatIR.X64.Machine.step_encoded
#print axioms NatIR.X64.Machine.step_decoded_sound
#print axioms NatIR.X64.Machine.condition_sound
#print axioms NatIR.X64.Machine.compare_branch_sound
#print axioms NatIR.validate_dumps_sound
#print axioms NatIR.RealPasses.arithmetic
#print axioms NatIR.RealPasses.signed_branch
#print axioms NatIR.RealPasses.chacha_quarter_round
#print axioms NatIR.RealPasses.sha256_benchmark_compression
#print axioms NatIR.RealPasses.sha256_portable_compression
#print axioms NatIR.RealPasses.dominator_cse
#print axioms NatIR.RealPasses.constant_branch
#print axioms NatIR.RealPasses.jump_threading
#print axioms NatIR.RealPasses.scalar_licm
#print axioms NatIR.RealPasses.sqlite_serial_length
#print axioms NatIR.RealPasses.sqlite_mask
#print axioms NatIR.RealPasses.sqlite_varint_length
#print axioms NatIR.RealPasses.sqlite_varint_step
#print axioms NatIR.RealPasses.sat_heap_left
#print axioms NatIR.RealPasses.sat_proof_id
#print axioms NatIR.RealPasses.redis_ascii_lower
#print axioms NatIR.RealPasses.arithmetic_arm64
#print axioms NatIR.RealPasses.chacha_quarter_round_arm64
#print axioms NatIR.RealPasses.sha256_small_sigma1
#print axioms NatIR.RealPasses.arithmetic_to_arm64_bytes
#print axioms NatIR.RealPasses.chacha_quarter_round_to_arm64_bytes
#print axioms NatIR.RealPasses.sha256_small_sigma1_to_arm64_bytes
#print axioms NatIR.RealPasses.arithmetic_to_x64_bytes
#print axioms NatIR.RealPasses.chacha_quarter_round_to_x64_bytes
#print axioms NatIR.RealPasses.sha256_small_sigma1_to_x64_bytes
#print axioms NatIR.RealPasses.arithmetic_dual_arch
#print axioms NatIR.RealPasses.chacha_quarter_round_dual_arch
#print axioms NatIR.RealPasses.sha256_small_sigma1_dual_arch
#print axioms NatIR.RealPasses.scalar_licm_to_arm64_bytes
#print axioms NatIR.RealPasses.redis_ascii_lower_to_arm64_bytes
#print axioms NatIR.Machine.CodeAt.fetch
#print axioms NatIR.Machine.CodeAt.transport
#print axioms NatIR.Machine.store_spec
#print axioms NatIR.Arm64.Machine.data_sound
#print axioms NatIR.Arm64.Machine.lowered_sound
#print axioms NatIR.Arm64.Machine.run_sound
#print axioms NatIR.Arm64.Machine.control_machine_sound
#print axioms NatIR.X64.Machine.decode_append
#print axioms NatIR.X64.Machine.lowered_sound
#print axioms NatIR.X64.Machine.x64_machine_sound
#print axioms NatIR.X64.Machine.natir_pre_to_x64_machine_sound
#print axioms NatIR.Cutpoint.cutpoint_sound
#print axioms NatIR.Cutpoint.segment_sound
#print axioms NatIR.Cutpoint.agree_sound
#print axioms NatIR.Cutpoint.validate_cutpoints_sound
#print axioms NatIR.Cutpoint.natir_pre_to_cutpoints_sound
#print axioms NatIR.MachineKernels.scalar_licm_arm64
#print axioms NatIR.MachineKernels.redis_ascii_lower_arm64
#print axioms NatIR.MachineKernels.arithmetic_arm64
#print axioms NatIR.MachineKernels.chacha_quarter_round_arm64
#print axioms NatIR.MachineKernels.sha256_small_sigma1_arm64
#print axioms NatIR.MachineKernels.arithmetic_x64
#print axioms NatIR.MachineKernels.chacha_quarter_round_x64
#print axioms NatIR.MachineKernels.sha256_small_sigma1_x64
#print axioms NatIR.MachineKernels.arithmetic_machines
#print axioms NatIR.MachineKernels.chacha_quarter_round_machines
#print axioms NatIR.MachineKernels.sha256_small_sigma1_machines
#print axioms NatIR.MachineKernels.scalar_licm_cutpoints
#print axioms NatIR.MachineKernels.scalar_licm_cutpoints_machine
#print axioms NatIR.MachineKernels.counted_loop_cutpoints
#print axioms NatIR.MachineKernels.counted_loop_arm64

open NatIR NatIR.Arm64 in
example : validateArm64 RealPasses.arithmeticPost (RealPasses.arithmeticArm64.map fun
    | .alu .lsl size dst lhs rhs => .alu .lsr size dst lhs rhs
    | instr => instr) = false := by decide +kernel

open NatIR NatIR.Arm64 in
example :
    Program.run [.movz .x 0 0xabcd 48, .movk .x 0 0x1234 16, .movk .w 0 0x5678 0, .ret]
      ⟨[], [32]⟩ ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩ (fun _ => 0) #[] =
    Outcome.returned [0x12345678] #[] := by decide +kernel

section BinaryDecoderChecks

open NatIR NatIR.Arm64

-- These instruction words were cross-checked with Apple's ARM64 assembler.
private def encodingCases : List (UInt32 × Instr) := [
  (0x91448c83, .alu .add .x 3 4 (.imm 0x123000)),
  (0x5100a8c5, .alu .sub .w 5 6 (.imm 42)),
  (0x8b041462, .alu .add .x 2 3 (.shifted .lsl 4 5)),
  (0x4b877cc5, .alu .sub .w 5 6 (.shifted .asr 7 31)),
  (0x8ac8fce6, .alu .and .x 6 7 (.shifted .ror 8 63)),
  (0x2a0303e2, .alu .orr .w 2 31 (.reg 3)),
  (0xca46a445, .alu .eor .x 5 2 (.shifted .lsr 6 41)),
  (0x92009ce6, .alu .and .x 6 7 (.imm 0x00ff00ff00ff00ff)),
  (0x320107e6, .alu .orr .w 6 31 (.imm 0x80000001)),
  (0xd24104e6, .alu .eor .x 6 7 (.imm 0x8000000000000001)),
  (0x93c630a4, .extr .x 4 5 6 12),
  (0x138600a4, .extr .w 4 5 6 0),
  (0x93c4fc83, .alu .ror .x 3 4 (.imm 63)),
  (0x531f7ce6, .alu .lsr .w 6 7 (.imm 31)),
  (0xd3410128, .alu .lsl .x 8 9 (.imm 63)),
  (0x1ac42062, .alu .lsl .w 2 3 (.reg 4)),
  (0x9ac42462, .alu .lsr .x 2 3 (.reg 4)),
  (0x9ac42c62, .alu .ror .x 2 3 (.reg 4)),
  (0x92c24682, .movn .x 2 0x1234 32),
  (0x52a24682, .movz .w 2 0x1234 16),
  (0xf2eacf02, .movk .x 2 0x5678 48),
  (0xd65f03c0, .ret)
]

example : encodingCases.all (fun (word, instr) => decide (decodeWord word = some instr)) =
    true := by decide +kernel

-- ADDS, SP operands, RET X0, unrelated bitfield moves, and reserved encodings.
example : ([0x31000462, 0x910007e2, 0xb2400c5f, 0xd65f0000, 0xd3422062,
    0x0bc20020, 0x0b028020, 0x13808000, 0x13c00000, 0x1200fc00, 0x12400000,
    0x32800000, 0x52c24682] : List UInt32).all (fun word => (decodeWord word).isNone) =
    true := by decide +kernel

example : decodeBytes ⟨#[0xc0, 0x03, 0x5f, 0xd6]⟩ = some [.ret] := by decide +kernel
example : decodeBytes ⟨#[0xc0, 0x03, 0x5f]⟩ = none := by decide +kernel
example : decodeBytes ⟨#[0xd6, 0x5f, 0x03, 0xc0]⟩ = none := by decide +kernel

private def wrongShift : ByteArray :=
  -- Change LSL X2,X0,#3 to the equally valid LSR X2,X0,#3 encoding.
  ⟨(([0x02, 0xfc, 0x43, 0xd3] : List UInt8) ++
    RealPasses.arithmeticBytes.data.toList.drop 4).toArray⟩

example : (decodeBytes wrongShift).isSome = true := by decide +kernel
example : validateArm64Bytes RealPasses.arithmeticPost wrongShift = false := by decide +kernel

example : runBytes ⟨#[0x20, 0x20, 0xc2, 0x93, 0xc0, 0x03, 0x5f, 0xd6]⟩
    ⟨[64, 64, 64], [64]⟩ ⟨fun i => if i == 1 then 0x12 else 0x3456, fun _ => 0, fun _ => 0⟩
    (fun _ => 0) #[] = some (Outcome.returned [0x1200000000000034] #[]) := by decide +kernel

example : runBytes ⟨#[0, 0, 0x80, 0x12, 0xc0, 0x03, 0x5f, 0xd6]⟩ ⟨[], [32]⟩
    ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩ (fun _ => -1) #[] =
    some (Outcome.returned [0xffffffff] #[]) := by decide +kernel

end BinaryDecoderChecks

section ControlAndX64Checks

open NatIR

example : Arm64.decodeWord 0x17fffffb = some (.branch (-5)) := by decide +kernel
example : Arm64.decodeWord 0x540000a2 = some (.bcond .uge 5) := by decide +kernel
example : Arm64.decodeWord 0xf100105f = some (.cmp .x 2 (.imm 4)) := by decide +kernel
example : Arm64.decodeWord 0x34000040 = some (.cbz .w 0 false 2) := by decide +kernel
example : Arm64.decodeWord 0xb5ffffe1 = some (.cbz .x 1 true (-1)) := by decide +kernel

-- A W-register compare-and-branch ignores high bits without changing the tested register.
example : Arm64.runControlBytes
    ⟨#[0x40, 0, 0, 0x34, 0x20, 0, 0x80, 0xd2, 0xc0, 0x03, 0x5f, 0xd6]⟩
    ⟨[64], [64]⟩ 3 ⟨fun _ => 0x100000000, fun _ => 0, fun _ => 0⟩ (fun _ => 0) #[] =
    some (Outcome.returned [0x100000000] #[]) := by decide +kernel

example : Arm64.validateArm64ControlBytes RealPasses.arithmeticPost
    ⟨#[0xff, 0xff, 0xff, 0x17]⟩ = false := by decide +kernel

example : X64.decodeOne [0x48, 0x83, 0xf6, 0xff, 0xc3] =
    some (.alu .bxor .qword 6 (.imm (-1)), [0xc3]) := by decide +kernel
example : X64.decodeOne [0x47, 0x8d, 0x0c, 0x10] =
    some (.lea .dword 9 ⟨some 8, some (10, 1), 0⟩, []) := by decide +kernel
example : X64.decodeOne [0x48, 0x8b, 0x5d, 0xf8] =
    some (.mov .qword (.reg 3) (.mem ⟨some 5, none, -8⟩), []) := by decide +kernel
example : X64.decodeOne [0x49, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff] =
    some (.mov .qword (.reg 8) (.imm (-1)), []) := by decide +kernel
example : X64.decodeOne [0x48, 0x8d, 0x05, 0, 0, 0, 0] = none := by decide +kernel
example : X64.decodeBytes ⟨#[0x48, 0xc1, 0xe7]⟩ = none := by decide +kernel
example : X64.decodeBytes ⟨#[0xc3, 0xcc, 0xcc]⟩ = some [.ret] := by decide +kernel
example : X64.decodeBytes ⟨#[0xc3, 0x90]⟩ = none := by decide +kernel

-- Change the ChaCha epilogue's POP RBP to POP RBX, retaining the instruction length.
private def wrongRestore : ByteArray := ⟨RealPasses.chachaX64Bytes.data.set! 147 0x5b⟩
example : (X64.decodeBytes wrongRestore).isSome = true := by decide +kernel
example : X64.validateX64Bytes RealPasses.chachaPost wrongRestore = false := by decide +kernel

end ControlAndX64Checks


open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let modules := env.allImportedModuleNames
  let mut count : Nat := 0
  for (decl, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? decl then
      let moduleName := modules[idx.toNat]!
      if (`NatIR).isPrefixOf moduleName || (`ARM64).isPrefixOf moduleName ||
          (`X64).isPrefixOf moduleName then
        for dependency in ← collectAxioms decl do
          unless allowed.contains dependency do
            throwError "{decl} depends on disallowed axiom {dependency}"
        count := count + 1
  logInfo m!"Audited {count} NatIR, ARM64, and X64 declarations. No placeholders or custom axioms."
