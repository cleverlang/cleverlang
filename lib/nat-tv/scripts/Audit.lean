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

open NatIR NatIR.Arm64 in
example : validateArm64 RealPasses.arithmeticPost (RealPasses.arithmeticArm64.map fun
    | .alu .lsl size dst lhs rhs => .alu .lsr size dst lhs rhs
    | instr => instr) = false := by decide +kernel

open NatIR NatIR.Arm64 in
example :
    Program.run [.movz .x 0 0xabcd 48, .movk .x 0 0x1234 16, .movk .w 0 0x5678 0, .ret]
      ⟨[], [32]⟩ ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩ (fun _ => 0) #[] =
    Outcome.returned [0x12345678] #[] := by decide +kernel


open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let modules := env.allImportedModuleNames
  let mut count : Nat := 0
  for (decl, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? decl then
      if (`NatIR).isPrefixOf modules[idx.toNat]! then
        for dependency in ← collectAxioms decl do
          unless allowed.contains dependency do
            throwError "{decl} depends on disallowed axiom {dependency}"
        count := count + 1
  logInfo m!"Audited {count} NatIR declarations. No placeholders or custom axioms."
