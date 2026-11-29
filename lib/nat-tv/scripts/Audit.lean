import NatIR

#print axioms NatIR.Expr.eval_subst
#print axioms NatIR.SymExpr.eval_lift
#print axioms NatIR.Code.run_symbolize
#print axioms NatIR.runCFG_map
#print axioms NatIR.Function.run_symbolic
#print axioms NatIR.validate_sound
#print axioms NatIR.validate_dumps_sound
#print axioms NatIR.RealPasses.arithmetic
#print axioms NatIR.RealPasses.signed_branch
#print axioms NatIR.RealPasses.chacha_quarter_round
#print axioms NatIR.RealPasses.sha256_benchmark_compression
#print axioms NatIR.RealPasses.sha256_portable_compression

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
