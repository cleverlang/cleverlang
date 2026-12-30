import Lean
import Clever.Kernel.Kernel
import Clever.Kernel.LeanRoute
import Clever.Kernel.Rec.Sound
import Clever.Kernel.Rec.Memo
import Clever.Kernel.FromCoreSound
import Clever.Kernel.Rec.FromCoreSound
import Clever.Core.Recursion

/-! The axioms of the Clever kernel's metatheory (SPEC-v3 §9.2, §9.6): soundness of `infer`,
of the `bv` rule, of every rule of `inferP` and of `checkLaw`/`checkLaws` (what `clever
prove` runs), the substitution lemmas behind them, and consistency. Run by
tests/kernel/run.sh, which accepts only `propext`, `Classical.choice` and `Quot.sound`. -/

#print axioms Clever.Kernel.infer_sound
#print axioms Clever.Kernel.checkBV_sound
#print axioms Clever.Kernel.checkLinear_sound
#print axioms Clever.Kernel.checkNonlinear_sound
#print axioms Clever.Kernel.checkRing_sound
#print axioms Clever.Kernel.checkModP_sound
#print axioms Clever.Kernel.checkLaw_sound
#print axioms Clever.Kernel.consistent_kernel
#print axioms Clever.Kernel.derives_valid
#print axioms Clever.Kernel.kernel
#print axioms Clever.Kernel.Blast.share
#print axioms Clever.Kernel.Blast.iteE
#print axioms Clever.Kernel.Blast.trans
#print axioms Clever.Kernel.Blast.Binds.push
#print axioms Clever.Kernel.Blast.readE
#print axioms Clever.Kernel.Blast.claimBit
#print axioms Clever.Kernel.checkBVBin_sound
#print axioms Clever.Kernel.Env.set_get
#print axioms Clever.Kernel.BOp.eval_eq_evalBounded
#print axioms Clever.Kernel.Rec.Memo.execute_eq
#print axioms Clever.Kernel.goal_eval
#print axioms Clever.Kernel.den_eq
#print axioms Clever.Kernel.inferP_sound
#print axioms Clever.Kernel.checkLaws_sound
#print axioms Clever.Kernel.den_replace
#print axioms Clever.Kernel.den_replace_congr
#print axioms Clever.Kernel.den_congr_reads
#print axioms Clever.Core.Recursion.packed_lt_iff
#print axioms Clever.Core.Recursion.packed_lt_bound
#print axioms Clever.Kernel.den_closed
#print axioms Clever.Kernel.den_upd_same

/-! `ac_rfl`, `tauto`, `by_contra` and the built-in `simp` rules (`Clever/Kernel/AC.lean`,
`Tauto.lean`, `Simp.lean`). -/

#print axioms Clever.Kernel.checkAC_sound
#print axioms Clever.Kernel.val_canon
#print axioms Clever.Kernel.checkTauto_sound
#print axioms Clever.Kernel.contra_valid
#print axioms Clever.Kernel.simp_valid
#print axioms Clever.Kernel.den_simpNorm

/-! The data kernel (SPEC-v3 §9.3 K1, `Clever/Kernel/Rec/`): soundness of `check` and of
`checkLaw`/`checkLaws`, consistency, each rule, the fuel semantics, the type checker, the
simplifier and the bridge to the word kernel. -/

#print axioms Clever.Kernel.Rec.check_sound
/-! The array theory (`Clever/Kernel/Rec/Array.lean`, `ArraySound.lean`): the built-in
read-over-write laws, extensionality over chains of writes, and the evaluation lemmas of
`$len`, `$get`, `$set` they rest on. -/
#print axioms Clever.Kernel.Rec.arrLaw_holds
#print axioms Clever.Kernel.Rec.valid_arr
#print axioms Clever.Kernel.Rec.valid_ext
#print axioms Clever.Kernel.Rec.chain_inv
#print axioms Clever.Kernel.Rec.len_inv
#print axioms Clever.Kernel.Rec.len_fuel
#print axioms Clever.Kernel.Rec.get_inv
#print axioms Clever.Kernel.Rec.get_fuel
#print axioms Clever.Kernel.Rec.set_inv
#print axioms Clever.Kernel.Rec.set_fuel
#print axioms Clever.Kernel.Rec.hasTy_dec
#print axioms Clever.Kernel.Rec.hasTy_dec_inj
#print axioms Clever.Kernel.Rec.setBase_varBound
#print axioms Clever.Kernel.Rec.checkLaw_sound
#print axioms Clever.Kernel.Rec.checkLaws_sound
#print axioms Clever.Kernel.Rec.consistent
#print axioms Clever.Kernel.Rec.den_stable
#print axioms Clever.Kernel.Rec.den_det
#print axioms Clever.Kernel.Rec.map_refine
#print axioms Clever.Kernel.Rec.den_pres
#print axioms Clever.Kernel.Rec.simple_total
#print axioms Clever.Kernel.Rec.strict_def
#print axioms Clever.Kernel.Rec.norm_exact
#print axioms Clever.Kernel.Rec.toWord_correct
#print axioms Clever.Kernel.Rec.valid_bv
#print axioms Clever.Kernel.Rec.valid_inst
#print axioms Clever.Kernel.Rec.valid_gen
#print axioms Clever.Kernel.Rec.valid_gnorm
#print axioms Clever.Kernel.Rec.valid_unfold
#print axioms Clever.Kernel.Rec.valid_induct
#print axioms Clever.Kernel.Rec.valid_measure
#print axioms Clever.Kernel.Rec.valid_minduct
#print axioms Clever.Kernel.Rec.valid_ecases
#print axioms Clever.Kernel.Rec.valid_rwLaw
#print axioms Clever.Kernel.Rec.checkGoals_sound

/-! The word translation `fromCore` preserves the meaning of Core (`CoreSem`), traps
included (`Clever/Kernel/FromCoreSound.lean`, SPEC-v3 §9.7). -/

#print axioms Clever.Kernel.FromCoreSound.all
#print axioms Clever.Kernel.FromCoreSound.shareV_ok
#print axioms Clever.Kernel.FromCoreSound.argsRel_congr
#print axioms Clever.Kernel.FromCoreSound.finish_ok
#print axioms Clever.Kernel.FromCoreSound.law_sound
#print axioms Clever.Kernel.FromCoreSound.law_valid
#print axioms Clever.Kernel.FromCoreSound.ensures_sound
#print axioms Clever.Kernel.FromCoreSound.ensures_valid

/-! The data translation `Rec.FromCore` preserves the meaning of Core's data fragment
(`Rec.CoreSem`), traps included (`Clever/Kernel/Rec/FromCoreSound.lean`). -/

#print axioms Clever.Kernel.Rec.FromCoreSound.law_sound
#print axioms Clever.Kernel.Rec.FromCoreSound.law_sound_first
#print axioms Clever.Kernel.Rec.FromCoreSound.law_sound_den
#print axioms Clever.Kernel.Rec.FromCoreSound.law_valid
#print axioms Clever.Kernel.Rec.FromCoreSound.law_core
#print axioms Clever.Kernel.Rec.FromCoreSound.lawK_sound
#print axioms Clever.Kernel.Rec.FromCoreSound.lawK_sound_first
#print axioms Clever.Kernel.Rec.FromCoreSound.lawK_sound_den
#print axioms Clever.Kernel.Rec.FromCoreSound.lawK_valid
#print axioms Clever.Kernel.Rec.FromCoreSound.lawK_core
#print axioms Clever.Kernel.Rec.FromCoreSound.bindLawParams_ok
#print axioms Clever.Kernel.Rec.FromCoreSound.bindLawParams_nodup_fresh
#print axioms Clever.Kernel.Rec.FromCoreSound.all
#print axioms Clever.Kernel.Rec.FromCoreSound.pe_call
#print axioms Clever.Kernel.Rec.FromCoreSound.pe_ofPlace
#print axioms Clever.Kernel.Rec.FromCoreSound.pe_arrayLit
#print axioms Clever.Kernel.Rec.FromCoreSound.pe_arrayRepeat
#print axioms Clever.Kernel.Rec.FromCoreSound.pe_index
#print axioms Clever.Kernel.Rec.FromCoreSound.pe_sliceOp
#print axioms Clever.Kernel.Rec.FromCoreSound.ps_letTuple
#print axioms Clever.Kernel.Rec.FromCoreSound.ps_assign_index
#print axioms Clever.Kernel.Rec.FromCoreSound.ps_forRange
#print axioms Clever.Kernel.Rec.FromCoreSound.pf_fnIndex
#print axioms Clever.Kernel.Rec.FromCoreSound.pt_tailStmts
#print axioms Clever.Kernel.Rec.FromCoreSound.callK_ok
#print axioms Clever.Kernel.Rec.FromCoreSound.branchesK_ok
#print axioms Clever.Kernel.Rec.FromCoreSound.loopK_for_ok
#print axioms Clever.Kernel.Rec.FromCoreSound.loopK_while_ok
#print axioms Clever.Kernel.Rec.FromCoreSound.checkpoint_join_ok
#print axioms Clever.Kernel.Rec.FromCoreSound.pek_exprK
#print axioms Clever.Kernel.Rec.FromCoreSound.psk_stmtsK
#print axioms Clever.Kernel.Rec.FromCoreSound.callOK_all
#print axioms Clever.Kernel.Rec.FromCoreSound.cT_sig
#print axioms Clever.Kernel.Rec.FromCoreSound.evalK_lift
#print axioms Clever.Kernel.Rec.FromCoreSound.totalIn_eq
#print axioms Clever.Kernel.Rec.FromCoreSound.place_ok
#print axioms Clever.Kernel.Rec.FromCoreSound.args_ok
#print axioms Clever.Kernel.Rec.FromCoreSound.joinEnv_envRel
#print axioms Clever.Kernel.Rec.FromCoreSound.readPlace_ne_trap
#print axioms Clever.Kernel.Rec.FromCoreSound.extendsSt_kf
#print axioms Clever.Kernel.Rec.FromCoreSound.GQ.frame
#print axioms Clever.Kernel.Rec.FromCoreSound.joinEnv_rel
#print axioms Clever.Kernel.Rec.FromCoreSound.lookup_joinEnvK
#print axioms Clever.Kernel.Rec.FromCoreSound.visible_lookup
#print axioms Clever.Kernel.Rec.FromCoreSound.binop_ok
#print axioms Clever.Kernel.Rec.FromCoreSound.enc_beq
#print axioms Clever.Kernel.Rec.FromCoreSound.tyOf_adt
#print axioms Clever.Kernel.Rec.FromCoreSound.tyOf_tyok
#print axioms Clever.Kernel.Rec.FromCoreSound.EnvRel.merge
#print axioms Clever.Kernel.Rec.FromCoreSound.pe_cases
#print axioms Clever.Kernel.Rec.FromCoreSound.cases_suffix
#print axioms Clever.Kernel.Rec.FromCoreSound.ev_armCond
#print axioms Clever.Kernel.Rec.FromCoreSound.frag_k
#print axioms Clever.Kernel.Rec.FromCoreSound.record_ok
#print axioms Clever.Kernel.Rec.FromCoreSound.mf_eq
#print axioms Clever.Kernel.Rec.FromCoreSound.armsE_ok
#print axioms Clever.Kernel.Rec.FromCoreSound.pe_cases_core
#print axioms Clever.Kernel.Rec.FromCoreSound.pe_ite
#print axioms Clever.Kernel.Rec.FromCoreSound.pe_andor
#print axioms Clever.Kernel.Rec.tyEq_iff

/-! The least fixed point of a signature as a callee (`Clever/Kernel/Rec/Lim.lean`): it never
runs out of fuel, unfolds exactly, and agrees with the fuel semantics where it has a value. -/

#print axioms Clever.Kernel.Rec.cT_unfold
#print axioms Clever.Kernel.Rec.cT_ne_more
#print axioms Clever.Kernel.Rec.cT_ok_den
#print axioms Clever.Kernel.Rec.holds_cT
#print axioms Clever.Kernel.Rec.den_cT
#print axioms Clever.Kernel.Rec.lim_den

-- Make --run enforce the allowlist for the translation even outside the shell suite.
open Lean in
elab "translationAxioms" : term => do
  let mut deps : List Name := []
  for n in [``Clever.Kernel.FromCoreSound.law_valid, ``Clever.Kernel.FromCoreSound.ensures_valid] do
    deps := (← collectAxioms n).toList ++ deps
  return toExpr deps.eraseDups

def main : IO Unit := do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in translationAxioms do
    unless allowed.contains ax do throw (IO.userError s!"unexpected translation axiom {ax}")
