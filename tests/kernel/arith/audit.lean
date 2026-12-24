import Clever.Kernel.Kernel
import Clever.Flow.Linear.Lemmas

/-! Axioms of the verified arithmetic rules (ARITH_KERNEL_RECEIPTS.md): the `nlinarith`
checker and its parts, the extended `linear` translation (variable-divisor Euclid, variable
products, bit-operation bounds, bit extraction), the stand-alone rule statements, and the Flow
fact lemmas behind the new strict no-abort eliminations. tests/kernel/arith/run.sh accepts only
`propext`, `Classical.choice` and `Quot.sound`. -/

#print axioms Clever.Kernel.checkNonlinear_sound
#print axioms Clever.Kernel.checkLinear_sound
#print axioms Clever.Kernel.derives_valid
#print axioms Clever.Kernel.checkLaws_sound
#print axioms Clever.Kernel.productFact_spec
#print axioms Clever.Kernel.prodOuter_spec
#print axioms Clever.Kernel.prodInner_spec
#print axioms Clever.Kernel.Branch.addProducts_spec
#print axioms Clever.Kernel.negBranches_complete
#print axioms Clever.Kernel.linWord_spec
#print axioms Clever.Kernel.addMulVar_spec
#print axioms Clever.Kernel.addDivVar_spec
#print axioms Clever.Kernel.addBitRel_spec
#print axioms Clever.Kernel.addDivRem_spec
#print axioms Clever.Kernel.canonDef_eval
#print axioms Clever.Kernel.Branch.intern_spec
#print axioms Clever.Kernel.euclid_bv
#print axioms Clever.Kernel.nonneg_product
#print axioms Clever.Kernel.index2d_lt
#print axioms Clever.Kernel.and_le_mask
#print axioms Clever.Kernel.lshr_eq_div
#print axioms Clever.Kernel.wrap_add_exact
#print axioms Clever.Kernel.wrap_mul_exact
#print axioms Clever.Flow.Linear.Lemmas.urem_le
#print axioms Clever.Flow.Linear.Lemmas.urem_lt
#print axioms Clever.Flow.Linear.Lemmas.udiv_le
#print axioms Clever.Flow.Linear.Lemmas.udiv_lt_of_lt_mul
#print axioms Clever.Flow.Linear.Lemmas.udiv_ge_of_mul_le
#print axioms Clever.Flow.Linear.Lemmas.mul_fit_of_le
#print axioms Clever.Flow.Linear.Lemmas.mulhi_zero_of_fit
#print axioms Clever.Flow.Linear.Lemmas.mul_mccormick
#print axioms Clever.Flow.Linear.Lemmas.mul_gap
