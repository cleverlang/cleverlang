import Lean
import NatIR.Soundness

/-! Facts shared by the ARM64 and x86-64 machine models: instruction-field extraction,
signed-overflow characterizations, and publication of machine registers by NatIR code. -/

namespace NatIR.Machine

/-- Bits `[low, low + count)` of an instruction word. -/
abbrev bits (word : BitVec n) (low count : Nat) : BitVec count := word.extractLsb' low count

theorem bits_append_high (a : BitVec n) (b : BitVec m) (low count : Nat) (h : m ≤ low) :
    bits (a ++ b) low count = bits a (low - m) count := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [bits, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
    Bool.true_and]
  rw [ite_eq_right (by omega)]
  congr 1
  omega

theorem bits_append_low (a : BitVec n) (b : BitVec m) (low count : Nat) (h : low + count ≤ m) :
    bits (a ++ b) low count = bits b low count := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [bits, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
    Bool.true_and]
  rw [ite_eq_left (by omega)]

theorem bits_all (a : BitVec n) (low : Nat) (h : low = 0) : bits a low n = a := by
  subst h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [bits, hi]

open Lean Meta in
/-- Evaluate a closed field extraction. The kernel checks the result by reduction. -/
dsimproc_decl reduceBits (bits _ _ _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  let some count ← getNatValue? e.appArg! | return .continue
  let .lit (.natVal value) ← whnfD (← mkAppM ``BitVec.toNat #[e]) | return .continue
  return .done (toExpr (BitVec.ofNat count value))

/-- Resolve field extractions from a right-nested concatenation headed by a literal opcode,
without normalizing the width of the concatenation. -/
macro "resolve_fields" "[" defs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (disch := decide) only [$defs,*, bits_append_high, bits_append_low, bits_all,
    reduceBits, BitVec.reduceEq, BitVec.reduceNe, ite_true, ite_false,
    reduceIte, false_and, true_and, and_true, or_false, false_or, ne_eq, not_true,
    not_false_eq_true])

theorem bits_join (a : BitVec n) (low mid high : Nat) :
    bits a (low + mid) high ++ bits a low mid = bits a low (high + mid) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [bits, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  split
  · simp [*]
  · have : i - mid < high := by omega
    simp only [this, hi, decide_true, Bool.true_and]
    congr 1
    omega

/-- A flag as the 0/1 word produced by a NatIR comparison. -/
def bit (b : Bool) : Word := (BitVec.ofBool b).setWidth 64

theorem bit_ne_zero (b : Bool) : (bit b != 0) = b := by cases b <;> decide

/-- Signed overflow: the exact integer result differs from the wrapped one. -/
def addOverflow (a b : BitVec w) : Bool := (a + b).toInt != a.toInt + b.toInt
def subOverflow (a b : BitVec w) : Bool := (a - b).toInt != a.toInt - b.toInt

/-- The widths of general-register arithmetic. -/
def Scalar (w : Nat) : Prop := w = 32 ∨ w = 64

theorem addOverflow_eq {w : Nat} (hw : Scalar w) (a b : BitVec w) :
    addOverflow a b = ((a + b).slt a ^^ b.slt 0#w) := by
  rcases hw with rfl | rfl <;>
  · rw [Bool.eq_iff_iff]
    simp only [addOverflow, BitVec.slt, bne_iff_ne, ne_eq, Bool.xor, decide_eq_decide]
    have ha := a.isLt
    have hb := b.isLt
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

theorem subOverflow_eq {w : Nat} (hw : Scalar w) (a b : BitVec w) :
    subOverflow a b = (a.slt b ^^ (a - b).slt 0#w) := by
  rcases hw with rfl | rfl <;>
  · rw [Bool.eq_iff_iff]
    simp only [subOverflow, BitVec.slt, bne_iff_ne, ne_eq, Bool.xor, decide_eq_decide]
    have ha := a.isLt
    have hb := b.isLt
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

theorem add_carry_eq {w : Nat} (a b : BitVec w) :
    decide (2 ^ w ≤ a.toNat + b.toNat) = (a + b).ult a := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [BitVec.ult, BitVec.toNat_add, decide_eq_decide]
  by_cases h : 2 ^ w ≤ a.toNat + b.toNat
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem trim {w : Nat} (hw : Scalar w) (v : BitVec w) : (v.setWidth 64).setWidth w = v := by
  rcases hw with rfl | rfl <;> simp

theorem zero_trim (w : Nat) : (0 : Word).setWidth w = 0#w := by simp

theorem eval_slt (w : Nat) (x y : Word) :
    Cmp.eval .slt w x y = bit ((x.setWidth w).slt (y.setWidth w)) := rfl
theorem eval_ult (w : Nat) (x y : Word) :
    Cmp.eval .ult w x y = bit ((x.setWidth w).ult (y.setWidth w)) := rfl
theorem eval_uge (w : Nat) (x y : Word) :
    Cmp.eval .uge w x y = bit ((y.setWidth w).ule (x.setWidth w)) := rfl
theorem eval_eq (w : Nat) (x y : Word) :
    Cmp.eval .eq w x y = bit (x.setWidth w == y.setWidth w) := rfl
theorem eval_ne (w : Nat) (x y : Word) :
    Cmp.eval .ne w x y = bit (x.setWidth w != y.setWidth w) := rfl
theorem eval_xor_bit (p q : Bool) : Bin.eval .bxor 64 (bit p) (bit q) = bit (p ^^ q) := by
  cases p <;> cases q <;> decide

theorem run_assign (input : Inputs) (carry : List Reg) (regs : Regs) (mem : Memory)
    (dst : Reg) (rhs : Expr Reg) (next : Code) (h : carry.contains dst = true) :
    (Code.assign dst rhs next).run input carry regs regs mem =
      next.run input carry (regs.set dst (rhs.eval input regs))
        (regs.set dst (rhs.eval input regs)) mem := by
  simp only [Code.run, Regs.publish, h, ite_true]

theorem range_contains {n r : Nat} (h : r < n) : (List.range n).contains r = true := by
  simpa using h

theorem set_same (regs : Regs) (r : Reg) (v : Word) : regs.set r v r = v := by
  simp [Regs.set]

theorem set_other (regs : Regs) {r q : Reg} (v : Word) (h : q ≠ r) : regs.set r v q = regs q := by
  simp [Regs.set, h]

/-- The four predicates determined by a subtraction, in terms of its operands. -/
theorem sub_eq_zero_iff (a b : BitVec w) : (a - b == 0#w) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact BitVec.sub_eq_iff_eq_add.trans (by simp)

theorem ule_iff (a b : BitVec w) : a.ule b = (a.ult b || a == b) := by
  rw [Bool.eq_iff_iff]
  simp only [BitVec.ule, BitVec.ult, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    ← BitVec.toNat_inj]
  omega

theorem ule_not (a b : BitVec w) : b.ule a = !a.ult b := by
  rw [Bool.eq_iff_iff]
  simp [BitVec.ule, BitVec.ult]

theorem sle_iff (a b : BitVec w) : a.sle b = (a.slt b || a == b) := by
  rw [Bool.eq_iff_iff]
  simp only [BitVec.sle, BitVec.slt, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    ← BitVec.toInt_inj]
  omega

theorem sle_not (a b : BitVec w) : b.sle a = !a.slt b := by
  rw [Bool.eq_iff_iff]
  simp [BitVec.sle, BitVec.slt]

/-- Reducing a shift count with a mask is reduction modulo the operand width. -/
theorem masked_count {w : Nat} (hw : Scalar w) (x : Word) :
    (((x.setWidth w &&& (BitVec.ofNat 64 (w - 1)).setWidth w).setWidth 64).setWidth w).toNat =
      (x.setWidth w).toNat % w := by
  rcases hw with rfl | rfl
  · have := Nat.and_two_pow_sub_one_eq_mod (x.setWidth 32).toNat 5
    have hlt := Nat.mod_lt (x.setWidth 32).toNat (show 0 < 32 by decide)
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat] at *
    simp at this ⊢
    omega
  · have := Nat.and_two_pow_sub_one_eq_mod x.toNat 6
    simp at this ⊢
    omega

/-- The number of bytes read by the fetch stage, clipped at the end of memory. -/
def fetchBytes (mem : Memory) (pc : Word) (count : Nat) : List (BitVec 8) :=
  (mem.toList.drop pc.toNat).take count

end NatIR.Machine
