import Backend
import Clever.Flow.Serial
import Clever.Backend.LLVM

namespace FlowEquivalence
open Clever.Flow

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem widthIndex (w : W) :
    Backend.flowWidthIndex w.bits.toUInt64 = (Serial.wIdx w).toUInt8 := by
  cases w <;> rfl

theorem pushWidth (b : ByteArray) (w : W) :
    Backend.putW b.data w.bits.toUInt64 = (Serial.pushW b w).data := by
  cases w <;> rfl

theorem pushBool (b : ByteArray) (v : Bool) :
    Backend.putBool b.data v = (Serial.pushBool b v).data := by
  cases v <;> rfl

theorem pushHint (b : ByteArray) (v : Option Bool) :
    Backend.putOptBool b.data (match v with | none => 0 | some false => 1 | some true => 2) =
    (Serial.pushOpt b v Serial.pushBool).data := by
  rcases v with _ | (_ | _) <;> rfl

theorem binaryMnemonic (k : BinOp) :
    Backend.lbin (Serial.binIdx k).toUInt8 = k.mnemonic.toUTF8.data := by
  cases k <;> decide +kernel

theorem isComparison (k : BinOp) :
    Backend.lcmp (Serial.binIdx k).toUInt8 = k.isComparison := by
  cases k <;> decide +kernel

def typeOf : VTy → Backend.FTy
  | .ptr => ⟨0,0⟩
  | .bv w => ⟨w.bits.toUInt64,0⟩
  | .vec w n => ⟨w.bits.toUInt64,n.toUInt64⟩

theorem pointerType :
    Backend.lty (typeOf .ptr) = .ok (Clever.Backend.LLVM.ty .ptr).toUTF8.data := by rfl

theorem scalarType (w : W) :
    Backend.lty (typeOf (.bv w)) = .ok (Clever.Backend.LLVM.ty (.bv w)).toUTF8.data := by
  cases w <;> rfl


-- The reference pushNat is opaque (partial). These are its two equations,
-- defined here by well-founded recursion so that the kernel can reduce them.
def leb (b : Array UInt8) (x : Nat) : Array UInt8 :=
  if x < 128 then b.push x.toUInt8
  else leb (b.push ((x % 128) + 128).toUInt8) (x / 128)
termination_by x
decreasing_by omega

private theorem high (x : Nat) :
    (x.toUInt8 ||| 128) = (x % 128 + 128).toUInt8 := by
  have bit : ∀ y : UInt8, (y ||| 128) = (y.toNat % 128 + 128).toUInt8 := by
    have table : ∀ i : Fin 256, (UInt8.ofFin i ||| 128) =
        ((UInt8.ofFin i).toNat % 128 + 128).toUInt8 := by decide +kernel
    intro y
    exact table y.toFin
  rw [bit]
  change ((UInt8.ofNat x).toNat % 128 + 128).toUInt8 = _
  rw [UInt8.toNat_ofNat']
  have h : x % 256 % 128 = x % 128 := by omega
  exact congrArg Nat.toUInt8 (congrArg (· + 128) h)

private def run {α : Type} (small : α → Bool) (byte : α → UInt8) (next : α → α)
    (i fuel : Nat) (b : Array UInt8) (x : α) :=
  let final := Backend.loopNat (m := Id) i fuel (b,x) fun _ s =>
    if small s.2 then pure (.done s)
    else pure (.yield (s.1.push (byte s.2 ||| 128), next s.2))
  final.1.push (byte final.2)

private theorem run_eq {α : Type} (small : α → Bool) (byte : α → UInt8) (next : α → α)
    (val : α → Nat) (hs : ∀ x, small x = true ↔ val x < 128)
    (hb : ∀ x, byte x = (val x).toUInt8) (hn : ∀ x, val (next x) = val x / 128)
    (i fuel : Nat) (b : Array UInt8) (x : α) (bound : val x < 128 ^ (fuel + 1)) :
    run small byte next i fuel b x = leb b (val x) := by
  induction fuel generalizing i b x with
  | zero =>
    have h : val x < 128 := by simpa using bound
    rw [leb, ite_eq_left h, ← hb]
    rfl
  | succ fuel ih =>
    rw [leb]
    by_cases h : val x < 128
    · rw [ite_eq_left h, ← hb]
      simp [run, Backend.loopNat, (hs x).mpr h]
      rfl
    · rw [ite_eq_right h, ← high, ← hb, ← hn]
      have h' : small x ≠ true := mt (hs x).mp h
      have bd : val (next x) < 128 ^ (fuel + 1) := by
        rw [hn, Nat.div_lt_iff_lt_mul (by decide)]
        rwa [Nat.pow_succ 128 (fuel+1)] at bound
      rw [← ih (i+1) _ _ bd]
      simp [run, Backend.loopNat, h']

theorem leb64 (b : Array UInt8) (x : UInt64) :
    Backend.putNat b x = leb b x.toNat := by
  change run (fun y : UInt64 => decide (y < 128)) (·.toUInt8) (· >>> 7) 0 9 b x = _
  apply run_eq _ _ _ UInt64.toNat
  · intro y
    simp [UInt64.lt_iff_toNat_lt]
  · intro y
    rfl
  · intro y
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  · exact Nat.lt_trans x.toNat_lt (by decide)

theorem leb128 (b : Array UInt8) (x : BitVec 128) :
    Backend.putWide b x = leb b x.toNat := by
  change run (fun y : BitVec 128 => decide (y < 128)) (fun y => ⟨y.setWidth 8⟩)
    (· >>> (7#128)) 0 18 b x = _
  apply run_eq _ _ _ BitVec.toNat
  · intro y
    simp [BitVec.lt_def]
  · intro y
    rfl
  · intro y
    change (y >>> (7 : Nat)).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  · exact Nat.lt_trans x.isLt (by decide)


theorem pushScalar (b : ByteArray) (w : W) :
    Backend.putTy b.data (typeOf (.bv w)) = (Serial.pushTy b (.bv w)).data := by
  cases w <;> rfl

theorem pushPointer (b : ByteArray) :
    Backend.putTy b.data (typeOf .ptr) = (Serial.pushTy b .ptr).data := by rfl

theorem pushVector (b : ByteArray) (w : W) (n : UInt64) (h : n ≠ 0) :
    Backend.putTy b.data ⟨w.bits.toUInt64,n⟩ =
      leb (Serial.pushW (b.push 2) w).data n.toNat := by
  rw [← leb64]
  cases w <;> simp [Backend.putTy, h] <;> rfl

theorem pushImmediate (b : ByteArray) (w : W) (x : BitVec 128) :
    Backend.putOp b.data ⟨w.bits.toUInt64,x⟩ =
      leb (Serial.pushW (b.push 1) w).data x.toNat := by
  rw [← leb128]
  cases w <;> rfl

theorem pushLocalId (b : ByteArray) (x : UInt64) :
    Backend.putOp b.data ⟨0, x.toBitVec.setWidth 128⟩ = leb (b.push 0).data x.toNat := by
  change Backend.putWide (b.push 0).data (x.toBitVec.setWidth 128) = _
  rw [leb128, BitVec.toNat_setWidth, UInt64.toNat_toBitVec,
      Nat.mod_eq_of_lt (Nat.lt_trans x.toNat_lt (by decide))]

theorem vectorType (w : W) (n : Nat)
    (hn : n ∈ [1, 2, 4, 8, 16, 32, 48, 64]) :
    Backend.lty (typeOf (.vec w n)) = .ok (Clever.Backend.LLVM.ty (.vec w n)).toUTF8.data := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases w <;> rfl

theorem voidResult :
    Backend.lresult #[] = .ok (Clever.Backend.LLVM.resultTy []).toUTF8.data := by rfl

theorem scalarResult (w : W) :
    Backend.lresult #[typeOf (.bv w)] = .ok (Clever.Backend.LLVM.resultTy [.bv w]).toUTF8.data := by
  cases w <;> rfl

theorem overflowResult (w : W) :
    Backend.lresult #[typeOf (.bv w),typeOf (.bv .w1)] =
      .ok (Clever.Backend.LLVM.resultTy [.bv w,.bv .w1]).toUTF8.data := by
  cases w <;> rfl

theorem runtimeSymbol (s : String)
    (h : s ∈ ["sysio_boot", "sysio_memcpy", "sysio_memmove", "sysio_memset",
      "sysio_memcmp", "sysio_strlen", "sysio_bzero"]) :
    Backend.lsym s.toUTF8.data = .ok (Clever.Backend.LLVM.symbol s).toUTF8.data := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

#print axioms widthIndex
#print axioms pushWidth
#print axioms pushBool
#print axioms pushHint
#print axioms binaryMnemonic
#print axioms isComparison
#print axioms pointerType
#print axioms scalarType
#print axioms leb64
#print axioms leb128
#print axioms pushScalar
#print axioms pushPointer
#print axioms pushVector
#print axioms pushImmediate
#print axioms pushLocalId
#print axioms vectorType
#print axioms voidResult
#print axioms scalarResult
#print axioms overflowResult
#print axioms runtimeSymbol
end FlowEquivalence
