import Clever.Prim

/-!
# Clever.Prim.BoundsProofs — `Prim.resultMax` holds of the reference semantics

The optimizer's intervals, the linear engine (as an atom axiom) and the translation
validator take `Prim.resultMax p k = some m` to mean: result `k` of `p` is at most `m`.
This file proves it against `Prim.eval`, the reference semantics:

* `ctz_le`, `clz_le`: `ctz` / `clz` of any value are at most the width;
* `compress_count_le`: the count of `compressLanes` is at most 16, on any arguments;
* `laneMask_lt`: `laneMask` of `n` lanes is below `2^n`, for well-formed vectors (at most
  `n` lanes, each below `2^bits`, which the interpreter's checker guarantees);
* `resultMax_sound`: the three together, for every primitive that has a bound.

Standard axioms only (`proofs/validate_audit.lean` lists them).
-/

namespace Clever.Prim.Bounds

open Clever

theorem find_range_getD_le (k : Nat) (f : Nat → Bool) :
    ((List.range k).find? f).getD k ≤ k := by
  cases h : (List.range k).find? f with
  | none => simp
  | some i =>
    have := List.mem_of_find?_eq_some h
    simp [List.mem_range] at this
    simp; omega

theorem trailingZeros_le (k n : Nat) : ScalarPrim.trailingZeros k n ≤ k :=
  find_range_getD_le k _

theorem leadingZeros_le (k n : Nat) : ScalarPrim.leadingZeros k n ≤ k :=
  find_range_getD_le k _

/-- The kept lanes of `compressLanes`: an array grown by at most one per step. -/
theorem foldl_push_size (l : List Nat) (c : Nat → Bool) (g : Nat → Nat) (acc : Array Nat) :
    (l.foldl (fun acc i => if c i then acc.push (g i) else acc) acc).size ≤ acc.size + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    split
    · have := ih (acc.push (g x)); simp at this; omega
    · have := ih acc; omega

/-- `(x >>> (b-1)) <<< i ≤ 2^i` for a lane `x < 2^b`. -/
theorem top_bit_term_le (b x i : Nat) (hb : 1 ≤ b) (hx : x < 2 ^ b) :
    (x >>> (b - 1)) <<< i ≤ 2 ^ i := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have h2 : 2 ^ b = 2 ^ (b - 1) * 2 := by
    rw [← Nat.pow_succ]; congr 1; omega
  have : x / 2 ^ (b - 1) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; rw [h2] at hx; rw [Nat.mul_comm]; exact hx
  have : x / 2 ^ (b - 1) ≤ 1 := by omega
  calc x / 2 ^ (b - 1) * 2 ^ i ≤ 1 * 2 ^ i := Nat.mul_le_mul_right _ this
    _ = 2 ^ i := Nat.one_mul _

/-- One term of `laneMask`: the top bit of lane `p.1` at bit `p.2`. -/
def term (b : Nat) (p : Nat × Nat) : Nat := (p.1 >>> (b - 1)) <<< p.2

theorem mask_sum_le (b : Nat) (hb : 1 ≤ b) (l : List Nat) (hl : ∀ x ∈ l, x < 2 ^ b)
    (s acc : Nat) :
    ((l.zipIdx s).map (term b)).foldl (· + ·) acc + 2 ^ s ≤ acc + 2 ^ (s + l.length) := by
  induction l generalizing s acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.zipIdx_cons, List.map_cons, List.foldl_cons, List.length_cons]
    have ht : term b (x, s) ≤ 2 ^ s := top_bit_term_le b x s hb (hl x (by simp))
    have hi := ih (fun y hy => hl y (by simp [hy])) (s + 1) (acc + term b (x, s))
    have e1 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ]; omega
    have e2 : s + 1 + xs.length = s + (xs.length + 1) := by omega
    rw [e2, e1] at hi
    omega

theorem evalRed_mask_lt (b : Nat) (hb : 1 ≤ b) (a : Array Nat) (hl : ∀ x ∈ a.toList, x < 2 ^ b) :
    VecPrim.evalRed .mask b a < 2 ^ a.size := by
  have h := mask_sum_le b hb a.toList hl 0 0
  have e : VecPrim.evalRed .mask b a = ((a.toList.zipIdx 0).map (term b)).foldl (· + ·) 0 := by
    simp only [VecPrim.evalRed]; rfl
  rw [e]
  simp only [Nat.pow_zero, Nat.zero_add, Array.length_toList] at h
  omega

/-! ## The results of `eval` -/

theorem ctz_le (w : Flow.W) (args : List PVal) (w' : Flow.W) (n : Nat)
    (h : (ScalarPrim.eval (.ctz w) args)[0]? = some (.bv w' n)) : n ≤ w.bits := by
  rcases args with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · simp [ScalarPrim.eval] at h
  · cases x with
    | bv _ a => simp [ScalarPrim.eval] at h; obtain ⟨-, rfl⟩ := h; exact trailingZeros_le _ _
    | vec _ _ => simp [ScalarPrim.eval] at h
  · cases x <;> simp [ScalarPrim.eval] at h

theorem clz_le (w : Flow.W) (args : List PVal) (w' : Flow.W) (n : Nat)
    (h : (ScalarPrim.eval (.clz w) args)[0]? = some (.bv w' n)) : n ≤ w.bits := by
  rcases args with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · simp [ScalarPrim.eval] at h
  · cases x with
    | bv _ a => simp [ScalarPrim.eval] at h; obtain ⟨-, rfl⟩ := h; exact leadingZeros_le _ _
    | vec _ _ => simp [ScalarPrim.eval] at h
  · cases x <;> simp [ScalarPrim.eval] at h

theorem evalCompress_count_le (l : Flow.W) (lanes : Nat) (args : List PVal) (w' : Flow.W) (n : Nat)
    (h : (VecPrim.evalCompress l lanes args)[1]? = some (.bv w' n)) : n ≤ lanes := by
  rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
  · simp [VecPrim.evalCompress] at h
  · cases x <;> simp [VecPrim.evalCompress] at h
  · cases x with
    | bv _ _ => cases y <;> simp [VecPrim.evalCompress] at h
    | vec _ v =>
      cases y with
      | vec _ _ => simp [VecPrim.evalCompress] at h
      | bv _ k =>
        simp only [VecPrim.evalCompress] at h
        simp at h
        obtain ⟨-, rfl⟩ := h
        have := foldl_push_size (List.range lanes) (fun i => (k >>> i) % 2 == 1) (fun i => v[i]!) #[]
        simp at this
        have bound : (Array.foldl (fun acc i => if k >>> i % 2 = 1 then acc.push v[i]! else acc) #[]
            (Array.range lanes)).size ≤ lanes := by
          rw [← Array.foldl_toList, Array.toList_range]
          exact this
        simpa only [Array.size_range] using bound
  · cases x <;> cases y <;> simp [VecPrim.evalCompress] at h

theorem compress_count_le (args : List PVal) (w' : Flow.W) (n : Nat)
    (h : (VecPrim.eval .compress args)[1]? = some (.bv w' n)) : n ≤ 16 :=
  evalCompress_count_le .w8 16 args w' n h

theorem laneMask_lt (l : Flow.W) (n : Nat) (args : List PVal) (w' : Flow.W) (r : Nat)
    (hwf : ∀ l' a, args = [.vec l' a] → a.size ≤ n ∧ ∀ x ∈ a.toList, x < 2 ^ l.bits)
    (h : (VecPrim.eval (.reduce .mask l n) args)[0]? = some (.bv w' r)) : r ≤ 2 ^ n - 1 := by
  rcases args with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · simp [VecPrim.eval] at h
  · cases x with
    | bv _ _ => simp [VecPrim.eval] at h
    | vec l' a =>
      simp [VecPrim.eval] at h
      obtain ⟨-, rfl⟩ := h
      obtain ⟨hsz, hl⟩ := hwf l' a rfl
      have hb : 1 ≤ l.bits := by cases l <;> decide
      have h1 := evalRed_mask_lt l.bits hb a hl
      have h2 : 2 ^ a.size ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hsz
      omega
  · cases x <;> simp [VecPrim.eval] at h

/-- What the interpreter's checker guarantees of the arguments, where a bound needs it:
the vector of `laneMask` has at most its `n` lanes, each a `bits`-wide lane. -/
def WellFormed : Prim → List PVal → Prop
  | .vec (.reduce _ l n), args => ∀ l' a, args = [.vec l' a] → a.size ≤ n ∧ ∀ x ∈ a.toList, x < 2 ^ l.bits
  | _, _ => True

/-- **`Prim.resultMax` is sound**: where it gives a bound `m` for result `k`, every
scalar result `k` of the reference semantics on well-formed arguments is at most `m`. -/
theorem resultMax_sound (p : Prim) (args : List PVal) (k m : Nat) (w : Flow.W) (n : Nat)
    (hwf : WellFormed p args) (hm : p.resultMax k = some m)
    (h : (p.eval args)[k]? = some (.bv w n)) : n ≤ m := by
  cases p with
  | scalar sp =>
    cases sp <;> simp only [Prim.resultMax, ScalarPrim.resultMax] at hm
    all_goals first | (simp at hm) | skip
    case ctz w' =>
      rcases k with _ | k <;> simp at hm
      subst hm; exact ctz_le _ args w n h
    case clz w' =>
      rcases k with _ | k <;> simp at hm
      subst hm; exact clz_le _ args w n h
  | vec vp =>
    cases vp <;> simp only [Prim.resultMax, VecPrim.resultMax] at hm
    all_goals first | (simp at hm) | skip
    case compress =>
      rcases k with _ | _ | k <;> simp at hm
      subst hm; exact compress_count_le args w n h
    case compressWide l lanes =>
      rcases k with _ | _ | k <;> simp at hm
      subst hm; exact evalCompress_count_le l lanes args w n h
    case reduce op l n' =>
      cases op <;> rcases k with _ | k <;> simp at hm
      subst hm; exact laneMask_lt l n' args w n hwf h
  | ct _ => simp [Prim.resultMax] at hm
  | float _ => simp [Prim.resultMax] at hm

end Clever.Prim.Bounds
