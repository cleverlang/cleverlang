import Clever.Prim.LimbProofs

/-!
Congruence and range of the weak representatives. The proof uses only natural
arithmetic. The architecture and backend tests check the emitted word sequences
against these definitions.
-/

namespace Clever.PseudoMersenne

theorem fold_mod {n c : Nat} (hc : c ≤ n) (x : Nat) :
    fold n c x % (n - c) = x % (n - c) := by
  have h : x = fold n c x + (n - c) * (x / n) := by
    unfold fold
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hc, Nat.mod_add_div]
  conv => rhs; rw [h]
  exact (Nat.add_mul_mod_self_left ..).symm

theorem reduce_mod {n c : Nat} (hc : c ≤ n) (x : Nat) :
    reduce n c x % (n - c) = x % (n - c) := by
  simp only [reduce, fold_mod hc]

private theorem fold_lt {n c x limit : Nat} (hn : 0 < n) (hx : x / n ≤ limit) :
    fold n c x < n + c * limit := by
  have hm := Nat.mod_lt x hn
  have hp := Nat.mul_le_mul_left c hx
  unfold fold
  omega

theorem reduce_lt {n c x : Nat} (hc : c * c + c < n) (hx : x < n * n) :
    reduce n c x < n := by
  have hn : 0 < n := by omega
  have h1 := fold_lt (c := c) hn
    (Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hn).2 hx))
  have h2 : fold n c x / n ≤ c := by
    apply Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hn).2 ?_)
    rw [Nat.succ_mul]
    omega
  let u := fold n c (fold n c x)
  have hu : u < n + c * c := fold_lt hn h2
  change fold n c u < n
  by_cases h : u < n
  · simpa [fold, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h] using h
  · have hu' : u = (u - n) + n := by omega
    have hr : u - n < n := by omega
    have hm : u % n = u - n := by
      conv => lhs; rw [hu']
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    have hd : u / n = 1 := by
      conv => lhs; rw [hu']
      rw [Nat.add_div_right _ hn, Nat.div_eq_of_lt hr]
    unfold fold
    rw [hm, hd, Nat.mul_one]
    omega

theorem add_eq_fold {w n a b c : Nat} (hw : w ≤ n) (hc : 2 * c < w)
    (ha : a < n) (hb : b < n) :
    add w n a b c = fold n c (fold n c (a + b)) := by
  let t := fold n c (a + b)
  have hn : 0 < n := by omega
  have hp : (a + b) / n ≤ 1 :=
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hn).2 (by omega))
  have ht : t < n + c := by simpa using (fold_lt (c := c) hn hp)
  have hk : t % n % w + c * (t / n) < w := by
    by_cases h : t < n
    · simpa [Nat.div_eq_of_lt h] using Nat.mod_lt (t % n) (by omega : 0 < w)
    · have hr : t - n < c := by omega
      have hm := Nat.mod_eq_sub_mod (show t ≥ n from by omega)
      rw [Nat.mod_eq_of_lt (show t - n < n by omega)] at hm
      have hd : t / n = 1 := by
        have he : t = (t - n) + n := by omega
        conv => lhs; rw [he]
        rw [Nat.add_div_right _ hn, Nat.div_eq_of_lt (show t - n < n by omega)]
      rw [hd, Nat.mul_one, hm, Nat.mod_eq_of_lt (show t - n < w by omega)]
      omega
  change t % n - t % n % w + (t % n % w + c * (t / n)) % w = _
  rw [Nat.mod_eq_of_lt hk]
  unfold fold at *
  change t % n - t % n % w + (t % n % w + c * (t / n)) = t % n + c * (t / n)
  have hle := Nat.mod_le (t % n) w
  omega

theorem add_mod {w n a b c : Nat} (hw : w ≤ n) (hc : 2 * c < w)
    (ha : a < n) (hb : b < n) :
    add w n a b c % (n - c) = (a + b) % (n - c) := by
  rw [add_eq_fold hw hc ha hb, fold_mod (by omega), fold_mod (by omega)]

theorem add_lt {w n a b c : Nat} (hw : w ≤ n) (hc : 2 * c < w)
    (ha : a < n) (hb : b < n) : add w n a b c < n := by
  rw [add_eq_fold hw hc ha hb]
  have hn : 0 < n := by omega
  have hp : (a + b) / n ≤ 1 :=
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hn).2 (by omega))
  have ht : fold n c (a + b) < n + c := by simpa using (fold_lt (c := c) hn hp)
  let t := fold n c (a + b)
  change fold n c t < n
  by_cases h : t < n
  · simpa [fold, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h] using h
  · have he : t = t - n + n := by omega
    have hr : t - n < n := by omega
    unfold fold
    rw [Nat.mod_eq_sub_mod (by omega : t ≥ n), Nat.mod_eq_of_lt hr]
    have hd : t / n = 1 := by
      conv => lhs; rw [he]
      rw [Nat.add_div_right _ hn, Nat.div_eq_of_lt hr]
    rw [hd, Nat.mul_one]
    omega

/-- If the final borrow is set, the low limb is at least `w-c`. -/
private theorem sub_last {w n r c : Nat} (hw : w ≤ n) (hdiv : w ∣ n)
    (hc : 2 * c < w) (hr : r < c) :
    let lo := r + n - c
    lo - lo % w + (lo % w + w - c) % w = lo - c := by
  let lo := r + n - c
  have hrem : lo % w = w + r - c := by
    obtain ⟨q, hq⟩ := hdiv
    have he : lo = w + r - c + w * (q - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hq]
      dsimp [lo]
      omega
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  change lo - lo % w + (lo % w + w - c) % w = lo - c
  rw [hrem]
  have he : w + r - c + w - c = w + (w + r - c - c) := by omega
  rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  dsimp [lo]
  omega

theorem sub_spec {w n a b c : Nat} (hw : w ≤ n) (hdiv : w ∣ n) (hc : 2 * c < w)
    (ha : a < n) (hb : b < n) :
    let out := sub w n a b c
    out < n ∧ out % (n - c) = (a + 2 * (n - c) - b) % (n - c) := by
  let p := n - c
  have hn : 0 < n := by omega
  have hw0 : 0 < w := by omega
  have lift : ∀ {v j : Nat}, j ≤ 2 → v + b = a + p * j →
      v % p = (a + 2 * p - b) % p := by
    intro v j hj h
    have he : a + 2 * p - b = v + p * (2 - j) := by
      have hsub : p * (2 - j) = p * 2 - p * j := Nat.mul_sub_left_distrib ..
      have he : p * 2 = 2 * p := Nat.mul_comm ..
      rw [hsub, he]
      have hm := Nat.mul_le_mul_left p hj
      rw [he] at hm
      omega
    rw [he, Nat.add_mul_mod_self_left]
  by_cases h : a < b
  · have hr : a + n - b < n := by omega
    simp only [sub, ite_eq_left h, Nat.mod_eq_of_lt hr]
    let r := a + n - b
    by_cases hk : r < c
    · have hlo : r + n - c < n := by omega
      simp only [show a + n - b = r from rfl, ite_eq_left hk, Nat.mod_eq_of_lt hlo]
      rw [sub_last hw hdiv hc hk]
      exact ⟨by omega, lift (j := 2) (by omega) (by dsimp [p, r]; omega)⟩
    · have he : r + n - c = n + (r - c) := by omega
      have hrc : r - c < n := by dsimp [r]; omega
      simp only [show a + n - b = r from rfl, ite_eq_right hk, he, Nat.add_mod_left,
        Nat.mod_eq_of_lt hrc, Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod]
      have hm := Nat.mod_le (r - c) w
      have heq : r - c - (r - c) % w + (r - c) % w = r - c := by omega
      change (r - c - (r - c) % w + (r - c) % w) < n ∧
        (r - c - (r - c) % w + (r - c) % w) % p = _
      rw [heq]
      exact ⟨hrc, lift (j := 1) (by omega) (by dsimp [p, r]; omega)⟩
  · have he : a + n - b = n + (a - b) := by omega
    have hr : a - b < n := by omega
    simp only [sub, ite_eq_right h, he, Nat.add_mod_left, Nat.mod_eq_of_lt hr,
      Nat.sub_zero, Nat.add_mod_right, Nat.not_lt_zero, ite_false, Nat.mod_mod]
    have hm := Nat.mod_le (a - b) w
    exact ⟨by omega, lift (j := 0) (by omega) (by dsimp [p]; omega)⟩

theorem half_spec {n a c : Nat} (ha : a < n) (hc : c ≤ n) (odd : (n - c) % 2 = 1) :
    half n a c < n ∧ 2 * half n a c % (n - c) = a % (n - c) := by
  have hbit : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hbit with h | h
  · simp only [half, h, Nat.zero_mul, Nat.add_zero]
    have he := Nat.mod_add_div a 2
    have he' : 2 * (a / 2) = a := by omega
    rw [he']
    exact ⟨by omega, rfl⟩
  · simp only [half, h, Nat.one_mul]
    have hm : (a + (n - c)) % 2 = 0 := by rw [Nat.add_mod, h, odd]
    have he := Nat.mod_add_div (a + (n - c)) 2
    rw [hm, Nat.zero_add] at he
    rw [he, Nat.add_mod_right]
    omega

theorem half_mod {n a c : Nat} (ha : a < n) (hc : c ≤ n) (odd : (n - c) % 2 = 1) :
    half n a c % (n - c) = (a * ((n - c + 1) / 2)) % (n - c) := by
  let p := n - c
  let inv := (p + 1) / 2
  have hinv : 2 * inv = p + 1 := by dsimp [inv, p]; omega
  change half n a c % p = (a * inv) % p
  calc
    _ = (half n a c * (p + 1)) % p := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (half n a c) p, Nat.add_comm, Nat.add_mul_mod_self_left]
    _ = ((2 * half n a c) * inv) % p := by rw [← hinv]; congr 1; ac_rfl
    _ = (((2 * half n a c) % p) * inv) % p := by simp
    _ = _ := by
      change (((2 * half n a c) % (n - c)) * inv) % (n - c) = (a * inv) % (n - c)
      rw [(half_spec ha hc odd).2, Nat.mod_mul_mod]

theorem sqrN_spec {n a c : Nat} (ha : a < n) (hc : c ≤ n) (hsmall : c * c + c < n)
    (count : Nat) :
    sqrN n a c count < n ∧ sqrN n a c count % (n - c) = (a ^ (2 ^ count)) % (n - c) := by
  induction count with
  | zero => simpa [sqrN, Nat.repeat] using ha
  | succ count ih =>
    let x := sqrN n a c count
    change reduce n c (x * x) < n ∧ reduce n c (x * x) % (n - c) = a ^ (2 ^ (count + 1)) % (n - c)
    constructor
    · exact reduce_lt hsmall (Nat.mul_lt_mul_of_lt_of_lt ih.1 ih.1)
    · rw [reduce_mod hc, Nat.pow_succ 2, Nat.pow_mul, Nat.pow_two]
      calc
        (x * x) % (n - c) = (x % (n - c) * (x % (n - c))) % (n - c) := Nat.mul_mod ..
        _ = _ := by rw [ih.2, ← Nat.mul_mod]

section FourWords

open LimbPrim (base join split)

private abbrev radix := base ^ 4

/-- Interpret the four output words of the evaluator as a natural. -/
def outNat (x : Nat) : Nat := join base (split base 4 x)

private theorem outNat_eq {x : Nat} (hx : x < radix) : outNat x = x :=
  LimbPrim.Proofs.join_split (by decide) 4 x hx

private theorem bound {c : Nat} (hc : c < 2 ^ 40) : 2 * c < base ∧ c * c + c < radix := by
  have h : c * c ≤ (2 ^ 40) * (2 ^ 40) := Nat.mul_le_mul (Nat.le_of_lt hc) (Nat.le_of_lt hc)
  constructor <;> unfold radix base at * <;> omega

/-- The field laws on the value obtained by rejoining the actual four result limbs. -/
theorem words_mod {a b c : Nat} (ha : a < radix) (hb : b < radix) (hc : c < 2 ^ 40) :
    let p := radix - c
    outNat (add base radix a b c) % p = (a + b) % p ∧
    outNat (sub base radix a b c) % p = (a + 2 * p - b) % p ∧
    outNat (reduce radix c (a * b)) % p = (a * b) % p ∧
    outNat (reduce radix c (a * a)) % p = (a * a) % p := by
  have hw : base ≤ radix := by decide
  have hd : base ∣ radix := ⟨base ^ 3, (Nat.pow_succ base 3).trans (Nat.mul_comm ..)⟩
  have hcn : c ≤ radix := by have := (bound hc).1; omega
  have hs := sub_spec hw hd (bound hc).1 ha hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [outNat_eq (add_lt hw (bound hc).1 ha hb), add_mod hw (bound hc).1 ha hb]
  · rw [outNat_eq hs.1, hs.2]
  · rw [outNat_eq (reduce_lt (bound hc).2 (Nat.mul_lt_mul_of_lt_of_lt ha hb)), reduce_mod hcn]
  · rw [outNat_eq (reduce_lt (bound hc).2 (Nat.mul_lt_mul_of_lt_of_lt ha ha)), reduce_mod hcn]

theorem half_words_mod {a c : Nat} (ha : a < radix) (hc : c < 2 ^ 40) (odd : c % 2 = 1) :
    let p := radix - c
    outNat (half radix a c) % p = (a * ((p + 1) / 2)) % p := by
  have hcn : c ≤ radix := by unfold radix base at *; omega
  have hp : (radix - c) % 2 = 1 := by unfold radix base at *; omega
  dsimp only
  rw [outNat_eq (half_spec ha hcn hp).1, half_mod ha hcn hp]

theorem sqrN_words_mod {a c : Nat} (ha : a < radix) (hc : c < 2 ^ 40) (count : Nat) :
    outNat (sqrN radix a c count) % (radix - c) = (a ^ (2 ^ count)) % (radix - c) := by
  have hcn : c ≤ radix := by unfold radix base at *; omega
  have h := sqrN_spec ha hcn (bound hc).2 count
  rw [outNat_eq h.1, h.2]

end FourWords

end Clever.PseudoMersenne
