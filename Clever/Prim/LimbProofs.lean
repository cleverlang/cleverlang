import Clever.Prim.Limb

/-!
The radix arithmetic used by the limb lowerings. The lemmas are over unbounded
naturals, so they cover every word value. The tests also compare the actual emitted
ARM64, C, Lean and Wasm programs with the reference evaluator.
-/

namespace Clever.LimbPrim.Proofs

theorem join_lt (b : Nat) (xs : List Nat)
    (hw : ∀ x ∈ xs, x < b) : join b xs < b ^ xs.length := by
  induction xs with
  | nil => simp [join]
  | cons x xs ih =>
    have h : join b xs < b ^ xs.length := ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))
    simp only [join, List.foldr_cons, List.length_cons] at *
    have hx := hw x (List.mem_cons_self ..)
    calc
      _ < b + b * xs.foldr (fun x n => x + b * n) 0 := Nat.add_lt_add_right hx _
      _ = b * (xs.foldr (fun x n => x + b * n) 0 + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ b * b ^ xs.length := Nat.mul_le_mul_left b h
      _ = b ^ (xs.length + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

theorem join_split {b : Nat} (hb : 0 < b) (n x : Nat) (hx : x < b ^ n) :
    join b (split b n x) = x := by
  induction n generalizing x with
  | zero => simp only [Nat.pow_zero] at hx; simp [split, join]; omega
  | succ n ih =>
    have hd : x / b < b ^ n := (Nat.div_lt_iff_lt_mul hb).2 (by simpa [Nat.pow_succ] using hx)
    change x % b + b * join b (split b n (x / b)) = x
    rw [ih _ hd, Nat.mod_add_div]

/-- One limb of the unsigned carry chain, including its carry into the next limb. -/
theorem add_step {b x y carry : Nat} (hx : x < b) (hy : y < b) (hc : carry ≤ 1) :
    let t := x + y + carry
    t % b + b * (t / b) = t ∧ t / b ≤ 1 := by
  dsimp
  have hb : 0 < b := by omega
  exact ⟨Nat.mod_add_div _ _, Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).2 (by omega))⟩

/-- A borrow is exactly the deficit that requires adding one radix to the limb. -/
theorem sub_step {b x y borrow : Nat} (hx : x < b) (hy : y < b) (hc : borrow ≤ 1) :
    let below := if x < y + borrow then 1 else 0
    let word := (x + b - y - borrow) % b
    word + y + borrow = x + b * below := by
  dsimp
  split <;> rename_i h
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mul_one]; omega
  · have he : x + b - y - borrow = b + (x - y - borrow) := by omega
    rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mul_zero, Nat.add_zero]
    omega

/-- A product, an accumulated word, and the preceding carry fit in 128 bits. -/
theorem mulAdd_step {b x k c carry : Nat} (hx : x < b) (hk : k < b) (hc : c < b)
    (hh : carry < b) : x * k + c + carry < b * b := by
  have hprod : x * k ≤ (b - 1) * (b - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hb : b = (b - 1) + 1 := by omega
  calc
    _ ≤ (b - 1) * (b - 1) + (b - 1) + (b - 1) := by omega
    _ < ((b - 1) + 1) * ((b - 1) + 1) := by simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
    _ = _ := by rw [← hb]

/-- In a column scan, writing one word and advancing the quotient preserves the
whole value. The terms of subsequent columns are left intact. -/
theorem scan_step (b column tail : Nat) :
    column % b + b * (column / b + tail) = column + b * tail := by
  rw [Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div]

private def columnValues (cross : Bool) (n : Nat) (xs ys : List Nat) : List Nat :=
  (List.range n).map fun col => ((products cross col).map fun (i, j) => xs[i]! * ys[j]!).sum

/-- The 16 scheduled products are exactly the polynomial product. -/
theorem mul_columns (b a0 a1 a2 a3 b0 b1 b2 b3 : Nat) :
    join b (columnValues false 7 [a0, a1, a2, a3] [b0, b1, b2, b3]) =
      join b [a0, a1, a2, a3] * join b [b0, b1, b2, b3] := by
  change join b [a0*b0, a1*b0 + a0*b1, a2*b0 + (a1*b1 + a0*b2),
    a3*b0 + (a2*b1 + (a1*b2 + a0*b3)), a3*b1 + (a2*b2 + a1*b3),
    a3*b2 + a2*b3, a3*b3] = _
  simp only [join, List.foldr_cons, List.foldr_nil, Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.add_mul]
  ac_rfl

/-- The six scheduled cross-products, doubled, plus the four diagonals equal the square. -/
theorem sqr_columns (b a0 a1 a2 a3 : Nat) :
    2 * join b (columnValues true 6 [a0, a1, a2, a3] [a0, a1, a2, a3]) +
      join b [a0*a0, 0, a1*a1, 0, a2*a2, 0, a3*a3] = join b [a0, a1, a2, a3] ^ 2 := by
  change 2 * join b [0, a0*a1, a0*a2, a1*a2 + a0*a3, a1*a3, a2*a3] + _ = _
  simp only [Nat.pow_two, Nat.two_mul, join, List.foldr_cons, List.foldr_nil, Nat.mul_zero,
    Nat.add_zero, Nat.zero_add, Nat.mul_add, Nat.add_mul]
  ac_rfl

/-- Bound the cross-product scan at maximum limbs. Moving each column's bound up to
the next shows that the final column has less than two limbs of value. -/
private theorem max_cross_lt (x : Nat) :
    let b := x + 1
    let m := x * x
    join b [0, m, m, m + m, m, m] < b ^ 7 := by
  let b := x + 1
  let m := x * x
  change join b [0, m, m, m + m, m, m] < b ^ 7
  have hb : 0 < b := Nat.succ_pos _
  have hx : x + m = b * x := by simp [b, m, Nat.add_mul, Nat.add_comm]
  have h2 : x + (m + m) ≤ b * (x + x) := by rw [Nat.mul_add, ← hx]; omega
  have h3 : x + x + m < b * b := by simp only [b, m, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  have h4 : b + m ≤ b * b := by simp only [b, m, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  calc
    _ = b * (m + b * (m + b * (m + m + b * (m + b * m)))) := by simp [join]
    _ ≤ b * (b * x + b * (m + b * (m + m + b * (m + b * m)))) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (by rw [← hx]; omega) _)
    _ = b * (b * (x + m + b * (m + m + b * (m + b * m)))) := by
      simp only [Nat.mul_add, Nat.add_assoc]
    _ = b * (b * (b * (x + (m + m) + b * (m + b * m)))) := by
      rw [hx]
      simp only [Nat.mul_add, Nat.add_assoc]
    _ ≤ b * (b * (b * (b * (x + x) + b * (m + b * m)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right h2 _)))
    _ = b * (b * (b * (b * (x + x + m + b * m)))) := by
      simp only [Nat.mul_add, Nat.add_assoc]
    _ < b * (b * (b * (b * (b * b + b * m)))) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right h3 _) hb) hb) hb) hb
    _ = b ^ 5 * (b + m) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.mul_assoc]
    _ ≤ b ^ 7 := by rw [show 7 = 5 + 2 from rfl, Nat.pow_add, Nat.pow_two]; exact Nat.mul_le_mul_left _ h4

theorem square_cross_fits (b a0 a1 a2 a3 : Nat)
    (h0 : a0 < b) (h1 : a1 < b) (h2 : a2 < b) (h3 : a3 < b) :
    join b (columnValues true 6 [a0, a1, a2, a3] [a0, a1, a2, a3]) < b ^ 7 := by
  let m := (b - 1) * (b - 1)
  have bound {x y : Nat} (hx : x < b) (hy : y < b) : x * y ≤ m :=
    Nat.mul_le_mul (Nat.le_sub_one_of_lt hx) (Nat.le_sub_one_of_lt hy)
  have fits : join b [0, m, m, m + m, m, m] < b ^ 7 := by
    have h := max_cross_lt (b - 1)
    dsimp only at h
    have hb : 1 ≤ b := Nat.zero_lt_of_lt h0
    rwa [Nat.sub_add_cancel hb] at h
  change join b [0, a0*a1, a0*a2, a1*a2 + a0*a3, a1*a3, a2*a3] < _
  apply Nat.lt_of_le_of_lt _ fits
  simp only [join, List.foldr_cons, List.foldr_nil, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add (bound h0 h1)
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add (bound h0 h2)
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add (Nat.add_le_add (bound h1 h2) (bound h0 h3))
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add (bound h1 h3)
  exact Nat.mul_le_mul_left _ (bound h2 h3)

end Clever.LimbPrim.Proofs
