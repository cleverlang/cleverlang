import Clever.Kernel.Rec.ArraySound

/-! The canonical range comparison computes the half-open relation in `Frame`.
The checker accepts frame certificates only for this body and the checked array helpers. -/

namespace Clever.Kernel.Rec
namespace Frame

open Arr

private theorem rangeEq_nil_left (h : rangeEq ([] : List α) b off len) : len = 0 := by
  by_cases hn : len = 0
  · exact hn
  · obtain ⟨v, hv, _⟩ := h off ⟨Nat.le_refl _, by omega⟩
    simp at hv

private theorem rangeEq_cons_succ :
    rangeEq (x :: xs) (y :: ys) (off + 1) len ↔ rangeEq xs ys off len := by
  constructor
  · intro h i hi
    have hi' : inRange (i + 1) (off + 1) len := by unfold inRange at *; omega
    simpa using h (i + 1) hi'
  · intro h i hi
    cases i with
    | zero => simp [inRange] at hi
    | succ j =>
      have hj : inRange j off len := by unfold inRange at *; omega
      simpa using h j hj

private theorem rangeEq_cons_zero :
    rangeEq (x :: xs) (y :: ys) 0 (len + 1) ↔ x = y ∧ rangeEq xs ys 0 len := by
  constructor
  · intro h
    have h0 := h 0 (by simp [inRange])
    simp at h0
    refine ⟨h0.symm, fun i hi => ?_⟩
    have hi' : inRange (i + 1) 0 (len + 1) := by unfold inRange at *; omega
    simpa using h (i + 1) hi'
  · rintro ⟨rfl, h⟩ i hi
    cases i with
    | zero => simp
    | succ j =>
      have hj : inRange j 0 len := by unfold inRange at *; omega
      simpa using h j hj

private def args (a b : Val) (off len : BitVec 64) : Val :=
  .pair a (.pair b (.pair (.bv 64 off) (.bv 64 len)))

private theorem run_empty {S : Sig} {f : Nat} (hf : ok S f = true) (n : Nat) :
    run S (n + 1) f (args a b off 0#64) = .ok (.bool true) := by
  simp only [ok, decide_eq_true_eq] at hf
  rw [run_body hf]
  simp [body, args, v0, u64, Tm.eq, Tm.tt, Tm.ff, Tm.bvLit, denWith, Op1.eval, Op2.eval, Res.bind, Res.sel, Res.ofOption]

private theorem run_nonempty {S : Sig} {f : Nat} {off len : BitVec 64}
    (hf : ok S f = true) (hn : len ≠ 0#64) (n : Nat) :
    run S (n + 1) f (args (.tag da 1 (.pair x a)) (.tag db 1 (.pair y b)) off len) =
      if off = 0#64 then
        if x = y then run S n f (args a b 0#64 (len - 1#64)) else .ok (.bool false)
      else run S n f (args a b (off - 1#64) len) := by
  simp only [ok, decide_eq_true_eq] at hf
  rw [run_body hf]
  by_cases ho : off = 0#64
  · subst off
    by_cases he : x = y
    all_goals simp [body, args, v0, u64, Tm.eq, Tm.tt, Tm.ff, Tm.bvLit, Tm.band, isNil, tail, head, pr, sub, denWith, Op1.eval, Op2.eval,
      Res.bind, Res.sel, Res.ofOption, BOp.eval, beq_bv_zero_false hn, he, beq_false_of_ne]
  · simp [body, args, v0, u64, Tm.eq, Tm.tt, Tm.ff, Tm.bvLit, isNil, tail, pr, sub, denWith, Op1.eval, Op2.eval,
      Res.bind, Res.sel, Res.ofOption, BOp.eval, beq_bv_zero_false hn, beq_bv_zero_false ho, ho]

private theorem run_nil_left {S : Sig} {f : Nat} {off len : BitVec 64}
    (hf : ok S f = true) (hn : len ≠ 0#64) (n : Nat) :
    run S (n + 1) f (args (.tag d 0 p) b off len) = .ok (.bool false) := by
  simp only [ok, decide_eq_true_eq] at hf
  rw [run_body hf]
  simp [body, args, v0, u64, Tm.eq, Tm.tt, Tm.ff, Tm.bvLit, isNil, denWith, Op1.eval, Op2.eval,
    Res.bind, Res.sel, Res.ofOption, beq_bv_zero_false hn]

private theorem run_nil_right {S : Sig} {f : Nat} {off len : BitVec 64}
    (hf : ok S f = true) (hn : len ≠ 0#64) (n : Nat) :
    run S (n + 1) f (args (.tag da 1 (.pair x a)) (.tag db 0 p) off len) = .ok (.bool false) := by
  simp only [ok, decide_eq_true_eq] at hf
  rw [run_body hf]
  simp [body, args, v0, u64, Tm.eq, Tm.tt, Tm.ff, Tm.bvLit, isNil, denWith, Op1.eval, Op2.eval,
    Res.bind, Res.sel, Res.ofOption, beq_bv_zero_false hn]

/-- A successful comparison implies the mathematical range relation. -/
theorem run_true_inv {S : Sig} {f : Nat} (hf : ok S f = true)
    (ha : dec a = some as) (hb : dec b = some bs) (off len : BitVec 64)
    (hr : run S n f (args a b off len) = .ok (.bool true)) :
    rangeEq as bs off.toNat len.toNat := by
  induction n generalizing a b as bs off len with
  | zero => simp [run] at hr
  | succ n ih =>
    by_cases hn : len = 0#64
    · subst len
      exact rangeEq_empty _ _ _
    cases as with
    | nil =>
      obtain ⟨_, _, rfl⟩ := dec_nil_inv ha
      rw [run_nil_left hf hn] at hr
      cases hr
    | cons x xs =>
      obtain ⟨_, a', rfl, ha'⟩ := dec_cons_inv ha
      cases bs with
      | nil =>
        obtain ⟨_, _, rfl⟩ := dec_nil_inv hb
        rw [run_nil_right hf hn] at hr
        cases hr
      | cons y ys =>
        obtain ⟨_, b', rfl, hb'⟩ := dec_cons_inv hb
        rw [run_nonempty hf hn] at hr
        by_cases ho : off = 0#64
        · subst off
          by_cases he : x = y
          · simp only [ite_true, he] at hr
            rw [← toNat_pred64 hn]
            exact rangeEq_cons_zero.mpr ⟨he, ih ha' hb' _ _ hr⟩
          · simp [he] at hr
        · simp only [ho, ite_false] at hr
          rw [← toNat_pred64 ho]
          exact rangeEq_cons_succ.mpr (ih ha' hb' _ _ hr)

/-- Agreement throughout a range supplies enough fuel for its comparison. -/
theorem run_true_fuel {S : Sig} {f : Nat} (hf : ok S f = true)
    (ha : dec a = some as) (hb : dec b = some bs) (off len : BitVec 64)
    (h : rangeEq as bs off.toNat len.toNat) :
    ∃ n, run S n f (args a b off len) = .ok (.bool true) := by
  induction as generalizing a b bs off len with
  | nil =>
    have hn : len = 0#64 := BitVec.eq_of_toNat_eq (rangeEq_nil_left h)
    subst len
    exact ⟨1, run_empty hf 0⟩
  | cons x xs ih =>
    by_cases hn : len = 0#64
    · subst len
      exact ⟨1, run_empty hf 0⟩
    cases bs with
    | nil =>
      exact False.elim (hn (BitVec.eq_of_toNat_eq (rangeEq_nil_left (rangeEq_symm h))))
    | cons y ys =>
      obtain ⟨_, a', rfl, ha'⟩ := dec_cons_inv ha
      obtain ⟨_, b', rfl, hb'⟩ := dec_cons_inv hb
      by_cases ho : off = 0#64
      · subst off
        rw [← toNat_pred64 hn] at h
        obtain ⟨he, h'⟩ := rangeEq_cons_zero.mp h
        obtain ⟨n, hr⟩ := ih ha' hb' 0#64 (len - 1#64) h'
        exact ⟨n + 1, by rw [run_nonempty hf hn]; simp [he, hr]⟩
      · rw [← toNat_pred64 ho] at h
        obtain ⟨n, hr⟩ := ih ha' hb' _ _ (rangeEq_cons_succ.mp h)
        exact ⟨n + 1, by rw [run_nonempty hf hn]; simp [ho, hr]⟩


/-- Even a comparison that fails (including an out-of-bounds range) evaluates. -/
theorem run_bool_fuel {S : Sig} {f : Nat} (hf : ok S f = true)
    (ha : dec a = some as) (hb : dec b = some bs) (off len : BitVec 64) :
    ∃ n v, run S n f (args a b off len) = .ok (.bool v) := by
  induction as generalizing a b bs off len with
  | nil =>
    by_cases hn : len = 0#64
    · subst len
      exact ⟨1, true, run_empty hf 0⟩
    · obtain ⟨_, _, rfl⟩ := dec_nil_inv ha
      exact ⟨1, false, run_nil_left hf hn 0⟩
  | cons x xs ih =>
    by_cases hn : len = 0#64
    · subst len
      exact ⟨1, true, run_empty hf 0⟩
    obtain ⟨_, a', rfl, ha'⟩ := dec_cons_inv ha
    cases bs with
    | nil =>
      obtain ⟨_, _, rfl⟩ := dec_nil_inv hb
      exact ⟨1, false, run_nil_right hf hn 0⟩
    | cons y ys =>
      obtain ⟨_, b', rfl, hb'⟩ := dec_cons_inv hb
      by_cases ho : off = 0#64
      · subst off
        by_cases he : x = y
        · obtain ⟨n, v, hr⟩ := ih ha' hb' 0#64 (len - 1#64)
          exact ⟨n + 1, v, by rw [run_nonempty hf hn]; simp [he, hr]⟩
        · exact ⟨1, false, by rw [run_nonempty hf hn]; simp [he]⟩
      · obtain ⟨n, v, hr⟩ := ih ha' hb' (off - 1#64) len
        exact ⟨n + 1, v, by rw [run_nonempty hf hn]; simp [ho, hr]⟩

theorem wordInRange_spec (i off len : BitVec 64) :
    (off.ule i && (i - off).ult len) = true ↔ inRange i.toNat off.toNat len.toNat := by
  simp only [Bool.and_eq_true, BitVec.ule_iff_toNat_le, BitVec.ult_iff_toNat_lt, inRange]
  constructor <;> rintro ⟨h, hi⟩ <;> refine ⟨h, ?_⟩
  · rw [BitVec.toNat_sub_of_le h] at hi
    omega
  · rw [BitVec.toNat_sub_of_le h]
    omega

theorem wordFits_spec (off len bound : BitVec 64) :
    (off.ule bound && len.ule (bound - off)) = true ↔ off.toNat + len.toNat ≤ bound.toNat := by
  simp only [Bool.and_eq_true, BitVec.ule_iff_toNat_le]
  constructor
  · rintro ⟨h, hn⟩
    rw [BitVec.toNat_sub_of_le h] at hn
    omega
  · intro h
    have ho : off.toNat ≤ bound.toNat := by omega
    refine ⟨ho, ?_⟩
    rw [BitVec.toNat_sub_of_le ho]
    omega

theorem wordDisjoint_spec (a n b m : BitVec 64) :
    ((a.ule b && n.ule (b - a)) || (b.ule a && m.ule (a - b))) = true ↔
      disjointRanges a.toNat n.toNat b.toNat m.toNat := by
  simp only [Bool.or_eq_true, wordFits_spec, disjointRanges]

private theorem holds_range_vars_inv {S : Sig} {f : Nat} {A : Env}
    (hf : ok S f = true) (ha : dec (A a) = some as) (hb : dec (A b) = some bs)
    (ho : A o = .bv 64 off) (hn : A l = .bv 64 len)
    (h : Holds S A (eq f (.var a) (.var b) (.var o) (.var l))) :
    rangeEq as bs off.toNat len.toNat := by
  obtain ⟨n, hr⟩ := h
  apply run_true_inv hf ha hb
  simpa [eq, args, pr, den, denWith, Res.bind, Res.ofOption, Op2.eval, ho, hn] using hr

private theorem holds_range_vars {S : Sig} {f : Nat} {A : Env}
    (hf : ok S f = true) (ha : dec (A a) = some as) (hb : dec (A b) = some bs)
    (ho : A o = .bv 64 off) (hn : A l = .bv 64 len)
    (h : rangeEq as bs off.toNat len.toNat) :
    Holds S A (eq f (.var a) (.var b) (.var o) (.var l)) := by
  obtain ⟨n, hr⟩ := run_true_fuel hf ha hb off len h
  exact ⟨n, by simpa [eq, args, pr, den, denWith, Res.bind, Res.ofOption, Op2.eval, ho, hn] using hr⟩

theorem law_holds {S : Sig} {h : ArrH} {f : Nat} (hok : h.ok S = true) (hf : ok S f = true)
    (r : Rule) (B : Env) : (r.law h f).HoldsAt S B := by
  have hok' := hok
  simp only [ArrH.ok, Bool.and_eq_true, decide_eq_true_eq] at hok'
  obtain ⟨⟨⟨hg, hs⟩, hl⟩, hd⟩ := hok'
  intro A hA _ hH
  obtain ⟨as, ha⟩ := hasTy_dec hd (hA 0 _ (by cases r <;> rfl))
  cases r with
  | refl =>
    obtain ⟨off, ho⟩ := typed_bv hA (i := 1) (w := 64) rfl
    obtain ⟨len, hn⟩ := typed_bv hA (i := 2) (w := 64) rfl
    obtain ⟨m, hm⟩ := len_fuel hl as (A 0) ha
    obtain ⟨n, hr⟩ := hH (fits (.var 1) (.var 2) (h.len (.var 0))) (by simp [Rule.law])
    have hrun := run_up hm (Nat.le_add_left m n)
    have hr := den_stable S hr (by simp) (Nat.le_add_right n m)
    have hb : (off.ule (BitVec.ofNat 64 as.length) &&
        len.ule (BitVec.ofNat 64 as.length - off)) = true := by
      by_cases hlow : off.ule (BitVec.ofNat 64 as.length) = true
      · simpa [fits, le, sub, ArrH.len, Tm.band, den, denWith, Op2.eval, COp.eval, BOp.eval,
          Res.bind, Res.sel, Res.ofOption, ho, hn, hrun, hlow] using hr
      · have hfalse : off.ule (BitVec.ofNat 64 as.length) = false := Bool.eq_false_iff.mpr hlow
        simp [fits, le, ArrH.len, Tm.band, Tm.ff, den, denWith, Op2.eval, COp.eval,
          Res.bind, Res.sel, Res.ofOption, ho, hrun, hfalse] at hr
    have hbound := wordFits_spec _ _ _ |>.mp hb
    have hmod := Nat.mod_le as.length (2 ^ 64)
    exact holds_range_vars hf ha ha ho hn (rangeEq_refl _ _ _ (Nat.le_trans hbound hmod))
  | empty =>
    obtain ⟨bs, hb⟩ := hasTy_dec hd (hA 1 _ rfl)
    obtain ⟨off, ho⟩ := typed_bv hA (i := 2) (w := 64) rfl
    obtain ⟨len, hn⟩ := typed_bv hA (i := 3) (w := 64) rfl
    obtain ⟨_, hr⟩ := hH (Tm.eq (.var 3) (u64 0)) (by simp [Rule.law])
    have hz : len = 0#64 := by
      simpa [Tm.eq, den, denWith, Op2.eval, Res.bind, Res.ofOption, u64, Tm.bvLit, hn] using hr
    subst len
    exact holds_range_vars hf ha hb ho hn (rangeEq_empty _ _ _)
  | symm =>
    obtain ⟨bs, hb⟩ := hasTy_dec hd (hA 1 _ rfl)
    obtain ⟨off, ho⟩ := typed_bv hA (i := 2) (w := 64) rfl
    obtain ⟨len, hn⟩ := typed_bv hA (i := 3) (w := 64) rfl
    have hab := holds_range_vars_inv hf hb ha ho hn (hH _ (by simp [Rule.law]))
    exact holds_range_vars hf ha hb ho hn (rangeEq_symm hab)
  | defined =>
    obtain ⟨bs, hb⟩ := hasTy_dec hd (hA 1 _ rfl)
    obtain ⟨off, ho⟩ := typed_bv hA (i := 2) (w := 64) rfl
    obtain ⟨len, hn⟩ := typed_bv hA (i := 3) (w := 64) rfl
    obtain ⟨n, v, hr⟩ := run_bool_fuel hf ha hb off len
    have he : den S n A (eq f (.var 0) (.var 1) (.var 2) (.var 3)) = .ok (.bool v) := by
      simpa [eq, args, pr, den, denWith, Res.bind, Res.ofOption, Op2.eval, ho, hn] using hr
    have he' := he
    simp only [den] at he'
    exact ⟨n, by simp [Rule.law, Tm.defined, den, denWith, Op2.eval, Res.bind, Res.ofOption, he']⟩
  | read =>
    obtain ⟨bs, hb⟩ := hasTy_dec hd (hA 1 _ rfl)
    obtain ⟨off, ho⟩ := typed_bv hA (i := 2) (w := 64) rfl
    obtain ⟨len, hn⟩ := typed_bv hA (i := 3) (w := 64) rfl
    obtain ⟨i, hi⟩ := typed_bv hA (i := 4) (w := 64) rfl
    have hab := holds_range_vars_inv hf ha hb ho hn (hH _ (by simp [Rule.law]))
    obtain ⟨_, hlow⟩ := hH (lower (.var 4) (.var 2)) (by simp [Rule.law])
    obtain ⟨_, hupp⟩ := hH (upper (.var 4) (.var 2) (.var 3)) (by simp [Rule.law])
    have hlo : off.ule i = true := by
      simpa [lower, le, den, denWith, Op2.eval, COp.eval, Res.bind, Res.ofOption, ho, hi] using hlow
    have hup : (i - off).ult len = true := by
      simpa [upper, lt, sub, den, denWith, Op2.eval, COp.eval, BOp.eval, Res.bind, Res.ofOption,
        ho, hn, hi] using hupp
    obtain ⟨v, hia, hib⟩ := hab i.toNat ((wordInRange_spec i off len).mp (by simp [hlo, hup]))
    obtain ⟨hla, hva⟩ := List.getElem?_eq_some_iff.mp hia
    obtain ⟨hlb, hvb⟩ := List.getElem?_eq_some_iff.mp hib
    obtain ⟨m, hm⟩ := get_fuel hg as (A 0) i ha hla
    obtain ⟨n, hr⟩ := get_fuel hg bs (A 1) i hb hlb
    rw [hva] at hm
    rw [hvb] at hr
    exact ⟨m + n, by
      simp [Rule.law, Tm.eq, ArrH.get, pr, den, denWith, Op2.eval, Res.bind, Res.ofOption, hi,
        run_up hm (Nat.le_add_right m n), run_up hr (Nat.le_add_left n m)]⟩
  | write =>
    obtain ⟨bs, hb⟩ := hasTy_dec hd (hA 1 _ rfl)
    obtain ⟨off, ho⟩ := typed_bv hA (i := 2) (w := 64) rfl
    obtain ⟨len, hn⟩ := typed_bv hA (i := 3) (w := 64) rfl
    have hab := holds_range_vars_inv hf ha hb ho hn (hH _ (by simp [Rule.law]))
    obtain ⟨as', w, ha', hw, hwa⟩ := get_vars_inv (i := 0) (j := 4) hok ⟨as, ha⟩
      (hH _ (by simp [Rule.law]))
    rw [ha] at ha'
    cases ha'
    obtain ⟨_, hneg⟩ := hH ((lower (.var 4) (.var 2)).band (upper (.var 4) (.var 2) (.var 3))).bnot
      (by simp [Rule.law])
    have houtside : ¬ inRange w.toNat off.toNat len.toNat := by
      intro hmem
      have hword := (wordInRange_spec _ _ _).mpr hmem
      simp only [Bool.and_eq_true] at hword
      obtain ⟨hlo, hup⟩ := hword
      simp [lower, upper, le, lt, sub, Tm.band, Tm.bnot, den, denWith, Op1.eval, Op2.eval,
        COp.eval, BOp.eval, Res.bind, Res.sel, Res.ofOption, ho, hn, hw, hlo, hup] at hneg
    obtain ⟨m, a', hm, hset⟩ := set_fuel hs as (A 0) (A 5) w ha hwa
    obtain ⟨n, hr⟩ := run_true_fuel hf hset hb off len (rangeEq_set_of_outside hab houtside)
    exact ⟨m + n, by
      simpa [Rule.law, eq, args, ArrH.set, pr, den, denWith, Op2.eval, Res.bind, Res.ofOption,
        ho, hn, hw, run_up hm (Nat.le_add_right m n)] using run_up hr (Nat.le_add_left n m)⟩

end Frame
end Clever.Kernel.Rec
