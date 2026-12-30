import Clever.Kernel.Rec.Check
import Clever.Kernel.Rec.Array

/-!
# Clever.Kernel.Rec.ArraySound — the array theory is true (SPEC-v3 §9.3 K1)

Every built-in law of `Clever/Kernel/Rec/Array.lean` holds in the data kernel's model, at
every assignment (`arrLaw_holds`), and the extensionality rule only derives true goals
(`valid_ext`), for any signature whose `$get`, `$set` and `$len` have the translation's bodies
(`ArrH.ok`). The proofs go through `dec`, the list a value encodes, and one evaluation lemma
per function in each direction (what an answer implies, and that the answer exists).
-/

namespace Clever.Kernel.Rec

open Arr

/-! ## Lists as values -/

/-- The elements of a list value (`none` when it is not one). The datatype numbers of the
constructors and the payload of `Nil` are not looked at, as the functions do not. -/
def dec : Val → Option (List Val)
  | .tag _ 0 _ => some []
  | .tag _ 1 (.pair x t) => (dec t).map (x :: ·)
  | _ => none

theorem dec_nil_inv {x : Val} (h : dec x = some []) : ∃ d p, x = .tag d 0 p := by
  match x with
  | .tag d 0 p => exact ⟨d, p, rfl⟩
  | .tag d 1 (.pair a t) => simp [dec] at h
  | .tag _ 1 (.bool _) | .tag _ 1 (.bv _ _) | .tag _ 1 .unit | .tag _ 1 (.tag ..) => simp [dec] at h
  | .tag _ (_ + 2) _ => simp [dec] at h
  | .bool _ | .bv _ _ | .unit | .pair .. => simp [dec] at h

theorem dec_cons_inv {x a : Val} {vs : List Val} (h : dec x = some (a :: vs)) :
    ∃ d t, x = .tag d 1 (.pair a t) ∧ dec t = some vs := by
  match x with
  | .tag d 0 p => simp [dec] at h
  | .tag d 1 (.pair b t) =>
    simp only [dec, Option.map_eq_some_iff, List.cons.injEq] at h
    obtain ⟨ws, hw, rfl, rfl⟩ := h
    exact ⟨d, t, rfl, hw⟩
  | .tag _ 1 (.bool _) | .tag _ 1 (.bv _ _) | .tag _ 1 .unit | .tag _ 1 (.tag ..) => simp [dec] at h
  | .tag _ (_ + 2) _ => simp [dec] at h
  | .bool _ | .bv _ _ | .unit | .pair .. => simp [dec] at h

theorem dec_cons (d : Nat) (a t : Val) : dec (.tag d 1 (.pair a t)) = (dec t).map (a :: ·) := by
  simp [dec]

theorem hasTy_dec_aux {S : Sig} {d : Nat} {E : Ty} (hd : S.datas[d]? = some [.unit, .pair E (.data d)]) :
    ∀ (n : Nat) (x : Val), x.size < n → HasTy S x (.data d) → ∃ vs, dec x = some vs
  | 0, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, x, hn, hx => by
    cases hx with
    | @tag _ k cs T p hds hk hp =>
      rw [hd] at hds; cases hds
      match k, hk, hp with
      | 0, _, _ => exact ⟨[], rfl⟩
      | 1, hk, hp =>
        simp at hk; subst hk
        cases hp with
        | @pair a t _ _ _ ht =>
          obtain ⟨vs, hvs⟩ := hasTy_dec_aux hd n t (by simp [Val.size] at hn; omega) ht
          exact ⟨a :: vs, by simp [dec, hvs]⟩
      | k + 2, hk, _ => simp at hk

/-- A well-typed value of a list datatype is a list. -/
theorem hasTy_dec {S : Sig} {d : Nat} {E : Ty} (hd : S.datas[d]? = some [.unit, .pair E (.data d)])
    {x : Val} (hx : HasTy S x (.data d)) : ∃ vs, dec x = some vs :=
  hasTy_dec_aux hd _ x (Nat.lt_succ_self _) hx

/-- Two well-typed values of a list datatype with the same elements are the same value. -/
theorem hasTy_dec_inj_aux {S : Sig} {d : Nat} {E : Ty} (hd : S.datas[d]? = some [.unit, .pair E (.data d)]) :
    ∀ (n : Nat) (x y : Val), x.size < n → HasTy S x (.data d) → HasTy S y (.data d) →
      dec x = dec y → dec x ≠ none → x = y
  | 0, _, _, hn, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, x, y, hn, hx, hy, he, hne => by
    cases hx with
    | @tag _ k cs T p hds hk hp =>
      rw [hd] at hds; cases hds
      cases hy with
      | @tag _ k' cs' T' p' hds' hk' hp' =>
        rw [hd] at hds'; cases hds'
        match k, hk, hp, k', hk', hp' with
        | 0, hk, hp, 0, hk', hp' =>
          simp at hk hk'; subst hk hk'
          cases hp; cases hp'; rfl
        | 1, hk, hp, 1, hk', hp' =>
          simp at hk hk'; subst hk hk'
          cases hp with
          | @pair a t _ _ _ ht =>
            cases hp' with
            | @pair a' t' _ _ _ ht' =>
              simp only [dec] at he hne
              cases h1 : dec t with
              | none => simp [h1] at hne
              | some vs =>
                cases h2 : dec t' with
                | none => simp [h1, h2] at he
                | some vs' =>
                  simp only [h1, h2, Option.map_some, Option.some.injEq, List.cons.injEq] at he
                  obtain ⟨rfl, rfl⟩ := he
                  have := hasTy_dec_inj_aux hd n t t' (by simp [Val.size] at hn; omega) ht ht'
                    (by rw [h1, h2]) (by simp [h1])
                  subst this; rfl
        | 0, _, _, 1, hk', hp' =>
          simp at hk'; subst hk'
          cases hp' with
          | @pair a' t' _ _ _ ht' =>
            obtain ⟨vs, hvs⟩ := hasTy_dec hd ht'
            simp [dec, hvs] at he
        | 1, hk, hp, 0, _, _ =>
          simp at hk; subst hk
          cases hp with
          | @pair a t _ _ _ ht =>
            obtain ⟨vs, hvs⟩ := hasTy_dec hd ht
            simp [dec, hvs] at he
        | k + 2, hk, _, _, _, _ => simp at hk
        | _, _, _, k + 2, hk', _ => simp at hk'

theorem hasTy_dec_inj {S : Sig} {d : Nat} {E : Ty} (hd : S.datas[d]? = some [.unit, .pair E (.data d)])
    {x y : Val} (hx : HasTy S x (.data d)) (hy : HasTy S y (.data d)) (he : dec x = dec y) : x = y := by
  obtain ⟨vs, hvs⟩ := hasTy_dec hd hx
  exact hasTy_dec_inj_aux hd _ x y (Nat.lt_succ_self _) hx hy he (by simp [hvs])

/-! ## Evaluating `$len`, `$get` and `$set` -/

theorem run_body {S : Sig} {f : Nat} {b : Tm} (hf : (S.fns[f]?).map (·.body) = some b) (n : Nat)
    (x : Val) : run S (n + 1) f x = denWith (run S n) (fun _ => x) b := by
  simp only [run]
  cases hfn : S.fns[f]? with
  | none => simp [hfn] at hf
  | some fn => simp [hfn] at hf; simp [hf]

theorem ofNat_succ64 (n : Nat) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 1 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]

theorem len_inv {S : Sig} {l : Nat} (hl : (S.fns[l]?).map (·.body) = some (lenBody l)) :
    ∀ (vs : List Val) (x : Val) (n : Nat) (r : Val), dec x = some vs → run S n l x = .ok r →
      r = .bv 64 (BitVec.ofNat 64 vs.length) := by
  intro vs
  induction vs with
  | nil =>
    intro x n r hx hr
    obtain ⟨d, p, rfl⟩ := dec_nil_inv hx
    cases n with
    | zero => simp [run] at hr
    | succ n =>
      rw [run_body hl] at hr
      simp [lenBody, isNil, v0, u64, tail, denWith, Op1.eval, Res.bind, Res.sel, Res.ofOption,
        Tm.bvLit] at hr
      exact hr.symm
  | cons a vs ih =>
    intro x n r hx hr
    obtain ⟨d, t, rfl, ht⟩ := dec_cons_inv hx
    cases n with
    | zero => simp [run] at hr
    | succ n =>
      rw [run_body hl] at hr
      simp [lenBody, isNil, v0, u64, tail, denWith, Op1.eval, Res.bind, Res.sel, Res.ofOption,
        Tm.bvLit] at hr
      cases hrun : run S n l t with
      | ok y =>
        rw [hrun] at hr
        have := ih t n y ht hrun
        subst this
        simp [Op2.eval, BOp.eval] at hr
        subst hr
        simp only [List.length_cons]
        rw [ofNat_succ64]
      | trap => rw [hrun] at hr; simp at hr
      | more => rw [hrun] at hr; simp at hr

theorem len_fuel {S : Sig} {l : Nat} (hl : (S.fns[l]?).map (·.body) = some (lenBody l)) :
    ∀ (vs : List Val) (x : Val), dec x = some vs →
      ∃ n, run S n l x = .ok (.bv 64 (BitVec.ofNat 64 vs.length)) := by
  intro vs
  induction vs with
  | nil =>
    intro x hx
    obtain ⟨d, p, rfl⟩ := dec_nil_inv hx
    refine ⟨1, ?_⟩
    rw [run_body hl]
    simp [lenBody, isNil, v0, u64, tail, denWith, Op1.eval, Res.bind, Res.sel, Res.ofOption, Tm.bvLit]
  | cons a vs ih =>
    intro x hx
    obtain ⟨d, t, rfl, ht⟩ := dec_cons_inv hx
    obtain ⟨n, hn⟩ := ih t ht
    refine ⟨n + 1, ?_⟩
    rw [run_body hl]
    simp [lenBody, isNil, v0, u64, tail, denWith, Op1.eval, Res.bind, Res.sel, Res.ofOption,
      Tm.bvLit, hn, Op2.eval, BOp.eval]
    rw [ofNat_succ64]

theorem toNat_pred64 {y : BitVec 64} (hy : y ≠ 0#64) : (y - 1#64).toNat + 1 = y.toNat := by
  have h0 : y.toNat ≠ 0 := by
    intro h; apply hy; exact BitVec.eq_of_toNat_eq (by simp [h])
  have hl := y.isLt
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

theorem get_inv {S : Sig} {g : Nat} {E : Ty} (hg : (S.fns[g]?).map (·.body) = some (getBody g E)) :
    ∀ (vs : List Val) (x i : Val) (n : Nat) (r : Val), dec x = some vs →
      run S n g (.pair x i) = .ok r →
      ∃ k : BitVec 64, i = .bv 64 k ∧ ∃ hk : k.toNat < vs.length, r = vs[k.toNat] := by
  intro vs
  induction vs with
  | nil =>
    intro x i n r hx hr
    obtain ⟨d, p, rfl⟩ := dec_nil_inv hx
    cases n with
    | zero => simp [run] at hr
    | succ n =>
      rw [run_body hg] at hr
      simp [getBody, isNil, v0, u64, tail, head, pr, Tm.eq, denWith, Op1.eval, Res.bind, Res.sel,
        Res.ofOption, Tm.bvLit] at hr
  | cons a vs ih =>
    intro x i n r hx hr
    obtain ⟨d, t, rfl, ht⟩ := dec_cons_inv hx
    cases n with
    | zero => simp [run] at hr
    | succ n =>
      rw [run_body hg] at hr
      simp [getBody, isNil, v0, u64, tail, head, pr, Tm.eq, denWith, Op1.eval, Res.bind, Res.sel,
        Res.ofOption, Tm.bvLit, Op2.eval] at hr
      cases i with
      | bv w y =>
        by_cases hw : w = 64
        · subst hw
          by_cases hy : y = 0#64
          · subst hy
            rw [show (Val.bv 64 0#64 == Val.bv 64 0#64) = true from beq_iff_eq.mpr rfl] at hr
            simp only [Res.ok.injEq] at hr
            subst hr
            exact ⟨0#64, rfl, by simp, by simp⟩
          · rw [show (Val.bv 64 y == Val.bv 64 0#64) = false from
              beq_false_of_ne (by intro h; cases h; exact hy rfl)] at hr
            simp [BOp.eval] at hr
            cases hrun : run S n g (t.pair (Val.bv 64 (y - 1#64))) with
            | ok r' =>
              rw [hrun] at hr
              simp at hr
              subst hr
              obtain ⟨k, hk, hlt, hr⟩ := ih t _ n r' ht hrun
              simp at hk
              subst hk
              have := toNat_pred64 hy
              refine ⟨y, rfl, by simp; omega, ?_⟩
              rw [hr]
              simp only [← this, List.getElem_cons_succ]
            | trap => rw [hrun] at hr; simp at hr
            | more => rw [hrun] at hr; simp at hr
        · rw [show (Val.bv w y == Val.bv 64 0#64) = false from
            beq_false_of_ne (by intro h; cases h; exact hw rfl)] at hr
          have hw' : ¬ 64 = w := fun h => hw h.symm
          simp [hw'] at hr
      | bool b => rw [show (Val.bool b == Val.bv 64 0#64) = false from
            beq_false_of_ne (by intro h; cases h)] at hr; simp at hr
      | unit => rw [show (Val.unit == Val.bv 64 0#64) = false from
            beq_false_of_ne (by intro h; cases h)] at hr; simp at hr
      | pair p q => rw [show (Val.pair p q == Val.bv 64 0#64) = false from
            beq_false_of_ne (by intro h; cases h)] at hr; simp at hr
      | tag e k p => rw [show (Val.tag e k p == Val.bv 64 0#64) = false from
            beq_false_of_ne (by intro h; cases h)] at hr; simp at hr

theorem beq_bv_zero_false {y : BitVec 64} (hy : y ≠ 0#64) :
    (Val.bv 64 y == Val.bv 64 0#64) = false :=
  beq_false_of_ne (by intro h; cases h; exact hy rfl)

theorem beq_bv_zero_true : (Val.bv 64 0#64 == Val.bv 64 0#64) = true := beq_iff_eq.mpr rfl

theorem get_fuel {S : Sig} {g : Nat} {E : Ty} (hg : (S.fns[g]?).map (·.body) = some (getBody g E)) :
    ∀ (vs : List Val) (x : Val) (k : BitVec 64), dec x = some vs → (hk : k.toNat < vs.length) →
      ∃ n, run S n g (.pair x (.bv 64 k)) = .ok vs[k.toNat] := by
  intro vs
  induction vs with
  | nil => intro x k _ hk; simp at hk
  | cons a vs ih =>
    intro x k hx hk
    obtain ⟨d, t, rfl, ht⟩ := dec_cons_inv hx
    by_cases hk0 : k = 0#64
    · subst hk0
      refine ⟨1, ?_⟩
      rw [run_body hg]
      simp only [getBody, isNil, v0, u64, tail, head, pr, Tm.eq, denWith, Op1.eval, Res.bind,
        Res.sel, Res.ofOption, Tm.bvLit, Op2.eval, beq_bv_zero_true]
      simp
    · have hp := toNat_pred64 hk0
      have hk' : (k - 1#64).toNat < vs.length := by simp at hk; omega
      obtain ⟨n, hn⟩ := ih t (k - 1#64) ht hk'
      refine ⟨n + 1, ?_⟩
      have heq : (a :: vs)[k.toNat] = vs[(k - 1#64).toNat] := by
        simp only [← hp, List.getElem_cons_succ]
      rw [heq, run_body hg]
      simp only [getBody, isNil, v0, u64, tail, head, pr, Tm.eq, denWith, Op1.eval, Res.bind,
        Res.sel, Res.ofOption, Tm.bvLit, Op2.eval, beq_bv_zero_false hk0]
      simp [BOp.eval, hn]

theorem set_inv {S : Sig} {s d : Nat} (hs : (S.fns[s]?).map (·.body) = some (setBody s d)) :
    ∀ (n : Nat) (x i v r : Val) (vs' : List Val), run S n s (.pair x (.pair i v)) = .ok r →
      dec r = some vs' →
      ∃ vs k, dec x = some vs ∧ i = .bv 64 k ∧ k.toNat < vs.length ∧ vs' = vs.set k.toNat v := by
  intro n
  induction n with
  | zero => intro x i v r vs' hr; simp [run] at hr
  | succ n ih =>
    intro x i v r vs' hr hd
    rw [run_body hs] at hr
    simp only [setBody, isNil, v0, u64, tail, head, pr, cons, Tm.eq, denWith, Op1.eval, Res.bind,
      Res.sel, Res.ofOption, Tm.bvLit, Op2.eval] at hr
    match x with
    | .tag d' 1 (.pair a t) =>
      simp only [Nat.reduceBEq] at hr
      match i with
      | .bv w y =>
        by_cases hw : w = 64
        · subst hw
          by_cases hy : y = 0#64
          · subst hy
            simp only [beq_bv_zero_true] at hr
            simp at hr
            subst hr
            cases vs' with
            | nil => simp [dec] at hd
            | cons b ws =>
              obtain ⟨_, _, he, hws⟩ := dec_cons_inv hd
              cases he
              exact ⟨a :: ws, 0#64, by simp [dec, hws], rfl, by simp, by simp⟩
          · simp only [beq_bv_zero_false hy] at hr
            simp [BOp.eval] at hr
            cases hrun : run S n s (t.pair ((Val.bv 64 (y - 1#64)).pair v)) with
            | ok r' =>
              rw [hrun] at hr
              simp at hr
              subst hr
              cases vs' with
              | nil => simp [dec] at hd
              | cons b ws' =>
                obtain ⟨_, _, he, hws'⟩ := dec_cons_inv hd
                cases he
                obtain ⟨ws, k', hdt, hk', hlt, hset⟩ := ih t _ v r' ws' hrun hws'
                simp at hk'
                subst hk' hset
                have hp := toNat_pred64 hy
                refine ⟨a :: ws, y, by simp [dec, hdt], rfl, by simp; omega, ?_⟩
                simp only [← hp, List.set_cons_succ]
            | trap => rw [hrun] at hr; simp at hr
            | more => rw [hrun] at hr; simp at hr
        · rw [show (Val.bv w y == Val.bv 64 0#64) = false from
            beq_false_of_ne (by intro h; cases h; exact hw rfl)] at hr
          have hw' : ¬ 64 = w := fun h => hw h.symm
          simp [hw'] at hr
      | .bool b => rw [show (Val.bool b == Val.bv 64 0#64) = false from
            beq_false_of_ne (by intro h; cases h)] at hr; simp at hr
      | .unit => rw [show (Val.unit == Val.bv 64 0#64) = false from
            beq_false_of_ne (by intro h; cases h)] at hr; simp at hr
      | .pair p q => rw [show (Val.pair p q == Val.bv 64 0#64) = false from
            beq_false_of_ne (by intro h; cases h)] at hr; simp at hr
      | .tag e k p => rw [show (Val.tag e k p == Val.bv 64 0#64) = false from
            beq_false_of_ne (by intro h; cases h)] at hr; simp at hr
    | .tag d' 0 p => simp at hr
    | .tag d' (k + 2) p =>
      simp at hr
      split at hr <;> simp_all
    | .tag d' 1 (.bool _) | .tag d' 1 (.bv _ _) | .tag d' 1 .unit | .tag d' 1 (.tag ..) =>
      simp at hr
      split at hr <;> simp_all
    | .bool _ | .bv _ _ | .unit | .pair .. => simp at hr

theorem set_fuel {S : Sig} {s d : Nat} (hs : (S.fns[s]?).map (·.body) = some (setBody s d)) :
    ∀ (vs : List Val) (x v : Val) (k : BitVec 64), dec x = some vs → k.toNat < vs.length →
      ∃ n r, run S n s (.pair x (.pair (.bv 64 k) v)) = .ok r ∧ dec r = some (vs.set k.toNat v) := by
  intro vs
  induction vs with
  | nil => intro x v k _ hk; simp at hk
  | cons a vs ih =>
    intro x v k hx hk
    obtain ⟨d', t, rfl, ht⟩ := dec_cons_inv hx
    by_cases hk0 : k = 0#64
    · subst hk0
      refine ⟨1, .tag d 1 (.pair v t), ?_, by simp [dec, ht]⟩
      rw [run_body hs]
      simp only [setBody, isNil, v0, u64, tail, head, pr, cons, Tm.eq, denWith, Op1.eval, Res.bind,
        Res.sel, Res.ofOption, Tm.bvLit, Op2.eval, beq_bv_zero_true]
      simp
    · have hp := toNat_pred64 hk0
      have hk' : (k - 1#64).toNat < vs.length := by simp at hk; omega
      obtain ⟨n, r, hn, hr⟩ := ih t v (k - 1#64) ht hk'
      refine ⟨n + 1, .tag d 1 (.pair a r), ?_, ?_⟩
      · rw [run_body hs]
        simp only [setBody, isNil, v0, u64, tail, head, pr, cons, Tm.eq, denWith, Op1.eval,
          Res.bind, Res.sel, Res.ofOption, Tm.bvLit, Op2.eval, beq_bv_zero_false hk0]
        simp [BOp.eval, hn]
      · rw [dec_cons, hr]
        simp only [← hp, List.set_cons_succ, Option.map_some]

/-! ## Inverting evaluation -/

theorem den_op2_inv {S : Sig} {n : Nat} {A : Env} {o : Op2} {a b : Tm} {v : Val}
    (h : den S n A (.op2 o a b) = .ok v) :
    ∃ x y, den S n A a = .ok x ∧ den S n A b = .ok y ∧ o.eval x y = some v := by
  simp only [den, denWith] at h
  cases ha : denWith (run S n) A a with
  | ok x =>
    rw [ha] at h
    cases hb : denWith (run S n) A b with
    | ok y =>
      rw [hb] at h
      simp only [Res.bind, Res.ofOption] at h
      cases he : o.eval x y with
      | none => rw [he] at h; cases h
      | some w =>
        rw [he] at h; simp only [Res.ok.injEq] at h; subst h; exact ⟨x, y, ha, hb, he⟩
    | trap => rw [hb] at h; cases h
    | more => rw [hb] at h; cases h
  | trap => rw [ha] at h; cases h
  | more => rw [ha] at h; cases h

theorem den_op1_inv {S : Sig} {n : Nat} {A : Env} {o : Op1} {a : Tm} {v : Val}
    (h : den S n A (.op1 o a) = .ok v) : ∃ x, den S n A a = .ok x ∧ o.eval x = some v := by
  simp only [den, denWith] at h
  cases ha : denWith (run S n) A a with
  | ok x =>
    rw [ha] at h
    simp only [Res.bind, Res.ofOption] at h
    cases he : o.eval x with
    | none => rw [he] at h; cases h
    | some w => rw [he] at h; simp only [Res.ok.injEq] at h; subst h; exact ⟨x, ha, he⟩
  | trap => rw [ha] at h; cases h
  | more => rw [ha] at h; cases h

theorem den_call_inv {S : Sig} {n : Nat} {A : Env} {f : Nat} {a : Tm} {v : Val}
    (h : den S n A (.call f a) = .ok v) : ∃ x, den S n A a = .ok x ∧ run S n f x = .ok v := by
  simp only [den, denWith] at h
  cases ha : denWith (run S n) A a with
  | ok x => rw [ha] at h; exact ⟨x, ha, h⟩
  | trap => rw [ha] at h; cases h
  | more => rw [ha] at h; cases h

theorem den_pair_inv {S : Sig} {n : Nat} {A : Env} {a b : Tm} {v : Val}
    (h : den S n A (pr a b) = .ok v) :
    ∃ x y, den S n A a = .ok x ∧ den S n A b = .ok y ∧ v = .pair x y := by
  obtain ⟨x, y, ha, hb, he⟩ := den_op2_inv h
  simp [Op2.eval] at he
  exact ⟨x, y, ha, hb, he.symm⟩

theorem holds_defined_inv {S : Sig} {A : Env} {t : Tm} (h : Holds S A (Tm.defined t)) :
    ∃ n v, den S n A t = .ok v := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨x, _, hx, _, _⟩ := den_op2_inv hn
  exact ⟨n, x, hx⟩

/-- A word variable of a typed assignment is a word. -/
theorem typed_bv {S : Sig} {A : Env} {Γ : List Ty} (hA : Typed S A Γ) {i w : Nat}
    (hi : Γ[i]? = some (.bv w)) : ∃ k : BitVec w, A i = .bv w k := by
  have := hA i _ hi
  generalize A i = x at this ⊢
  cases this with
  | bv _ k => exact ⟨k, rfl⟩

/-- A read `a[i]` of variables that evaluates: `a` is a list and `i` is in bounds. -/
theorem get_vars_inv {S : Sig} {h : ArrH} (hok : h.ok S = true) {A : Env} {i j : Nat}
    (hs : ∃ vs, dec (A i) = some vs) (hd : Holds S A (Tm.defined (h.get (.var i) (.var j)))) :
    ∃ vs k, dec (A i) = some vs ∧ A j = .bv 64 k ∧ k.toNat < vs.length := by
  simp only [ArrH.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨vs, hvs⟩ := hs
  obtain ⟨n, v, hn⟩ := holds_defined_inv hd
  obtain ⟨x, hx, hr⟩ := den_call_inv hn
  obtain ⟨a, b, ha, hb, rfl⟩ := den_pair_inv hx
  simp only [den, denWith] at ha hb
  cases ha; cases hb
  obtain ⟨k, hk, hlt, _⟩ := get_inv hok.1.1.1 vs _ _ n v hvs hr
  exact ⟨vs, k, hvs, hk, hlt⟩

/-! ## The built-in laws hold -/

/-- Lift an answer to more fuel. -/
theorem run_up {S : Sig} {n m f : Nat} {x v : Val} (h : run S n f x = .ok v) (hm : n ≤ m) :
    run S m f x = .ok v := run_stable S h (by simp) hm

theorem arrLaw_holds {S : Sig} {h : ArrH} (hok : h.ok S = true) (r : ArrRule)
    (B : Env) : (r.law h).HoldsAt S B := by
  have hok' := hok
  simp only [ArrH.ok, Bool.and_eq_true, decide_eq_true_eq] at hok'
  obtain ⟨⟨⟨hg, hs⟩, hl⟩, hd⟩ := hok'
  intro A hA _ hH
  have h0 : ∃ vs, dec (A 0) = some vs := hasTy_dec hd (hA 0 _ (by cases r <;> rfl))
  cases r with
  | inb =>
    have hH0 := hH (h.inBounds (.var 0) (.var 1)) (by simp [ArrRule.law, ArrRule.hyps])
    obtain ⟨n, hn⟩ := hH0
    simp only [ArrH.inBounds] at hn
    obtain ⟨x, y, hx, hy, he⟩ := den_op2_inv hn
    simp only [den, denWith] at hx; cases hx
    obtain ⟨z, hz, hlr⟩ := den_call_inv hy
    simp only [den, denWith] at hz; cases hz
    obtain ⟨vs, hvs⟩ := h0
    have hy' := len_inv hl vs _ n y hvs hlr
    subst hy'
    obtain ⟨k, hk⟩ := typed_bv hA (i := 1) (w := 64) rfl
    rw [hk] at he
    simp [Op2.eval, COp.eval, BitVec.ult] at he
    have hlt : k.toNat < vs.length := by
      have := Nat.mod_le vs.length 18446744073709551616
      omega
    obtain ⟨m, hm⟩ := get_fuel hg vs _ k hvs hlt
    refine ⟨m, ?_⟩
    simp [ArrRule.law, ArrRule.claim, ArrH.get, Tm.defined, pr, den, denWith, Res.bind, Op2.eval,
      Res.ofOption, hk, hm]
  | setDef =>
    obtain ⟨vs, k, hvs, hk, hlt⟩ := get_vars_inv (i := 0) (j := 1) hok h0
      (hH (Tm.defined (h.get (.var 0) (.var 1))) (by simp [ArrRule.law, ArrRule.hyps]))
    obtain ⟨m, r, hm, _⟩ := set_fuel hs vs _ (A 2) k hvs hlt
    refine ⟨m, ?_⟩
    simp [ArrRule.law, ArrRule.claim, ArrH.set, Tm.defined, pr, den, denWith, Res.bind, Op2.eval,
      Res.ofOption, hk, hm]
  | setLen =>
    obtain ⟨vs, k, hvs, hk, hlt⟩ := get_vars_inv (i := 0) (j := 1) hok h0
      (hH (Tm.defined (h.get (.var 0) (.var 1))) (by simp [ArrRule.law, ArrRule.hyps]))
    obtain ⟨m1, r, hm1, hr⟩ := set_fuel hs vs _ (A 2) k hvs hlt
    obtain ⟨m2, hm2⟩ := len_fuel hl _ r hr
    obtain ⟨m3, hm3⟩ := len_fuel hl _ _ hvs
    refine ⟨m1 + m2 + m3, ?_⟩
    simp [Tm.eq, ArrRule.law, ArrRule.claim, ArrH.set, ArrH.len, pr, den, denWith, Res.bind, Op2.eval,
      Res.ofOption, hk, run_up hm1 (by omega : m1 ≤ m1 + m2 + m3),
      run_up hm2 (by omega : m2 ≤ m1 + m2 + m3), run_up hm3 (by omega : m3 ≤ m1 + m2 + m3)]
  | rowSame =>
    obtain ⟨vs, k, hvs, hk, hlt⟩ := get_vars_inv (i := 0) (j := 1) hok h0
      (hH (Tm.defined (h.get (.var 0) (.var 1))) (by simp [ArrRule.law, ArrRule.hyps]))
    obtain ⟨m1, r, hm1, hr⟩ := set_fuel hs vs _ (A 2) k hvs hlt
    obtain ⟨m2, hm2⟩ := get_fuel hg _ r k hr (by simpa using hlt)
    refine ⟨m1 + m2, ?_⟩
    simp only [List.getElem_set_self] at hm2
    simp [Tm.eq, ArrRule.law, ArrRule.claim, ArrH.set, ArrH.get, pr, den, denWith, Res.bind, Op2.eval,
      Res.ofOption, hk, run_up hm1 (by omega : m1 ≤ m1 + m2), run_up hm2 (by omega : m2 ≤ m1 + m2)]
  | rowOther =>
    obtain ⟨vs, k1, hvs, hk1, hlt1⟩ :=
      get_vars_inv (i := 0) (j := 1) hok h0
        (hH (Tm.defined (h.get (.var 0) (.var 1))) (by simp [ArrRule.law, ArrRule.hyps]))
    obtain ⟨vs', k2, hvs', hk2, hlt2⟩ :=
      get_vars_inv (i := 0) (j := 2) hok h0
        (hH (Tm.defined (h.get (.var 0) (.var 2))) (by simp [ArrRule.law, ArrRule.hyps]))
    rw [hvs] at hvs'; cases hvs'
    have hne := hH (wordNe (.var 1) (.var 2)) (by simp [ArrRule.law, ArrRule.hyps])
    obtain ⟨n, hn⟩ := hne
    simp only [wordNe] at hn
    obtain ⟨x, hx, he⟩ := den_op1_inv hn
    obtain ⟨y, z, hy, hz, he'⟩ := den_op2_inv hx
    simp only [den, denWith] at hy hz; cases hy; cases hz
    rw [hk1, hk2] at he'
    simp [Op2.eval] at he'
    subst he'
    simp [Op1.eval, COp.eval] at he
    have hkne : k1.toNat ≠ k2.toNat := fun h => he (BitVec.eq_of_toNat_eq h)
    obtain ⟨m1, r, hm1, hr⟩ := set_fuel hs vs _ (A 3) k1 hvs hlt1
    obtain ⟨m2, hm2⟩ := get_fuel hg _ r k2 hr (by simpa using hlt2)
    obtain ⟨m3, hm3⟩ := get_fuel hg _ _ k2 hvs hlt2
    rw [List.getElem_set_ne hkne] at hm2
    refine ⟨m1 + m2 + m3, ?_⟩
    simp [Tm.eq, ArrRule.law, ArrRule.claim, ArrH.set, ArrH.get, pr, den, denWith, Res.bind, Op2.eval,
      Res.ofOption, hk1, hk2, run_up hm1 (by omega : m1 ≤ m1 + m2 + m3),
      run_up hm2 (by omega : m2 ≤ m1 + m2 + m3), run_up hm3 (by omega : m3 ≤ m1 + m2 + m3)]

/-! ## Extensionality for chains of writes -/

/-- A chain of writes that evaluates to a list has as many elements as its base, and the
same elements at and past `2^64` (a write reaches only a 64-bit index). -/
theorem chain_inv {S : Sig} {s d : Nat} (hs : (S.fns[s]?).map (·.body) = some (setBody s d))
    {B : Env} (t : Tm) : ∀ (n : Nat) (r : Val) (vs : List Val), den S n B t = .ok r →
      dec r = some vs →
      ∃ m rb vsb, den S m B (setBase s t) = .ok rb ∧ dec rb = some vsb ∧
        vs.length = vsb.length ∧ ∀ p, 2 ^ 64 ≤ p → vs[p]? = vsb[p]? := by
  fun_induction setBase s t
  case case1 x i v ih =>
    intro n r vs hr hd
    obtain ⟨w, hw, hrun⟩ := den_call_inv hr
    obtain ⟨rx, w', hx, hw', rfl⟩ := den_pair_inv hw
    obtain ⟨ri, rv, hi, hv, rfl⟩ := den_pair_inv hw'
    obtain ⟨vs0, k, hvs0, rfl, hlt, rfl⟩ := set_inv hs n rx ri rv r vs hrun hd
    obtain ⟨m, rb, vsb, hm, hrb, hlen, hhigh⟩ := ih n rx vs0 hx hvs0
    refine ⟨m, rb, vsb, hm, hrb, by simp [hlen], ?_⟩
    intro p hp
    have hk : k.toNat ≠ p := by have := k.isLt; omega
    rw [List.getElem?_set_ne hk]
    exact hhigh p hp
  all_goals
    intro n r vs hr hd
    exact ⟨n, r, vs, hr, hd, rfl, fun _ _ => rfl⟩

theorem valid_ext {S : Sig} (hS : S.ok = true) {hA : ArrH} (hok : hA.ok S = true)
    {Δ : List Law} {Γ : List Ty} {H : List Tm} {a b : Tm}
    (hwa : wt S Γ a = some (.data hA.d)) (hwb : wt S Γ b = some (.data hA.d))
    (hbase : setBase hA.s a = setBase hA.s b)
    (hva : a.varBound ≤ Γ.length) (hvb : b.varBound ≤ Γ.length)
    (hH : ∀ x ∈ H, x.varBound ≤ Γ.length) (hΔ : ∀ L ∈ Δ, ∀ i ∈ L.rigid, i < Γ.length)
    (pa : Goal.Valid S ⟨Δ, Γ, H, a.defined⟩) (pb : Goal.Valid S ⟨Δ, Γ, H, b.defined⟩)
    (pel : Goal.Valid S ⟨Δ, Γ ++ [.bv 64], H ++ [extElemHyp hA a Γ.length],
      extElemClaim hA a b Γ.length⟩) :
    Goal.Valid S ⟨Δ, Γ, H, .op2 .eq a b⟩ := by
  have hok' := hok
  simp only [ArrH.ok, Bool.and_eq_true, decide_eq_true_eq] at hok'
  obtain ⟨⟨⟨hg, hs⟩, _⟩, hd⟩ := hok'
  intro B hB hΔB hHB
  obtain ⟨na, va, hna⟩ := holds_defined_inv (pa B hB hΔB hHB)
  obtain ⟨nb, vb, hnb⟩ := holds_defined_inv (pb B hB hΔB hHB)
  have tya := den_pres S hS hB hwa hna
  have tyb := den_pres S hS hB hwb hnb
  obtain ⟨vsa, hvsa⟩ := hasTy_dec hd tya
  obtain ⟨vsb, hvsb⟩ := hasTy_dec hd tyb
  obtain ⟨ma, rba, vsba, hma, hrba, hlena, hhia⟩ := chain_inv hs a na va vsa hna hvsa
  obtain ⟨mb, rbb, vsbb, hmb, hrbb, hlenb, hhib⟩ := chain_inv hs b nb vb vsb hnb hvsb
  rw [← hbase] at hmb
  have := den_det S hma hmb (by simp) (by simp)
  cases this
  rw [hrba] at hrbb; cases hrbb
  have heq : vsa = vsb := by
    apply List.ext_getElem?
    intro p
    by_cases hp : 2 ^ 64 ≤ p
    · rw [hhia p hp, hhib p hp]
    by_cases hpl : vsa.length ≤ p
    · rw [List.getElem?_eq_none hpl, List.getElem?_eq_none (by omega)]
    have hpl' : p < vsba.length := by omega
    -- the index `p` as the new variable
    let z : BitVec 64 := BitVec.ofNat 64 p
    have hz : z.toNat = p := by simp [z]; omega
    let B' : Env := fun i => if i = Γ.length then .bv 64 z else B i
    have hin : ∀ i, i < Γ.length → B' i = B i := fun i hi => by
      simp only [B', show i ≠ Γ.length by omega, ite_false]
    have hB' : Typed S B' (Γ ++ [.bv 64]) := by
      intro i U hU
      by_cases hi : i < Γ.length
      · rw [List.getElem?_append_left hi] at hU
        rw [hin i hi]; exact hB i U hU
      · have hlt := (List.getElem?_eq_some_iff.mp hU).1
        simp only [List.length_append, List.length_cons, List.length_nil] at hlt
        have hiz : i = Γ.length := by omega
        subst hiz
        simp at hU
        subst hU
        simp only [B', ite_true]; exact .bv 64 z
    have congrB : ∀ (t : Tm) (m : Nat), t.varBound ≤ Γ.length → den S m B' t = den S m B t :=
      fun t m ht => den_congr S m B' B t (fun i hi => hin i (by omega))
    have hbase' : den S ma B' (setBase hA.s a) = .ok rba := by
      rw [congrB _ _ (Nat.le_trans (setBase_varBound _ _) hva)]; exact hma
    obtain ⟨mg, hmg⟩ := get_fuel hg vsba rba z hrba (by rw [hz]; exact hpl')
    have hyp : Holds S B' (extElemHyp hA a Γ.length) := by
      refine ⟨ma + mg, ?_⟩
      have h1 := den_stable S hbase' (by simp) (by omega : ma ≤ ma + mg)
      have h2 := run_up hmg (by omega : mg ≤ ma + mg)
      simp only [den] at h1
      simp [extElemHyp, Tm.defined, ArrH.get, pr, den, denWith, Res.bind, Op2.eval, Res.ofOption, h1,
        B', h2]
    have hel := pel B' hB'
      (fun L hL A hA hrig hh => hΔB L hL A hA (fun i hi => by rw [hrig i hi, hin i (hΔ L hL i hi)]) hh)
      (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨m, hm⟩ := hHB x hx
          exact ⟨m, by rw [congrB x m (hH x hx)]; exact hm⟩
        · simp at hx; subst hx; exact hyp)
    obtain ⟨n, hn⟩ := hel
    obtain ⟨x, y, hx, hy, he⟩ := den_op2_inv hn
    simp [Op2.eval] at he
    subst he
    -- each side reads its array at `z`
    have side : ∀ (t : Tm) (vt : Val) (vst : List Val) (nt : Nat), t.varBound ≤ Γ.length →
        den S nt B t = .ok vt → dec vt = some vst →
        den S n B' (hA.get t (.var Γ.length)) = .ok x → vst[p]? = some x := by
      intro t vt vst nt htv ht hdt hget
      obtain ⟨w, hw, hrun⟩ := den_call_inv hget
      obtain ⟨rt, rz, hrt, hrz, rfl⟩ := den_pair_inv hw
      rw [congrB t n htv] at hrt
      have := den_det S hrt ht (by simp) (by simp)
      cases this
      simp only [den, denWith, B', ite_true] at hrz
      cases hrz
      obtain ⟨k, hk, hlt, hxv⟩ := get_inv hg vst _ _ n x hdt hrun
      cases hk
      subst hxv
      rw [← hz]
      exact List.getElem?_eq_getElem hlt
    have ha' := side a va vsa na hva hna hvsa hx
    have hb' := side b vb vsb nb hvb hnb hvsb hy
    rw [ha', hb']
  have hvab : va = vb := hasTy_dec_inj hd tya tyb (by rw [hvsa, hvsb, heq])
  subst hvab
  refine ⟨na + nb, ?_⟩
  have h1 := den_stable S hna (by simp) (by omega : na ≤ na + nb)
  have h2 := den_stable S hnb (by simp) (by omega : nb ≤ na + nb)
  simp only [den] at h1 h2
  simp [den, denWith, Res.bind, Op2.eval, Res.ofOption, h1, h2]

end Clever.Kernel.Rec
