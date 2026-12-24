import Clever.Kernel.Rec.FrameSound

/-!
# Clever.Kernel.Rec.Sound — every goal the checker accepts is valid

`check_sound`: in a checked signature, `check S Δ Γ H c p = true` implies
`Goal.Valid S ⟨Δ, Γ, H, c⟩`. Each rule has its own lemma (`valid_*`); the theorem unpacks the
checker's conditions and applies them. `checkLaws_sound` is what `clever prove` relies on:
laws checked in order, each with the laws before it as lemmas, all hold.
-/

namespace Clever.Kernel.Rec

/-! ## Facts about holding claims -/

theorem holds_eq_inv {S : Sig} {B : Env} {s₁ s₂ : Tm} (h : Holds S B (.eq s₁ s₂)) :
    ∃ v, (∃ n, den S n B s₁ = .ok v) ∧ (∃ n, den S n B s₂ = .ok v) := by
  obtain ⟨n, hn⟩ := h
  simp only [Tm.eq, den, denWith] at hn
  rcases Res.bind_inv hn (by simp) with ⟨x, hx, hf⟩ | ⟨_, h⟩
  · rcases Res.bind_inv hf (by simp) with ⟨y, hy, hg⟩ | ⟨_, h⟩
    · simp [Op2.eval, Res.ofOption] at hg
      subst hg
      exact ⟨x, ⟨n, hx⟩, ⟨n, hy⟩⟩
    · cases h
  · cases h

theorem holds_cmp_eq_inv {S : Sig} {B : Env} {s₁ s₂ : Tm} (h : Holds S B (.op2 (.cmp .eq) s₁ s₂)) :
    ∃ v, (∃ n, den S n B s₁ = .ok v) ∧ (∃ n, den S n B s₂ = .ok v) := by
  obtain ⟨n, hn⟩ := h
  simp only [den, denWith] at hn
  rcases Res.bind_inv hn (by simp) with ⟨x, hx, hf⟩ | ⟨_, h⟩
  · rcases Res.bind_inv hf (by simp) with ⟨y, hy, hg⟩ | ⟨_, h⟩
    · cases x with
      | bv w1 x1 =>
        cases y with
        | bv w2 y2 =>
          simp only [Op2.eval] at hg
          split at hg
          · rename_i hw; subst hw
            simp only [Res.ofOption, Res.ok.injEq, Val.bool.injEq, Clever.Kernel.COp.eval,
              beq_iff_eq] at hg
            subst hg
            exact ⟨.bv _ x1, ⟨n, hx⟩, ⟨n, hy⟩⟩
          · simp [Res.ofOption] at hg
        | _ => simp [Op2.eval, Res.ofOption] at hg
      | _ => simp [Op2.eval, Res.ofOption] at hg
    · cases h
  · cases h

theorem holds_isBool_inv {S : Sig} {B : Env} {b : Tm} (h : Holds S B b.isBool) :
    ∃ bb, ∃ n, den S n B b = .ok (.bool bb) := by
  obtain ⟨n, hn⟩ := h
  simp only [Tm.isBool, den, denWith] at hn
  rcases Res.bind_inv hn (by simp) with ⟨x, hx, hf⟩ | ⟨_, h⟩
  · cases x with
    | bool bb => exact ⟨bb, n, hx⟩
    | _ => simp [Res.sel] at hf
  · cases h

theorem refines_of_same {S : Sig} {A A' : Env} {t t' : Tm} {v : Val}
    (h : ∃ n, den S n A t = .ok v) (h' : ∃ n, den S n A' t' = .ok v) : Refines S A t A' t' := by
  intro r hr ⟨n, hn⟩
  obtain ⟨m, hm⟩ := h
  have := den_det S hn hm hr (by simp)
  subst this; exact h'

theorem subst1_refines {S : Sig} {B : Env} {s s' : Tm} (P : Tm) (y : Nat)
    (h : Refines S B s B s') : Refines S B (P.subst1 y s) B (P.subst1 y s') := by
  unfold Tm.subst1
  apply map_refine
  intro i
  by_cases hi : i = y
  · simp only [hi, ite_true]; exact h
  · simp only [hi, ite_false]; exact fun r _ hn => hn

theorem hyps_snoc {S : Sig} {B : Env} {H : List Tm} {a : Tm} (hH : ∀ h ∈ H, Holds S B h)
    (ha : Holds S B a) : ∀ h ∈ H ++ [a], Holds S B h := by
  intro h hm
  rcases List.mem_append.mp hm with h1 | h1
  · exact hH h h1
  · simp at h1; subst h1; exact ha

/-! ## The rules -/

theorem valid_hyp {S : Sig} {Δ : List Law} {Γ : List Ty} {H : List Tm} {c : Tm} {i : Nat}
    (h : H[i]? = some c) : Goal.Valid S ⟨Δ, Γ, H, c⟩ :=
  fun _ _ _ hH => hH c (List.mem_of_getElem? h)

theorem valid_cut {S : Sig} {Δ : List Law} {Γ : List Ty} {H : List Tm} {a c : Tm}
    (ha : Goal.Valid S ⟨Δ, Γ, H, a⟩) (hc : Goal.Valid S ⟨Δ, Γ, H ++ [a], c⟩) :
    Goal.Valid S ⟨Δ, Γ, H, c⟩ :=
  fun B hB hΔ hH => hc B hB hΔ (hyps_snoc hH (ha B hB hΔ hH))

theorem valid_eval {S : Sig} {Δ : List Law} {Γ : List Ty} {H : List Tm} {c : Tm} {fuel : Nat}
    (h0 : c.varBound = 0) (he : den S fuel (fun _ => .unit) c = .ok (.bool true)) :
    Goal.Valid S ⟨Δ, Γ, H, c⟩ :=
  fun B _ _ _ => ⟨fuel, by
    rw [den_congr S fuel B (fun _ => .unit) c (by intro i hi; omega)]; exact he⟩

theorem valid_simpleDef {S : Sig} {Δ : List Law} {Γ : List Ty} {H : List Tm} {t : Tm}
    (hs : t.simple = true) (hw : (wt S Γ t).isSome = true) : Goal.Valid S ⟨Δ, Γ, H, .op2 .eq t t⟩ := by
  intro B hB _ _
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hw
  obtain ⟨v, hv, _⟩ := simple_total S (run S 0) hB t T hT hs
  exact ⟨0, by simp [den, denWith, hv, Res.bind, Op2.eval, Res.ofOption]⟩

theorem valid_simpleBool {S : Sig} {Δ : List Law} {Γ : List Ty} {H : List Tm} {b : Tm}
    (hs : b.simple = true) (hw : wt S Γ b = some .bool) :
    Goal.Valid S ⟨Δ, Γ, H, .ite b (.lit (.bool true)) (.lit (.bool true))⟩ := by
  intro B hB _ _
  obtain ⟨v, hv, hvt⟩ := simple_total S (run S 0) hB b _ hw hs
  cases hvt with
  | bool bb => exact ⟨0, by cases bb <;> simp [den, denWith, hv, Res.bind, Res.sel]⟩

theorem valid_defSub {S : Sig} {Δ : List Law} {Γ : List Ty} {H : List Tm} {P s : Tm} {y : Nat}
    (hs : P.strictIn y = true) (hp : Goal.Valid S ⟨Δ, Γ, H, P.subst1 y s⟩) :
    Goal.Valid S ⟨Δ, Γ, H, .op2 .eq s s⟩ := by
  intro B hB hΔ hH
  obtain ⟨n, hn⟩ := hp B hB hΔ hH
  obtain ⟨v, hv⟩ := strict_def (run S n) B y s P _ hs hn
  exact ⟨n, by simp [den, denWith, hv, Res.bind, Op2.eval, Res.ofOption]⟩

theorem valid_cases {S : Sig} {Δ : List Law} {Γ : List Ty} {H : List Tm} {b c : Tm}
    (hd : Goal.Valid S ⟨Δ, Γ, H, b.isBool⟩) (ht : Goal.Valid S ⟨Δ, Γ, H ++ [b], c⟩)
    (hf : Goal.Valid S ⟨Δ, Γ, H ++ [b.bnot], c⟩) : Goal.Valid S ⟨Δ, Γ, H, c⟩ := by
  intro B hB hΔ hH
  obtain ⟨bb, n, hn⟩ := holds_isBool_inv (hd B hB hΔ hH)
  cases bb with
  | true => exact ht B hB hΔ (hyps_snoc hH ⟨n, hn⟩)
  | false =>
    refine hf B hB hΔ (hyps_snoc hH ⟨n, ?_⟩)
    simp only [den] at hn
    simp [Tm.bnot, den, denWith, hn, Res.bind, Op1.eval, Res.ofOption]

theorem valid_intro {S : Sig} {Δ : List Law} {Γ : List Ty} {H : List Tm} {h c : Tm}
    (hd : Goal.Valid S ⟨Δ, Γ, H, h.isBool⟩) (hp : Goal.Valid S ⟨Δ, Γ, H ++ [h], c⟩) :
    Goal.Valid S ⟨Δ, Γ, H, .ite h c (.lit (.bool true))⟩ := by
  intro B hB hΔ hH
  obtain ⟨bb, n, hn⟩ := holds_isBool_inv (hd B hB hΔ hH)
  cases bb with
  | true =>
    obtain ⟨m, hm⟩ := hp B hB hΔ (hyps_snoc hH ⟨n, hn⟩)
    refine ⟨max n m, ?_⟩
    have e1 := den_stable S hn (by simp) (Nat.le_max_left n m)
    have e2 := den_stable S hm (by simp) (Nat.le_max_right n m)
    simp only [den] at e1 e2
    simp [den, denWith, e1, e2, Res.bind, Res.sel]
  | false =>
    simp only [den] at hn
    exact ⟨n, by simp [den, denWith, hn, Res.bind, Res.sel]⟩

theorem valid_mp {S : Sig} {Δ : List Law} {Γ : List Ty} {H : List Tm} {h c : Tm}
    (hi : Goal.Valid S ⟨Δ, Γ, H, h.imp c⟩) (hh : Goal.Valid S ⟨Δ, Γ, H, h⟩) :
    Goal.Valid S ⟨Δ, Γ, H, c⟩ := by
  intro B hB hΔ hH
  obtain ⟨n, hn⟩ := hi B hB hΔ hH
  obtain ⟨m, hm⟩ := hh B hB hΔ hH
  simp only [Tm.imp, den, denWith] at hn
  rcases Res.bind_inv hn (by simp) with ⟨x, hx, hf⟩ | ⟨_, h⟩
  · have := den_det S (show den S n B h = .ok x from hx) hm (by simp) (by simp)
    cases this
    exact ⟨n, hf⟩
  · cases h

theorem valid_absurd {S : Sig} {Δ : List Law} {Γ : List Ty} {H : List Tm} {c : Tm}
    (hp : Goal.Valid S ⟨Δ, Γ, H, .ff⟩) : Goal.Valid S ⟨Δ, Γ, H, c⟩ := by
  intro B hB hΔ hH
  obtain ⟨n, hn⟩ := hp B hB hΔ hH
  simp [Tm.ff, den, denWith] at hn

theorem valid_rw {S : Sig} {Δ : List Law} {Γ : List Ty} {H : List Tm} {P s₁ s₂ : Tm} {y : Nat}
    (rev : Bool) (he : Goal.Valid S ⟨Δ, Γ, H, .eq s₁ s₂⟩)
    (hb : Goal.Valid S ⟨Δ, Γ, H, P.subst1 y (if rev then s₁ else s₂)⟩) :
    Goal.Valid S ⟨Δ, Γ, H, P.subst1 y (if rev then s₂ else s₁)⟩ := by
  intro B hB hΔ hH
  obtain ⟨v, h1, h2⟩ := holds_eq_inv (he B hB hΔ hH)
  have hb' := hb B hB hΔ hH
  cases rev with
  | true => exact (subst1_refines P y (refines_of_same h1 h2)).holds hb'
  | false => exact (subst1_refines P y (refines_of_same h2 h1)).holds hb'

theorem valid_rwCmpEq {S : Sig} {Δ : List Law} {Γ : List Ty} {H : List Tm} {P s₁ s₂ : Tm} {y : Nat}
    (rev : Bool) (he : Goal.Valid S ⟨Δ, Γ, H, .op2 (.cmp .eq) s₁ s₂⟩)
    (hb : Goal.Valid S ⟨Δ, Γ, H, P.subst1 y (if rev then s₁ else s₂)⟩) :
    Goal.Valid S ⟨Δ, Γ, H, P.subst1 y (if rev then s₂ else s₁)⟩ := by
  intro B hB hΔ hH
  obtain ⟨v, h1, h2⟩ := holds_cmp_eq_inv (he B hB hΔ hH)
  have hb' := hb B hB hΔ hH
  cases rev with
  | true => exact (subst1_refines P y (refines_of_same h1 h2)).holds hb'
  | false => exact (subst1_refines P y (refines_of_same h2 h1)).holds hb'

theorem valid_rwBool {S : Sig} {Δ : List Law} {Γ : List Ty} {H : List Tm} {P b : Tm} {y : Nat}
    (rev val : Bool) (hp : Goal.Valid S ⟨Δ, Γ, H, if val then b else b.bnot⟩)
    (hb : Goal.Valid S ⟨Δ, Γ, H, P.subst1 y (if rev then b else .lit (.bool val))⟩) :
    Goal.Valid S ⟨Δ, Γ, H, P.subst1 y (if rev then .lit (.bool val) else b)⟩ := by
  intro B hB hΔ hH
  have hb' := hb B hB hΔ hH
  have hv : ∃ n, den S n B b = .ok (.bool val) := by
    obtain ⟨n, hn⟩ := hp B hB hΔ hH
    cases val with
    | true => exact ⟨n, hn⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, Tm.bnot, den, denWith] at hn
      rcases Res.bind_inv hn (by simp) with ⟨x, hx, hf⟩ | ⟨_, h⟩
      · cases x <;> simp [Op1.eval, Res.ofOption] at hf
        subst hf; exact ⟨n, hx⟩
      · cases h
  have hl : ∃ n, den S n B (.lit (.bool val)) = .ok (.bool val) := ⟨0, rfl⟩
  cases rev with
  | true => exact (subst1_refines P y (refines_of_same hv hl)).holds hb'
  | false => exact (subst1_refines P y (refines_of_same hl hv)).holds hb'

theorem valid_norm {S : Sig} {Δ : List Law} {Γ : List Ty} {H : List Tm} {c c' : Tm}
    (hn : c.norm = c'.norm) (hp : Goal.Valid S ⟨Δ, Γ, H, c'⟩) : Goal.Valid S ⟨Δ, Γ, H, c⟩ := by
  intro B hB hΔ hH
  obtain ⟨n, h⟩ := hp B hB hΔ hH
  refine ⟨n, ?_⟩
  simp only [den] at h ⊢
  rw [← norm_exact, hn, norm_exact]; exact h

/-! ## Unfolding a call -/

theorem call_refines {S : Sig} {B : Env} {f : Nat} {fn : Fn} {a : Tm} {va : Val}
    (hf : S.fns[f]? = some fn) (hb : fn.body.varBound ≤ 1) (ha : ∃ n, den S n B a = .ok va) :
    Refines S B (.call f a) B (fn.body.subst [a]) ∧
      Refines S B (fn.body.subst [a]) B (.call f a) := by
  obtain ⟨na, hna⟩ := ha
  let Bf : Env := fun i => if i = 0 then va else B i
  have hloc : ∀ n, den S n (fun _ => va) fn.body = den S n Bf fn.body := fun n =>
    den_congr S n _ _ _ (by
      intro i hi
      have : i = 0 := by omega
      simp [Bf, this])
  have hg : ∀ i, Refines S Bf (.var i) B (([a][i]?).getD (.var i)) := by
    intro i
    cases i with
    | zero => exact refines_of_same (v := va) ⟨0, by simp [den, denWith, Bf]⟩ ⟨na, by simpa using hna⟩
    | succ i => exact refines_of_same (v := B (i + 1)) ⟨0, by simp [den, denWith, Bf]⟩ ⟨0, by simp [den, denWith]⟩
  have hg' : ∀ i, Refines S B (([a][i]?).getD (.var i)) Bf (.var i) := by
    intro i
    cases i with
    | zero => exact refines_of_same (v := va) ⟨na, by simpa using hna⟩ ⟨0, by simp [den, denWith, Bf]⟩
    | succ i => exact refines_of_same (v := B (i + 1)) ⟨0, by simp [den, denWith]⟩ ⟨0, by simp [den, denWith, Bf]⟩
  constructor
  · intro r hr ⟨n, hn⟩
    simp only [den, denWith] at hn
    rcases Res.bind_inv hn hr with ⟨x, hx, hrun⟩ | ⟨ht, _⟩
    · have hxa := den_det S (show den S n B a = .ok x from hx) hna (by simp) (by simp)
      cases hxa
      cases n with
      | zero => simp only [run] at hrun; exact absurd hrun.symm hr
      | succ n =>
        simp only [run, hf] at hrun
        have h1 : den S n Bf fn.body = r := by rw [← hloc]; exact hrun
        have := map_refine S .var (fun i => ([a][i]?).getD (.var i)) Bf B hg fn.body r hr
          ⟨n, by rw [mapVars_var]; exact h1⟩
        exact this
    · have := den_det S (show den S n B a = .trap from ht) hna (by simp) (by simp)
      cases this
  · intro r hr hn
    obtain ⟨m, hm⟩ := map_refine S (fun i => ([a][i]?).getD (.var i)) .var B Bf hg' fn.body r hr hn
    rw [mapVars_var, ← hloc] at hm
    refine ⟨max na (m + 1), ?_⟩
    have e1 := den_stable S hna (by simp) (Nat.le_max_left na (m + 1))
    have e2 : run S (m + 1) f va = r := by simp only [run, hf]; exact hm
    have e3 := run_stable S e2 hr (Nat.le_max_right na (m + 1))
    simp only [den] at e1
    simp only [den, denWith, e1, Res.bind, e3]

theorem valid_unfold {S : Sig} {Δ : List Law} {Γ : List Ty} {H : List Tm} {P a : Tm} {y f : Nat}
    {fn : Fn} (rev : Bool) (hf : S.fns[f]? = some fn) (hb : fn.body.varBound ≤ 1)
    (hd : Goal.Valid S ⟨Δ, Γ, H, a.defined⟩)
    (hp : Goal.Valid S ⟨Δ, Γ, H, P.subst1 y (if rev then .call f a else fn.body.subst [a])⟩) :
    Goal.Valid S ⟨Δ, Γ, H, P.subst1 y (if rev then fn.body.subst [a] else .call f a)⟩ := by
  intro B hB hΔ hH
  obtain ⟨v, h1, _⟩ := holds_eq_inv (hd B hB hΔ hH)
  obtain ⟨r1, r2⟩ := call_refines hf hb h1
  have hp' := hp B hB hΔ hH
  cases rev with
  | true => exact (subst1_refines P y r1).holds hp'
  | false => exact (subst1_refines P y r2).holds hp'

/-! ## Instantiating a lemma -/

theorem valid_inst {S : Sig} (hS : S.ok = true) {Δ : List Law} {Γ : List Ty} {H : List Tm}
    {L : Law} {σ : List Tm} (hL : L ∈ Δ) (hlen : σ.length = L.tys.length)
    (hrig : ∀ i ∈ L.rigid, σ[i]? = some (.var i))
    (hwt : ∀ i (h : i < σ.length) T, L.tys[i]? = some T → wt S Γ σ[i] = some T)
    (hdef : ∀ s ∈ σ, Goal.Valid S ⟨Δ, Γ, H, s.defined⟩)
    (hhyp : ∀ h ∈ L.hyps, Goal.Valid S ⟨Δ, Γ, H, h.subst σ⟩) :
    Goal.Valid S ⟨Δ, Γ, H, L.claim.subst σ⟩ := by
  intro B hB hΔ hH
  have hev : ∀ i (h : i < σ.length), ∃ v, ∃ n, den S n B σ[i] = .ok v := fun i h => by
    obtain ⟨v, h1, _⟩ := holds_eq_inv (hdef σ[i] (List.getElem_mem h) B hB hΔ hH)
    exact ⟨v, h1⟩
  let A : Env := fun i => if h : i < σ.length then Classical.choose (hev i h) else B i
  have hA : ∀ i (h : i < σ.length), ∃ n, den S n B σ[i] = .ok (A i) := fun i h => by
    simp only [A, h, dite_true]; exact Classical.choose_spec (hev i h)
  have hAout : ∀ i, ¬ i < σ.length → A i = B i := fun i h => by simp only [A, h, dite_false]
  have hAty : Typed S A L.tys := by
    intro i T hT
    have hi : i < σ.length := by
      rw [hlen]; exact (List.getElem?_eq_some_iff.mp hT).1
    obtain ⟨n, hn⟩ := hA i hi
    exact den_pres S hS hB (hwt i hi T hT) hn
  have hArig : ∀ i ∈ L.rigid, A i = B i := by
    intro i hi
    have hs := hrig i hi
    by_cases h : i < σ.length
    · obtain ⟨n, hn⟩ := hA i h
      rw [List.getElem?_eq_getElem h] at hs
      injection hs with e
      rw [e] at hn
      simp only [den, denWith] at hn
      injection hn with hn
      exact hn.symm
    · exact hAout i h
  have fwd : ∀ i, Refines S B ((σ[i]?).getD (.var i)) A (.var i) := by
    intro i
    by_cases h : i < σ.length
    · simp only [List.getElem?_eq_getElem h, Option.getD_some]
      exact refines_of_same (hA i h) ⟨0, rfl⟩
    · simp only [List.getElem?_eq_none (Nat.le_of_not_lt h), Option.getD_none]
      exact refines_of_same (v := B i) ⟨0, rfl⟩ ⟨0, by simp [den, denWith, hAout i h]⟩
  have bwd : ∀ i, Refines S A (.var i) B ((σ[i]?).getD (.var i)) := by
    intro i
    by_cases h : i < σ.length
    · simp only [List.getElem?_eq_getElem h, Option.getD_some]
      exact refines_of_same ⟨0, rfl⟩ (hA i h)
    · simp only [List.getElem?_eq_none (Nat.le_of_not_lt h), Option.getD_none]
      exact refines_of_same (v := B i) ⟨0, by simp [den, denWith, hAout i h]⟩ ⟨0, rfl⟩
  have hyps : ∀ h ∈ L.hyps, Holds S A h := by
    intro h hh
    have hb := hhyp h hh B hB hΔ hH
    have r := map_refine S _ .var B A fwd h
    rw [mapVars_var] at r
    exact r.holds hb
  have hc := hΔ L hL A hAty hArig hyps
  have r := map_refine S .var _ A B bwd L.claim
  rw [mapVars_var] at r
  exact r.holds hc

/-- Opaque equational lemma rewriting: instantiates an equational lemma `L ∈ Δ` (`s₁ == s₂`)
and rewrites without unfolding any callee. -/
theorem valid_rwLaw {S : Sig} (hS : S.ok = true) {Δ : List Law} {Γ : List Ty} {H : List Tm}
    {L : Law} {P s₁ s₂ : Tm} {y : Nat} {σ : List Tm} (rev : Bool)
    (hL : L ∈ Δ) (hclaim : L.claim = .op2 .eq s₁ s₂ ∨ L.claim = .op2 (.cmp .eq) s₁ s₂)
    (hlen : σ.length = L.tys.length)
    (hrig : ∀ i ∈ L.rigid, σ[i]? = some (.var i))
    (hwt : ∀ i (h : i < σ.length) T, L.tys[i]? = some T → wt S Γ σ[i] = some T)
    (hdef : ∀ s ∈ σ, Goal.Valid S ⟨Δ, Γ, H, s.defined⟩)
    (hhyp : ∀ h ∈ L.hyps, Goal.Valid S ⟨Δ, Γ, H, h.subst σ⟩)
    (hb : Goal.Valid S ⟨Δ, Γ, H, P.subst1 y (if rev then s₁.subst σ else s₂.subst σ)⟩) :
    Goal.Valid S ⟨Δ, Γ, H, P.subst1 y (if rev then s₂.subst σ else s₁.subst σ)⟩ := by
  have hinst := valid_inst hS hL hlen hrig hwt hdef hhyp
  rcases hclaim with hc | hc
  · rw [hc] at hinst
    exact valid_rw rev hinst hb
  · rw [hc] at hinst
    exact valid_rwCmpEq rev hinst hb

/-! ## Built-in array laws -/

theorem valid_lemmas_weaken {S : Sig} {Δ : List Law} {Γ : List Ty} {H : List Tm} {c : Tm}
    (L : Law) (hL : ∀ B, L.HoldsAt S B) (h : Goal.Valid S ⟨Δ ++ [L], Γ, H, c⟩) :
    Goal.Valid S ⟨Δ, Γ, H, c⟩ :=
  fun B hB hΔ hH => h B hB (fun M hM => by
    rcases List.mem_append.mp hM with hM | hM
    · exact hΔ M hM
    · simp at hM; subst hM; exact hL B) hH

theorem valid_lemmas_extend {S : Sig} {Δ : List Law} {Γ : List Ty} {H : List Tm} {c : Tm}
    (L : Law) (h : Goal.Valid S ⟨Δ, Γ, H, c⟩) : Goal.Valid S ⟨Δ ++ [L], Γ, H, c⟩ :=
  fun B hB hΔ hH => h B hB (fun M hM => hΔ M (List.mem_append_left _ hM)) hH

/-- A built-in array law at terms that evaluate is an instance of a lemma that holds
everywhere (`arrLaw_holds`). -/
theorem valid_arr {S : Sig} (hS : S.ok = true) {hA : ArrH} (hok : hA.ok S = true) {r : ArrRule}
    {Δ : List Law} {Γ : List Ty} {H : List Tm} {σ : List Tm}
    (hlen : σ.length = (r.law hA).tys.length)
    (hwt : ∀ i (h : i < σ.length) T, (r.law hA).tys[i]? = some T → wt S Γ σ[i] = some T)
    (hdef : ∀ s ∈ σ, Goal.Valid S ⟨Δ, Γ, H, s.defined⟩)
    (hhyp : ∀ h ∈ (r.law hA).hyps, Goal.Valid S ⟨Δ, Γ, H, h.subst σ⟩) :
    Goal.Valid S ⟨Δ, Γ, H, (r.law hA).claim.subst σ⟩ :=
  valid_lemmas_weaken _ (arrLaw_holds hok r)
    (valid_inst hS (L := r.law hA) (by simp) hlen (by simp [ArrRule.law]) hwt
      (fun s hs => valid_lemmas_extend _ (hdef s hs))
      (fun h hh => valid_lemmas_extend _ (hhyp h hh)))

/-- A checked range rule is an instance of a law proved for the canonical helpers. -/
theorem valid_frame {S : Sig} (hS : S.ok = true) {hA : ArrH} (hok : hA.ok S = true)
    {f : Nat} (hf : Frame.ok S f = true) {r : Frame.Rule}
    {Δ : List Law} {Γ : List Ty} {H : List Tm} {σ : List Tm}
    (hlen : σ.length = (r.law hA f).tys.length)
    (hwt : ∀ i (h : i < σ.length) T, (r.law hA f).tys[i]? = some T → wt S Γ σ[i] = some T)
    (hdef : ∀ s ∈ σ, Goal.Valid S ⟨Δ, Γ, H, s.defined⟩)
    (hhyp : ∀ h ∈ (r.law hA f).hyps, Goal.Valid S ⟨Δ, Γ, H, h.subst σ⟩) :
    Goal.Valid S ⟨Δ, Γ, H, (r.law hA f).claim.subst σ⟩ :=
  valid_lemmas_weaken _ (Frame.law_holds hok hf r)
    (valid_inst hS (L := r.law hA f) (by simp) hlen (by cases r <;> simp [Frame.Rule.law]) hwt
      (fun s hs => valid_lemmas_extend _ (hdef s hs))
      (fun h hh => valid_lemmas_extend _ (hhyp h hh)))

/-! ## Generalization -/

theorem valid_gen {S : Sig} (hS : S.ok = true) {Δ : List Law} {Γ : List Ty} {H : List Tm}
    {P s : Tm} {T : Ty} (hw : wt S Γ s = some T) (hH : ∀ h ∈ H, h.varBound ≤ Γ.length)
    (hΔ : ∀ L ∈ Δ, ∀ i ∈ L.rigid, i < Γ.length)
    (hd : Goal.Valid S ⟨Δ, Γ, H, s.defined⟩) (hp : Goal.Valid S ⟨Δ, Γ ++ [T], H, P⟩) :
    Goal.Valid S ⟨Δ, Γ, H, P.subst1 Γ.length s⟩ := by
  intro B hB hΔB hHB
  obtain ⟨v, ⟨n, hn⟩, _⟩ := holds_eq_inv (hd B hB hΔB hHB)
  have hv := den_pres S hS hB hw hn
  let B' : Env := fun i => if i = Γ.length then v else B i
  have hin : ∀ i, i < Γ.length → B' i = B i := fun i hi => by
    simp only [B', show i ≠ Γ.length by omega, ite_false]
  have hz : B' Γ.length = v := by simp only [B', ite_true]
  have hB' : Typed S B' (Γ ++ [T]) := by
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
      rw [hz]; exact hv
  have hP := hp B' hB'
    (fun L hL A hA hrig hh => hΔB L hL A hA (fun i hi => by rw [hrig i hi, hin i (hΔ L hL i hi)]) hh)
    (fun h hh => by
      obtain ⟨m, hm⟩ := hHB h hh
      exact ⟨m, by rw [den_congr S m B' B h (fun i hi => hin i (by have := hH h hh; omega))]; exact hm⟩)
  have r := map_refine S .var (fun i => if i = Γ.length then s else .var i) B' B
    (by
      intro i
      by_cases hi : i = Γ.length
      · subst hi
        simp only [ite_true]
        exact refines_of_same (v := v) ⟨0, by simp [den, denWith, hz]⟩ ⟨n, hn⟩
      · simp only [hi, ite_false]
        exact refines_of_same (v := B i) ⟨0, by simp [den, denWith, B', hi]⟩ ⟨0, rfl⟩) P
  rw [mapVars_var] at r
  exact r.holds hP

/-! ## Substitution of terms that evaluate -/

/-- If every term of `σ` evaluates under `B`, there is an assignment `A` (the values, and `B`
beyond `σ`) under which `t` means what `t.subst σ` means under `B`. -/
theorem subst_env {S : Sig} {B : Env} {σ : List Tm}
    (hev : ∀ i (h : i < σ.length), ∃ v, ∃ n, den S n B σ[i] = .ok v) :
    ∃ A : Env, (∀ i, ¬ i < σ.length → A i = B i) ∧
      (∀ i (h : i < σ.length), ∃ n, den S n B σ[i] = .ok (A i)) ∧
      (∀ t, Refines S B (t.subst σ) A t) ∧ (∀ t, Refines S A t B (t.subst σ)) := by
  let A : Env := fun i => if h : i < σ.length then Classical.choose (hev i h) else B i
  have hA : ∀ i (h : i < σ.length), ∃ n, den S n B σ[i] = .ok (A i) := fun i h => by
    simp only [A, h, dite_true]; exact Classical.choose_spec (hev i h)
  have hAout : ∀ i, ¬ i < σ.length → A i = B i := fun i h => by simp only [A, h, dite_false]
  have fwd : ∀ i, Refines S B ((σ[i]?).getD (.var i)) A (.var i) := by
    intro i
    by_cases h : i < σ.length
    · simp only [List.getElem?_eq_getElem h, Option.getD_some]
      exact refines_of_same (hA i h) ⟨0, rfl⟩
    · simp only [List.getElem?_eq_none (Nat.le_of_not_lt h), Option.getD_none]
      exact refines_of_same (v := B i) ⟨0, rfl⟩ ⟨0, by simp [den, denWith, hAout i h]⟩
  have bwd : ∀ i, Refines S A (.var i) B ((σ[i]?).getD (.var i)) := by
    intro i
    by_cases h : i < σ.length
    · simp only [List.getElem?_eq_getElem h, Option.getD_some]
      exact refines_of_same ⟨0, rfl⟩ (hA i h)
    · simp only [List.getElem?_eq_none (Nat.le_of_not_lt h), Option.getD_none]
      exact refines_of_same (v := B i) ⟨0, by simp [den, denWith, hAout i h]⟩ ⟨0, rfl⟩
  refine ⟨A, hAout, hA, ?_, ?_⟩
  · intro t
    have r := map_refine S _ .var B A fwd t
    rw [mapVars_var] at r
    exact r
  · intro t
    have r := map_refine S .var _ A B bwd t
    rw [mapVars_var] at r
    exact r

theorem valid_gnorm {S : Sig} {Δ : List Law} {Γ : List Ty} {H : List Tm} {P : Tm} {ss : List Tm}
    (hd : ∀ s ∈ ss, Goal.Valid S ⟨Δ, Γ, H, s.defined⟩)
    (hp : Goal.Valid S ⟨Δ, Γ, H, P.norm.subst ((List.range Γ.length).map Tm.var ++ ss)⟩) :
    Goal.Valid S ⟨Δ, Γ, H, P.subst ((List.range Γ.length).map Tm.var ++ ss)⟩ := by
  intro B hB hΔ hH
  have hev : ∀ i (h : i < ((List.range Γ.length).map Tm.var ++ ss).length),
      ∃ v, ∃ n, den S n B ((List.range Γ.length).map Tm.var ++ ss)[i] = .ok v := by
    intro i h
    by_cases hi : i < ((List.range Γ.length).map Tm.var).length
    · rw [List.getElem_append_left hi]
      simp only [List.getElem_map, List.getElem_range]
      exact ⟨B i, 0, rfl⟩
    · rw [List.getElem_append_right (Nat.le_of_not_lt hi)]
      obtain ⟨v, h1, _⟩ := holds_eq_inv (hd _ (List.getElem_mem _) B hB hΔ hH)
      exact ⟨v, h1⟩
  obtain ⟨A, _, _, hfwd, hbwd⟩ := subst_env hev
  obtain ⟨n, hn⟩ := (hfwd P.norm).holds (hp B hB hΔ hH)
  have : Holds S A P := ⟨n, by simp only [den] at hn ⊢; rw [← norm_exact]; exact hn⟩
  exact (hbwd P).holds this

/-! ## Words: the bridge to the word kernel -/

open Std.Tactic.BVDecide in
/-- A value as a packed word (a Boolean is one bit). -/
def pack : Val → BVExpr.PackedBitVec
  | .bv _ x => ⟨x⟩
  | .bool b => ⟨BitVec.ofBool b⟩
  | _ => ⟨0#0⟩

/-- The word kernel's assignment of the variables `0 .. n` with the values of `B`. -/
def wordEnv (n : Nat) (B : Env) : Clever.Kernel.Env :=
  Lean.RArray.ofFn (n := n + 1) (fun j => pack (B j.val)) (by omega)

open Std.Tactic.BVDecide in
theorem wordEnv_get (n : Nat) (B : Env) (i : Nat) (hi : i ≤ n) :
    (wordEnv n B).get i = pack (B i) := by
  simp only [wordEnv, BVExpr.Assignment.get]
  exact Lean.RArray.get_ofFn (n := n + 1) (fun j : Fin (n + 1) => pack (B j.val)) (by omega)
    ⟨i, by omega⟩

theorem agree_wordEnv (S : Sig) (Γ : List Ty) (B : Env) (hB : Typed S B Γ) :
    Agree Γ B (wordEnv Γ.length B) := by
  intro i
  constructor
  · intro w hw
    have hi : i < Γ.length := (List.getElem?_eq_some_iff.mp hw).1
    have hv := hB i _ hw
    generalize hbi : B i = v at hv
    cases hv with
    | bv w x =>
      refine ⟨x, rfl, ?_⟩
      simp only [Clever.Kernel.read]
      rw [wordEnv_get Γ.length B i (by omega), hbi]
      simp [pack]
  · intro hb
    have hi : i < Γ.length := (List.getElem?_eq_some_iff.mp hb).1
    have hv := hB i _ hb
    generalize hbi : B i = v at hv
    cases hv with
    | bool b =>
      refine ⟨b, rfl, ?_⟩
      simp only [Clever.Kernel.read]
      rw [wordEnv_get Γ.length B i (by omega), hbi]
      simp [pack]

theorem valid_word {S : Sig} {Δ : List Law} {Γ : List Ty} {H : List Tm} {c : Tm}
    {t : Clever.Kernel.Tm .bool} (ht : toWord Γ c = some ⟨.bool, t⟩)
    (hv : Clever.Kernel.Valid t) : Goal.Valid S ⟨Δ, Γ, H, c⟩ := by
  intro B hB _ _
  have := toWord_correct Γ (run S 0) B _ (agree_wordEnv S Γ B hB) _ _ _ ht
  rw [hv (wordEnv Γ.length B)] at this
  exact ⟨0, this⟩

theorem valid_bv {S : Sig} {Δ : List Law} {Γ : List Ty} {H : List Tm} {c : Tm}
    {t : Clever.Kernel.Tm .bool} {cert : String} (ht : toWord Γ c = some ⟨.bool, t⟩)
    (hc : Clever.Kernel.checkBV t cert = true) : Goal.Valid S ⟨Δ, Γ, H, c⟩ :=
  valid_word ht (Clever.Kernel.checkBV_sound t cert hc)

/-! ## Structural induction -/

/-- The values of the fields of a payload. -/
def spineVals : Ty → Val → List Val
  | .unit, _ => []
  | .pair _ b, .pair x y => x :: spineVals b y
  | .pair _ _, _ => []
  | _, v => [v]

theorem spine_ok (S : Sig) : ∀ (T : Ty) (v : Val), HasTy S v T →
    (∀ (j : Nat) (U : Ty), (spine T)[j]? = some U →
      ∃ u, (spineVals T v)[j]? = some u ∧ HasTy S u U ∧ u.size ≤ v.size) ∧
    (∀ (c : Nat → Val → Res) (A : Env) (base : Nat),
      (∀ (j : Nat) (u : Val), (spineVals T v)[j]? = some u → A (base + j) = u) →
      denWith c A (spineTm base T) = .ok v) := by
  intro T
  induction T with
  | bool =>
    intro v hv
    refine ⟨?_, ?_⟩
    · intro j U hj
      cases j with
      | zero => simp [spine] at hj; subst hj; exact ⟨v, by simp [spineVals], hv, Nat.le_refl _⟩
      | succ j => simp [spine] at hj
    · intro c A base h
      have := h 0 v (by simp [spineVals])
      simp only [Nat.add_zero] at this
      simp [spineTm, denWith, this]
  | bv w =>
    intro v hv
    refine ⟨?_, ?_⟩
    · intro j U hj
      cases j with
      | zero => simp [spine] at hj; subst hj; exact ⟨v, by simp [spineVals], hv, Nat.le_refl _⟩
      | succ j => simp [spine] at hj
    · intro c A base h
      have := h 0 v (by simp [spineVals])
      simp only [Nat.add_zero] at this
      simp [spineTm, denWith, this]
  | data d =>
    intro v hv
    refine ⟨?_, ?_⟩
    · intro j U hj
      cases j with
      | zero => simp [spine] at hj; subst hj; exact ⟨v, by simp [spineVals], hv, Nat.le_refl _⟩
      | succ j => simp [spine] at hj
    · intro c A base h
      have := h 0 v (by simp [spineVals])
      simp only [Nat.add_zero] at this
      simp [spineTm, denWith, this]
  | unit =>
    intro v hv
    cases hv
    refine ⟨?_, ?_⟩
    · intro j U hj; simp [spine] at hj
    · intro c A base _; simp [spineTm, denWith]
  | pair a b _ ihb =>
    intro v hv
    cases hv with
    | pair ha hb =>
      rename_i x y
      obtain ⟨ih1, ih2⟩ := ihb y hb
      refine ⟨?_, ?_⟩
      · intro j U hj
        cases j with
        | zero =>
          simp [spine] at hj; subst hj
          exact ⟨x, by simp [spineVals], ha, by simp only [Val.size]; omega⟩
        | succ j =>
          simp only [spine, List.getElem?_cons_succ] at hj
          obtain ⟨u, hu, hut, hus⟩ := ih1 j U hj
          exact ⟨u, by simp [spineVals, hu], hut, by simp only [Val.size]; omega⟩
      · intro c A base h
        have h0 := h 0 x (by simp [spineVals])
        simp only [Nat.add_zero] at h0
        have hrest := ih2 c A (base + 1) (fun j u hj => by
          have := h (j + 1) u (by simp [spineVals, hj])
          rw [← this]; congr 1; omega)
        simp [spineTm, denWith, h0, hrest, Res.bind, Op2.eval, Res.ofOption]

theorem valid_induct {S : Sig} {Δ : List Law} {Γ : List Ty} {c : Tm} {x d : Nat} {cs : List Ty}
    {G : List Nat} (hx : Γ[x]? = some (.data d)) (hcs : S.datas[d]? = some cs) (hGx : x ∈ G)
    (hG : ∀ i ∈ G, i < Γ.length) (hΔ : ∀ L ∈ Δ, ∀ i ∈ L.rigid, i ∉ G ∧ i < Γ.length)
    (hc : c.varBound ≤ Γ.length)
    (hprem : ∀ k T, cs[k]? = some T →
      Goal.Valid S ⟨Δ ++ ihLaws (Γ ++ spine T) G c x d Γ.length T, Γ ++ spine T, [],
        caseClaim c x d k Γ.length T⟩) :
    Goal.Valid S ⟨Δ, Γ, [], c⟩ := by
  intro B0 hB0 hΔ0 _
  have hxlt : x < Γ.length := (List.getElem?_eq_some_iff.mp hx).1
  have key : ∀ m, ∀ B, Typed S B Γ → (∀ i, i < Γ.length → i ∉ G → B i = B0 i) →
      (B x).size < m → Holds S B c := by
    intro m
    induction m with
    | zero => intro B _ _ h; omega
    | succ m ih =>
      intro B hB hagree hsz
      have hxty := hB x _ hx
      generalize hbx : B x = bx at hxty
      cases hxty with
      | tag hcs' hk hv =>
        rename_i k cs' T v
        rw [hcs] at hcs'
        cases hcs'
        obtain ⟨hty, hden⟩ := spine_ok S T v hv
        let B' : Env := fun i =>
          if Γ.length ≤ i then ((spineVals T v)[i - Γ.length]?).getD (B i) else B i
        have hB'in : ∀ i, i < Γ.length → B' i = B i := fun i hi => by
          simp only [B', show ¬ Γ.length ≤ i by omega, ite_false]
        have hB'z : ∀ j u, (spineVals T v)[j]? = some u → B' (Γ.length + j) = u := by
          intro j u hj
          simp only [B', Nat.le_add_right, ite_true, Nat.add_sub_cancel_left, hj, Option.getD_some]
        have hB' : Typed S B' (Γ ++ spine T) := by
          intro i U hU
          by_cases hi : i < Γ.length
          · rw [List.getElem?_append_left hi] at hU
            rw [hB'in i hi]; exact hB i U hU
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hU
            obtain ⟨u, hu, hut, _⟩ := hty _ U hU
            have := hB'z _ u hu
            rw [show Γ.length + (i - Γ.length) = i by omega] at this
            rw [this]; exact hut
        have hΔ' : ∀ L ∈ Δ ++ ihLaws (Γ ++ spine T) G c x d Γ.length T, L.HoldsAt S B' := by
          intro L hL
          rcases List.mem_append.mp hL with hL | hL
          · intro A hA hrig hh
            refine hΔ0 L hL A hA (fun i hi => ?_) hh
            have hir := hΔ L hL i hi
            rw [hrig i hi, hB'in i hir.2]
            exact hagree i hir.2 hir.1
          · simp only [ihLaws, List.mem_map, List.mem_filter] at hL
            obtain ⟨⟨Tj, j⟩, ⟨hmem, hbeq⟩, rfl⟩ := hL
            have hTj : Tj = .data d := by simpa using hbeq
            subst hTj
            have hj : (spine T)[j]? = some (.data d) := by
              have := List.mem_zipIdx_iff_getElem?.mp hmem
              simpa using this
            obtain ⟨u, hu, hut, hus⟩ := hty j _ hj
            have hjlt : j < (spine T).length := (List.getElem?_eq_some_iff.mp hj).1
            intro A hA hrig _
            have hrigMem : ∀ i, i < Γ.length + (spine T).length → i ∉ G →
                i ∈ (List.range (Γ ++ spine T).length).filter (fun i => !G.contains i) := by
              intro i hi hiG
              simp only [List.mem_filter, List.mem_range, List.length_append,
                List.contains_eq_mem, Bool.not_eq_true', decide_eq_false_iff_not]
              exact ⟨hi, hiG⟩
            have hzG : Γ.length + j ∉ G := fun h => by have := hG _ h; omega
            have hz : A (Γ.length + j) = u := by
              rw [hrig _ (hrigMem _ (by omega) hzG)]; exact hB'z j u hu
            let A2 : Env := fun i => if i = x then u else A i
            have hA2 : Typed S A2 Γ := by
              intro i U hU
              by_cases hi : i = x
              · subst hi
                rw [hx] at hU; cases hU
                simp only [A2, ite_true]; exact hut
              · simp only [A2, hi, ite_false]
                have hlt := (List.getElem?_eq_some_iff.mp hU).1
                exact hA i U (by rw [List.getElem?_append_left hlt]; exact hU)
            have hag2 : ∀ i, i < Γ.length → i ∉ G → A2 i = B0 i := by
              intro i hi hiG
              have hix : i ≠ x := fun e => hiG (e ▸ hGx)
              simp only [A2, hix, ite_false]
              rw [hrig i (hrigMem i (by omega) hiG), hB'in i hi]
              exact hagree i hi hiG
            have hsz2 : (A2 x).size < m := by
              simp only [A2, ite_true]
              rw [hbx] at hsz
              simp only [Val.size] at hsz
              omega
            have hh := ih A2 hA2 hag2 hsz2
            have r := map_refine S .var (fun i => if i = x then .var (Γ.length + j) else .var i) A2 A
              (by
                intro i
                by_cases hi : i = x
                · subst hi
                  simp only [ite_true]
                  exact refines_of_same (v := u) ⟨0, by simp [den, denWith, A2]⟩
                    ⟨0, by simp [den, denWith, hz]⟩
                · simp only [hi, ite_false]
                  exact refines_of_same (v := A i) ⟨0, by simp [den, denWith, A2, hi]⟩ ⟨0, rfl⟩) c
            rw [mapVars_var] at r
            exact r.holds hh
        have hcase := hprem k T hk B' hB' hΔ' (by simp)
        let B2 : Env := fun i => if i = x then .tag d k v else B' i
        have hpay := hden (run S 0) B' Γ.length hB'z
        have r := map_refine S
          (fun i => if i = x then .op1 (.tag d k) (spineTm Γ.length T) else .var i) .var B' B2
          (by
            intro i
            by_cases hi : i = x
            · subst hi
              simp only [ite_true]
              exact refines_of_same (v := .tag d k v)
                ⟨0, by simp [den, denWith, hpay, Res.bind, Op1.eval, Res.ofOption]⟩
                ⟨0, by simp [den, denWith, B2]⟩
            · simp only [hi, ite_false]
              exact refines_of_same (v := B' i) ⟨0, rfl⟩ ⟨0, by simp [den, denWith, B2, hi]⟩) c
        rw [mapVars_var] at r
        obtain ⟨n, hn⟩ := r.holds hcase
        refine ⟨n, ?_⟩
        rw [den_congr S n B B2 c (by
          intro i hi
          by_cases hix : i = x
          · subst hix; simp only [B2, ite_true]; exact hbx
          · simp only [B2, hix, ite_false]; exact (hB'in i (by omega)).symm)]
        exact hn
  exact key ((B0 x).size + 1) B0 hB0 (fun _ _ _ => rfl) (Nat.lt_succ_self _)

/-! ## Induction on a measure (and over a word) -/

theorem holds_ult_inv {S : Sig} {A : Env} {a b : Tm} {w : Nat} {v : BitVec w}
    (hb : ∀ n, den S n A b = .ok (.bv w v)) (h : Holds S A (.op2 (.cmp .ult) a b)) :
    ∃ u : BitVec w, (∃ n, den S n A a = .ok (.bv w u)) ∧ u.toNat < v.toNat := by
  obtain ⟨n, hn⟩ := h
  have hbn := hb n
  simp only [den, denWith] at hn hbn
  rcases Res.bind_inv hn (by simp) with ⟨x, hx, hf⟩ | ⟨_, h⟩
  · rw [hbn] at hf
    simp only [Res.bind] at hf
    cases x with
    | bv w1 x1 =>
      simp only [Op2.eval] at hf
      split at hf
      · rename_i hw
        subst hw
        simp [Res.ofOption, Clever.Kernel.COp.eval, BitVec.ult] at hf
        exact ⟨x1, ⟨n, hx⟩, hf⟩
      · simp [Res.ofOption] at hf
    | _ => simp [Op2.eval, Res.ofOption] at hf
  · cases h

theorem typed_prefix {S : Sig} {A : Env} {Γ Γ' : List Ty} (h : Typed S A (Γ ++ Γ')) :
    Typed S A Γ := fun i T hT =>
  h i T (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hT).1]; exact hT)

theorem valid_measure {S : Sig} (hS : S.ok = true) {Δ : List Law} {Γ : List Ty} {H : List Tm}
    {c m : Tm}
    {w : Nat} {G : List Nat} (hG : ∀ i ∈ G, i < Γ.length)
    (hΔ : ∀ L ∈ Δ, ∀ i ∈ L.rigid, i ∉ G ∧ i < Γ.length)
    (hHb : ∀ h ∈ H, h.varBound ≤ Γ.length)
    (hc : c.varBound ≤ Γ.length) (hm : m.varBound ≤ Γ.length) (hw : wt S Γ m = some (.bv w))
    (hd : Goal.Valid S ⟨Δ, Γ, H, m.defined⟩)
    (hp : Goal.Valid S ⟨Δ ++ [measureLaw Γ G c m w H], Γ ++ [.bv w], H ++ [.eq m (.var Γ.length)], c⟩) :
    Goal.Valid S ⟨Δ, Γ, H, c⟩ := by
  intro B0 hB0 hΔ0 hH0
  have key : ∀ n, ∀ B, Typed S B Γ → (∀ i, i < Γ.length → i ∉ G → B i = B0 i) →
      (∀ h ∈ H, Holds S B h) →
      ∀ v : BitVec w, (∃ k, den S k B m = .ok (.bv w v)) → v.toNat < n → Holds S B c := by
    intro n
    induction n with
    | zero => intro B _ _ _ v _ h; omega
    | succ n ih =>
      intro B hB hagree hHB v ⟨k, hk⟩ hv
      let B' : Env := fun i => if i = Γ.length then .bv w v else B i
      have hin : ∀ i, i < Γ.length → B' i = B i := fun i hi => by
        simp only [B', show i ≠ Γ.length by omega, ite_false]
      have hz : B' Γ.length = .bv w v := by simp only [B', ite_true]
      have hB' : Typed S B' (Γ ++ [.bv w]) := by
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
          rw [hz]; exact .bv w v
      have hmB' : ∀ j, den S j B' m = den S j B m := fun j =>
        den_congr S j B' B m (fun i hi => hin i (by omega))
      have hH : ∀ h ∈ H ++ [Tm.eq m (.var Γ.length)], Holds S B' h := by
        intro h hh
        rcases List.mem_append.mp hh with hh | hh
        · obtain ⟨j, hj⟩ := hHB h hh
          exact ⟨j, by rw [den_congr S j B' B h (fun i hi => hin i (by have := hHb h hh; omega))]; exact hj⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        subst hh
        have := hmB' k
        rw [hk] at this
        simp only [den] at this
        exact ⟨k, by simp [Tm.eq, den, denWith, this, hz, Res.bind, Op2.eval, Res.ofOption]⟩
      have hΔ' : ∀ L ∈ Δ ++ [measureLaw Γ G c m w H], L.HoldsAt S B' := by
        intro L hL
        rcases List.mem_append.mp hL with hL | hL
        · intro A hA hrig hh
          refine hΔ0 L hL A hA (fun i hi => ?_) hh
          have hir := hΔ L hL i hi
          rw [hrig i hi, hin i hir.2]
          exact hagree i hir.2 hir.1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
          subst hL
          intro A hA hrig hh
          have hrigMem : ∀ i, i ≤ Γ.length → i ∉ G → i ∈ (measureLaw Γ G c m w H).rigid := by
            intro i hi hiG
            simp only [measureLaw, List.mem_filter, List.mem_range, List.contains_eq_mem,
              Bool.not_eq_true', decide_eq_false_iff_not]
            exact ⟨by omega, hiG⟩
          have hzG : Γ.length ∉ G := fun h => by have := hG _ h; omega
          have hAz : A Γ.length = .bv w v := by
            rw [hrig _ (hrigMem _ (Nat.le_refl _) hzG)]; exact hz
          have hult := hh (.op2 (.cmp .ult) m (.var Γ.length)) (by simp [measureLaw])
          obtain ⟨u, hu, hlt⟩ := holds_ult_inv (w := w) (v := v) (fun j => by simp [den, denWith, hAz]) hult
          refine ih A (typed_prefix hA) (fun i hi hiG => ?_) (fun h hh' => hh h (by simp only [measureLaw]; exact List.mem_append_left _ hh')) u hu (by omega)
          rw [hrig i (hrigMem i (by omega) hiG), hin i hi]
          exact hagree i hi hiG
      obtain ⟨n0, h0⟩ := hp B' hB' hΔ' hH
      exact ⟨n0, by rw [← den_congr S n0 B' B c (fun i hi => hin i (by omega))]; exact h0⟩
  obtain ⟨u, ⟨n, hn⟩, _⟩ := holds_eq_inv (hd B0 hB0 hΔ0 hH0)
  have hu := den_pres S hS hB0 hw hn
  cases hu with
  | bv _ v => exact key (v.toNat + 1) B0 hB0 (fun _ _ _ => rfl) hH0 v ⟨n, hn⟩ (by omega)

/-! ## Mutual induction -/

theorem getElem?_set_ty (Γ : List Ty) (x : Nat) (T : Ty) (i : Nat) :
    (Γ.set x T)[i]? = if i = x then (if x < Γ.length then some T else none) else Γ[i]? := by
  rw [List.getElem?_set]
  by_cases h : x = i
  · subst h; simp
  · simp [h, Ne.symm h]

theorem set_self_ty {Γ : List Ty} {x : Nat} {T : Ty} (h : Γ[x]? = some T) : Γ.set x T = Γ := by
  apply List.ext_getElem?
  intro i
  rw [getElem?_set_ty]
  have hx := (List.getElem?_eq_some_iff.mp h).1
  by_cases hi : i = x
  · subst hi
    rw [List.getElem?_eq_getElem hx] at h
    cases h
    simp [hx]
  · simp [hi]

theorem valid_minduct {S : Sig} {Δ : List Law} {Γ : List Ty} {c : Tm} {x d : Nat}
    {fam : List (Nat × Tm)} {G : List Nat} (hx : Γ[x]? = some (.data d)) (hfam : (d, c) ∈ fam)
    (hGx : x ∈ G) (hG : ∀ i ∈ G, i < Γ.length)
    (hΔ : ∀ L ∈ Δ, ∀ i ∈ L.rigid, i ∉ G ∧ i < Γ.length)
    (hc : ∀ q ∈ fam, q.2.varBound ≤ Γ.length)
    (hprem : ∀ g ∈ mcases S Δ Γ G x fam, Goal.Valid S g) :
    Goal.Valid S ⟨Δ, Γ, [], c⟩ := by
  intro B0 hB0 hΔ0 _
  have hxlt : x < Γ.length := (List.getElem?_eq_some_iff.mp hx).1
  have hlenset : ∀ T, (Γ.set x T).length = Γ.length := fun T => List.length_set
  have key : ∀ m, ∀ q ∈ fam, ∀ B, Typed S B (Γ.set x (.data q.1)) →
      (∀ i, i < Γ.length → i ∉ G → B i = B0 i) → (B x).size < m → Holds S B q.2 := by
    intro m
    induction m with
    | zero => intro q _ B _ _ h; omega
    | succ m ih =>
      intro q hq B hB hagree hsz
      have hxty := hB x (.data q.1) (by rw [getElem?_set_ty]; simp [hxlt])
      generalize hbx : B x = bx at hxty
      cases hxty with
      | tag hcs hk hv =>
        rename_i k cs T v
        obtain ⟨hty, hden⟩ := spine_ok S T v hv
        let Γj := Γ.set x (.data q.1)
        have hΓj : Γj.length = Γ.length := hlenset _
        let B' : Env := fun i =>
          if Γ.length ≤ i then ((spineVals T v)[i - Γ.length]?).getD (B i) else B i
        have hB'in : ∀ i, i < Γ.length → B' i = B i := fun i hi => by
          simp only [B', show ¬ Γ.length ≤ i by omega, ite_false]
        have hB'z : ∀ j u, (spineVals T v)[j]? = some u → B' (Γ.length + j) = u := by
          intro j u hj
          simp only [B', Nat.le_add_right, ite_true, Nat.add_sub_cancel_left, hj, Option.getD_some]
        have hB' : Typed S B' (Γj ++ spine T) := by
          intro i U hU
          by_cases hi : i < Γ.length
          · rw [List.getElem?_append_left (by omega)] at hU
            rw [hB'in i hi]; exact hB i U hU
          · rw [List.getElem?_append_right (by omega)] at hU
            rw [hΓj] at hU
            obtain ⟨u, hu, hut, _⟩ := hty _ U hU
            have := hB'z _ u hu
            rw [show Γ.length + (i - Γ.length) = i by omega] at this
            rw [this]; exact hut
        have hΔ' : ∀ L ∈ Δ ++ mihLaws fam (Γj ++ spine T) G x Γ.length T, L.HoldsAt S B' := by
          intro L hL
          rcases List.mem_append.mp hL with hL | hL
          · intro A hA hrig hh
            refine hΔ0 L hL A hA (fun i hi => ?_) hh
            have hir := hΔ L hL i hi
            rw [hrig i hi, hB'in i hir.2]
            exact hagree i hir.2 hir.1
          · simp only [mihLaws, List.mem_filterMap] at hL
            obtain ⟨⟨Tj, j⟩, hmem, hf⟩ := hL
            cases Tj with
            | data d' =>
              simp only [Option.map_eq_some_iff] at hf
              obtain ⟨q', hfind, rfl⟩ := hf
              have hq' : q' ∈ fam := List.mem_of_find?_eq_some hfind
              have hq'd : q'.1 = d' := by simpa using List.find?_some hfind
              have hj : (spine T)[j]? = some (.data d') := by
                have := List.mem_zipIdx_iff_getElem?.mp hmem
                simpa using this
              obtain ⟨u, hu, hut, hus⟩ := hty j _ hj
              intro A hA hrig _
              have hrigMem : ∀ i, i < Γ.length + (spine T).length → i ∉ G →
                  i ∈ (List.range (Γj ++ spine T).length).filter (fun i => !G.contains i) := by
                intro i hi hiG
                simp only [List.mem_filter, List.mem_range, List.length_append, hΓj,
                  List.contains_eq_mem, Bool.not_eq_true', decide_eq_false_iff_not]
                exact ⟨hi, hiG⟩
              have hjlt : j < (spine T).length := (List.getElem?_eq_some_iff.mp hj).1
              have hzG : Γ.length + j ∉ G := fun h => by have := hG _ h; omega
              have hz : A (Γ.length + j) = u := by
                rw [hrig _ (hrigMem _ (by omega) hzG)]; exact hB'z j u hu
              let A2 : Env := fun i => if i = x then u else A i
              have hA2 : Typed S A2 (Γ.set x (.data q'.1)) := by
                intro i U hU
                rw [getElem?_set_ty] at hU
                by_cases hi : i = x
                · subst hi
                  simp [hxlt] at hU
                  subst hU
                  simp only [A2, ite_true]; rw [hq'd]; exact hut
                · simp only [hi, ite_false] at hU
                  simp only [A2, hi, ite_false]
                  have hlt := (List.getElem?_eq_some_iff.mp hU).1
                  refine hA i U ?_
                  rw [List.getElem?_append_left (by rw [hΓj]; exact hlt), getElem?_set_ty]
                  simp [hi, hU]
              have hag2 : ∀ i, i < Γ.length → i ∉ G → A2 i = B0 i := by
                intro i hi hiG
                have hix : i ≠ x := fun e => hiG (e ▸ hGx)
                simp only [A2, hix, ite_false]
                rw [hrig i (hrigMem i (by omega) hiG), hB'in i hi]
                exact hagree i hi hiG
              have hsz2 : (A2 x).size < m := by
                simp only [A2, ite_true]
                rw [hbx] at hsz
                simp only [Val.size] at hsz
                omega
              have hh := ih q' hq' A2 hA2 hag2 hsz2
              have r := map_refine S .var (fun i => if i = x then .var (Γ.length + j) else .var i) A2 A
                (by
                  intro i
                  by_cases hi : i = x
                  · subst hi
                    simp only [ite_true]
                    exact refines_of_same (v := u) ⟨0, by simp [den, denWith, A2]⟩
                      ⟨0, by simp [den, denWith, hz]⟩
                  · simp only [hi, ite_false]
                    exact refines_of_same (v := A i) ⟨0, by simp [den, denWith, A2, hi]⟩ ⟨0, rfl⟩) q'.2
              rw [mapVars_var] at r
              exact r.holds hh
            | _ => simp at hf
        have hmem : (⟨Δ ++ mihLaws fam (Γj ++ spine T) G x Γ.length T, Γj ++ spine T, [],
            q.2.subst1 x (.op1 (.tag q.1 k) (spineTm Γ.length T))⟩ : Goal) ∈ mcases S Δ Γ G x fam := by
          simp only [mcases, List.mem_flatMap]
          refine ⟨q, hq, ?_⟩
          rw [hcs]
          simp only [List.mem_map]
          exact ⟨(T, k), List.mem_zipIdx_iff_getElem?.mpr (by simpa using hk), rfl⟩
        have hcase := hprem _ hmem B' hB' hΔ' (by simp)
        let B2 : Env := fun i => if i = x then .tag q.1 k v else B' i
        have hpay := hden (run S 0) B' Γ.length hB'z
        have r := map_refine S
          (fun i => if i = x then .op1 (.tag q.1 k) (spineTm Γ.length T) else .var i) .var B' B2
          (by
            intro i
            by_cases hi : i = x
            · subst hi
              simp only [ite_true]
              exact refines_of_same (v := .tag q.1 k v)
                ⟨0, by simp [den, denWith, hpay, Res.bind, Op1.eval, Res.ofOption]⟩
                ⟨0, by simp [den, denWith, B2]⟩
            · simp only [hi, ite_false]
              exact refines_of_same (v := B' i) ⟨0, rfl⟩ ⟨0, by simp [den, denWith, B2, hi]⟩) q.2
        rw [mapVars_var] at r
        obtain ⟨n, hn⟩ := r.holds hcase
        refine ⟨n, ?_⟩
        rw [den_congr S n B B2 q.2 (by
          intro i hi
          have := hc q hq
          by_cases hix : i = x
          · subst hix; simp only [B2, ite_true]; exact hbx
          · simp only [B2, hix, ite_false]; exact (hB'in i (by omega)).symm)]
        exact hn
  exact key ((B0 x).size + 1) (d, c) hfam B0 (by rw [set_self_ty hx]; exact hB0)
    (fun _ _ _ => rfl) (Nat.lt_succ_self _)

/-! ## Case analysis of a term -/

theorem valid_ecases {S : Sig} (hS : S.ok = true) {Δ : List Law} {Γ : List Ty} {H : List Tm}
    {c e : Tm} {d : Nat} (hw : wt S Γ e = some (.data d))
    (hc : c.varBound ≤ Γ.length) (hH : ∀ h ∈ H, h.varBound ≤ Γ.length)
    (hΔ : ∀ L ∈ Δ, ∀ i ∈ L.rigid, i < Γ.length) (he : e.varBound ≤ Γ.length)
    (hd : Goal.Valid S ⟨Δ, Γ, H, e.defined⟩)
    (hprem : ∀ g ∈ ecaseGoals S Δ Γ H c e, Goal.Valid S g) :
    Goal.Valid S ⟨Δ, Γ, H, c⟩ := by
  intro B hB hΔB hHB
  obtain ⟨u, ⟨n, hn⟩, _⟩ := holds_eq_inv (hd B hB hΔB hHB)
  have hu := den_pres S hS hB hw hn
  generalize hue : u = u' at hu
  cases hu with
  | tag hcs hk hv =>
    rename_i k cs T v
    subst hue
    obtain ⟨hty, hden⟩ := spine_ok S T v hv
    let B' : Env := fun i =>
      if Γ.length ≤ i then ((spineVals T v)[i - Γ.length]?).getD (B i) else B i
    have hin : ∀ i, i < Γ.length → B' i = B i := fun i hi => by
      simp only [B', show ¬ Γ.length ≤ i by omega, ite_false]
    have hB'z : ∀ j u, (spineVals T v)[j]? = some u → B' (Γ.length + j) = u := by
      intro j u hj
      simp only [B', Nat.le_add_right, ite_true, Nat.add_sub_cancel_left, hj, Option.getD_some]
    have hB' : Typed S B' (Γ ++ spine T) := by
      intro i U hU
      by_cases hi : i < Γ.length
      · rw [List.getElem?_append_left hi] at hU
        rw [hin i hi]; exact hB i U hU
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hU
        obtain ⟨w, hw', hwt, _⟩ := hty _ U hU
        have := hB'z _ w hw'
        rw [show Γ.length + (i - Γ.length) = i by omega] at this
        rw [this]; exact hwt
    have hmem : (⟨Δ, Γ ++ spine T, H ++ [.eq e (.op1 (.tag d k) (spineTm Γ.length T))], c⟩ : Goal)
        ∈ ecaseGoals S Δ Γ H c e := by
      simp only [ecaseGoals, hw, hcs, List.mem_map]
      exact ⟨(T, k), List.mem_zipIdx_iff_getElem?.mpr (by simpa using hk), rfl⟩
    have hen : den S n B' e = .ok (.tag d k v) := by
      rw [den_congr S n B' B e (fun i hi => hin i (by omega))]; exact hn
    have hpay := hden (run S n) B' Γ.length hB'z
    have hH' : ∀ h ∈ H ++ [.eq e (.op1 (.tag d k) (spineTm Γ.length T))], Holds S B' h := by
      refine hyps_snoc (fun h hh => ?_) ⟨n, ?_⟩
      · obtain ⟨m, hm⟩ := hHB h hh
        exact ⟨m, by rw [den_congr S m B' B h (fun i hi => hin i (by have := hH h hh; omega))]; exact hm⟩
      · simp only [den] at hen
        simp [Tm.eq, den, denWith, hen, hpay, Res.bind, Op1.eval, Op2.eval, Res.ofOption]
    obtain ⟨m, hm⟩ := hprem _ hmem B' hB'
      (fun L hL A hA hrig hh => hΔB L hL A hA (fun i hi => by rw [hrig i hi, hin i (hΔ L hL i hi)]) hh)
      hH'
    exact ⟨m, by rw [← den_congr S m B' B c (fun i hi => hin i (by omega))]; exact hm⟩

/-! ## The checker is sound -/

mutual
theorem check_sound (S : Sig) (hS : S.ok = true) : ∀ (p : Proof) (Δ : List Law) (Γ : List Ty)
    (H : List Tm) (c : Tm), check S Δ Γ H c p = true → Goal.Valid S ⟨Δ, Γ, H, c⟩
  | .hyp i, Δ, Γ, H, c, h => by
    simp only [check, decide_eq_true_eq] at h
    exact valid_hyp h
  | .cut a pa pc, Δ, Γ, H, c, h => by
    simp only [check, Bool.and_eq_true] at h
    exact valid_cut (check_sound S hS pa _ _ _ _ h.1) (check_sound S hS pc _ _ _ _ h.2)
  | .eval fuel, Δ, Γ, H, c, h => by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact valid_eval h.1 h.2
  | .simpleDef, Δ, Γ, H, c, h => by
    simp only [check] at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨he, hs⟩, hw⟩ := h
      subst he
      exact valid_simpleDef hs hw
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact valid_simpleBool h.1 h.2
    · cases h
  | .defSub P y p, Δ, Γ, H, c, h => by
    simp only [check] at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨he, hs⟩, hp⟩ := h
      subst he
      exact valid_defSub hs (check_sound S hS p _ _ _ _ hp)
    · cases h
  | .cases b pd pt pf, Δ, Γ, H, c, h => by
    simp only [check, Bool.and_eq_true] at h
    exact valid_cases (check_sound S hS pd _ _ _ _ h.1.1) (check_sound S hS pt _ _ _ _ h.1.2)
      (check_sound S hS pf _ _ _ _ h.2)
  | .intro pd p, Δ, Γ, H, c, h => by
    simp only [check] at h
    split at h
    · simp only [Bool.and_eq_true] at h
      exact valid_intro (check_sound S hS pd _ _ _ _ h.1) (check_sound S hS p _ _ _ _ h.2)
    · cases h
  | .mp hh pimp ph, Δ, Γ, H, c, h => by
    simp only [check, Bool.and_eq_true] at h
    exact valid_mp (check_sound S hS pimp _ _ _ _ h.1) (check_sound S hS ph _ _ _ _ h.2)
  | .absurd p, Δ, Γ, H, c, h => by
    simp only [check] at h
    exact valid_absurd (check_sound S hS p _ _ _ _ h)
  | .inst k σ pds phs, Δ, Γ, H, c, h => by
    simp only [check] at h
    split at h
    · rename_i L hL
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨⟨hlen, hrig⟩, hwt⟩, hc⟩, hds⟩, hhs⟩ := h
      subst hc
      refine valid_inst hS (List.mem_of_getElem? hL) hlen hrig ?_ ?_ ?_
      · intro i hi T hT
        have hiT : i < L.tys.length := (List.getElem?_eq_some_iff.mp hT).1
        have hm : (σ[i], L.tys[i]) ∈ σ.zip L.tys := by
          have : (σ.zip L.tys)[i]? = some (σ[i], L.tys[i]) := by
            simp [List.getElem?_zip_eq_some, hi, hiT]
          exact List.mem_of_getElem? this
        have := hwt _ hm
        rw [List.getElem?_eq_getElem hiT] at hT
        cases hT
        exact this
      · intro s hs
        exact checkList_sound S hS _ pds Δ Γ H hds (s.defined) (List.mem_map.mpr ⟨s, hs, rfl⟩)
      · intro hy hhy
        exact checkList_sound S hS _ phs Δ Γ H hhs _ (List.mem_map.mpr ⟨hy, hhy, rfl⟩)
    · cases h
  | .rw rev P y s₁ s₂ peq pbody, Δ, Γ, H, c, h => by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hc, he⟩, hb⟩ := h
    subst hc
    exact valid_rw rev (check_sound S hS peq _ _ _ _ he) (check_sound S hS pbody _ _ _ _ hb)
  | .rwLaw rev P y k σ pds phs pbody, Δ, Γ, H, c, h => by
    simp only [check] at h
    split at h
    · rename_i L hL
      cases hcl : L.claim with
      | op2 o s₁ s₂ =>
        cases o with
        | eq =>
          rw [hcl] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
          obtain ⟨⟨⟨⟨⟨⟨hlen, hrig⟩, hwt⟩, hc⟩, hds⟩, hhs⟩, hpb⟩ := h
          subst hc
          refine valid_rwLaw hS rev (List.mem_of_getElem? hL) (Or.inl hcl) hlen hrig ?_ ?_ ?_
            (check_sound S hS pbody _ _ _ _ hpb)
          · intro i hi T hT
            have hiT : i < L.tys.length := (List.getElem?_eq_some_iff.mp hT).1
            have hm : (σ[i], L.tys[i]) ∈ σ.zip L.tys := by
              have : (σ.zip L.tys)[i]? = some (σ[i], L.tys[i]) := by
                simp [List.getElem?_zip_eq_some, hi, hiT]
              exact List.mem_of_getElem? this
            have := hwt _ hm
            rw [List.getElem?_eq_getElem hiT] at hT
            cases hT
            exact this
          · intro s hs
            exact checkList_sound S hS _ pds Δ Γ H hds s.defined (List.mem_map.mpr ⟨s, hs, rfl⟩)
          · intro hy hhy
            exact checkList_sound S hS _ phs Δ Γ H hhs _ (List.mem_map.mpr ⟨hy, hhy, rfl⟩)
        | cmp cop =>
          cases cop with
          | eq =>
            rw [hcl] at h
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
            obtain ⟨⟨⟨⟨⟨⟨hlen, hrig⟩, hwt⟩, hc⟩, hds⟩, hhs⟩, hpb⟩ := h
            subst hc
            refine valid_rwLaw hS rev (List.mem_of_getElem? hL) (Or.inr hcl) hlen hrig ?_ ?_ ?_
              (check_sound S hS pbody _ _ _ _ hpb)
            · intro i hi T hT
              have hiT : i < L.tys.length := (List.getElem?_eq_some_iff.mp hT).1
              have hm : (σ[i], L.tys[i]) ∈ σ.zip L.tys := by
                have : (σ.zip L.tys)[i]? = some (σ[i], L.tys[i]) := by
                  simp [List.getElem?_zip_eq_some, hi, hiT]
                exact List.mem_of_getElem? this
              have := hwt _ hm
              rw [List.getElem?_eq_getElem hiT] at hT
              cases hT
              exact this
            · intro s hs
              exact checkList_sound S hS _ pds Δ Γ H hds s.defined (List.mem_map.mpr ⟨s, hs, rfl⟩)
            · intro hy hhy
              exact checkList_sound S hS _ phs Δ Γ H hhs _ (List.mem_map.mpr ⟨hy, hhy, rfl⟩)
          | ult | ule => rw [hcl] at h; simp at h
        | bin _ | pair => rw [hcl] at h; simp at h
      | _ => rw [hcl] at h; simp at h
    · cases h
  | .rwBool rev val P y b pb pbody, Δ, Γ, H, c, h => by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hc, hp⟩, hb⟩ := h
    subst hc
    exact valid_rwBool rev val (check_sound S hS pb _ _ _ _ hp) (check_sound S hS pbody _ _ _ _ hb)
  | .unfold rev P y f a pd pbody, Δ, Γ, H, c, h => by
    simp only [check] at h
    split at h
    · rename_i fn hfn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hb, hc⟩, hd⟩, hp⟩ := h
      subst hc
      exact valid_unfold rev hfn hb (check_sound S hS pd _ _ _ _ hd) (check_sound S hS pbody _ _ _ _ hp)
    · cases h
  | .norm c' p, Δ, Γ, H, c, h => by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact valid_norm h.1 (check_sound S hS p _ _ _ _ h.2)
  | .gen P T s pd p, Δ, Γ, H, c, h => by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hc, hw⟩, hH⟩, hΔ⟩, hd⟩, hp⟩ := h
    subst hc
    exact valid_gen hS hw hH hΔ (check_sound S hS pd _ _ _ _ hd) (check_sound S hS p _ _ _ _ hp)
  | .gnorm P ss pds p, Δ, Γ, H, c, h => by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hc, hd⟩, hp⟩ := h
    subst hc
    refine valid_gnorm ?_ (check_sound S hS p _ _ _ _ hp)
    intro s hs
    exact checkList_sound S hS _ pds Δ Γ H hd (s.defined) (List.mem_map.mpr ⟨s, hs, rfl⟩)
  | .bv cert, Δ, Γ, H, c, h => by
    simp only [check] at h
    split at h
    · exact valid_bv (by assumption) h
    · cases h
  | .linear cert, Δ, Γ, H, c, h => by
    simp only [check] at h
    split at h
    · exact valid_word (by assumption) (Clever.Kernel.checkLinear_sound _ cert h)
    · cases h
  | .induct x G ps, Δ, Γ, H, c, h => by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.isEmpty_iff,
      List.contains_eq_mem] at h
    obtain ⟨⟨⟨⟨⟨hH, hGx⟩, hG⟩, hΔ⟩, hc⟩, hm⟩ := h
    subst hH
    split at hm
    · rename_i d hx
      split at hm
      · rename_i cs hcs
        refine valid_induct hx hcs hGx hG ?_ hc ?_
        · intro L hL i hi
          have := hΔ L hL i hi
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
          exact this
        · intro k T hk
          have := checkCases_sound S hS cs ps 0 Δ Γ G c x d hm k T hk
          simpa using this
      · cases hm
    · cases hm

  | .measure m w G pd p, Δ, Γ, H, c, h => by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.isEmpty_iff,
      List.contains_eq_mem] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hH, hG⟩, hΔ⟩, hc⟩, hm⟩, hw⟩, hd⟩, hp⟩ := h
    refine valid_measure hS hG ?_ hH hc hm hw (check_sound S hS pd _ _ _ _ hd)
      (check_sound S hS p _ _ _ _ hp)
    intro L hL i hi
    have := hΔ L hL i hi
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact this
  | .minduct x G fam ps, Δ, Γ, H, c, h => by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.isEmpty_iff,
      List.contains_eq_mem] at h
    obtain ⟨⟨⟨⟨⟨⟨hH, hGx⟩, hG⟩, hΔ⟩, hc⟩, hm⟩, hps⟩ := h
    subst hH
    split at hm
    · rename_i d hx
      simp only [decide_eq_true_eq] at hm
      refine valid_minduct hx hm hGx hG ?_ hc (checkGoals_sound S hS _ ps hps)
      intro L hL i hi
      have := hΔ L hL i hi
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact this
    · cases hm
  | .ecases e pd ps, Δ, Γ, H, c, h => by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨hc, hH⟩, hΔ⟩, he⟩, hw⟩, hd⟩, hps⟩ := h
    split at hw
    · rename_i d hwd
      exact valid_ecases hS hwd hc hH hΔ he (check_sound S hS pd _ _ _ _ hd)
        (checkGoals_sound S hS _ ps hps)
    · cases hw

  | .arr hA r σ pds phs, Δ, Γ, H, c, h => by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hok, hlen⟩, hwt⟩, hc⟩, hds⟩, hhs⟩ := h
    subst hc
    refine valid_arr hS hok hlen ?_ ?_ ?_
    · intro i hi T hT
      have hiT : i < (r.law hA).tys.length := (List.getElem?_eq_some_iff.mp hT).1
      have hm : (σ[i], (r.law hA).tys[i]) ∈ σ.zip (r.law hA).tys := by
        have : (σ.zip (r.law hA).tys)[i]? = some (σ[i], (r.law hA).tys[i]) := by
          simp [List.getElem?_zip_eq_some, hi, hiT]
        exact List.mem_of_getElem? this
      have := hwt _ hm
      rw [List.getElem?_eq_getElem hiT] at hT
      cases hT
      exact this
    · intro s hs
      exact checkList_sound S hS _ pds Δ Γ H hds (s.defined) (List.mem_map.mpr ⟨s, hs, rfl⟩)
    · intro hy hhy
      exact checkList_sound S hS _ phs Δ Γ H hhs _ (List.mem_map.mpr ⟨hy, hhy, rfl⟩)
  | .frame hA f r σ pds phs, Δ, Γ, H, c, h => by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨hok, hf⟩, hlen⟩, hwt⟩, hc⟩, hds⟩, hhs⟩ := h
    subst hc
    refine valid_frame hS hok hf hlen ?_ ?_ ?_
    · intro i hi T hT
      have hiT : i < (r.law hA f).tys.length := (List.getElem?_eq_some_iff.mp hT).1
      have hm : (σ[i], (r.law hA f).tys[i]) ∈ σ.zip (r.law hA f).tys := by
        have : (σ.zip (r.law hA f).tys)[i]? = some (σ[i], (r.law hA f).tys[i]) := by
          simp [List.getElem?_zip_eq_some, hi, hiT]
        exact List.mem_of_getElem? this
      have := hwt _ hm
      rw [List.getElem?_eq_getElem hiT] at hT
      cases hT
      exact this
    · intro s hs
      exact checkList_sound S hS _ pds Δ Γ H hds (s.defined) (List.mem_map.mpr ⟨s, hs, rfl⟩)
    · intro hy hhy
      exact checkList_sound S hS _ phs Δ Γ H hhs _ (List.mem_map.mpr ⟨hy, hhy, rfl⟩)
  | .ext hA pa pb pel, Δ, Γ, H, c, h => by
    simp only [check] at h
    split at h
    · rename_i a b
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hok, hwa⟩, hwb⟩, hbase⟩, hva⟩, hvb⟩, hH⟩, hΔ⟩, hpa⟩, hpb⟩, hpel⟩ := h
      exact valid_ext hS hok hwa hwb hbase hva hvb hH
        (fun L hL i hi => by simpa using hΔ L hL i hi)
        (check_sound S hS pa _ _ _ _ hpa) (check_sound S hS pb _ _ _ _ hpb)
        (check_sound S hS pel _ _ _ _ hpel)
    · cases h

theorem checkGoals_sound (S : Sig) (hS : S.ok = true) : ∀ (gs : List Goal) (ps : List Proof),
    checkGoals S gs ps = true → ∀ g ∈ gs, Goal.Valid S g
  | [], [], _ => by intro g hg; cases hg
  | g :: gs, p :: ps, h => by
    simp only [checkGoals, Bool.and_eq_true] at h
    intro g' hg'
    rcases List.mem_cons.mp hg' with e | e
    · subst e; exact check_sound S hS p _ _ _ _ h.1
    · exact checkGoals_sound S hS gs ps h.2 g' e
  | [], _ :: _, h => by simp [checkGoals] at h
  | _ :: _, [], h => by simp [checkGoals] at h

theorem checkList_sound (S : Sig) (hS : S.ok = true) : ∀ (gs : List Tm) (ps : List Proof)
    (Δ : List Law) (Γ : List Ty) (H : List Tm), checkList S Δ Γ H gs ps = true →
    ∀ g ∈ gs, Goal.Valid S ⟨Δ, Γ, H, g⟩
  | [], [], _, _, _, _ => by intro g hg; cases hg
  | g :: gs, p :: ps, Δ, Γ, H, h => by
    simp only [checkList, Bool.and_eq_true] at h
    intro g' hg'
    rcases List.mem_cons.mp hg' with e | e
    · subst e; exact check_sound S hS p _ _ _ _ h.1
    · exact checkList_sound S hS gs ps Δ Γ H h.2 g' e
  | [], _ :: _, _, _, _, h => by simp [checkList] at h
  | _ :: _, [], _, _, _, h => by simp [checkList] at h

theorem checkCases_sound (S : Sig) (hS : S.ok = true) : ∀ (cs : List Ty) (ps : List Proof)
    (k : Nat) (Δ : List Law) (Γ : List Ty) (G : List Nat) (c : Tm) (x d : Nat),
    checkCases S Δ Γ G c x d k cs ps = true → ∀ j T, cs[j]? = some T →
    Goal.Valid S ⟨Δ ++ ihLaws (Γ ++ spine T) G c x d Γ.length T, Γ ++ spine T, [],
      caseClaim c x d (k + j) Γ.length T⟩
  | [], [], _, _, _, _, _, _, _, _ => by intro j T hj; simp at hj
  | T :: cs, p :: ps, k, Δ, Γ, G, c, x, d, h => by
    simp only [checkCases, Bool.and_eq_true] at h
    intro j U hj
    cases j with
    | zero =>
      simp at hj; subst hj
      exact check_sound S hS p _ _ _ _ h.1
    | succ j =>
      simp at hj
      have := checkCases_sound S hS cs ps (k + 1) Δ Γ G c x d h.2 j U hj
      rw [show k + (j + 1) = k + 1 + j by omega]
      exact this
  | [], _ :: _, _, _, _, _, _, _, _, h => by simp [checkCases] at h
  | _ :: _, [], _, _, _, _, _, _, _, h => by simp [checkCases] at h
end

/-! ## Laws in order -/

/-- Check one law's proof: no rigid variables, the lemmas are the laws before it. -/
def checkLaw (S : Sig) (Δ : List Law) (L : Law) (p : Proof) : Bool :=
  L.rigid.isEmpty && Δ.all (fun M => M.rigid.isEmpty) && check S Δ L.tys L.hyps L.claim p

theorem checkLaw_sound (S : Sig) (hS : S.ok = true) (Δ : List Law) (L : Law) (p : Proof)
    (hΔ : ∀ M ∈ Δ, ∀ B, M.HoldsAt S B) (h : checkLaw S Δ L p = true) : ∀ B, L.HoldsAt S B := by
  simp only [checkLaw, Bool.and_eq_true] at h
  intro B A hA _ hh
  exact check_sound S hS p _ _ _ _ h.2 A hA (fun M hM => hΔ M hM A) hh

/-- Check laws in order, each with the laws before it as lemmas. -/
def checkLaws (S : Sig) : List Law → List (Law × Proof) → Bool
  | _, [] => true
  | Δ, (L, p) :: rest => checkLaw S Δ L p && checkLaws S (Δ ++ [L]) rest

theorem checkLaws_sound (S : Sig) (hS : S.ok = true) : ∀ (Δ : List Law) (ls : List (Law × Proof)),
    (∀ M ∈ Δ, ∀ B, M.HoldsAt S B) → checkLaws S Δ ls = true →
    ∀ L ∈ ls.map (·.1), ∀ B, L.HoldsAt S B
  | _, [], _, _ => by simp
  | Δ, (L, p) :: rest, hΔ, h => by
    simp only [checkLaws, Bool.and_eq_true] at h
    have hL := checkLaw_sound S hS Δ L p hΔ h.1
    have hr := checkLaws_sound S hS (Δ ++ [L]) rest (by
      intro M hM
      rcases List.mem_append.mp hM with hM | hM
      · exact hΔ M hM
      · simp at hM; subst hM; exact hL) h.2
    intro M hM
    simp only [List.map_cons, List.mem_cons] at hM
    rcases hM with e | e
    · subst e; exact hL
    · exact hr M e

/-- The kernel proves no falsehood: no proof of the closed claim `false` is accepted. -/
theorem consistent (S : Sig) (hS : S.ok = true) (p : Proof) :
    checkLaw S [] { tys := [], claim := .ff } p = false := by
  cases h : checkLaw S [] { tys := [], claim := .ff } p with
  | false => rfl
  | true =>
    have := checkLaw_sound S hS [] _ p (by simp) h (fun _ => .unit) (fun _ => .unit)
      (by intro i T hT; simp at hT) (by simp) (by simp)
    obtain ⟨n, hn⟩ := this
    simp [Tm.ff, den, denWith] at hn

end Clever.Kernel.Rec
