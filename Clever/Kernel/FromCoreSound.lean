import Clever.Kernel.FromCore
import Clever.Kernel.CoreSem

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Clever.Kernel.FromCoreSound

open Clever.Core Clever.Kernel Clever.Kernel.FromCore
open Clever.Kernel.CoreSem (R VEnv)

/-! ## The state monad of the translation -/

theorem bind_ok {α β} {x : M α} {f : α → M β} {s s'' : St} {b : β}
    (h : (x >>= f) s = .ok (b, s'')) : ∃ a s', x s = .ok (a, s') ∧ f a s' = .ok (b, s'') := by
  simp only [bind, StateT.bind] at h
  cases hx : x s with
  | error e => simp only [hx, Except.bind] at h; cases h
  | ok p =>
    obtain ⟨a, s'⟩ := p
    refine ⟨a, s', rfl, ?_⟩
    simpa only [hx, Except.bind] using h

theorem map_ok {α β} {f : α → β} {x : M α} {s s' : St} {b : β}
    (h : (f <$> x) s = .ok (b, s')) : ∃ a, x s = .ok (a, s') ∧ b = f a := by
  simp only [Functor.map, StateT.map] at h
  cases hx : x s with
  | error e => simp only [hx, bind, Except.bind] at h; cases h
  | ok p =>
    obtain ⟨a, s1⟩ := p
    simp only [hx, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨a, rfl, rfl⟩

theorem pure_ok {α} {a b : α} {s s' : St} (h : (pure a : M α) s = .ok (b, s')) : b = a ∧ s' = s := by
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem get_ok {s a s' : St} (h : (get : M St) s = .ok (a, s')) : a = s ∧ s' = s := by
  simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem set_ok {s s1 s' : St} {u : PUnit} (h : (set s1 : M PUnit) s = .ok (u, s')) : s' = s1 := by
  simp only [set, MonadStateOf.set, StateT.set, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at h
  exact h.2.symm

theorem modify_ok {s s' : St} {f : St → St} {u : PUnit} (h : (modify f : M PUnit) s = .ok (u, s')) :
    s' = f s := by
  simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact h.2.symm

theorem throw_ne {α} {e : String} {s : St} {p : α × St} : ¬ ((throw e : M α) s = .ok p) := by
  simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, bind, Except.bind]

theorem refuse_ne {α} {e : String} {s : St} {p : α × St} : ¬ ((refuse e : M α) s = .ok p) :=
  throw_ne

/-! ## What a translated term means -/

/-- A scalar value as the kernel sees it: a Boolean, or a `k`-bit word as a number. -/
inductive SV where
  | b (x : Bool)
  | w (k n : Nat)
  deriving DecidableEq

def denK (A : Env) : KT → Option SV
  | ⟨.bool, t⟩ => (den A t).map SV.b
  | ⟨.bv k, t⟩ => (den A t).map fun x => SV.w k x.toNat

/-- Does the term evaluate (not trap)? -/
def kOk (A : Env) (k : KT) : Bool := (den A k.2).isSome

theorem denK_isSome (A : Env) (k : KT) : (denK A k).isSome = kOk A k := by
  obtain ⟨t, x⟩ := k; cases t <;> simp [denK, kOk]

/-- A Core value and the term the translation holds for it: the same value (a `Unit` value
is any term that does not trap: the translation binds a placeholder for it). -/
def Rel (A : Env) : Value → KT → Prop
  | .unit, k => kOk A k = true
  | .bool b, k => denK A k = some (.b b)
  | .uint w n, k => denK A k = some (.w w.bits n)
  | _, _ => False

theorem Rel.ok {A : Env} {v : Value} {k : KT} (h : Rel A v k) : kOk A k = true := by
  cases v <;> simp only [Rel] at h <;> first | exact h | (rw [← denK_isSome, h]; rfl) | exact h.elim

theorem refuse_bind_ne {α β} {w : String} {k : α → M β} {s : St} {p : β × St} :
    ¬ ((refuse w >>= k) s = .ok p) := by
  intro h; obtain ⟨_, _, g, _⟩ := bind_ok h; exact refuse_ne g

theorem throw_bind_ne {α β} {w : String} {k : α → M β} {s : St} {p : β × St} :
    ¬ ((throw w >>= k) s = .ok p) := by
  intro h; obtain ⟨_, _, g, _⟩ := bind_ok h; exact throw_ne g

/-! ### Aggregates -/

/-- Two lists related element by element. -/
def Forall2 {α β} (r : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | x :: xs, y :: ys => r x y ∧ Forall2 r xs ys
  | _, _ => False

theorem Forall2.length {α β} {r : α → β → Prop} : ∀ {xs : List α} {ys : List β}, Forall2 r xs ys →
    xs.length = ys.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => by simp [Forall2.length h]
  | [], _ :: _, h => absurd h (by simp [Forall2])
  | _ :: _, [], h => absurd h (by simp [Forall2])

theorem Forall2.imp {α β} {r q : α → β → Prop} (h : ∀ x y, r x y → q x y) :
    ∀ {xs : List α} {ys : List β}, Forall2 r xs ys → Forall2 q xs ys
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h _ _ h1, h2.imp h⟩
  | [], _ :: _, h => absurd h (by simp [Forall2])
  | _ :: _, [], h => absurd h (by simp [Forall2])

theorem Forall2.get {α β} {r : α → β → Prop} : ∀ {xs : List α} {ys : List β}, Forall2 r xs ys →
    ∀ {i : Nat} {x : α} {y : β}, xs[i]? = some x → ys[i]? = some y → r x y
  | _ :: _, _ :: _, ⟨h1, _⟩, 0, _, _, hx, hy => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy; subst hx hy; exact h1
  | _ :: _, _ :: _, ⟨_, h2⟩, i + 1, _, _, hx, hy => by
    simp only [List.getElem?_cons_succ] at hx hy; exact h2.get hx hy
  | [], [], _, _, _, _, hx, _ => by simp at hx
  | [], _ :: _, h, _, _, _, _, _ => absurd h (by simp [Forall2])
  | _ :: _, [], h, _, _, _, _, _ => absurd h (by simp [Forall2])

theorem Forall2.set {α β} {r : α → β → Prop} : ∀ {xs : List α} {ys : List β}, Forall2 r xs ys →
    ∀ {i : Nat} {x : α} {y : β}, r x y → Forall2 r (xs.set i x) (ys.set i y)
  | _ :: _, _ :: _, ⟨_, h2⟩, 0, _, _, h => ⟨h, h2⟩
  | _ :: _, _ :: _, ⟨h1, h2⟩, _ + 1, _, _, h => ⟨h1, h2.set h⟩
  | [], [], _, _, _, _, _ => by simp [Forall2]
  | [], _ :: _, h, _, _, _, _ => absurd h (by simp [Forall2])
  | _ :: _, [], h, _, _, _, _ => absurd h (by simp [Forall2])

theorem Forall2.snoc {α β} {r : α → β → Prop} : ∀ {xs : List α} {ys : List β}, Forall2 r xs ys →
    ∀ {x : α} {y : β}, r x y → Forall2 r (xs ++ [x]) (ys ++ [y])
  | [], [], _, _, _, h => ⟨h, trivial⟩
  | _ :: _, _ :: _, ⟨h1, h2⟩, _, _, h => ⟨h1, h2.snoc h⟩
  | [], _ :: _, h, _, _, _ => absurd h (by simp [Forall2])
  | _ :: _, [], h, _, _, _ => absurd h (by simp [Forall2])

theorem Forall2.replicate {α β} {r : α → β → Prop} {x : α} {y : β} (h : r x y) :
    ∀ n, Forall2 r (List.replicate n x) (List.replicate n y)
  | 0 => trivial
  | n + 1 => ⟨h, Forall2.replicate h n⟩

/-- What the scalars of a value denote. -/
inductive DV where
  | s (o : Option SV)
  | agg (ds : List DV)

mutual
def denV (A : Env) : KVal → DV
  | .s k => .s (denK A k)
  | .agg ks => .agg (denL A ks)

def denL (A : Env) : List KVal → List DV
  | [] => []
  | k :: ks => denV A k :: denL A ks
end

mutual
/-- Does every scalar evaluate? -/
def DV.ok : DV → Bool
  | .s o => o.isSome
  | .agg ds => DV.okL ds

def DV.okL : List DV → Bool
  | [] => true
  | d :: ds => d.ok && DV.okL ds
end

mutual
/-- A Core value and what the scalars of its translation denote: a scalar as `Rel`, an aggregate
component by component. -/
def DRel : DV → Value → Prop
  | .s o, v => match v with
    | .unit => o.isSome = true
    | .bool b => o = some (.b b)
    | .uint w n => o = some (.w w.bits n)
    | _ => False
  | .agg ds, v => match CoreSem.kids? v with
    | some vs => DRelL ds vs
    | none => False

def DRelL : List DV → List Value → Prop
  | [], [] => True
  | d :: ds, v :: vs => DRel d v ∧ DRelL ds vs
  | _, _ => False
end

def vOk (A : Env) (k : KVal) : Bool := (denV A k).ok
def VRel (A : Env) (v : Value) (k : KVal) : Prop := DRel (denV A k) v

theorem VRel_s {A : Env} {v : Value} {k : KT} : VRel A v (.s k) = Rel A v k := by
  cases v <;> simp [VRel, denV, DRel, Rel, denK_isSome]

theorem vOk_s {A : Env} {k : KT} : vOk A (.s k) = kOk A k := by
  simp [vOk, denV, DV.ok, denK_isSome]

theorem DRelL_iff {A : Env} : ∀ {ks : List KVal} {vs : List Value},
    DRelL (denL A ks) vs ↔ Forall2 (VRel A) vs ks
  | [], [] => by simp [denL, DRelL, Forall2]
  | [], _ :: _ => by simp [denL, DRelL, Forall2]
  | _ :: _, [] => by simp [denL, DRelL, Forall2]
  | k :: ks, v :: vs => by simp only [denL, DRelL, Forall2, VRel, DRelL_iff]

theorem VRel_agg {A : Env} {v : Value} {ks : List KVal} :
    VRel A v (.agg ks) ↔ ∃ vs, CoreSem.kids? v = some vs ∧ Forall2 (VRel A) vs ks := by
  simp only [VRel, denV, DRel]
  cases CoreSem.kids? v with
  | none => simp
  | some vs => simp [DRelL_iff]

mutual
theorem DRel.ok : ∀ {d : DV} {v : Value}, DRel d v → d.ok = true
  | .s o, v, h => by
    cases v <;> simp only [DRel] at h <;> first | exact h | (subst h; rfl)
  | .agg ds, v, h => by
    simp only [DRel] at h
    split at h
    · exact DRelL.ok h
    · exact h.elim

theorem DRelL.ok : ∀ {ds : List DV} {vs : List Value}, DRelL ds vs → DV.okL ds = true
  | [], _, _ => rfl
  | d :: ds, v :: vs, h => by
    simp only [DRelL] at h
    simp only [DV.okL, Bool.and_eq_true]
    exact ⟨DRel.ok h.1, DRelL.ok h.2⟩
  | _ :: _, [], h => absurd h (by simp [DRelL])
end

theorem VRel.ok {A : Env} {v : Value} {k : KVal} (h : VRel A v k) : vOk A k = true := DRel.ok h

/-- An expression's translation: `none` for `Unit`. -/
def RelO (A : Env) (v : Value) : Option KVal → Prop
  | none => v = .unit
  | some k => VRel A v k

def rOk (A : Env) : Option KVal → Bool
  | none => true
  | some k => vOk A k

def ER (A : Env) : Option Value → Option KVal → Prop
  | some v, some k => VRel A v k
  | none, none => True
  | _, _ => False

/-- The locals: the same names, related values. -/
def EnvRel (A : Env) (ρ : VEnv) (env : List (String × KVal)) : Prop :=
  ∀ x, ER A (ρ.lookup x) (env.lookup x)

/-- Every effect evaluates. -/
def allOk (A : Env) (l : List KT) : Bool := l.all (kOk A)

abbrev effOk (A : Env) (s : St) : Prop := allOk A s.eff.toList = true

/-- The values named so far. -/
def St.named (s : St) : List Def := match s.defs with
  | none => []
  | some d => d.list

/-- The assignment gives each name its value. -/
def Sat (A : Env) (s : St) : Prop := ∀ d ∈ St.named s, A.get d.i = ⟨val A d.rhs⟩

/-- The effects of `s'` extend those of `s`, and so do its named values. -/
def Ext (s s' : St) : Prop :=
  (∃ es, s'.eff.toList = s.eff.toList ++ es) ∧ ∀ d ∈ St.named s, d ∈ St.named s'

theorem Ext.refl (s : St) : Ext s s := ⟨⟨[], by simp⟩, fun _ h => h⟩

/-- A step that keeps the named values. -/
theorem Ext.same {s s' : St} (es : List KT) (h : s'.eff.toList = s.eff.toList ++ es)
    (hd : s'.defs = s.defs) : Ext s s' := ⟨⟨es, h⟩, fun d h => by simpa [St.named, hd] using h⟩

theorem Ext.sat {A : Env} {s s' : St} (h : Ext s s') (h' : Sat A s') : Sat A s :=
  fun d hd => h' d (h.2 d hd)

theorem Ext.trans {s1 s2 s3 : St} (h1 : Ext s1 s2) (h2 : Ext s2 s3) : Ext s1 s3 := by
  obtain ⟨⟨a, ha⟩, n1⟩ := h1; obtain ⟨⟨b, hb⟩, n2⟩ := h2
  exact ⟨⟨a ++ b, by rw [hb, ha, List.append_assoc]⟩, fun d h => n2 d (n1 d h)⟩

theorem Ext.effOk {A : Env} {s s' : St} (h : Ext s s') (h' : effOk A s') : effOk A s := by
  obtain ⟨⟨es, he⟩, -⟩ := h
  simp only [FromCoreSound.effOk, allOk, he, List.all_append, Bool.and_eq_true] at h' ⊢
  exact h'.1

theorem den_seqs (A : Env) (l : List KT) (t : Tm ty) :
    den A (seqs l t) = if allOk A l then den A t else none := by
  induction l with
  | nil => simp [seqs, allOk]
  | cons e l ih =>
    simp only [seqs, List.foldr_cons] at ih ⊢
    obtain ⟨te, x⟩ := e
    simp only [den, ih, allOk, List.all_cons, kOk]
    cases hk : ok A x <;> simp [den_eq A x, hk]

theorem den_effTerm (A : Env) (s : St) : den A (effTerm s.eff) = if effOk A s then some true else none := by
  simp only [effTerm, den_seqs, den]

/-- How an expression's translation and its evaluation agree. -/
def OutE (A : Env) (res : R (Value × VEnv)) (s : St) (r : Option KVal) : Prop :=
  match res with
  | .ok (v, ρ') => effOk A s ∧ RelO A v r ∧ EnvRel A ρ' s.env
  | .trap => ¬ (effOk A s ∧ rOk A r = true)
  | .err => True

/-- The same for statements (no value: a trap is in the effects). -/
def OutS (A : Env) (res : R VEnv) (s : St) : Prop :=
  match res with
  | .ok ρ' => effOk A s ∧ EnvRel A ρ' s.env
  | .trap => ¬ effOk A s
  | .err => True

/-! ## Association lists -/

theorem lookup_filter {β} (l : List (String × β)) (x y : String) :
    (l.filter (·.1 != x)).lookup y = if y = x then none else l.lookup y := by
  induction l with
  | nil => simp [List.lookup]
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    by_cases hax : a = x
    · subst hax
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false, ih,
        List.lookup_cons]
      by_cases hy : y = a
      · simp [hy]
      · have : (y == a) = false := by simpa using hy
        simp [hy, this]
    · have hb : (a != x) = true := by simpa using hax
      simp only [List.filter_cons, hb, ite_true, List.lookup_cons, ih]
      by_cases hy : y = x
      · subst hy
        have : (y == a) = false := by simp; exact fun h => hax h.symm
        simp [this]
      · simp [hy]

theorem lookup_set {β} (l : List (String × β)) (x y : String) (v : β) :
    ((x, v) :: l.filter (·.1 != x)).lookup y = if y = x then some v else l.lookup y := by
  simp only [List.lookup_cons, lookup_filter]
  by_cases h : y = x
  · simp [h]
  · have : (y == x) = false := by simpa using h
    simp [h, this]

theorem lookup_mapv {β γ} (l : List (String × β)) (f : String → β → γ) (y : String) :
    (l.map fun (p : String × β) => (p.1, f p.1 p.2)).lookup y = (l.lookup y).map (f y) := by
  induction l with
  | nil => simp [List.lookup]
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    simp only [List.map_cons, List.lookup_cons, ih]
    by_cases h : y = a
    · subst h; simp
    · have : (y == a) = false := by simpa using h
      simp [this]

theorem restore_lookup (saved env : List (String × KVal)) (y : String) :
    (FromCore.restore saved env).lookup y = (saved.lookup y).map fun v0 => (env.lookup y).getD v0 := by
  have := lookup_mapv saved (fun x v0 => (env.lookup x).getD v0) y
  simpa [FromCore.restore] using this

theorem restoreV_lookup (saved env : VEnv) (y : String) :
    (CoreSem.restore saved env).lookup y = (saved.lookup y).map fun v0 => (env.lookup y).getD v0 := by
  have := lookup_mapv saved (fun x v0 => (env.lookup x).getD v0) y
  simpa [CoreSem.restore] using this

theorem EnvRel.set {A : Env} {ρ : VEnv} {env : List (String × KVal)} {x : String} {v : Value} {k : KVal}
    (h : EnvRel A ρ env) (hv : VRel A v k) :
    EnvRel A (CoreSem.setVar ρ x v) ((x, k) :: env.filter (·.1 != x)) := by
  intro y
  have := h y
  simp only [CoreSem.setVar, lookup_set]
  by_cases hy : y = x
  · simp [hy, ER, hv]
  · simpa [hy] using this

theorem EnvRel.restore {A : Env} {ρs ρ : VEnv} {envs env : List (String × KVal)}
    (hs : EnvRel A ρs envs) (h : EnvRel A ρ env) :
    EnvRel A (CoreSem.restore ρs ρ) (FromCore.restore envs env) := by
  intro y
  have h1 := hs y
  have h2 := h y
  simp only [restore_lookup, restoreV_lookup]
  revert h1 h2
  cases ρs.lookup y <;> cases envs.lookup y <;> cases ρ.lookup y <;> cases env.lookup y <;>
    simp [ER]

/-! ## The translation's primitive steps -/

theorem checkSize_ok {k : KT} {s s' : St} {u : Unit} (h : checkSize k s = .ok (u, s')) : s' = s := by
  unfold checkSize at h
  split at h
  · exact absurd h refuse_ne
  · exact (pure_ok h).2

theorem pushEff_ok {k : KT} {s s' : St} {u : Unit} (h : pushEff k s = .ok (u, s')) :
    s' = { s with eff := s.eff.push k } := by
  unfold pushEff at h; exact modify_ok h

theorem ok_isSome (A : Env) (t : Tm ty) : (den A t).isSome = ok A t := by
  rw [den_eq]; cases ok A t <;> simp

theorem mayTrap_ok (A : Env) (t : Tm ty) (h : t.mayTrap = false) : ok A t = true := by
  induction t generalizing A with
  | assert => simp [Tm.mayTrap] at h
  | _ => simp_all [Tm.mayTrap, Kernel.ok]

theorem kOk_of_mayTrap (A : Env) (k : KT) (h : k.2.mayTrap = false) : kOk A k = true := by
  simp only [kOk, ok_isSome]; exact mayTrap_ok A k.2 h

theorem allOk_push (A : Env) (e : Array KT) (k : KT) :
    allOk A (e.push k).toList = (allOk A e.toList && kOk A k) := by
  simp [allOk, Array.toList_push, List.all_append]

theorem record_ok {k : KT} {s s' : St} {u : Unit} (h : record k s = .ok (u, s')) :
    s'.env = s.env ∧ Ext s s' ∧ ∀ A, (effOk A s' ↔ effOk A s ∧ kOk A k = true) := by
  unfold record at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  have := checkSize_ok h1; subst this
  split at h2
  · have := pushEff_ok h2; subst this
    refine ⟨rfl, .same [k] (by simp) rfl, fun A => ?_⟩
    simp only [effOk, allOk_push, Bool.and_eq_true]
  · have := (pure_ok h2).2; subst this
    refine ⟨rfl, Ext.refl _, fun A => ?_⟩
    have := kOk_of_mayTrap A k (by simpa using ‹¬k.snd.mayTrap = true›)
    simp [this]

/-! ## Named values -/

theorem den_strip (A : Env) (t : Tm ty) : den A (strip t) = some (val A t) := by
  induction t generalizing A with
  | var | lit | blit => rfl
  | letE i a b iha ihb => simp [strip, den, Kernel.val, iha, ihb]
  | _ => simp_all [strip, den, Kernel.val] <;> split <;> simp_all

theorem den_okTm (A : Env) (t : Tm ty) : den A (okTm t) = some (ok A t) := by
  induction t generalizing A with
  | var | lit | blit => rfl
  | letE i a b iha ihb =>
    simp only [okTm, den, Kernel.ok, den_strip, iha, ihb]; cases ok A a <;> simp
  | _ => simp_all [okTm, den, Kernel.ok, den_strip] <;> split <;> simp_all <;> split <;> simp_all

theorem denK_strip {A : Env} {ty : Ty} {t : Tm ty} (h : ok A t = true) :
    denK A ⟨ty, strip t⟩ = denK A ⟨ty, t⟩ := by
  cases ty <;> simp [denK, den_strip, den_eq A t, h]

theorem val_strip (A : Env) (t : Tm ty) : val A (strip t) = val A t := by
  have h := den_strip A t
  rw [den_eq] at h
  split at h
  · exact Option.some.inj h
  · cases h

theorem nameValue_ok {k k' : KT} {s s' : St} (h : nameValue k s = .ok (k', s')) :
    s'.env = s.env ∧ s'.eff = s.eff ∧ Ext s s' ∧
      ∀ A, Sat A s' → kOk A k = true → denK A k' = denK A k := by
  obtain ⟨env, eff, defs⟩ := s
  unfold nameValue at h
  cases defs with
  | none => cases h; exact ⟨rfl, rfl, Ext.refl _, fun _ _ _ => rfl⟩
  | some d =>
  obtain ⟨i, ds⟩ := d
  simp only at h
  split at h
  · cases h; exact ⟨rfl, rfl, Ext.refl _, fun _ _ _ => rfl⟩
  split at h
  · exact absurd h refuse_ne
  obtain ⟨ty, t⟩ := k
  cases ty with
  | bv w =>
    cases h
    refine ⟨rfl, rfl, ⟨⟨[], by simp⟩, fun d hd => List.mem_cons_of_mem _ hd⟩, fun A hS hk => ?_⟩
    have hg := hS _ List.mem_cons_self
    have hk : ok A t = true := by rw [← ok_isSome]; exact hk
    simp only [paramTerm, denK, den, den_eq A t, hk, ite_true]
    rw [hg, val_strip]; simp
  | bool =>
    cases h
    refine ⟨rfl, rfl, ⟨⟨[], by simp⟩, fun d hd => List.mem_cons_of_mem _ hd⟩, fun A hS hk => ?_⟩
    have hg := hS _ List.mem_cons_self
    have hk : ok A t = true := by rw [← ok_isSome]; exact hk
    simp only [paramTerm, denK, den, den_eq A t, hk, ite_true]
    rw [hg]; simp only [val, val_strip]
    cases val A t <;> rfl

theorem shareTotal_ok {k k' : KT} {s s' : St} (h : shareTotal k s = .ok (k', s')) :
    s'.env = s.env ∧ s'.eff = s.eff ∧ Ext s s' ∧ ∀ A, Sat A s' → denK A k' = denK A k := by
  unfold shareTotal at h
  split at h
  · obtain ⟨rfl, rfl⟩ := pure_ok h; exact ⟨rfl, rfl, Ext.refl _, fun _ _ => rfl⟩
  · rename_i ht
    obtain ⟨h1, h2, h3, h4⟩ := nameValue_ok h
    exact ⟨h1, h2, h3, fun A hS => h4 A hS (kOk_of_mayTrap A k (by simpa using ht))⟩

theorem shareK_ok {k k' : KT} {s s' : St} (h : shareK k s = .ok (k', s')) :
    s'.env = s.env ∧ Ext s s' ∧ ∀ A, Sat A s' →
      (effOk A s' → kOk A k' = true → effOk A s ∧ kOk A k = true) ∧
      (effOk A s → kOk A k = true → effOk A s' ∧ denK A k' = denK A k) := by
  unfold shareK at h
  obtain ⟨b, s1, h1, h2⟩ := bind_ok h
  cases h1
  split at h2
  · obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨re, rx, rk⟩ := record_ok h3
    obtain ⟨ne, nf, nx, nk⟩ := nameValue_ok h4
    refine ⟨ne.trans re, rx.trans nx, fun A hS => ⟨fun hk _ => ?_, fun hk hv => ?_⟩⟩
    · exact (rk A).1 (nx.effOk hk)
    · refine ⟨?_, nk A hS hv⟩
      have := (rk A).2 ⟨hk, hv⟩
      simpa only [effOk, nf] using this
  · obtain ⟨rfl, rfl⟩ := pure_ok h2
    exact ⟨rfl, Ext.refl _, fun A _ => ⟨fun a b => ⟨a, b⟩, fun a _ => ⟨a, rfl⟩⟩⟩

theorem checkSizeV_ok {k : KVal} {s s' : St} {u : Unit} (h : checkSizeV k s = .ok (u, s')) :
    s' = s := by
  cases k with
  | s k => simp only [checkSizeV] at h; exact checkSize_ok h
  | agg ks =>
    simp only [checkSizeV] at h
    split at h
    · exact absurd h refuse_ne
    · exact (pure_ok h).2

theorem bindVar_ok {x : String} {k : KVal} {s s' : St} {u : Unit} (h : bindVar x k s = .ok (u, s')) :
    s' = { s with env := (x, k) :: s.env.filter (·.1 != x) } := by
  unfold bindVar at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  have := checkSizeV_ok h1; subst this
  exact modify_ok h2

theorem lookupVar_ok {x : String} {k : KVal} {s s' : St} (h : lookupVar x s = .ok (k, s')) :
    s' = s ∧ s.env.lookup x = some k := by
  unfold lookupVar at h
  obtain ⟨s0, s1, h1, h2⟩ := bind_ok h
  obtain ⟨ha, hb⟩ := get_ok h1
  subst ha hb
  cases hl : List.lookup x s1.env with
  | none => simp only [hl] at h2; exact absurd h2 throw_ne
  | some v => simp only [hl] at h2; obtain ⟨rfl, rfl⟩ := pure_ok h2; exact ⟨rfl, rfl⟩

theorem asBool_ok {k : KT} {t : Tm .bool} {s s' : St} (h : asBool k s = .ok (t, s')) :
    s' = s ∧ k = ⟨.bool, t⟩ := by
  obtain ⟨ty, x⟩ := k
  unfold asBool at h
  cases ty with
  | bool => simp only [dite_true] at h; obtain ⟨rfl, rfl⟩ := pure_ok h; exact ⟨rfl, rfl⟩
  | bv w => simp only [reduceCtorEq, dite_false] at h; exact absurd h throw_ne

theorem asBV_ok {w : Nat} {k : KT} {t : Tm (.bv w)} {s s' : St} (h : asBV w k s = .ok (t, s')) :
    s' = s ∧ k = ⟨.bv w, t⟩ := by
  obtain ⟨ty, x⟩ := k
  unfold asBV at h
  cases ty with
  | bool => simp only [reduceCtorEq, dite_false] at h; exact absurd h throw_ne
  | bv v =>
    by_cases hv : v = w
    · subst hv; simp only [dite_true] at h; obtain ⟨rfl, rfl⟩ := pure_ok h; exact ⟨rfl, rfl⟩
    · simp only [Ty.bv.injEq, hv, dite_false] at h; exact absurd h throw_ne

theorem widthOf_ok {k : KT} {w : Nat} {s s' : St} (h : widthOf k s = .ok (w, s')) :
    s' = s ∧ k.1 = .bv w := by
  obtain ⟨ty, x⟩ := k
  unfold widthOf at h
  cases ty with
  | bool => exact absurd h throw_ne
  | bv v => obtain ⟨rfl, rfl⟩ := pure_ok h; exact ⟨rfl, rfl⟩

theorem tyOf_ok {t : Core.Ty} {r : Option Kernel.Ty} {s s' : St} (h : tyOf t s = .ok (r, s')) :
    s' = s ∧ (t = .bool ∧ r = some .bool ∨ (∃ w, t = .uint w ∧ r = some (.bv w.bits)) ∨
      t = .unit ∧ r = none) := by
  unfold tyOf at h
  cases t <;> dsimp only at h <;> first
    | (obtain ⟨rfl, rfl⟩ := pure_ok h; simp)
    | exact absurd h refuse_ne

theorem constValue_ok {v : Value} {k : KT} {s s' : St} (h : constValue v s = .ok (k, s')) :
    s' = s ∧ ((∃ b, v = .bool b ∧ k = ⟨.bool, .blit b⟩) ∨ (∃ w n, v = .uint w n ∧ k = lit w.bits n)) := by
  unfold constValue at h
  cases v <;> dsimp only at h <;> first
    | (obtain ⟨rfl, rfl⟩ := pure_ok h; exact ⟨rfl, .inr ⟨_, _, rfl, rfl⟩⟩)
    | (obtain ⟨rfl, rfl⟩ := pure_ok h; simp)
    | exact absurd h refuse_ne

theorem denK_lit (A : Env) (w n : Nat) (h : n < 2 ^ w) : denK A (lit w n) = some (.w w n) := by
  simp [lit, denK, den, Nat.mod_eq_of_lt h]

theorem denK_ite (A : Env) (c : Tm .bool) (ty : Ty) (x y : Tm ty) (cb : Bool)
    (hc : den A c = some cb) :
    denK A ⟨ty, .ite c x y⟩ = if cb then denK A ⟨ty, x⟩ else denK A ⟨ty, y⟩ := by
  cases ty <;> cases cb <;> simp [denK, den, hc]

theorem mkIte_ok {c : Tm .bool} {a b k : KT} {s s' : St} (h : mkIte c a b s = .ok (k, s')) :
    s' = s ∧ k.1 = a.1 ∧ a.1 = b.1 ∧
      ∀ A cb, den A c = some cb → denK A k = denK A (if cb then a else b) := by
  obtain ⟨ta, xa⟩ := a
  obtain ⟨tb, xb⟩ := b
  unfold mkIte at h
  by_cases hab : ta = tb
  · subst hab
    simp only [dite_true] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := pure_ok h
      have he : xa = xb := by simp_all
      subst he
      refine ⟨rfl, rfl, rfl, fun A cb _ => ?_⟩
      cases cb <;> rfl
    · obtain ⟨rfl, rfl⟩ := pure_ok h
      refine ⟨rfl, rfl, rfl, fun A cb hc => ?_⟩
      rw [denK_ite A c ta xa xb cb hc]
      cases cb <;> rfl
  · simp only [hab, dite_false] at h
    exact absurd h throw_ne

/-! ### Structured values -/

theorem scalarOf_ok {v : KVal} {k : KT} {s s' : St} (h : scalarOf v s = .ok (k, s')) :
    s' = s ∧ v = .s k := by
  cases v with
  | s x => simp only [scalarOf] at h; obtain ⟨rfl, rfl⟩ := pure_ok h; exact ⟨rfl, rfl⟩
  | agg => simp only [scalarOf] at h; exact absurd h throw_ne

theorem scalar_bind {β} {v : KVal} {f : KT → M β} {s : St} {p : β × St}
    (h : (scalarOf v >>= f) s = .ok p) : ∃ k, v = .s k ∧ f k s = .ok p := by
  obtain ⟨k, s1, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := scalarOf_ok h1
  exact ⟨k, rfl, h2⟩

theorem kidsOf_ok {v : KVal} {ks : List KVal} {s s' : St} (h : kidsOf v s = .ok (ks, s')) :
    s' = s ∧ v = .agg ks := by
  cases v with
  | s x => simp only [kidsOf] at h; exact absurd h throw_ne
  | agg => simp only [kidsOf] at h; obtain ⟨rfl, rfl⟩ := pure_ok h; exact ⟨rfl, rfl⟩

theorem needAggs_ok {cx : Ctx} {s s' : St} {u : Unit} (h : needAggs cx s = .ok (u, s')) : s' = s := by
  unfold needAggs at h
  split at h
  · exact (pure_ok h).2
  · exact absurd h refuse_ne

mutual
theorem recordV_ok : ∀ {k : KVal} {s s' : St} {u : Unit}, recordV k s = .ok (u, s') →
    s'.env = s.env ∧ Ext s s' ∧ ∀ A, (effOk A s' ↔ effOk A s ∧ vOk A k = true)
  | .s k, s, s', u, h => by
    simp only [recordV] at h
    obtain ⟨h1, h2, h3⟩ := record_ok h
    exact ⟨h1, h2, fun A => by rw [h3 A, vOk_s]⟩
  | .agg ks, s, s', u, h => by
    simp only [recordV] at h
    exact recordL_ok h

theorem recordL_ok : ∀ {ks : List KVal} {s s' : St} {u : Unit}, recordL ks s = .ok (u, s') →
    s'.env = s.env ∧ Ext s s' ∧ ∀ A, (effOk A s' ↔ effOk A s ∧ vOk A (.agg ks) = true)
  | [], s, s', u, h => by
    simp only [recordL] at h
    obtain ⟨-, rfl⟩ := pure_ok h
    exact ⟨rfl, Ext.refl _, fun A => by simp [vOk, denV, denL, DV.ok, DV.okL]⟩
  | k :: ks, s, s', u, h => by
    simp only [recordL] at h
    obtain ⟨_, s1, h1, h2⟩ := bind_ok h
    obtain ⟨a1, a2, a3⟩ := recordV_ok h1
    obtain ⟨b1, b2, b3⟩ := recordL_ok h2
    refine ⟨b1.trans a1, a2.trans b2, fun A => ?_⟩
    rw [b3 A, a3 A]
    simp only [vOk, denV, denL, DV.ok, DV.okL, Bool.and_eq_true, and_assoc]
end

theorem ok_strip (A : Env) (t : Tm ty) : ok A (strip t) = true := by
  rw [← ok_isSome, den_strip]; rfl

theorem ok_clean (A : Env) (t : Tm ty) : ok A (clean t) = true := by
  unfold clean
  split
  · exact ok_strip A t
  · exact mayTrap_ok A t (by simpa using ‹¬t.mayTrap = true›)

theorem den_clean {A : Env} {t : Tm ty} (h : ok A t = true) : den A (clean t) = den A t := by
  unfold clean
  split
  · rw [den_eq, den_eq, ok_strip, val_strip, h]
  · rfl

theorem den_clean_some {A : Env} {t : Tm ty} {x} (h : den A t = some x) : den A (clean t) = some x := by
  rw [den_clean (by rw [← ok_isSome, h]; rfl), h]

mutual
theorem denV_clean {A : Env} : ∀ {k : KVal}, vOk A k = true → denV A (cleanV k) = denV A k
  | .s ⟨ty, t⟩, h => by
    have h' : ok A t = true := by rw [vOk_s] at h; simpa [kOk, ok_isSome] using h
    simp only [cleanV, denV, DV.s.injEq]
    cases ty <;> simp only [denK, den_clean h']
  | .agg ks, h => by
    simp only [cleanV, denV, DV.agg.injEq]
    exact denL_clean (by simpa [vOk, denV, DV.ok] using h)

theorem denL_clean {A : Env} : ∀ {ks : List KVal}, DV.okL (denL A ks) = true →
    denL A (cleanL ks) = denL A ks
  | [], _ => rfl
  | k :: ks, h => by
    simp only [denL, DV.okL, Bool.and_eq_true] at h
    simp only [cleanL, denL, denV_clean (k := k) h.1, denL_clean h.2]
end

theorem VRel.clean {A : Env} {v : Value} {k : KVal} (h : VRel A v k) : VRel A v (cleanV k) := by
  have := h.ok
  unfold VRel at h ⊢
  rw [denV_clean this]; exact h

mutual
theorem mkIteV_ok : ∀ {a b : KVal} {c : Tm .bool} {k : KVal} {s s' : St},
    mkIteV c a b s = .ok (k, s') →
    s' = s ∧ ∀ A cb, den A c = some cb → denV A k = denV A (if cb then a else b)
  | .s a, .s b, c, k, s, s', h => by
    simp only [mkIteV] at h
    obtain ⟨x, h1, rfl⟩ := map_ok h
    obtain ⟨rfl, -, -, hk⟩ := mkIte_ok h1
    refine ⟨rfl, fun A cb hc => ?_⟩
    have := hk A cb hc
    cases cb <;> simpa [denV] using this
  | .agg as, .agg bs, c, k, s, s', h => by
    simp only [mkIteV] at h
    obtain ⟨x, h1, rfl⟩ := map_ok h
    obtain ⟨rfl, hk⟩ := mkIteL_ok h1
    refine ⟨rfl, fun A cb hc => ?_⟩
    have := hk A cb (den_clean_some hc)
    cases cb <;> simpa [denV] using this
  | .s _, .agg _, _, _, _, _, h => by simp only [mkIteV] at h; exact absurd h throw_ne
  | .agg _, .s _, _, _, _, _, h => by simp only [mkIteV] at h; exact absurd h throw_ne

theorem mkIteL_ok : ∀ {as bs : List KVal} {c : Tm .bool} {ks : List KVal} {s s' : St},
    mkIteL c as bs s = .ok (ks, s') →
    s' = s ∧ ∀ A cb, den A c = some cb → denL A ks = denL A (if cb then as else bs)
  | [], [], c, ks, s, s', h => by
    simp only [mkIteL] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨rfl, fun A cb _ => by cases cb <;> rfl⟩
  | a :: as, b :: bs, c, ks, s, s', h => by
    simp only [mkIteL] at h
    obtain ⟨k, s1, h1, h2⟩ := bind_ok h
    obtain ⟨r, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨rfl, rfl⟩ := pure_ok h4
    obtain ⟨rfl, hk⟩ := mkIteV_ok h1
    obtain ⟨rfl, hr⟩ := mkIteL_ok h3
    refine ⟨rfl, fun A cb hc => ?_⟩
    have e1 := hk A cb hc
    have e2 := hr A cb hc
    cases cb <;> simp_all [denL]
  | [], _ :: _, _, _, _, _, h => by simp only [mkIteL] at h; exact absurd h throw_ne
  | _ :: _, [], _, _, _, _, h => by simp only [mkIteL] at h; exact absurd h throw_ne
end

mutual
theorem shareTotalV_ok : ∀ {k k' : KVal} {s s' : St}, shareTotalV k s = .ok (k', s') →
    s'.env = s.env ∧ s'.eff = s.eff ∧ Ext s s' ∧ ∀ A, Sat A s' → denV A k' = denV A k
  | .s k, k', s, s', h => by
    simp only [shareTotalV] at h
    obtain ⟨x, h1, rfl⟩ := map_ok h
    obtain ⟨a1, a2, a3, a4⟩ := shareTotal_ok h1
    exact ⟨a1, a2, a3, fun A hS => by simp only [denV, a4 A hS]⟩
  | .agg ks, k', s, s', h => by
    simp only [shareTotalV] at h
    obtain ⟨x, h1, rfl⟩ := map_ok h
    obtain ⟨a1, a2, a3, a4⟩ := shareTotalL_ok h1
    exact ⟨a1, a2, a3, fun A hS => by simp only [denV, a4 A hS]⟩

theorem shareTotalL_ok : ∀ {ks ks' : List KVal} {s s' : St}, shareTotalL ks s = .ok (ks', s') →
    s'.env = s.env ∧ s'.eff = s.eff ∧ Ext s s' ∧ ∀ A, Sat A s' → denL A ks' = denL A ks
  | [], ks', s, s', h => by
    simp only [shareTotalL] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨rfl, rfl, Ext.refl _, fun _ _ => rfl⟩
  | k :: ks, ks', s, s', h => by
    simp only [shareTotalL] at h
    obtain ⟨k1, s1, h1, h2⟩ := bind_ok h
    obtain ⟨r, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨rfl, rfl⟩ := pure_ok h4
    obtain ⟨a1, a2, a3, a4⟩ := shareTotalV_ok h1
    obtain ⟨b1, b2, b3, b4⟩ := shareTotalL_ok h3
    exact ⟨b1.trans a1, b2.trans a2, a3.trans b3, fun A hS => by
      simp only [denL, a4 A (b3.sat hS), b4 A hS]⟩
end

mutual
/-- Naming every scalar of a value: their traps are effects, the value is the same. -/
theorem shareV_ok : ∀ {k k' : KVal} {s s' : St}, shareV k s = .ok (k', s') →
    s'.env = s.env ∧ Ext s s' ∧ ∀ A, Sat A s' →
      (effOk A s' → vOk A k' = true → effOk A s ∧ vOk A k = true) ∧
      (effOk A s → vOk A k = true → effOk A s' ∧ denV A k' = denV A k)
  | .s k, k', s, s', h => by
    simp only [shareV] at h
    obtain ⟨x, h1, rfl⟩ := map_ok h
    obtain ⟨a1, a2, a3⟩ := shareK_ok h1
    refine ⟨a1, a2, fun A hS => ?_⟩
    simp only [vOk_s]
    exact ⟨(a3 A hS).1, fun hk hv => ⟨((a3 A hS).2 hk hv).1, by
      simp only [denV, ((a3 A hS).2 hk hv).2]⟩⟩
  | .agg ks, k', s, s', h => by
    simp only [shareV] at h
    obtain ⟨x, h1, rfl⟩ := map_ok h
    obtain ⟨a1, a2, a3⟩ := shareL_ok h1
    refine ⟨a1, a2, fun A hS => ?_⟩
    simp only [vOk, denV, DV.ok]
    exact ⟨(a3 A hS).1, fun hk hv => ⟨((a3 A hS).2 hk hv).1, by rw [((a3 A hS).2 hk hv).2]⟩⟩

theorem shareL_ok : ∀ {ks ks' : List KVal} {s s' : St}, shareL ks s = .ok (ks', s') →
    s'.env = s.env ∧ Ext s s' ∧ ∀ A, Sat A s' →
      (effOk A s' → DV.okL (denL A ks') = true → effOk A s ∧ DV.okL (denL A ks) = true) ∧
      (effOk A s → DV.okL (denL A ks) = true → effOk A s' ∧ denL A ks' = denL A ks)
  | [], ks', s, s', h => by
    simp only [shareL] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨rfl, Ext.refl _, fun A _ => ⟨fun a b => ⟨a, b⟩, fun a _ => ⟨a, rfl⟩⟩⟩
  | k :: ks, ks', s, s', h => by
    simp only [shareL] at h
    obtain ⟨k1, s1, h1, h2⟩ := bind_ok h
    obtain ⟨r, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨rfl, rfl⟩ := pure_ok h4
    obtain ⟨a1, a2, a3⟩ := shareV_ok h1
    obtain ⟨b1, b2, b3⟩ := shareL_ok h3
    refine ⟨b1.trans a1, a2.trans b2, fun A hS => ?_⟩
    have p := a3 A (b2.sat hS)
    have q := b3 A hS
    simp only [denL, DV.okL, Bool.and_eq_true]
    refine ⟨fun hk ⟨hv, hr⟩ => ?_, fun hk ⟨hv, hr⟩ => ?_⟩
    · obtain ⟨hk1, hr1⟩ := q.1 hk hr
      obtain ⟨hk0, hv0⟩ := p.1 hk1 hv
      exact ⟨hk0, hv0, hr1⟩
    · obtain ⟨hk1, e1⟩ := p.2 hk hv
      obtain ⟨hk2, e2⟩ := q.2 hk1 hr
      exact ⟨hk2, by rw [e1, e2]⟩
end

/-- `mergeEnv`: the merged locals are those of `saved`, each the branch value under `c`. -/
theorem mergeEnv_ok {c : Tm .bool} {ea eb : List (String × KVal)} :
    ∀ {saved res : List (String × KVal)} {s s' : St}, mergeEnv c ea eb saved s = .ok (res, s') →
    s'.env = s.env ∧ s'.eff = s.eff ∧ Ext s s' ∧
      ∀ x, (res.lookup x).isSome = (saved.lookup x).isSome ∧
      ∀ k v0, res.lookup x = some k → saved.lookup x = some v0 →
        ∀ A cb, Sat A s' → den A c = some cb →
          denV A k = denV A (if cb then (ea.lookup x).getD v0 else (eb.lookup x).getD v0) := by
  intro saved
  induction saved with
  | nil =>
    intro res s s' h
    simp only [mergeEnv] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨rfl, rfl, Ext.refl _, fun x => ⟨rfl, by simp [List.lookup]⟩⟩
  | cons e rest ih =>
    intro res s s' h
    obtain ⟨n, v0⟩ := e
    simp only [mergeEnv] at h
    obtain ⟨m0, s1, h1, h2⟩ := bind_ok h
    obtain ⟨m, s1', h1', h2⟩ := bind_ok h2
    obtain ⟨r, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨rfl, rfl⟩ := pure_ok h4
    obtain ⟨rfl, hm⟩ := mkIteV_ok h1
    obtain ⟨ne, nf, nx, nk⟩ := shareTotalV_ok h1'
    obtain ⟨re, rf, rx, hr⟩ := ih h3
    refine ⟨re.trans ne, rf.trans nf, nx.trans rx, fun x => ?_⟩
    by_cases hx : x = n
    · subst hx
      simp only [List.lookup_cons, beq_self_eq_true, Option.isSome_some, true_and]
      intro k v1 hk hv
      simp only [Option.some.injEq] at hk hv
      subst hk hv
      intro A cb hS hc
      rw [nk A (rx.sat hS)]; exact hm A cb hc
    · have : (x == n) = false := by simpa using hx
      simp only [List.lookup_cons, this]
      exact hr x

/-! ## Operators -/

theorem rel_bool {A : Env} {b : Bool} {t : Tm .bool} : Rel A (.bool b) ⟨.bool, t⟩ ↔ den A t = some b := by
  simp only [Rel, denK]
  rw [den_eq]; cases ok A t <;> simp

theorem rel_bool_bv {A : Env} {b : Bool} {k : Nat} {t : Tm (.bv k)} : ¬ Rel A (.bool b) ⟨.bv k, t⟩ := by
  simp only [Rel, denK]
  rw [den_eq]; cases ok A t <;> simp

theorem rel_uint {A : Env} {w : Width} {n k : Nat} {t : Tm (.bv k)} :
    Rel A (.uint w n) ⟨.bv k, t⟩ ↔ ∃ X, den A t = some X ∧ k = w.bits ∧ X.toNat = n := by
  simp only [Rel, denK]
  rw [den_eq]; cases ok A t <;> simp [eq_comm]

theorem rel_uint_bool {A : Env} {w : Width} {n : Nat} {t : Tm .bool} : ¬ Rel A (.uint w n) ⟨.bool, t⟩ := by
  simp only [Rel, denK]
  rw [den_eq]; cases ok A t <;> simp

theorem kOk_bool {A : Env} {t : Tm .bool} : kOk A ⟨.bool, t⟩ = (den A t).isSome := rfl

/-- An operation's result and its evaluation agree. -/
def OutV (A : Env) (r : R Value) (k : KT) : Prop :=
  match r with
  | .ok v => Rel A v k
  | .trap => kOk A k = false
  | .err => True

/-- The result of `binop` on Booleans. -/
theorem binop_bool_ok {op : BinOp} {xa xb : Tm .bool} {k : KT} {s s' : St}
    (h : binop op ⟨.bool, xa⟩ ⟨.bool, xb⟩ s = .ok (k, s')) (hop : op ≠ .and ∧ op ≠ .or) :
    s' = s ∧ ∀ A, (kOk A k = true → kOk A ⟨.bool, xa⟩ = true ∧ kOk A ⟨.bool, xb⟩ = true) ∧
      ∀ bx by_, den A xa = some bx → den A xb = some by_ →
        OutV A (CoreSem.evalBin op (.bool bx) (.bool by_)) k := by
  unfold binop at h
  obtain ⟨x, s1, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, hx⟩ := asBool_ok h1
  obtain ⟨y, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨rfl, hy⟩ := asBool_ok h3
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hx hy
  subst hx hy
  cases op <;> simp only at h4 <;> first
    | exact absurd h4 refuse_ne
    | (obtain ⟨rfl, rfl⟩ := pure_ok h4
       refine ⟨rfl, fun A => ⟨?_, ?_⟩⟩
       · simp only [kOk, den]
         rw [den_eq A xa, den_eq A xb]
         cases ok A xa <;> cases ok A xb <;> simp
       · intro bx by_ hx hy
         simp [OutV, CoreSem.evalBin, rel_bool, den, hx, hy]
         try (cases bx <;> cases by_ <;> rfl))
    | (simp at hop; done)

@[simp] theorem OutV_ok {A : Env} {v : Value} {k : KT} : OutV A (.ok v) k = Rel A v k := rfl
@[simp] theorem OutV_trap {A : Env} {k : KT} : OutV A .trap k = (kOk A k = false) := rfl
@[simp] theorem OutV_err {A : Env} {k : KT} : OutV A .err k = True := rfl
theorem OutV_ite {A : Env} {c : Prop} [Decidable c] {r1 r2 : R Value} {k : KT} :
    OutV A (if c then r1 else r2) k = if c then OutV A r1 k else OutV A r2 k := by
  split <;> rfl

theorem Width.bne_self (w : Width) : (w != w) = false := by cases w <;> rfl

/-! ### Words as numbers -/

theorem bv_add_ult {w : Nat} (X Y : BitVec w) : (X + Y).ult X = !(decide (X.toNat + Y.toNat < 2 ^ w)) := by
  have := X.isLt; have := Y.isLt
  simp only [BitVec.ult, BitVec.toNat_add]
  by_cases h : X.toNat + Y.toNat < 2 ^ w
  · simp only [Nat.mod_eq_of_lt h]; simp [h]
  · have he : (X.toNat + Y.toNat) % 2 ^ w = X.toNat + Y.toNat - 2 ^ w := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [he]; simp [h]; omega
theorem bv_add_toNat {w : Nat} {X Y : BitVec w} (h : X.toNat + Y.toNat < 2 ^ w) :
    (X + Y).toNat = X.toNat + Y.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
theorem bv_sub_toNat {w : Nat} {X Y : BitVec w} (h : Y.toNat ≤ X.toNat) :
    (X - Y).toNat = X.toNat - Y.toNat := by
  have := X.isLt; have := Y.isLt
  rw [BitVec.toNat_sub, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
theorem bv_sub_wrap {w : Nat} (X Y : BitVec w) :
    (X - Y).toNat = (X.toNat + 2 ^ w - Y.toNat) % 2 ^ w := by
  have := Y.isLt
  rw [BitVec.toNat_sub]; congr 1; omega
theorem bv_mul_hi {w : Nat} (X Y : BitVec w) :
    (BitVec.extractLsb' w w (BitVec.setWidth (2 * w) X * BitVec.setWidth (2 * w) Y) == 0#w) =
      decide (X.toNat * Y.toNat < 2 ^ w) := by
  have hx := X.isLt; have hy := Y.isLt
  have hm : X.toNat * Y.toNat < 2 ^ (2 * w) := by
    rw [show 2 * w = w + w by omega, Nat.pow_add]; exact Nat.mul_lt_mul'' hx hy
  have h2 : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide) (by omega)
  have he : (BitVec.extractLsb' w w (BitVec.setWidth (2 * w) X * BitVec.setWidth (2 * w) Y)).toNat
      = X.toNat * Y.toNat / 2 ^ w := by
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_mul, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega : X.toNat < 2 ^ (2*w)), Nat.mod_eq_of_lt (by omega : Y.toNat < 2 ^ (2*w)), Nat.mod_eq_of_lt hm, Nat.shiftRight_eq_div_pow]
    apply Nat.mod_eq_of_lt
    exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, show w + w = 2 * w by omega]; exact hm)
  rw [Bool.eq_iff_iff, beq_iff_eq, BitVec.toNat_eq, he, decide_eq_true_iff]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod]
  constructor
  · intro h; exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos w)).mp h
  · intro h; exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos w)).mpr h
theorem bv_mul_toNat {w : Nat} {X Y : BitVec w} (h : X.toNat * Y.toNat < 2 ^ w) :
    (X * Y).toNat = X.toNat * Y.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]
theorem bv_eq_zero {w : Nat} (Y : BitVec w) : (Y == 0#w) = decide (Y.toNat = 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, BitVec.toNat_eq]; simp
theorem bv_ult_w {w : Nat} (Y : BitVec w) : Y.ult (BitVec.ofNat w w) = decide (Y.toNat < w) := by
  have : w < 2 ^ w := Nat.lt_two_pow_self
  simp [BitVec.ult, Nat.mod_eq_of_lt this]
theorem bv_beq {w : Nat} (X Y : BitVec w) : (X == Y) = (X.toNat == Y.toNat) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, BitVec.toNat_eq]

theorem den_some_toNat {A : Env} {t : Tm (.bv w)} {X : BitVec w} (h : den A t = some X) :
    X.toNat < 2 ^ w := X.isLt

/-- The result of `binop` on words. -/
theorem binop_bv_ok {op : BinOp} {w : Nat} {xa : Tm (.bv w)} {b k : KT} {s s' : St}
    (h : binop op ⟨.bv w, xa⟩ b s = .ok (k, s')) :
    ∃ xb, b = ⟨.bv w, xb⟩ ∧ s' = s ∧ ∀ A,
      (kOk A k = true → kOk A ⟨.bv w, xa⟩ = true ∧ kOk A ⟨.bv w, xb⟩ = true) ∧
      ∀ (wd : Width) X Y, wd.bits = w → den A xa = some X → den A xb = some Y →
        OutV A (CoreSem.evalBin op (.uint wd X.toNat) (.uint wd Y.toNat)) k := by
  unfold binop at h
  obtain ⟨x, s1, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, hx⟩ := asBV_ok h1
  obtain ⟨y, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨rfl, hy⟩ := asBV_ok h3
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hx
  subst hx hy
  refine ⟨y, rfl, ?_⟩
  cases op <;> simp only at h4 <;> first
    | exact absurd h4 refuse_ne
    | (obtain ⟨rfl, rfl⟩ := pure_ok h4
       refine ⟨rfl, fun A => ⟨?_, ?_⟩⟩
       · intro hk
         simp only [kOk, den_eq] at hk ⊢
         simp_all [Kernel.ok]
       · intro wd X Y hw hX hY
         subst hw
         have hXl := X.isLt; have hYl := Y.isLt
         simp only [CoreSem.evalBin, Width.bne_self, Bool.false_eq_true, ite_false]
         simp only [OutV_ite, OutV_ok, OutV_trap, OutV_err, rel_uint, rel_bool, kOk]
         simp only [den, hX, hY, BOp.eval, COp.eval, Option.bind_eq_bind, Option.bind_some,
           Option.pure_def]
         have hXl := X.isLt; have hYl := Y.isLt
         try simp only [bv_mul_hi]
         try simp only [bv_add_ult, bv_eq_zero, bv_ult_w, bv_beq,
           BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
         all_goals first
           | (split <;> rename_i hc <;>
               simp_all [bv_add_toNat, bv_sub_toNat, bv_mul_toNat, BitVec.ult, BitVec.ule,
                 Nat.mod_eq_of_lt] <;> omega)
           | (simp_all [bv_sub_wrap, BitVec.ult, BitVec.ule, Nat.mod_eq_of_lt] <;> omega)
           | (simp_all [BitVec.ult, BitVec.ule]; done)
           | exact ⟨_, rfl, trivial, bv_sub_wrap X Y⟩
           | rfl
           | (split <;> rename_i hc
              · have : ¬ (X.toNat < Y.toNat) := by omega
                simp only [BitVec.ult, this, decide_false, Bool.not_false, ite_true,
                  Option.some.injEq, exists_eq_left', true_and]
                exact bv_sub_toNat hc
              · have : X.toNat < Y.toNat := by omega
                simp [BitVec.ult, this])
           | (split <;> rename_i hc <;>
              simp only [hc, decide_true, decide_false, ite_true, ite_false, Option.some.injEq,
                exists_eq_left', true_and, Option.isSome_none, Bool.false_eq_true] <;>
              exact bv_mul_toNat hc))

theorem Width.bits_inj {a b : Width} (h : a.bits = b.bits) : a = b := by
  cases a <;> cases b <;> simp_all [Width.bits]

theorem evalBin_unit_l {op : BinOp} {y : Value} : CoreSem.evalBin op .unit y = .err := by
  cases y <;> rfl

theorem evalBin_unit_r {op : BinOp} {x : Value} : CoreSem.evalBin op x .unit = .err := by
  cases x <;> rfl

/-- `binop`: strict in both operands, and the value `evalBin` gives. -/
theorem binop_ok {op : BinOp} {a b k : KT} {s s' : St} (h : binop op a b s = .ok (k, s'))
    (hop : op ≠ .and ∧ op ≠ .or) :
    s' = s ∧ ∀ A, (kOk A k = true → kOk A a = true ∧ kOk A b = true) ∧
      ∀ x y, Rel A x a → Rel A y b → OutV A (CoreSem.evalBin op x y) k := by
  obtain ⟨ta, xa⟩ := a
  cases ta with
  | bool =>
    have hb : ∃ xb, b = ⟨.bool, xb⟩ := by
      unfold binop at h
      obtain ⟨_, _, _, h2⟩ := bind_ok h
      obtain ⟨y, _, h3, _⟩ := bind_ok h2
      exact ⟨y, (asBool_ok h3).2⟩
    obtain ⟨xb, rfl⟩ := hb
    obtain ⟨rfl, hs⟩ := binop_bool_ok h hop
    refine ⟨rfl, fun A => ⟨(hs A).1, fun x y hx hy => ?_⟩⟩
    cases x with
    | unit => simp only [evalBin_unit_l, OutV_err]
    | bool bx =>
      cases y with
      | unit => simp only [evalBin_unit_r, OutV_err]
      | bool by_ => exact (hs A).2 _ _ (rel_bool.1 hx) (rel_bool.1 hy)
      | uint _ _ => exact absurd hy rel_uint_bool
      | _ => exact hy.elim
    | uint _ _ => exact absurd hx rel_uint_bool
    | _ => exact hx.elim
  | bv w =>
    obtain ⟨xb, rfl, rfl, hs⟩ := binop_bv_ok h
    refine ⟨rfl, fun A => ⟨(hs A).1, fun x y hx hy => ?_⟩⟩
    cases x with
    | unit => simp only [evalBin_unit_l, OutV_err]
    | bool _ => exact absurd hx rel_bool_bv
    | uint wd n =>
      obtain ⟨X, hX, hw, rfl⟩ := rel_uint.1 hx
      cases y with
      | unit => simp only [evalBin_unit_r, OutV_err]
      | bool _ => exact absurd hy rel_bool_bv
      | uint wd' n' =>
        obtain ⟨Y, hY, hw', rfl⟩ := rel_uint.1 hy
        have := Width.bits_inj (hw.symm.trans hw')
        subst this
        exact (hs A).2 wd X Y hw.symm hX hY
      | _ => exact hy.elim
    | _ => exact hx.elim

/-- `Sat` of an earlier state, from `Sat` of a later one. -/
macro "sat" : tactic => `(tactic| first
  | assumption
  | solve_by_elim (maxDepth := 8) [Ext.sat])

/-! ## Operations on structured values -/

theorem vrel_congr {A : Env} {v : Value} {k k' : KVal} (h : denV A k = denV A k') (hv : VRel A v k) :
    VRel A v k' := by
  unfold VRel at hv ⊢; rw [← h]; exact hv

/-- A step and the index it is. -/
def StepRel (A : Env) : Step → Nat → Prop
  | .at i, k => i = k
  | .idx _ t, k => ∃ X, den A t = some X ∧ X.toNat = k

theorem den_eqLit {A : Env} {w : Nat} {t : Tm (.bv w)} {X : BitVec w} {j : Nat}
    (h : den A t = some X) (hj : j < 2 ^ w) :
    den A (.cmp .eq t (.lit w j)) = some (decide (X.toNat = j)) := by
  simp only [den, h, COp.eval, Option.bind_eq_bind, Option.bind_some, Option.pure_def, bv_beq,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj, Option.some.injEq]
  rw [Bool.eq_iff_iff]; simp

theorem pick_ok {w : Nat} {t : Tm (.bv w)} : ∀ {ks : List KVal} {j : Nat} {k : KVal} {s s' : St},
    pick t j ks s = .ok (k, s') → s' = s ∧ ∀ A X, den A t = some X → ∀ vs, Forall2 (VRel A) vs ks →
      ∀ i x, X.toNat = j + i → vs[i]? = some x → VRel A x k
  | [], j, k, s, s', h => by simp only [pick] at h; exact absurd h refuse_ne
  | [k0], j, k, s, s', h => by
    simp only [pick] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨rfl, fun A X hX vs hvs i x hi hx => ?_⟩
    match vs, hvs, i, hx with
    | [v], ⟨hv, _⟩, 0, hx => simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; exact hx ▸ hv
    | [v], _, i + 1, hx => simp at hx
  | k0 :: k1 :: ks, j, k, s, s', h => by
    simp only [pick] at h
    obtain ⟨r, s1, h1, h2⟩ := bind_ok h
    obtain ⟨rfl, hr⟩ := pick_ok (ks := k1 :: ks) h1
    obtain ⟨rfl, hk⟩ := mkIteV_ok h2
    refine ⟨rfl, fun A X hX vs hvs i x hi hx => ?_⟩
    have hlt := X.isLt
    have hc := den_eqLit hX (show j < 2 ^ w by omega)
    have hk := hk A _ hc
    match vs, hvs, i, hx with
    | v :: vs, ⟨hv, _⟩, 0, hx =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx
      have : X.toNat = j := by omega
      simp only [this, decide_true, ite_true] at hk
      exact vrel_congr hk.symm hv
    | v :: vs, ⟨_, hrest⟩, i + 1, hx =>
      simp only [List.getElem?_cons_succ] at hx
      have : ¬ X.toNat = j := by omega
      simp only [this, decide_false, Bool.false_eq_true, ite_false] at hk
      exact vrel_congr hk.symm (hr A X hX vs hrest i x (by omega) hx)

theorem getStep_ok {v k : KVal} {st : Step} {s s' : St} (h : getStep v st s = .ok (k, s')) :
    s' = s ∧ ∀ A w vs i x, StepRel A st i → VRel A w v → CoreSem.kids? w = some vs →
      vs[i]? = some x → VRel A x k := by
  cases st with
  | «at» i0 =>
    simp only [getStep] at h
    obtain ⟨ks, s1, h1, h2⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := kidsOf_ok h1
    cases hk : ks[i0]? with
    | none => simp only [hk] at h2; exact absurd h2 throw_ne
    | some k0 =>
      simp only [hk] at h2
      obtain ⟨rfl, rfl⟩ := pure_ok h2
      refine ⟨rfl, fun A w vs i x hi hw hvs hx => ?_⟩
      obtain ⟨vs', e1, hr⟩ := VRel_agg.1 hw
      rw [hvs] at e1; cases e1
      cases (show i0 = i from hi)
      exact hr.get hx hk
  | idx w0 t =>
    simp only [getStep] at h
    obtain ⟨ks, s1, h1, h2⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := kidsOf_ok h1
    obtain ⟨rfl, hp⟩ := pick_ok h2
    refine ⟨rfl, fun A w vs i x hi hw hvs hx => ?_⟩
    obtain ⟨vs', e1, hr⟩ := VRel_agg.1 hw
    rw [hvs] at e1; cases e1
    obtain ⟨X, hX, hXi⟩ := hi
    exact hp A X hX vs hr i x (by omega) hx

theorem getAt_ok : ∀ {sts : List Step} {v k : KVal} {s s' : St}, getAt v sts s = .ok (k, s') →
    s' = s ∧ ∀ A w π, Forall2 (StepRel A) sts π → VRel A w v → ∀ x, CoreSem.readAt w π = some x →
      VRel A x k
  | [], v, k, s, s', h => by
    simp only [getAt] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨rfl, fun A w π hπ hw x hx => ?_⟩
    cases π with
    | nil => simp only [CoreSem.readAt, Option.some.injEq] at hx; exact hx ▸ hw
    | cons => exact absurd hπ (by simp [Forall2])
  | st :: sts, v, k, s, s', h => by
    simp only [getAt] at h
    obtain ⟨k1, s1, h1, h2⟩ := bind_ok h
    obtain ⟨rfl, hs⟩ := getStep_ok h1
    obtain ⟨rfl, hr⟩ := getAt_ok h2
    refine ⟨rfl, fun A w π hπ hw x hx => ?_⟩
    cases π with
    | nil => exact absurd hπ (by simp [Forall2])
    | cons i π =>
      simp only [CoreSem.readAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx
      obtain ⟨vs, hvs, y, hy, hx⟩ := hx
      exact hr A y π hπ.2 (hs A w vs i y hπ.1 hw hvs hy) x hx

theorem updAll_ok {w : Nat} {t : Tm (.bv w)} {f : KVal → M KVal}
    (hf : ∀ {k k' s s'}, f k s = .ok (k', s') → s' = s) :
    ∀ {ks ks' : List KVal} {j : Nat} {s s' : St}, updAll t f j ks s = .ok (ks', s') →
    s' = s ∧ ∀ A X, den A t = some X → j + ks.length ≤ 2 ^ w → ∀ vs, Forall2 (VRel A) vs ks →
      (X.toNat < j → Forall2 (VRel A) vs ks') ∧
      ∀ i x y, X.toNat = j + i → vs[i]? = some x →
        (∀ k k' s s', f k s = .ok (k', s') → VRel A x k → VRel A y k') →
        Forall2 (VRel A) (vs.set i y) ks'
  | [], ks', j, s, s', h => by
    simp only [updAll] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨rfl, fun A X hX hb vs hvs => ⟨fun _ => hvs, fun i x y hi hx _ => ?_⟩⟩
    cases vs with
    | nil => simp at hx
    | cons => exact absurd hvs (by simp [Forall2])
  | k :: ks, ks', j, s, s', h => by
    simp only [updAll] at h
    obtain ⟨u, s1, h1, h2⟩ := bind_ok h
    obtain ⟨k', s2, h3, h4⟩ := bind_ok h2
    obtain ⟨r, s3, h5, h6⟩ := bind_ok h4
    obtain ⟨rfl, rfl⟩ := pure_ok h6
    obtain rfl := hf h1
    obtain ⟨rfl, hk⟩ := mkIteV_ok h3
    obtain ⟨rfl, hr⟩ := updAll_ok hf h5
    refine ⟨rfl, fun A X hX hb vs hvs => ?_⟩
    simp only [List.length_cons] at hb
    have hc := den_eqLit hX (show j < 2 ^ w by omega)
    have hk := hk A _ hc
    cases vs with
    | nil => exact absurd hvs (by simp [Forall2])
    | cons v vs =>
    obtain ⟨hv, hvs⟩ := hvs
    obtain ⟨hr1, hr2⟩ := hr A X hX (by omega) vs hvs
    refine ⟨fun hlt => ?_, fun i x y hi hx hy => ?_⟩
    · have : ¬ X.toNat = j := by omega
      simp only [this, decide_false, Bool.false_eq_true, ite_false] at hk
      exact ⟨vrel_congr hk.symm hv, hr1 (by omega)⟩
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx
        have : X.toNat = j := by omega
        simp only [this, decide_true, ite_true] at hk
        exact ⟨vrel_congr hk.symm (hy _ _ _ _ h1 hv), hr1 (by omega)⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at hx
        have : ¬ X.toNat = j := by omega
        simp only [this, decide_false, Bool.false_eq_true, ite_false] at hk
        exact ⟨vrel_congr hk.symm hv, hr2 i x y (by omega) hx hy⟩

theorem kids_withKids {v : Value} {vs us : List Value} (h : CoreSem.kids? v = some vs) :
    CoreSem.kids? (CoreSem.withKids v us) = some us := by
  cases v <;> simp_all [CoreSem.kids?, CoreSem.withKids]

theorem putAt_ok : ∀ {sts : List Step} {u v k : KVal} {s s' : St}, putAt sts u v s = .ok (k, s') →
    s' = s ∧ ∀ A w π uv y, Forall2 (StepRel A) sts π → VRel A w v → VRel A uv u →
      CoreSem.writeAt w π uv = some y → VRel A y k
  | [], u, v, k, s, s', h => by
    simp only [putAt] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨rfl, fun A w π uv y hπ hw hu hy => ?_⟩
    cases π with
    | nil => simp only [CoreSem.writeAt, Option.some.injEq] at hy; exact hy ▸ hu
    | cons => exact absurd hπ (by simp [Forall2])
  | .at i0 :: sts, u, v, k, s, s', h => by
    simp only [putAt] at h
    obtain ⟨ks, s1, h1, h2⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := kidsOf_ok h1
    cases hk : ks[i0]? with
    | none => simp only [hk] at h2; exact absurd h2 throw_ne
    | some k0 =>
    simp only [hk] at h2
    obtain ⟨k', s2, h3, h4⟩ := bind_ok h2
    obtain ⟨rfl, hp⟩ := putAt_ok h3
    obtain ⟨rfl, rfl⟩ := pure_ok h4
    refine ⟨rfl, fun A w π uv y hπ hw hu hy => ?_⟩
    cases π with
    | nil => exact absurd hπ (by simp [Forall2])
    | cons i π =>
    cases (show i0 = i from hπ.1)
    simp only [CoreSem.writeAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hy
    obtain ⟨vs, hvs, x, hx, z, hz, rfl⟩ := hy
    obtain ⟨vs', e1, hr⟩ := VRel_agg.1 hw
    rw [hvs] at e1; cases e1
    exact VRel_agg.2 ⟨_, kids_withKids hvs, hr.set (hp A x π uv z hπ.2 (hr.get hx hk) hu hz)⟩
  | .idx w0 t :: sts, u, v, k, s, s', h => by
    simp only [putAt] at h
    obtain ⟨ks, s1, h1, h2⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := kidsOf_ok h1
    split at h2
    · exact absurd h2 refuse_bind_ne
    rename_i hlen
    obtain ⟨ks', h3, rfl⟩ := map_ok h2
    obtain ⟨rfl, hr⟩ := updAll_ok (fun h => (putAt_ok h).1) h3
    refine ⟨rfl, fun A w π uv y hπ hw hu hy => ?_⟩
    cases π with
    | nil => exact absurd hπ (by simp [Forall2])
    | cons i π =>
    obtain ⟨⟨X, hX, hXi⟩, hπ⟩ := hπ
    simp only [CoreSem.writeAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hy
    obtain ⟨vs, hvs, x, hx, z, hz, rfl⟩ := hy
    obtain ⟨vs', e1, hrel⟩ := VRel_agg.1 hw
    rw [hvs] at e1; cases e1
    exact VRel_agg.2 ⟨_, kids_withKids hvs, (hr A X hX (by omega) vs hrel).2 i x z (by omega) hx
      (fun k k' s s' h hk => (putAt_ok h).2 A x π uv z hπ hk hu hz)⟩

theorem litIdx_ok {w : Nat} {t : Tm (.bv w)} {i : Nat} (h : litIdx? t = some i) {A : Env}
    {X : BitVec w} (hX : den A t = some X) : X.toNat = i := by
  unfold litIdx? at h
  split at h
  · simp only [Option.some.injEq] at h
    simp only [den, Option.some.injEq] at hX
    subst hX h; simp
  · simp at h

theorem idxStep_ok {k : KT} {n : Nat} {checked : Bool} {st : Step} {s s' : St}
    (h : idxStep k n checked s = .ok (st, s')) :
    s'.env = s.env ∧ Ext s s' ∧ ∀ A, (effOk A s' → effOk A s ∧ kOk A k = true) ∧
      ∀ wd j, Rel A (.uint wd j) k → effOk A s →
        (j < n → effOk A s' ∧ StepRel A st j) ∧ (checked = true → ¬ j < n → ¬ effOk A s') := by
  unfold idxStep at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  obtain ⟨renv, rext, reff⟩ := record_ok h1
  obtain ⟨ty, t⟩ := k
  cases ty with
  | bool => simp only at h2; exact absurd h2 throw_ne
  | bv w =>
  simp only at h2
  split at h2
  · exact absurd h2 refuse_bind_ne
  rename_i hn
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt, Nat.not_le] at hn
  have hc : (∃ i, litIdx? t = some i ∧ i < n ∧ (pure (.at i) : M Step) s1 = .ok (st, s')) ∨
      (do
        if checked then
          pushEff ⟨.bool, .assert (.cmp .ult (clean t) (.lit w n)) (.blit true)⟩
        pure (.idx w (clean t)) : M Step) s1 = .ok (st, s') := by
    revert h2
    cases litIdx? t with
    | none => intro h2; exact .inr h2
    | some i =>
      by_cases hi : i < n
      · simp only [hi, ite_true]; intro h2; exact .inl ⟨i, rfl, hi, h2⟩
      · simp only [hi, ite_false]; intro h2; exact .inr h2
  clear h2
  rcases hc with ⟨i, hl, hi, h2⟩ | h2
  · obtain ⟨rfl, rfl⟩ := pure_ok h2
    have hlit : litIdx? t = some i ∧ i < n := ⟨hl, hi⟩
    refine ⟨renv, rext, fun A => ⟨(reff A).1, fun wd j hj hok => ?_⟩⟩
    obtain ⟨X, hX, -, rfl⟩ := rel_uint.1 hj
    have := litIdx_ok hlit.1 hX
    exact ⟨fun _ => ⟨(reff A).2 ⟨hok, hj.ok⟩, this.symm⟩, fun _ hj' => absurd (this ▸ hlit.2) hj'⟩
  · have hst : st = .idx w (clean t) ∧ s'.env = s1.env ∧ Ext s1 s' ∧
        ∀ A, effOk A s' ↔ effOk A s1 ∧ (checked = true →
          kOk A ⟨.bool, .assert (.cmp .ult (clean t) (.lit w n)) (.blit true)⟩ = true) := by
      cases checked with
      | true =>
        simp only [ite_true] at h2
        obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
        obtain rfl := pushEff_ok h3
        obtain ⟨rfl, rfl⟩ := pure_ok h4
        exact ⟨rfl, rfl, .same _ (Array.toList_push ..) rfl, fun A => by
          simp only [effOk, allOk_push, Bool.and_eq_true, forall_const]⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h2
        obtain ⟨rfl, rfl⟩ := pure_ok h2
        exact ⟨rfl, rfl, Ext.refl _, fun A => ⟨fun h => ⟨h, fun h => nomatch h⟩, fun h => h.1⟩⟩
    obtain ⟨rfl, e1, e2, e3⟩ := hst
    refine ⟨e1.trans renv, rext.trans e2, fun A => ⟨fun h => (reff A).1 ((e3 A).1 h).1,
      fun wd j hj hok => ?_⟩⟩
    obtain ⟨X, hX, -, rfl⟩ := rel_uint.1 hj
    have hc := den_clean_some hX
    have hd : kOk A ⟨.bool, .assert (.cmp .ult (clean t) (.lit w n)) (.blit true)⟩ =
        decide (X.toNat < n) := by
      simp only [kOk, den, hc, COp.eval, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn.2]
      by_cases hx : X.toNat < n <;> simp [hx]
    have e3 := e3 A
    rw [hd] at e3
    refine ⟨fun hlt => ⟨e3.2 ⟨(reff A).2 ⟨hok, hj.ok⟩, fun _ => by simpa using hlt⟩, X, hc, rfl⟩,
      fun hch hlt hk => hlt (by simpa using (e3.1 hk).2 hch)⟩

theorem packVals_ok : ∀ {vs : List (Option KVal)} {ks : List KVal} {s s' : St},
    packVals vs s = .ok (ks, s') → s'.env = s.env ∧ Ext s s' ∧
      ∀ A, (effOk A s' ↔ effOk A s ∧ vs.all (rOk A) = true) ∧
        ∀ us, Forall2 (RelO A) us vs → Forall2 (VRel A) us ks
  | [], ks, s, s', h => by
    simp only [packVals] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨rfl, Ext.refl _, fun A => ⟨by simp, fun us hus => ?_⟩⟩
    cases us with
    | nil => trivial
    | cons => exact absurd hus (by simp [Forall2])
  | none :: _, ks, s, s', h => by simp only [packVals] at h; exact absurd h refuse_ne
  | some v :: vs, ks, s, s', h => by
    simp only [packVals] at h
    obtain ⟨_, s1, h1, h2⟩ := bind_ok h
    obtain ⟨r, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨rfl, rfl⟩ := pure_ok h4
    obtain ⟨a1, a2, a3⟩ := recordV_ok h1
    obtain ⟨b1, b2, b3⟩ := packVals_ok h3
    refine ⟨b1.trans a1, a2.trans b2, fun A => ⟨?_, fun us hus => ?_⟩⟩
    · rw [(b3 A).1, a3 A]; simp only [List.all_cons, rOk, Bool.and_eq_true, and_assoc]
    · cases us with
      | nil => exact absurd hus (by simp [Forall2])
      | cons u us => exact ⟨VRel.clean hus.1, (b3 A).2 us hus.2⟩

theorem rOk_all {A : Env} : ∀ {us : List Value} {vs : List (Option KVal)}, Forall2 (RelO A) us vs →
    vs.all (rOk A) = true
  | [], [], _ => rfl
  | _ :: _, none :: vs, h => by simp only [List.all_cons, rOk, Bool.true_and]; exact rOk_all h.2
  | _ :: _, some v :: vs, h => by
    simp only [List.all_cons, rOk, Bool.and_eq_true]; exact ⟨VRel.ok h.1, rOk_all h.2⟩
  | [], _ :: _, h => absurd h (by simp [Forall2])
  | _ :: _, [], h => absurd h (by simp [Forall2])

theorem bindVars_ok : ∀ {ns : List (Option String × Core.Ty)} {ks : List KVal} {s s' : St} {u : Unit},
    bindVars ns ks s = .ok (u, s') → s'.eff = s.eff ∧ s'.defs = s.defs ∧ ∀ A ρ vs, Forall2 (VRel A) vs ks →
      EnvRel A ρ s.env → EnvRel A (CoreSem.setVars ρ ns vs) s'.env
  | [], [], s, s', u, h => by
    simp only [bindVars] at h
    obtain ⟨-, rfl⟩ := pure_ok h
    exact ⟨rfl, rfl, fun A ρ vs _ hρ => by simpa [CoreSem.setVars] using hρ⟩
  | (some x, t) :: ns, k :: ks, s, s', u, h => by
    simp only [bindVars] at h
    obtain ⟨_, s1, h1, h2⟩ := bind_ok h
    have := bindVar_ok h1; subst this
    obtain ⟨e1, e2, hr⟩ := bindVars_ok h2
    refine ⟨e1, e2, fun A ρ vs hvs hρ => ?_⟩
    cases vs with
    | nil => exact absurd hvs (by simp [Forall2])
    | cons v vs => simp only [CoreSem.setVars]; exact hr A _ vs hvs.2 (hρ.set hvs.1)
  | (none, t) :: ns, k :: ks, s, s', u, h => by
    simp only [bindVars] at h
    obtain ⟨e1, e2, hr⟩ := bindVars_ok h
    refine ⟨e1, e2, fun A ρ vs hvs hρ => ?_⟩
    cases vs with
    | nil => exact absurd hvs (by simp [Forall2])
    | cons v vs => simp only [CoreSem.setVars]; exact hr A _ vs hvs.2 hρ
  | [], _ :: _, _, _, _, h => by simp only [bindVars] at h; exact absurd h throw_ne
  | (some _, _) :: _, [], _, _, _, h => by simp only [bindVars] at h; exact absurd h throw_ne
  | (none, _) :: _, [], _, _, _, h => by simp only [bindVars] at h; exact absurd h throw_ne

mutual
theorem shapeOf_ok {cx : Ctx} : ∀ {n : Nat} {t : Core.Ty} {r : Shape} {s s' : St},
    shapeOf cx n t s = .ok (r, s') → s' = s
  | n, t, r, s, s', h => by
    cases t <;> cases n <;> simp only [shapeOf] at h <;>
      first
      | exact (pure_ok h).2
      | exact absurd h refuse_ne
      | skip
    · rename_i e k n
      obtain ⟨_, s1, h1, h2⟩ := bind_ok h
      obtain rfl := needAggs_ok h1
      split at h2
      · exact absurd h2 refuse_bind_ne
      obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
      obtain rfl := shapeOf_ok h3
      exact (pure_ok h4).2
    · rename_i r0 n
      obtain ⟨_, s1, h1, h2⟩ := bind_ok h
      obtain rfl := needAggs_ok h1
      cases hd : cx.prog.findData? r0 with
      | none => simp only [hd] at h2; exact absurd h2 refuse_ne
      | some d =>
        simp only [hd] at h2
        split at h2
        · exact absurd h2 refuse_bind_ne
        obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
        obtain rfl := shapesOf_ok h3
        exact (pure_ok h4).2
    · obtain ⟨_, s1, h1, h2⟩ := bind_ok h
      obtain rfl := needAggs_ok h1
      obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
      obtain rfl := shapesOf_ok h3
      exact (pure_ok h4).2

theorem shapesOf_ok {cx : Ctx} : ∀ {n : Nat} {ts : List Core.Ty} {r : List Shape} {s s' : St},
    shapesOf cx n ts s = .ok (r, s') → s' = s
  | 0, _, _, _, _, h => by simp only [shapesOf] at h; exact absurd h refuse_ne
  | _ + 1, [], _, _, _, h => by simp only [shapesOf] at h; exact (pure_ok h).2
  | n + 1, t :: ts, _, _, _, h => by
    simp only [shapesOf] at h
    obtain ⟨_, s1, h1, h2⟩ := bind_ok h
    obtain rfl := shapeOf_ok h1
    obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
    obtain rfl := shapesOf_ok h3
    exact (pure_ok h4).2
end


/-! ## The statements, one per function of the translation -/

open CoreSem in
/-- A list of expressions' translations and their evaluation agree. -/
def OutEs (A : Env) (res : R (List Value × VEnv)) (s : St) (rs : List (Option KVal)) : Prop :=
  match res with
  | .ok (vs, ρ') => effOk A s ∧ Forall2 (RelO A) vs rs ∧ EnvRel A ρ' s.env
  | .trap => ¬ (effOk A s ∧ rs.all (rOk A) = true)
  | .err => True

/-- Call arguments: every trap is an effect. -/
def OutA (A : Env) (res : R (List Value × VEnv)) (s : St) (ks : List KVal) : Prop :=
  match res with
  | .ok (vs, ρ') => effOk A s ∧ Forall2 (VRel A) vs ks ∧ EnvRel A ρ' s.env
  | .trap => ¬ effOk A s
  | .err => True

/-- The evaluation of a call: arguments, then the callee. -/
def callE (m : Nat) (p : Program) (ρ : VEnv) (f : String) (args : List CallArg) :
    R (Value × VEnv) := do
  let (vs, ρ1) ← CoreSem.evalArgs m p ρ args
  let v ← CoreSem.callFn m p f vs
  pure (v, ρ1)

def PE (n : Nat) : Prop := ∀ (cx : Ctx) (e : Expr) (s s' : St) (r : Option KVal),
  expr n cx e s = .ok (r, s') → Ext s s' ∧ ∀ A ρ m, Sat A s' → EnvRel A ρ s.env → effOk A s →
    OutE A (CoreSem.eval m cx.prog ρ e) s' r

def PEC (n : Nat) : Prop := ∀ (cx : Ctx) (e : Expr) (s s' : St) (r : Option KVal),
  exprC n cx e s = .ok (r, s') → Ext s s' ∧ ∀ A ρ m, Sat A s' → EnvRel A ρ s.env → effOk A s →
    OutE A (CoreSem.eval m cx.prog ρ e) s' r

def PEs (n : Nat) : Prop := ∀ (cx : Ctx) (es : List Expr) (s s' : St) (rs : List (Option KVal)),
  exprs n cx es s = .ok (rs, s') → Ext s s' ∧ ∀ A ρ m, Sat A s' → EnvRel A ρ s.env → effOk A s →
    OutEs A (CoreSem.evals m cx.prog ρ es) s' rs

def PArgs (n : Nat) : Prop := ∀ (cx : Ctx) (f : String) (args : List CallArg) (s s' : St)
  (ks : List KVal), argVals n cx f args s = .ok (ks, s') → Ext s s' ∧ ∀ A ρ m, Sat A s' → EnvRel A ρ s.env →
    effOk A s → OutA A (CoreSem.evalArgs m cx.prog ρ args) s' ks

def PArg (n : Nat) : Prop := ∀ (cx : Ctx) (f : String) (a : CallArg) (s s' : St)
  (k : KVal), argVal n cx f a s = .ok (k, s') → Ext s s' ∧ ∀ A ρ m, Sat A s' → EnvRel A ρ s.env →
    effOk A s → match CoreSem.evalArg m cx.prog ρ a with
      | .ok (v, ρ1) => effOk A s' ∧ VRel A v k ∧ EnvRel A ρ1 s'.env
      | .trap => ¬ effOk A s'
      | .err => True

def PCall (n : Nat) : Prop := ∀ (cx : Ctx) (f : String) (args : List CallArg) (s s' : St)
  (r : Option KVal), call n cx f args s = .ok (r, s') → Ext s s' ∧ ∀ A ρ m, Sat A s' → EnvRel A ρ s.env →
    effOk A s → OutE A (callE m cx.prog ρ f args) s' r

def PReqs (n : Nat) : Prop := ∀ (cx : Ctx) (rs : List Requires) (s s' : St) (u : Unit),
  reqs n cx rs s = .ok (u, s') → Ext s s' ∧ ∀ A ρ m, Sat A s' → EnvRel A ρ s.env → effOk A s →
    OutS A (CoreSem.checkReqs m cx.prog ρ rs) s'

def PBody (n : Nat) : Prop := ∀ (cx : Ctx) (e : Expr) (s s' : St) (r : Option KVal),
  fnBody n cx e s = .ok (r, s') → Ext s s' ∧ ∀ A ρ m, Sat A s' → EnvRel A ρ s.env → effOk A s →
    OutE A (CoreSem.evalBody m cx.prog ρ e) s' r

def PStmts (n : Nat) : Prop := ∀ (cx : Ctx) (ss : List Stmt) (s s' : St) (u : Unit),
  stmts n cx ss s = .ok (u, s') → Ext s s' ∧ ∀ A ρ m, Sat A s' → EnvRel A ρ s.env → effOk A s →
    OutS A (CoreSem.execs m cx.prog ρ ss) s'

def PStmt (n : Nat) : Prop := ∀ (cx : Ctx) (st : Stmt) (s s' : St) (u : Unit),
  stmt n cx st s = .ok (u, s') → Ext s s' ∧ ∀ A ρ m, Sat A s' → EnvRel A ρ s.env → effOk A s →
    OutS A (CoreSem.exec m cx.prog ρ st) s'

def PUnroll (n : Nat) : Prop := ∀ (cx : Ctx) (x : String) (w : Width) (body : List Stmt)
  (ks : List Nat) (s s' : St) (u : Unit), unroll n cx x w body ks s = .ok (u, s') → Ext s s' ∧
    ∀ A ρ m k hi, ks = List.range' k (hi - k) → hi ≤ 2 ^ w.bits → Sat A s' → EnvRel A ρ s.env → effOk A s →
      OutS A (CoreSem.loop m cx.prog ρ x w body k hi) s'

def PPlace (n : Nat) : Prop := ∀ (cx : Ctx) (pl : Place) (s s' : St) (x : String) (sts : List Step),
  place n cx pl s = .ok ((x, sts), s') → Ext s s' ∧ ∀ A ρ m, Sat A s' → EnvRel A ρ s.env → effOk A s →
    match CoreSem.evalPlace m cx.prog ρ pl with
      | .ok (l, ρ1) => effOk A s' ∧ l.1 = x ∧ Forall2 (StepRel A) sts l.2 ∧ EnvRel A ρ1 s'.env
      | .trap => ¬ effOk A s'
      | .err => True

def PUnrollBrk (n : Nat) : Prop := ∀ (cx : Ctx) (x : String) (w : Width) (pre : List Stmt) (c : Expr)
  (ss : List Stmt) (ks : List Nat) (s s' : St) (u : Unit),
  unrollBrk n cx x w pre c ss ks s = .ok (u, s') → Ext s s' ∧
    ∀ A ρ m k hi, ks = List.range' k (hi - k) → hi ≤ 2 ^ w.bits → Sat A s' → EnvRel A ρ s.env → effOk A s →
      OutS A (CoreSem.loopBrk m cx.prog ρ x w pre c ss k hi) s'

structure All (n : Nat) : Prop where
  e : PE n
  ec : PEC n
  es : PEs n
  args : PArgs n
  arg : PArg n
  call : PCall n
  reqs : PReqs n
  body : PBody n
  stmts : PStmts n
  stmt : PStmt n
  unroll : PUnroll n
  place : PPlace n
  unrollBrk : PUnrollBrk n

theorem tooDeep_ne {α} {s : St} {p : α × St} : ¬ ((tooDeep : M α) s = .ok p) := throw_ne

theorem all_zero : All 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ h; simp only [expr] at h; exact absurd h tooDeep_ne
  · intro _ _ _ _ _ h; simp only [exprC] at h; exact absurd h tooDeep_ne
  · intro _ _ _ _ _ h; simp only [exprs] at h; exact absurd h tooDeep_ne
  · intro _ _ _ _ _ _ h; simp only [argVals] at h; exact absurd h tooDeep_ne
  · intro _ _ _ _ _ _ h; simp only [argVal] at h; exact absurd h tooDeep_ne
  · intro _ _ _ _ _ _ h; simp only [call] at h; exact absurd h tooDeep_ne
  · intro _ _ _ _ _ h; simp only [reqs] at h; exact absurd h tooDeep_ne
  · intro _ _ _ _ _ h; simp only [fnBody] at h; exact absurd h tooDeep_ne
  · intro _ _ _ _ _ h; simp only [stmts] at h; exact absurd h tooDeep_ne
  · intro _ _ _ _ _ h; simp only [stmt] at h; exact absurd h tooDeep_ne
  · intro _ _ _ _ _ _ _ _ h; simp only [unroll] at h; exact absurd h tooDeep_ne
  · intro _ _ _ _ _ _ h; simp only [place] at h; exact absurd h tooDeep_ne
  · intro _ _ _ _ _ _ _ _ _ _ h; simp only [unrollBrk] at h; exact absurd h tooDeep_ne

/-! ## Lists of expressions, statements, requires clauses, unrolled loops -/

theorem pes_succ {n : Nat} (ih : All n) : PEs (n + 1) := by
  intro cx es s s' rs h
  cases es with
  | nil =>
    simp only [exprs] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨Ext.refl _, fun A ρ m hS hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ => exact ⟨hok, trivial, hρ⟩
  | cons e es =>
    simp only [exprs] at h
    obtain ⟨v, s1, h1, h2⟩ := bind_ok h
    obtain ⟨vs, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨e1, ih1⟩ := ih.e cx e s s1 v h1
    obtain ⟨e2, ih2⟩ := ih.es cx es s1 s2 vs h3
    obtain ⟨rfl, rfl⟩ := pure_ok h4
    refine ⟨e1.trans e2, fun A ρ m hS hρ hok => ?_⟩
    cases m with
    | zero => simp [OutEs, CoreSem.evals]
    | succ m =>
      have o1 := ih1 A ρ m (by sat) hρ hok
      simp only [CoreSem.evals]
      cases hv : CoreSem.eval m cx.prog ρ e with
      | err => simp [OutEs]
      | trap =>
        simp only [hv, OutE] at o1
        simp only [CoreSem.trap_bind, OutEs, List.all_cons, Bool.and_eq_true]
        intro ⟨hk, hr, _⟩; exact o1 ⟨e2.effOk hk, hr⟩
      | ok p =>
        obtain ⟨v1, ρ1⟩ := p
        simp only [hv, OutE] at o1
        obtain ⟨hk1, hr1, hρ1⟩ := o1
        have o2 := ih2 A ρ1 m (by sat) hρ1 hk1
        simp only [CoreSem.ok_bind]
        cases hvs : CoreSem.evals m cx.prog ρ1 es with
        | err => simp [OutEs]
        | trap =>
          simp only [hvs, OutEs] at o2
          simp only [CoreSem.trap_bind, OutEs, List.all_cons, Bool.and_eq_true]
          intro ⟨hk, _, hr⟩; exact o2 ⟨hk, hr⟩
        | ok q =>
          obtain ⟨vs1, ρ2⟩ := q
          simp only [hvs, OutEs] at o2
          obtain ⟨hk2, hr2, hρ2⟩ := o2
          simp only [CoreSem.ok_bind, CoreSem.pure_ok, OutEs, Forall2]
          exact ⟨hk2, ⟨hr1, hr2⟩, hρ2⟩

theorem pstmts_succ {n : Nat} (ih : All n) : PStmts (n + 1) := by
  intro cx ss s s' u h
  cases ss with
  | nil =>
    simp only [stmts] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨Ext.refl _, fun A ρ m hS hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ => exact ⟨hok, hρ⟩
  | cons st ss =>
    simp only [stmts] at h
    obtain ⟨_, s1, h1, h2⟩ := bind_ok h
    obtain ⟨e1, ih1⟩ := ih.stmt cx st s s1 () h1
    obtain ⟨e2, ih2⟩ := ih.stmts cx ss s1 s' u h2
    refine ⟨e1.trans e2, fun A ρ m hS hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m =>
      have o1 := ih1 A ρ m (by sat) hρ hok
      simp only [CoreSem.execs]
      cases hv : CoreSem.exec m cx.prog ρ st with
      | err => trivial
      | trap =>
        simp only [hv, OutS] at o1
        simp only [CoreSem.trap_bind, OutS]
        exact fun hk => o1 (e2.effOk hk)
      | ok ρ1 =>
        simp only [hv, OutS] at o1
        exact ih2 A ρ1 m (by sat) o1.2 o1.1

theorem effOk_push {A : Env} {s : St} {k : KT} :
    effOk A { s with eff := s.eff.push k } ↔ effOk A s ∧ kOk A k = true := by
  simp only [effOk, allOk_push, Bool.and_eq_true]

theorem preqs_succ {n : Nat} (ih : All n) : PReqs (n + 1) := by
  intro cx rs s s' u h
  cases rs with
  | nil =>
    simp only [reqs] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨Ext.refl _, fun A ρ m hS hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ => exact ⟨hok, hρ⟩
  | cons r rs =>
    simp only [reqs] at h
    obtain ⟨c?, s1, h1, h2⟩ := bind_ok h
    obtain ⟨e1, ih1⟩ := ih.e cx r.clause s s1 c? h1
    cases c? with
    | none => exact absurd h2 refuse_ne
    | some c =>
    simp only at h2
    replace h2 := scalar_bind h2; obtain ⟨c, rfl, h2⟩ := h2
    obtain ⟨t, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨hs, hc⟩ := asBool_ok h3
    rw [hs] at h4
    subst hc
    obtain ⟨_, s3, h5, h6⟩ := bind_ok h4
    have := pushEff_ok h5; subst this
    obtain ⟨e2, ih2⟩ := ih.reqs cx rs _ s' u h6
    have e12 : Ext s1 { s1 with eff := s1.eff.push ⟨.bool, .assert t (.blit true)⟩ } :=
      .same [⟨.bool, .assert t (.blit true)⟩] (by simp) rfl
    refine ⟨e1.trans (e12.trans e2), fun A ρ m hS hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m =>
      have o1 := ih1 A ρ m ((e12.trans e2).sat hS) hρ hok
      simp only [CoreSem.checkReqs]
      cases hv : CoreSem.eval m cx.prog ρ r.clause with
      | err => trivial
      | trap =>
        simp only [hv, OutE] at o1
        simp only [CoreSem.trap_bind, OutS]
        intro hk
        have hk2 := e2.effOk hk
        rw [effOk_push] at hk2
        apply o1 ⟨hk2.1, ?_⟩
        have := hk2.2
        simp only [kOk, den, rOk, vOk_s] at this ⊢
        revert this; rw [den_eq A t]; cases ok A t <;> simp
      | ok p =>
        obtain ⟨v, ρ1⟩ := p
        simp only [hv, OutE] at o1
        obtain ⟨hk1, hr1, hρ1⟩ := o1
        simp only [CoreSem.ok_bind]
        cases v with
        | bool b =>
          simp only [RelO, VRel_s, rel_bool] at hr1
          cases b with
          | true =>
            simp only
            have hk2 : effOk A { s1 with eff := s1.eff.push ⟨.bool, .assert t (.blit true)⟩ } := by
              rw [effOk_push]; refine ⟨hk1, ?_⟩; simp [kOk, den, hr1]
            exact ih2 A ρ1 m (by sat) hρ1 hk2
          | false =>
            simp only [OutS]
            intro hk
            have hk2 := e2.effOk hk
            rw [effOk_push] at hk2
            have := hk2.2
            simp [kOk, den, hr1] at this
        | _ => trivial

theorem punroll_succ {n : Nat} (ih : All n) : PUnroll (n + 1) := by
  intro cx x w body ks s s' u h
  cases ks with
  | nil =>
    simp only [unroll] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨Ext.refl _, fun A ρ m k hi hks _ hS hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m =>
      have : ¬ k < hi := by
        intro hk; have := hks.symm; rw [List.range'_eq_nil_iff] at this; omega
      simp only [CoreSem.loop, this, ite_false]
      exact ⟨hok, hρ⟩
  | cons k1 ks =>
    simp only [unroll] at h
    obtain ⟨_, s1, h1, h2⟩ := bind_ok h
    have := bindVar_ok h1; subst this
    obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨e1, ih1⟩ := ih.stmts cx body _ s2 () h3
    obtain ⟨e2, ih2⟩ := ih.unroll cx x w body ks s2 s' u h4
    refine ⟨(show Ext s _ from .same [] (by simp) rfl).trans (e1.trans e2), fun A ρ m k hi hks hhi hS hρ hok => ?_⟩
    have hks' := hks.symm
    rw [List.range'_eq_cons_iff] at hks'
    obtain ⟨rfl, hlt0, hks⟩ := hks'
    have hlt : k < hi := by omega
    cases m with
    | zero => trivial
    | succ m =>
      simp only [CoreSem.loop, hlt, ite_true]
      have hρ1 : EnvRel A (CoreSem.setVar ρ x (.uint w k)) ((x, .s (lit w.bits k)) :: s.env.filter (·.1 != x)) :=
        hρ.set (by simp only [VRel_s, Rel]; exact denK_lit A _ _ (by omega))
      have o1 := ih1 A _ m (by sat) hρ1 hok
      cases hv : CoreSem.execs m cx.prog (CoreSem.setVar ρ x (.uint w k)) body with
      | err => trivial
      | trap =>
        simp only [hv, OutS] at o1
        simp only [CoreSem.trap_bind, OutS]
        exact fun hk => o1 (e2.effOk hk)
      | ok ρ1 =>
        simp only [hv, OutS] at o1
        simp only [CoreSem.ok_bind]
        exact ih2 A ρ1 m (k + 1) hi (by rw [hks]; congr 1) hhi (by sat) o1.2 o1.1

/-- Statements, then an expression (a block's body, a function body). -/
theorem stmts_expr {n : Nat} (ih : All n) {cx : Ctx} {ss : List Stmt} {v : Expr} {s s' : St}
    {r : Option KVal} (h : (stmts n cx ss >>= fun _ => expr n cx v) s = .ok (r, s')) :
    Ext s s' ∧ ∀ A ρ m, Sat A s' → EnvRel A ρ s.env → effOk A s →
      OutE A (do let ρ1 ← CoreSem.execs m cx.prog ρ ss; CoreSem.eval m cx.prog ρ1 v) s' r := by
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  obtain ⟨e1, ih1⟩ := ih.stmts cx ss s s1 () h1
  obtain ⟨e2, ih2⟩ := ih.e cx v s1 s' r h2
  refine ⟨e1.trans e2, fun A ρ m hS hρ hok => ?_⟩
  have o1 := ih1 A ρ m (by sat) hρ hok
  cases hv : CoreSem.execs m cx.prog ρ ss with
  | err => trivial
  | trap =>
    simp only [hv, OutS] at o1
    simp only [CoreSem.trap_bind, OutE]
    exact fun ⟨hk, _⟩ => o1 (e2.effOk hk)
  | ok ρ1 =>
    simp only [hv, OutS] at o1
    simp only [CoreSem.ok_bind]
    exact ih2 A ρ1 m (by sat) o1.2 o1.1

theorem pbody_succ {n : Nat} (ih : All n) : PBody (n + 1) := by
  intro cx e s s' r h
  cases e with
  | block ty ss res =>
    simp only [fnBody] at h
    cases hl : CoreSem.lastRet? ss with
    | some v =>
      simp only [hl] at h
      obtain ⟨ex, o⟩ := stmts_expr ih h
      refine ⟨ex, fun A ρ m hS hρ hok => ?_⟩
      cases m with
      | zero => trivial
      | succ m => simp only [CoreSem.evalBody, hl]; exact o A ρ m (by sat) hρ hok
    | none =>
      simp only [hl] at h
      obtain ⟨ex, o⟩ := stmts_expr ih h
      refine ⟨ex, fun A ρ m hS hρ hok => ?_⟩
      cases m with
      | zero => trivial
      | succ m => simp only [CoreSem.evalBody, hl]; exact o A ρ m (by sat) hρ hok
  | _ =>
    simp only [fnBody] at h
    obtain ⟨ex, o⟩ := ih.e cx _ s s' r h
    refine ⟨ex, fun A ρ m hS hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m => simp only [CoreSem.evalBody]; exact o A ρ m (by sat) hρ hok

theorem constValue_rel {v : Value} {k : KT} {s s' : St} (h : constValue v s = .ok (k, s'))
    (hv : CoreSem.scalar v = true) (A : Env) : Rel A v k := by
  obtain ⟨-, h⟩ := constValue_ok h
  rcases h with ⟨b, rfl, rfl⟩ | ⟨w, n, rfl, rfl⟩
  · simp [Rel, denK, den]
  · simp only [CoreSem.scalar, decide_eq_true_eq] at hv
    simp only [Rel]; exact denK_lit A _ _ hv

mutual
theorem constV_ok {cx : Ctx} : ∀ {v : Value} {k : KVal} {s s' : St}, constV cx v s = .ok (k, s') →
    s' = s ∧ (CoreSem.plain v = true → ∀ A, VRel A v k)
  | .bool b, k, s, s', h => by
    simp only [constV] at h
    obtain ⟨x, h1, rfl⟩ := map_ok h
    exact ⟨(constValue_ok h1).1, fun _ A => by rw [VRel_s]; exact constValue_rel h1 rfl A⟩
  | .uint w n, k, s, s', h => by
    simp only [constV] at h
    obtain ⟨x, h1, rfl⟩ := map_ok h
    exact ⟨(constValue_ok h1).1, fun hp A => by
      rw [VRel_s]; exact constValue_rel h1 (by simpa [CoreSem.plain, CoreSem.scalar] using hp) A⟩
  | .array e vs, k, s, s', h => by
    simp only [constV] at h
    obtain ⟨_, s1, h1, h2⟩ := bind_ok h
    obtain rfl := needAggs_ok h1
    split at h2
    · exact absurd h2 refuse_bind_ne
    obtain ⟨ks, h3, rfl⟩ := map_ok h2
    obtain ⟨hs, hr⟩ := constL_ok h3
    exact ⟨hs, fun hp A => VRel_agg.2 ⟨vs, rfl, hr (by simpa [CoreSem.plain] using hp) A⟩⟩
  | .record e vs, k, s, s', h => by
    simp only [constV] at h
    obtain ⟨_, s1, h1, h2⟩ := bind_ok h
    obtain rfl := needAggs_ok h1
    obtain ⟨ks, h3, rfl⟩ := map_ok h2
    obtain ⟨hs, hr⟩ := constL_ok h3
    exact ⟨hs, fun hp A => VRel_agg.2 ⟨vs, rfl, hr (by simpa [CoreSem.plain] using hp) A⟩⟩
  | .tuple vs, k, s, s', h => by
    simp only [constV] at h
    obtain ⟨_, s1, h1, h2⟩ := bind_ok h
    obtain rfl := needAggs_ok h1
    obtain ⟨ks, h3, rfl⟩ := map_ok h2
    obtain ⟨hs, hr⟩ := constL_ok h3
    exact ⟨hs, fun hp A => VRel_agg.2 ⟨vs, rfl, hr (by simpa [CoreSem.plain] using hp) A⟩⟩
  | .sint .., k, s, s', h => by simp only [constV] at h; exact absurd h refuse_ne
  | .float .., k, s, s', h => by simp only [constV] at h; exact absurd h refuse_ne
  | .unit, k, s, s', h => by simp only [constV] at h; exact absurd h refuse_ne
  | .slice .., k, s, s', h => by simp only [constV] at h; exact absurd h refuse_ne
  | .variant .., k, s, s', h => by simp only [constV] at h; exact absurd h refuse_ne
  | .buf .., k, s, s', h => by simp only [constV] at h; exact absurd h refuse_ne
  | .str .., k, s, s', h => by simp only [constV] at h; exact absurd h refuse_ne

theorem constL_ok {cx : Ctx} : ∀ {vs : List Value} {ks : List KVal} {s s' : St},
    constL cx vs s = .ok (ks, s') →
    s' = s ∧ (CoreSem.plains vs = true → ∀ A, Forall2 (VRel A) vs ks)
  | [], ks, s, s', h => by
    simp only [constL] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨rfl, fun _ _ => trivial⟩
  | v :: vs, ks, s, s', h => by
    simp only [constL] at h
    obtain ⟨k, s1, h1, h2⟩ := bind_ok h
    obtain ⟨r, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨rfl, rfl⟩ := pure_ok h4
    obtain ⟨rfl, hk⟩ := constV_ok h1
    obtain ⟨rfl, hr⟩ := constL_ok h3
    refine ⟨rfl, fun hp A => ?_⟩
    simp only [CoreSem.plains, Bool.and_eq_true] at hp
    exact ⟨hk hp.1 A, hr hp.2 A⟩
end

/-- A constant read by `fromCore` and by `CoreSem`. -/
theorem const_ok {cx : Ctx} {x : String} {k : KVal} {s s' : St}
    (h : (match cx.prog.findConst? x with
      | some c => constV cx c.value
      | none => throw s!"kernel translation: unknown constant {x}") s = .ok (k, s')) :
    s' = s ∧ ∀ A, match CoreSem.constVal cx.prog x with
      | .ok v => VRel A v k
      | _ => True := by
  cases hc : cx.prog.findConst? x with
  | none => simp only [hc] at h; exact absurd h throw_ne
  | some c =>
    simp only [hc] at h
    refine ⟨(constV_ok h).1, fun A => ?_⟩
    simp only [CoreSem.constVal, hc]
    by_cases hs : CoreSem.plain c.value = true
    · simp only [hs, ite_true]; exact (constV_ok h).2 hs A
    · simp only [hs]; trivial

theorem constVal_ne_trap {p : Program} {x : String} : CoreSem.constVal p x ≠ .trap := by
  unfold CoreSem.constVal
  split
  · split <;> simp
  · simp

theorem parg_succ {n : Nat} (ih : All n) : PArg (n + 1) := by
  intro cx f a s s' k h
  cases a with
  | val e | refTemp e =>
    simp only [argVal] at h
    obtain ⟨r?, t1, g1, g2⟩ := bind_ok h
    obtain ⟨x1, o1⟩ := ih.e cx e s t1 r? g1
    cases r? with
    | none => exact absurd g2 refuse_ne
    | some v =>
      simp only at g2
      obtain ⟨_, t2, g3, g4⟩ := bind_ok g2
      obtain ⟨rfl, rfl⟩ := pure_ok g4
      obtain ⟨renv, rext, reff⟩ := recordV_ok g3
      refine ⟨x1.trans rext, fun A ρ m hS hρ hok => ?_⟩
      cases m with
      | zero => trivial
      | succ m =>
      simp only [CoreSem.evalArg]
      have o := o1 A ρ m (by sat) hρ hok
      cases hv : CoreSem.eval m cx.prog ρ e with
      | err => trivial
      | trap =>
        simp only [hv, OutE, rOk] at o
        simp only
        rw [reff]; exact o
      | ok p =>
        obtain ⟨v1, ρ1⟩ := p
        simp only [hv, OutE, RelO] at o
        obtain ⟨hk1, hr1, hρ1⟩ := o
        simp only
        refine ⟨(reff A).2 ⟨hk1, hr1.ok⟩, hr1, ?_⟩
        rw [renv]; exact hρ1
  | refMut p => simp only [argVal] at h; exact absurd h refuse_ne
  | ref p =>
    cases p with
    | var ty x mode =>
      simp only [argVal] at h
      split at h
      · obtain ⟨_, _, g, _⟩ := bind_ok h; exact absurd g refuse_ne
      have g4 : lookupVar x s = .ok (k, s') := by
        split at h
        · obtain ⟨_, t2, g3, g4⟩ := bind_ok h
          obtain ⟨rfl, -⟩ := tyOf_ok g3
          exact g4
        · exact h
      obtain ⟨rfl, hl⟩ := lookupVar_ok g4
      refine ⟨Ext.refl _, fun A ρ m hS hρ hok => ?_⟩
      cases m with
      | zero => trivial
      | succ m =>
      simp only [CoreSem.evalArg]
      have := hρ x
      rw [hl] at this
      cases hx : ρ.lookup x with
      | none => simp [hx, ER] at this
      | some v => simp only [hx, ER] at this ⊢; exact ⟨hok, this, hρ⟩
    | const ty x =>
      simp only [argVal] at h
      obtain ⟨rfl, hc⟩ := const_ok h
      refine ⟨Ext.refl _, fun A ρ m hS hρ hok => ?_⟩
      cases m with
      | zero => trivial
      | succ m =>
      simp only [CoreSem.evalArg]
      have := hc A
      cases hv : CoreSem.constVal cx.prog x with
      | ok v => simp only [hv] at this; simp only [CoreSem.ok_bind, CoreSem.pure_ok]; exact ⟨hok, this, hρ⟩
      | trap => exact absurd hv constVal_ne_trap
      | err => simp
    | _ =>
      simp only [argVal] at h
      obtain ⟨⟨x, sts⟩, s1, h1, h2⟩ := bind_ok h
      obtain ⟨x1, o1⟩ := ih.place cx _ s s1 x sts h1
      simp only at h2
      obtain ⟨v, s2, h3, h4⟩ := bind_ok h2
      obtain ⟨rfl, hl⟩ := lookupVar_ok h3
      obtain ⟨r0, s3, h5, h6⟩ := bind_ok h4
      obtain ⟨rfl, hg⟩ := getAt_ok h5
      obtain ⟨ne, nf, nx, nk⟩ := shareTotalV_ok h6
      refine ⟨x1.trans nx, fun A ρ m hS hρ hok => ?_⟩
      cases m with
      | zero => trivial
      | succ m =>
      have o := o1 A ρ m (by sat) hρ hok
      simp only [CoreSem.evalArg]
      revert o
      cases CoreSem.evalPlace m cx.prog ρ _ with
      | err => intro _; trivial
      | trap => intro o; exact fun hk => o (nx.effOk hk)
      | ok q =>
        obtain ⟨l, ρ1⟩ := q
        intro ⟨hk1, hx, hst, hρ1⟩
        simp only [CoreSem.ok_bind]
        cases hrd : (ρ1.lookup l.1).bind (CoreSem.readAt · l.2) with
        | none => trivial
        | some u =>
          rw [Option.bind_eq_some_iff] at hrd
          obtain ⟨w, hw, hrd⟩ := hrd
          have := hρ1 l.1
          rw [hx, hl, ← hx, hw] at this
          exact ⟨by simpa only [effOk, nf] using hk1,
            vrel_congr (nk A hS).symm (hg A w _ hst this u hrd), ne ▸ hρ1⟩

theorem pargs_succ {n : Nat} (ih : All n) : PArgs (n + 1) := by
  intro cx f args s s' ks h
  cases args with
  | nil =>
    simp only [argVals] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨Ext.refl _, fun A ρ m hS hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ => exact ⟨hok, trivial, hρ⟩
  | cons a as =>
    simp only [argVals] at h
    obtain ⟨k, s1, h1, h2⟩ := bind_ok h
    obtain ⟨vs, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨e1, o1⟩ := ih.arg cx f a s s1 k h1
    obtain ⟨e2, ih2⟩ := ih.args cx f as s1 s2 vs h3
    obtain ⟨rfl, rfl⟩ := pure_ok h4
    refine ⟨e1.trans e2, fun A ρ m hS hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m =>
      have o := o1 A ρ m (by sat) hρ hok
      simp only [CoreSem.evalArgs]
      cases hv : CoreSem.evalArg m cx.prog ρ a with
      | err => trivial
      | trap => simp only [hv] at o; exact fun hk => o (e2.effOk hk)
      | ok p =>
        obtain ⟨v1, ρ1⟩ := p
        simp only [hv] at o
        obtain ⟨hk1, hr1, hρ1⟩ := o
        have o2 := ih2 A ρ1 m (by sat) hρ1 hk1
        simp only [CoreSem.ok_bind]
        cases hvs : CoreSem.evalArgs m cx.prog ρ1 as with
        | err => trivial
        | trap => simp only [hvs, OutA] at o2; exact o2
        | ok q =>
          obtain ⟨vs1, ρ2⟩ := q
          simp only [hvs, OutA] at o2
          obtain ⟨hk2, hr2, hρ2⟩ := o2
          exact ⟨hk2, ⟨hr1, hr2⟩, hρ2⟩

/-- `val x = e` and `x = e`: the value is recorded, then bound. -/
theorem bind_value {n : Nat} (ih : All n) {cx : Ctx} {e : Expr} {x : String} {s s' : St}
    {v : KVal} {s1 : St} (h1 : expr n cx e s = .ok (some v, s1))
    (h2 : (recordV v >>= fun _ => bindVar x v) s1 = .ok ((), s')) :
    Ext s s' ∧ ∀ A ρ m, Sat A s' → EnvRel A ρ s.env → effOk A s →
      OutS A (do let (u, ρ1) ← CoreSem.eval m cx.prog ρ e; pure (CoreSem.setVar ρ1 x u)) s' := by
  obtain ⟨x1, o1⟩ := ih.e cx e s s1 _ h1
  obtain ⟨_, s2, g3, g4⟩ := bind_ok h2
  obtain ⟨renv, rext, reff⟩ := recordV_ok g3
  have := bindVar_ok g4; subst this
  refine ⟨x1.trans (rext.trans (.same [] (by simp) rfl)), fun A ρ m hS hρ hok => ?_⟩
  have o := o1 A ρ m (by sat) hρ hok
  cases hv : CoreSem.eval m cx.prog ρ e with
  | err => trivial
  | trap =>
    simp only [hv, OutE, rOk] at o
    simp only [CoreSem.trap_bind, OutS]
    have := reff A
    simp only [effOk] at this ⊢
    rw [this]; exact o
  | ok p =>
    obtain ⟨u, ρ1⟩ := p
    simp only [hv, OutE, RelO] at o
    obtain ⟨hk1, hr1, hρ1⟩ := o
    simp only [CoreSem.ok_bind, CoreSem.pure_ok, OutS]
    refine ⟨(reff A).2 ⟨hk1, hr1.ok⟩, ?_⟩
    rw [renv] at *
    exact hρ1.set hr1

theorem litBounds_some {lo hi : Expr} {a b : Nat} (h : litBounds? lo hi = some (a, b)) :
    ∃ t1 t2, lo = .lit t1 a ∧ hi = .lit t2 b := by
  unfold litBounds? at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, rfl, rfl⟩
  · simp at h

theorem pplace_succ {n : Nat} (ih : All n) : PPlace (n + 1) := by
  intro cx pl s s' x sts h
  cases pl with
  | var ty y mode =>
    simp only [place] at h
    split at h
    · exact absurd h refuse_bind_ne
    obtain ⟨h1, rfl⟩ := pure_ok h
    cases h1
    refine ⟨Ext.refl _, fun A ρ m hS hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m => exact ⟨hok, rfl, trivial, hρ⟩
  | field ty b r f i =>
    simp only [place] at h
    obtain ⟨⟨x0, sts0⟩, s1, h1, h2⟩ := bind_ok h
    obtain ⟨x1, o1⟩ := ih.place cx b s s1 x0 sts0 h1
    simp only at h2
    obtain ⟨h3, rfl⟩ := pure_ok h2
    cases h3
    refine ⟨x1, fun A ρ m hS hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m =>
      have o := o1 A ρ m (by sat) hρ hok
      simp only [CoreSem.evalPlace]
      revert o
      cases CoreSem.evalPlace m cx.prog ρ b with
      | err => intro _; trivial
      | trap => intro o; exact o
      | ok q =>
        obtain ⟨l, ρ1⟩ := q
        intro ⟨hk1, hx, hst, hρ1⟩
        exact ⟨hk1, hx, hst.snoc rfl, hρ1⟩
  | index ty pos b i checked =>
    simp only [place] at h
    obtain ⟨⟨x0, sts0⟩, s1, h1, h2⟩ := bind_ok h
    obtain ⟨x1, o1⟩ := ih.place cx b s s1 x0 sts0 h1
    simp only at h2
    obtain ⟨k?, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨x2, o2⟩ := ih.e cx i s1 s2 k? h3
    cases k? with
    | none => exact absurd h4 refuse_ne
    | some k =>
    simp only at h4
    replace h4 := scalar_bind h4; obtain ⟨k, rfl, h4⟩ := h4
    obtain ⟨v, s3, h5, h6⟩ := bind_ok h4
    obtain ⟨rfl, hl⟩ := lookupVar_ok h5
    obtain ⟨w, s4, h7, h8⟩ := bind_ok h6
    obtain ⟨rfl, hg⟩ := getAt_ok h7
    obtain ⟨ks, s5, h9, h10⟩ := bind_ok h8
    obtain ⟨rfl, rfl⟩ := kidsOf_ok h9
    obtain ⟨st, s6, h11, h12⟩ := bind_ok h10
    obtain ⟨renv, rext, reff⟩ := idxStep_ok h11
    obtain ⟨h13, rfl⟩ := pure_ok h12
    cases h13
    refine ⟨x1.trans (x2.trans rext), fun A ρ m hS hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m =>
      have o := o1 A ρ m (by sat) hρ hok
      simp only [CoreSem.evalPlace]
      revert o
      cases CoreSem.evalPlace m cx.prog ρ b with
      | err => intro _; trivial
      | trap => intro o; exact fun hk => o (x2.effOk (rext.effOk hk))
      | ok q =>
        obtain ⟨l, ρ1⟩ := q
        intro ⟨hk1, hx, hst, hρ1⟩
        simp only [CoreSem.ok_bind]
        have p2 := o2 A ρ1 m (by sat) hρ1 hk1
        cases hv : CoreSem.eval m cx.prog ρ1 i with
        | err => trivial
        | trap =>
          simp only [hv, OutE, rOk, vOk_s] at p2
          exact fun hk => p2 ((reff A).1 hk)
        | ok q2 =>
          obtain ⟨j, ρ2⟩ := q2
          simp only [hv, OutE, RelO, VRel_s] at p2
          obtain ⟨hk2, hj, hρ2⟩ := p2
          simp only [CoreSem.ok_bind]
          cases hrd : (ρ2.lookup l.1).bind (CoreSem.readAt · l.2) with
          | none => trivial
          | some u =>
            rw [Option.bind_eq_some_iff] at hrd
            obtain ⟨w0, hw, hrd⟩ := hrd
            have hrel := hρ2 l.1
            rw [hx, hl, ← hx, hw] at hrel
            have hu := hg A w0 _ hst hrel u hrd
            cases u <;> try trivial
            rename_i e vs
            cases j <;> try trivial
            rename_i wd j
            obtain ⟨vs', e1, hvs⟩ := VRel_agg.1 hu
            cases e1
            have hf := ((reff A).2 wd j hj hk2)
            rw [← hvs.length] at hf
            by_cases hlt : j < vs.length
            · simp only [hlt, ite_true]
              exact ⟨(hf.1 hlt).1, hx, hst.snoc (hf.1 hlt).2, renv ▸ hρ2⟩
            · simp only [hlt, ite_false]
              cases checked with
              | true => exact hf.2 rfl hlt
              | false => trivial
  | _ => simp only [place] at h; exact absurd h refuse_ne

/-- `place = e`. -/
theorem assign_place {n : Nat} (ih : All n) {cx : Ctx} {pos : Pos} {pl : Place} {value : Expr}
    {s s' : St} {u : Unit}
    (hex : ∀ m ρ, CoreSem.exec (m + 1) cx.prog ρ (.assign pos pl value) = (do
      let (l, ρ1) ← CoreSem.evalPlace m cx.prog ρ pl
      let (v, ρ2) ← CoreSem.eval m cx.prog ρ1 value
      match (ρ2.lookup l.1).bind (CoreSem.writeAt · l.2 v) with
      | some u => pure (CoreSem.setVar ρ2 l.1 u)
      | none => .err))
    (h : (do
      let (x, sts) ← place n cx pl
      let some v ← expr n cx value | refuse "unit assignment"
      recordV v
      let old ← lookupVar x
      let new ← putAt sts (cleanV v) old
      let new ← shareTotalV new
      bindVar x new : M Unit) s = .ok (u, s')) :
    Ext s s' ∧ ∀ A ρ m, Sat A s' → EnvRel A ρ s.env → effOk A s →
      OutS A (CoreSem.exec m cx.prog ρ (.assign pos pl value)) s' := by
  obtain ⟨⟨x, sts⟩, s1, h1, h2⟩ := bind_ok h
  obtain ⟨x1, o1⟩ := ih.place cx pl s s1 x sts h1
  simp only at h2
  obtain ⟨v?, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨x2, o2⟩ := ih.e cx value s1 s2 v? h3
  cases v? with
  | none => exact absurd h4 refuse_ne
  | some v =>
  simp only at h4
  obtain ⟨_, s3, h5, h6⟩ := bind_ok h4
  obtain ⟨renv, rext, reff⟩ := recordV_ok h5
  obtain ⟨old, s4, h7, h8⟩ := bind_ok h6
  obtain ⟨rfl, hl⟩ := lookupVar_ok h7
  obtain ⟨new, s5, h9, h10⟩ := bind_ok h8
  obtain ⟨rfl, hp⟩ := putAt_ok h9
  obtain ⟨new', s6, h11, h12⟩ := bind_ok h10
  obtain ⟨ne, nf, nx, nk⟩ := shareTotalV_ok h11
  have := bindVar_ok h12; subst this
  have hf : ∀ A, effOk A s6 ↔ effOk A s5 := fun A => by simp only [effOk, nf]
  refine ⟨x1.trans (x2.trans (rext.trans (nx.trans (.same [] (by simp) rfl)))), fun A ρ m hS hρ hok => ?_⟩
  cases m with
  | zero => trivial
  | succ m =>
  rw [hex]
  have o := o1 A ρ m (by sat) hρ hok
  revert o
  cases CoreSem.evalPlace m cx.prog ρ pl with
  | err => intro _; trivial
  | trap => intro o; exact fun hk => o (x2.effOk (rext.effOk ((hf A).1 hk)))
  | ok q =>
    obtain ⟨l, ρ1⟩ := q
    intro ⟨hk1, hx, hst, hρ1⟩
    simp only [CoreSem.ok_bind]
    have p2 := o2 A ρ1 m (by sat) hρ1 hk1
    cases hv : CoreSem.eval m cx.prog ρ1 value with
    | err => trivial
    | trap =>
      simp only [hv, OutE, rOk] at p2
      exact fun hk => p2 ((reff A).1 ((hf A).1 hk))
    | ok q2 =>
      obtain ⟨vv, ρ2⟩ := q2
      simp only [hv, OutE, RelO] at p2
      obtain ⟨hk2, hvv, hρ2⟩ := p2
      simp only [CoreSem.ok_bind]
      cases hrd : (ρ2.lookup l.1).bind (CoreSem.writeAt · l.2 vv) with
      | none => trivial
      | some y =>
        rw [Option.bind_eq_some_iff] at hrd
        obtain ⟨w0, hw, hrd⟩ := hrd
        have hrel := hρ2 l.1
        rw [← renv, hx, hl, ← hx, hw] at hrel
        have hy := hp A w0 _ vv y hst hrel hvv.clean hrd
        simp only [CoreSem.pure_ok, OutS]
        refine ⟨(hf A).2 ((reff A).2 ⟨hk2, hvv.ok⟩), ?_⟩
        rw [hx]
        exact (ne ▸ renv ▸ hρ2 : EnvRel A ρ2 s6.env).set (vrel_congr (nk A hS).symm hy)

/-- `val (a, b) = e`. -/
theorem let_tuple {n : Nat} (ih : All n) {cx : Ctx} {pos : Pos}
    {names : List (Option String × Core.Ty)} {init : Expr} {s s' : St} {u : Unit}
    (h : (do
      let some v ← expr n cx init | refuse "unit operand"
      recordV v
      let ks ← kidsOf v
      bindVars names ks : M Unit) s = .ok (u, s')) :
    Ext s s' ∧ ∀ A ρ m, Sat A s' → EnvRel A ρ s.env → effOk A s →
      OutS A (CoreSem.exec m cx.prog ρ (.letTuple pos names init)) s' := by
  obtain ⟨v?, s1, h1, h2⟩ := bind_ok h
  obtain ⟨x1, o1⟩ := ih.e cx init s s1 v? h1
  cases v? with
  | none => exact absurd h2 refuse_ne
  | some v =>
  simp only at h2
  obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨renv, rext, reff⟩ := recordV_ok h3
  obtain ⟨ks, s3, h5, h6⟩ := bind_ok h4
  obtain ⟨rfl, rfl⟩ := kidsOf_ok h5
  obtain ⟨he, hd, hb⟩ := bindVars_ok h6
  have heff : ∀ A, effOk A s' ↔ effOk A s3 := fun A => by simp [effOk, he]
  have nx : Ext s3 s' := .same [] (by simp [he]) hd
  refine ⟨x1.trans (rext.trans nx), fun A ρ m hS hρ hok => ?_⟩
  cases m with
  | zero => trivial
  | succ m =>
  simp only [CoreSem.exec]
  have p := o1 A ρ m (by sat) hρ hok
  cases hv : CoreSem.eval m cx.prog ρ init with
  | err => trivial
  | trap =>
    simp only [hv, OutE, rOk] at p
    exact fun hk => p ((reff A).1 ((heff A).1 hk))
  | ok q =>
    obtain ⟨vv, ρ1⟩ := q
    simp only [hv, OutE, RelO] at p
    obtain ⟨hk1, hvv, hρ1⟩ := p
    simp only [CoreSem.ok_bind]
    cases vv <;> try trivial
    rename_i vs
    obtain ⟨vs', e1, hvs⟩ := VRel_agg.1 hvv
    cases e1
    simp only
    split
    · exact ⟨(heff A).2 ((reff A).2 ⟨hk1, hvv.ok⟩), hb A ρ1 vs hvs (renv ▸ hρ1)⟩
    · trivial

theorem branch_eq {c : Tm .bool} {a b : M Unit} {s s' : St} {u : Unit}
    (h : branch c a b s = .ok (u, s')) :
    ∃ sa sb sm env, a { s with eff := #[] } = .ok ((), sa) ∧
      b { sa with env := s.env, eff := #[] } = .ok ((), sb) ∧
      mergeEnv c sa.env sb.env s.env sb = .ok (env, sm) ∧
      s' = { sm with env, eff := if sa.eff.isEmpty && sb.eff.isEmpty then s.eff
        else s.eff.push ⟨.bool, .ite c (effTerm sa.eff) (effTerm sb.eff)⟩ } := by
  unfold branch at h
  obtain ⟨saved, s4, h7, h8⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := get_ok h7
  obtain ⟨_, s5, h9, h10⟩ := bind_ok h8
  have := set_ok h9; subst this
  obtain ⟨_, sa, h11, h12⟩ := bind_ok h10
  obtain ⟨sa', s6, h13, h14⟩ := bind_ok h12
  obtain ⟨rfl, rfl⟩ := get_ok h13
  obtain ⟨_, s7, h15, h16⟩ := bind_ok h14
  have := modify_ok h15; subst this
  obtain ⟨_, sb, h17, h18⟩ := bind_ok h16
  obtain ⟨sb', s8, h19, h20⟩ := bind_ok h18
  obtain ⟨rfl, rfl⟩ := get_ok h19
  obtain ⟨env, s9, h21, h22⟩ := bind_ok h20
  exact ⟨_, _, s9, env, h11, h17, h21, modify_ok h22⟩

theorem pstmt_succ {n : Nat} (ih : All n) : PStmt (n + 1) := by
  intro cx st s s' u h
  cases st with
  | «let» pos x ty mt init =>
    simp only [stmt] at h
    obtain ⟨r?, s1, h1, h2⟩ := bind_ok h
    cases r? with
    | some v =>
      obtain ⟨ex, o⟩ := bind_value ih h1 h2
      refine ⟨ex, fun A ρ m hS hρ hok => ?_⟩
      cases m with
      | zero => trivial
      | succ m => simp only [CoreSem.exec]; exact o A ρ m (by sat) hρ hok
    | none =>
      simp only at h2
      have := bindVar_ok h2; subst this
      obtain ⟨x1, o1⟩ := ih.e cx init s s1 none h1
      refine ⟨x1.trans (.same [] (by simp) rfl), fun A ρ m hS hρ hok => ?_⟩
      cases m with
      | zero => trivial
      | succ m =>
        simp only [CoreSem.exec]
        have o := o1 A ρ m (by sat) hρ hok
        cases hv : CoreSem.eval m cx.prog ρ init with
        | err => trivial
        | trap =>
          simp only [hv, OutE, rOk] at o
          simp only [CoreSem.trap_bind, OutS]
          exact fun hk => o ⟨hk, trivial⟩
        | ok p =>
          obtain ⟨u, ρ1⟩ := p
          simp only [hv, OutE, RelO] at o
          obtain ⟨hk1, rfl, hρ1⟩ := o
          simp only [CoreSem.ok_bind, CoreSem.pure_ok, OutS]
          exact ⟨hk1, hρ1.set (by simp [VRel_s, Rel, kOk, den])⟩
  | assign pos pl value =>
    cases pl with
    | var ty x mode =>
      simp only [stmt] at h
      obtain ⟨r?, s1, h1, h2⟩ := bind_ok h
      cases r? with
      | none => exact absurd h2 refuse_ne
      | some v =>
        obtain ⟨ex, o⟩ := bind_value ih h1 h2
        refine ⟨ex, fun A ρ m hS hρ hok => ?_⟩
        cases m with
        | zero => trivial
        | succ m => simp only [CoreSem.exec]; exact o A ρ m (by sat) hρ hok
    | _ => simp only [stmt] at h; exact assign_place ih (fun _ _ => rfl) h
  | letTuple pos names init =>
    simp only [stmt] at h
    exact let_tuple ih h
  | expr pos e =>
    simp only [stmt] at h
    obtain ⟨r?, s1, h1, h2⟩ := bind_ok h
    obtain ⟨x1, o1⟩ := ih.e cx e s s1 r? h1
    cases r? with
    | none =>
      simp only at h2
      obtain ⟨rfl, rfl⟩ := pure_ok h2
      refine ⟨x1, fun A ρ m hS hρ hok => ?_⟩
      cases m with
      | zero => trivial
      | succ m =>
        simp only [CoreSem.exec]
        have o := o1 A ρ m (by sat) hρ hok
        cases hv : CoreSem.eval m cx.prog ρ e with
        | err => trivial
        | trap =>
          simp only [hv, OutE, rOk] at o
          simp only [CoreSem.trap_bind, OutS]
          exact fun hk => o ⟨hk, trivial⟩
        | ok p =>
          obtain ⟨u, ρ1⟩ := p
          simp only [hv, OutE, RelO] at o
          obtain ⟨hk1, -, hρ1⟩ := o
          exact ⟨hk1, hρ1⟩
    | some v =>
      simp only at h2
      obtain ⟨renv, rext, reff⟩ := recordV_ok h2
      refine ⟨x1.trans rext, fun A ρ m hS hρ hok => ?_⟩
      cases m with
      | zero => trivial
      | succ m =>
        simp only [CoreSem.exec]
        have o := o1 A ρ m (by sat) hρ hok
        cases hv : CoreSem.eval m cx.prog ρ e with
        | err => trivial
        | trap =>
          simp only [hv, OutE, rOk] at o
          simp only [CoreSem.trap_bind, OutS]
          have := reff A
          simp only [effOk] at this ⊢
          rw [this]; exact o
        | ok p =>
          obtain ⟨u, ρ1⟩ := p
          simp only [hv, OutE, RelO] at o
          obtain ⟨hk1, hr1, hρ1⟩ := o
          simp only [CoreSem.ok_bind, CoreSem.pure_ok, OutS]
          refine ⟨(reff A).2 ⟨hk1, hr1.ok⟩, ?_⟩
          rw [renv]; exact hρ1
  | forRange pos x w lo hi body =>
    simp only [stmt] at h
    cases hl : litBounds? lo hi with
    | none => simp only [hl] at h; exact absurd h refuse_ne
    | some ab =>
      obtain ⟨a, b⟩ := ab
      obtain ⟨t1, t2, rfl, rfl⟩ := litBounds_some hl
      simp only [hl] at h
      by_cases hb : b > a + maxUnroll
      · simp only [hb, ite_true] at h
        obtain ⟨_, _, g, _⟩ := bind_ok h; exact absurd g refuse_ne
      simp only [hb, ite_false] at h
      obtain ⟨d, s1, h1, h2⟩ := bind_ok h
      obtain ⟨rfl, rfl⟩ := get_ok h1
      have hbody : ∃ s2, s' = { s2 with env := restore s1.env s2.env } ∧
          Ext s1 s2 ∧ ∀ A ρ m, b ≤ 2 ^ w.bits → Sat A s2 → EnvRel A ρ s1.env → effOk A s1 →
          OutS A (match CoreSem.brkTail? body with
            | none => CoreSem.loop m cx.prog ρ x w body a b
            | some (pre, c, ss) => CoreSem.loopBrk m cx.prog ρ x w pre c ss a b) s2 := by
        revert h2
        cases CoreSem.brkTail? body with
        | none =>
          intro h2
          obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
          obtain ⟨x1, o1⟩ := ih.unroll cx x w body _ _ s2 () h3
          exact ⟨s2, modify_ok h4, x1, fun A ρ m hb => o1 A ρ m a b rfl hb⟩
        | some t =>
          obtain ⟨pre, c, ss⟩ := t
          intro h2
          obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
          obtain ⟨x1, o1⟩ := ih.unrollBrk cx x w pre c ss _ _ s2 () h3
          exact ⟨s2, modify_ok h4, x1, fun A ρ m hb => o1 A ρ m a b rfl hb⟩
      obtain ⟨s2, rfl, x1, o1⟩ := hbody
      refine ⟨x1.trans (.same [] (by simp) rfl), fun A ρ m hS hρ hok => ?_⟩
      cases m with
      | zero => trivial
      | succ m =>
      cases m with
      | zero => simp only [CoreSem.exec, CoreSem.eval, CoreSem.err_bind]; trivial
      | succ m =>
      simp only [CoreSem.exec]
      cases t1 <;> simp only [CoreSem.eval, CoreSem.err_bind] <;> try trivial
      rename_i wl
      by_cases ha : a < 2 ^ wl.bits
      · simp only [ha, ite_true, CoreSem.ok_bind]
        cases t2 <;> simp only [CoreSem.eval, CoreSem.err_bind] <;> try trivial
        rename_i wh
        by_cases hb2 : b < 2 ^ wh.bits
        · simp only [hb2, ite_true, CoreSem.ok_bind]
          by_cases hw : wl = w ∧ wh = w
          · obtain ⟨rfl, rfl⟩ := hw
            simp only [and_self, ite_true]
            have o := o1 A ρ (m + 1) (by omega) (by sat) hρ hok
            revert o
            cases CoreSem.brkTail? body with
            | none =>
              simp only
              cases CoreSem.loop (m + 1) cx.prog ρ x wh body a b with
              | err => intro _; trivial
              | trap => intro o; exact o
              | ok ρ3 => intro o; exact ⟨o.1, hρ.restore o.2⟩
            | some t =>
              obtain ⟨pre, c, ss⟩ := t
              simp only
              cases CoreSem.loopBrk (m + 1) cx.prog ρ x wh pre c ss a b with
              | err => intro _; trivial
              | trap => intro o; exact o
              | ok ρ3 => intro o; exact ⟨o.1, hρ.restore o.2⟩
          · simp only [hw, ite_false]; trivial
        · simp only [hb2, ite_false]; trivial
      · simp only [ha, ite_false]; trivial
  | _ => simp only [stmt] at h; exact absurd h refuse_ne

/-! ## Calls -/

theorem EnvRel.zip {A : Env} : ∀ (ps : List Param) {vs : List Value} {ks : List KVal},
    Forall2 (VRel A) vs ks →
    EnvRel A (ps.zip vs |>.map fun (q, v) => (q.name, v)) (ps.zip ks |>.map fun (q, v) => (q.name, v))
  | [], _, _, _ => fun x => by simp [ER, List.lookup]
  | p :: ps, [], [], _ => fun x => by simp [ER, List.lookup]
  | p :: ps, v :: vs, k :: ks, ⟨hv, hr⟩ => fun x => by
    have ih := EnvRel.zip ps hr x
    simp only [List.zip_cons_cons, List.map_cons, List.lookup_cons]
    by_cases hx : x = p.name
    · simp [hx, ER, hv]
    · have : (x == p.name) = false := by simpa using hx
      simp only [this]; exact ih
  | _ :: _, [], _ :: _, h => absurd h (by simp [Forall2])
  | _ :: _, _ :: _, [], h => absurd h (by simp [Forall2])

theorem effOk_append {A : Env} {s1 s2 : St} :
    effOk A { s2 with env := s1.env, eff := s1.eff ++ s2.eff } ↔ effOk A s1 ∧ effOk A s2 := by
  simp [effOk, allOk, List.all_append]

theorem pcall_succ {n : Nat} (ih : All n) : PCall (n + 1) := by
  intro cx callee args s s' r h
  simp only [call] at h
  cases hf : cx.prog.findFunc? callee with
  | none => simp only [hf] at h; exact absurd h throw_ne
  | some f =>
  simp only [hf] at h
  by_cases c1 : cx.depth ≥ maxDepth
  · simp only [c1, ite_true] at h; exact absurd h refuse_bind_ne
  simp only [c1, ite_false] at h
  by_cases c2 : (!f.recGroup.isEmpty) = true
  · simp only [c2, ite_true] at h; exact absurd h refuse_bind_ne
  simp only [c2, ite_false] at h
  by_cases c3 : f.isExtern = true
  · simp only [c3, ite_true] at h; exact absurd h refuse_bind_ne
  simp only [c3, ite_false] at h
  by_cases c4 : f.isSuspend = true
  · simp only [c4, ite_true] at h; exact absurd h refuse_bind_ne
  simp only [c4, ite_false] at h
  by_cases c5 : (f.hw.isSome && f.body.isNone) = true
  · simp only [c5, ite_true] at h; exact absurd h refuse_bind_ne
  simp only [c5, ite_false] at h
  cases hb : f.body with
  | none => simp only [hb] at h; exact absurd h refuse_ne
  | some body =>
  simp only [hb] at h
  obtain ⟨vals, s1, h1, h2⟩ := bind_ok h
  by_cases c6 : f.params.any (·.mode == .refMut) = true
  · simp only [c6, ite_true] at h2; exact absurd h2 refuse_bind_ne
  simp only [c6, ite_false] at h2
  obtain ⟨outer, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨rfl, rfl⟩ := get_ok h3
  obtain ⟨_, s3, h5, h6⟩ := bind_ok h4
  have := modify_ok h5; subst this
  obtain ⟨_, s4, h7, h8⟩ := bind_ok h6
  obtain ⟨v, s5, h9, h10⟩ := bind_ok h8
  obtain ⟨_, s7, h13, h14⟩ := bind_ok h10
  have := modify_ok h13; subst this
  obtain ⟨rfl, rfl⟩ := pure_ok h14
  obtain ⟨xa, oa⟩ := ih.args cx callee args s _ vals h1
  obtain ⟨xr, or⟩ := ih.reqs _ f.requires _ s4 () h7
  obtain ⟨xb, ob⟩ := ih.body _ body s4 _ _ h9
  refine ⟨xa.trans ⟨⟨_, Array.toList_append ..⟩, fun d hd => xb.2 d (xr.2 d hd)⟩, fun A ρ m hS hρ hok => ?_⟩
  have hS5 : Sat A s5 := hS
  have hS4 := xb.sat hS5
  have hS1 : Sat A s2 := xr.sat hS4
  have o1 := oa A ρ m (by sat) hρ hok
  simp only [callE]
  cases hv : CoreSem.evalArgs m cx.prog ρ args with
  | err => trivial
  | trap =>
    simp only [hv, OutA] at o1
    simp only [CoreSem.trap_bind, OutE, effOk_append]
    exact fun ⟨⟨hk, _⟩, _⟩ => o1 hk
  | ok p =>
    obtain ⟨vs, ρ1⟩ := p
    simp only [hv, OutA] at o1
    obtain ⟨hk1, hr1, hρ1⟩ := o1
    simp only [CoreSem.ok_bind]
    cases m with
    | zero => simp only [CoreSem.callFn, CoreSem.err_bind]; trivial
    | succ m =>
    simp only [CoreSem.callFn, hf]
    have c3' : f.isExtern = false := by simpa using c3
    have c4' : f.isSuspend = false := by simpa using c4
    have c6' : f.params.any (·.mode == .refMut) = false := by simpa using c6
    simp only [c3', c4', c6', Bool.false_or]
    by_cases hlen : (f.params.length != vs.length) = true
    · simp only [hlen, ite_true, CoreSem.err_bind]; trivial
    simp only [hlen, ite_false, hb]
    have hρc := EnvRel.zip f.params hr1
    have hokc : effOk A ({ s2 with env := (f.params.zip vals).map fun (q, v) => (q.name, v), eff := #[] } : St) := by
      simp [effOk, allOk]
    have o2 := or A _ m (by sat) hρc hokc
    cases hq : CoreSem.checkReqs m cx.prog ((f.params.zip vs).map fun (q, v) => (q.name, v)) f.requires with
    | err => trivial
    | trap =>
      simp only [hq, OutS] at o2
      simp only [CoreSem.trap_bind, OutE, effOk_append]
      exact fun ⟨⟨_, hk⟩, _⟩ => o2 (xb.effOk hk)
    | ok ρ2 =>
      simp only [hq, OutS] at o2
      obtain ⟨hk2, hρ2⟩ := o2
      have o3 := ob A ρ2 m (by sat) hρ2 hk2
      simp only [CoreSem.ok_bind]
      cases hbv : CoreSem.evalBody m cx.prog ρ2 body with
      | err => trivial
      | trap =>
        simp only [hbv, OutE] at o3
        simp only [CoreSem.trap_bind, OutE, effOk_append]
        exact fun ⟨⟨_, hk⟩, hr⟩ => o3 ⟨hk, hr⟩
      | ok q =>
        obtain ⟨u, ρ3⟩ := q
        simp only [hbv, OutE] at o3
        obtain ⟨hk3, hr3, -⟩ := o3
        simp only [CoreSem.ok_bind, CoreSem.pure_ok, OutE, effOk_append]
        exact ⟨⟨hk1, hk3⟩, hr3, hρ1⟩

/-! ## Expressions -/

/-- The statement `PE` for one expression `e` at fuel `n + 1`. -/
def PE1 (n : Nat) (cx : Ctx) (e : Expr) : Prop := ∀ (s s' : St) (r : Option KVal),
  exprC (n + 1) cx e s = .ok (r, s') → Ext s s' ∧ ∀ A ρ m, Sat A s' → EnvRel A ρ s.env → effOk A s →
    OutE A (CoreSem.eval m cx.prog ρ e) s' r

theorem pe_lit {n : Nat} {cx : Ctx} {t : Core.Ty} {k : Nat} : PE1 n cx (.lit t k) := by
  intro s s' r h
  simp only [exprC] at h
  obtain ⟨ty?, s1, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, ht⟩ := tyOf_ok h1
  rcases ht with ⟨rfl, rfl⟩ | ⟨w, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd h2 refuse_ne
  · simp only at h2
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    refine ⟨Ext.refl _, fun A ρ m hS hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m =>
      simp only [CoreSem.eval]
      by_cases hk : k < 2 ^ w.bits
      · simp only [hk, ite_true, OutE, RelO, VRel_s, Rel]; exact ⟨hok, denK_lit A _ _ hk, hρ⟩
      · simp only [hk, ite_false]; trivial
  · exact absurd h2 refuse_ne

theorem pe_boolLit {n : Nat} {cx : Ctx} {t : Core.Ty} {b : Bool} : PE1 n cx (.boolLit t b) := by
  intro s s' r h
  simp only [exprC] at h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  refine ⟨Ext.refl _, fun A ρ m hS hρ hok => ?_⟩
  cases m with
  | zero => trivial
  | succ m => simp only [CoreSem.eval, OutE, RelO, VRel_s, rel_bool, den]; exact ⟨hok, trivial, hρ⟩

theorem pe_unit {n : Nat} {cx : Ctx} {t : Core.Ty} : PE1 n cx (.unit t) := by
  intro s s' r h
  simp only [exprC] at h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  refine ⟨Ext.refl _, fun A ρ m hS hρ hok => ?_⟩
  cases m with
  | zero => trivial
  | succ m => simp only [CoreSem.eval, OutE, RelO, VRel_s]; exact ⟨hok, trivial, hρ⟩

theorem pe_var {n : Nat} {cx : Ctx} {t : Core.Ty} {x : String} {mode : BorrowMode} :
    PE1 n cx (.var t x mode) := by
  intro s s' r h
  simp only [exprC] at h
  split at h
  · obtain ⟨_, _, g, _⟩ := bind_ok h; exact absurd g refuse_ne
  obtain ⟨k, s1, h1, h2⟩ := bind_ok (show (lookupVar x >>= fun k => pure (some k)) s = _ from h)
  obtain ⟨rfl, hl⟩ := lookupVar_ok h1
  obtain ⟨rfl, rfl⟩ := pure_ok h2
  refine ⟨Ext.refl _, fun A ρ m hS hρ hok => ?_⟩
  cases m with
  | zero => trivial
  | succ m =>
    simp only [CoreSem.eval]
    have := hρ x
    rw [hl] at this
    cases hx : ρ.lookup x with
    | none => simp [hx, ER] at this
    | some v => simp only [hx, ER] at this ⊢; exact ⟨hok, this, hρ⟩

theorem pe_const {n : Nat} {cx : Ctx} {t : Core.Ty} {x : String} : PE1 n cx (.const t x) := by
  intro s s' r h
  simp only [exprC] at h
  cases hc0 : cx.prog.findConst? x with
  | none => simp only [hc0] at h; exact absurd h throw_ne
  | some c =>
  simp only [hc0] at h
  obtain ⟨k, h1, rfl⟩ := map_ok h
  have hc : s' = s ∧ ∀ A, match CoreSem.constVal cx.prog x with
      | .ok v => VRel A v k
      | _ => True := const_ok (show (match cx.prog.findConst? x with
        | some c => constV cx c.value
        | none => throw s!"kernel translation: unknown constant {x}") s = _ by rw [hc0]; exact h1)
  obtain ⟨rfl, hc⟩ := hc
  refine ⟨Ext.refl _, fun A ρ m hS hρ hok => ?_⟩
  cases m with
  | zero => trivial
  | succ m =>
    simp only [CoreSem.eval]
    have := hc A
    cases hv : CoreSem.constVal cx.prog x with
    | ok v => simp only [hv] at this; simp only [CoreSem.ok_bind, CoreSem.pure_ok, OutE, RelO]; exact ⟨hok, this, hρ⟩
    | trap => exact absurd hv constVal_ne_trap
    | err => trivial

theorem pe_call {n : Nat} (ih : All n) {cx : Ctx} {t : Core.Ty} {pos : Pos} {f : String}
    {args : List CallArg} : PE1 n cx (.call t pos f args) := by
  intro s s' r h
  simp only [exprC] at h
  obtain ⟨ex, o⟩ := ih.call cx f args s s' r h
  refine ⟨ex, fun A ρ m hS hρ hok => ?_⟩
  cases m with
  | zero => trivial
  | succ m => exact o A ρ m (by sat) hρ hok

theorem pe_block {n : Nat} (ih : All n) {cx : Ctx} {t : Core.Ty} {ss : List Stmt} {res : Expr} :
    PE1 n cx (.block t ss res) := by
  intro s s' r h
  simp only [exprC] at h
  obtain ⟨d, s1, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := get_ok h1
  obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨v, s3, h5, h6⟩ := bind_ok h4
  obtain ⟨_, s4, h7, h8⟩ := bind_ok h6
  have := modify_ok h7; subst this
  obtain ⟨rfl, rfl⟩ := pure_ok h8
  obtain ⟨x1, o1⟩ := ih.stmts cx ss _ s2 () h3
  obtain ⟨x2, o2⟩ := ih.e cx res s2 s3 _ h5
  refine ⟨x1.trans (x2.trans (.same [] (by simp) rfl)), fun A ρ m hS hρ hok => ?_⟩
  cases m with
  | zero => trivial
  | succ m =>
    simp only [CoreSem.eval]
    have p1 := o1 A ρ m (by sat) hρ hok
    cases hv : CoreSem.execs m cx.prog ρ ss with
    | err => trivial
    | trap =>
      simp only [hv, OutS] at p1
      simp only [CoreSem.trap_bind, OutE]
      exact fun ⟨hk, _⟩ => p1 (x2.effOk hk)
    | ok ρ1 =>
      simp only [hv, OutS] at p1
      have p2 := o2 A ρ1 m (by sat) p1.2 p1.1
      simp only [CoreSem.ok_bind]
      cases hw : CoreSem.eval m cx.prog ρ1 res with
      | err => trivial
      | trap => simp only [hw, OutE] at p2; simp only [CoreSem.trap_bind, OutE]; exact p2
      | ok q =>
        obtain ⟨u, ρ2⟩ := q
        simp only [hw, OutE] at p2
        simp only [CoreSem.ok_bind, CoreSem.pure_ok, OutE]
        exact ⟨p2.1, p2.2.1, hρ.restore p2.2.2⟩

theorem pe_unary {n : Nat} (ih : All n) {cx : Ctx} {t : Core.Ty} {op : UnOp} {a : Expr} :
    PE1 n cx (.unary t op a) := by
  intro s s' r h
  simp only [exprC] at h
  obtain ⟨r?, s1, h1, h2⟩ := bind_ok h
  obtain ⟨x1, o1⟩ := ih.e cx a s s1 r? h1
  cases r? with
  | none => exact absurd h2 refuse_ne
  | some v =>
  simp only at h2
  replace h2 := scalar_bind h2; obtain ⟨v, rfl, h2⟩ := h2
  obtain ⟨ty, tv⟩ := v
  cases op <;> cases ty <;> simp only at h2 <;> try exact absurd h2 refuse_ne
  · -- `~x`
    rename_i w
    obtain ⟨t1, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨rfl, ht⟩ := asBV_ok h3
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at ht; subst ht
    obtain ⟨rfl, rfl⟩ := pure_ok h4
    refine ⟨x1, fun A ρ m hS hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m =>
    have o := o1 A ρ m (by sat) hρ hok
    simp only [CoreSem.eval]
    cases hv : CoreSem.eval m cx.prog ρ a with
    | err => trivial
    | trap =>
      simp only [hv, OutE, rOk, vOk_s, kOk] at o
      simp only [CoreSem.trap_bind, OutE, rOk, vOk_s, kOk, den]
      intro ⟨hk, hr⟩; apply o ⟨hk, ?_⟩
      revert hr; rw [den_eq A tv]; cases ok A tv <;> simp
    | ok p =>
      obtain ⟨u, ρ1⟩ := p
      simp only [hv, OutE, RelO, VRel_s] at o
      obtain ⟨hk1, hr1, hρ1⟩ := o
      simp only [CoreSem.ok_bind]
      cases u with
      | uint wd k =>
        obtain ⟨X, hX, rfl, rfl⟩ := rel_uint.1 hr1
        simp only [CoreSem.pure_ok, OutE, RelO, VRel_s, rel_uint, den, hX, Option.bind_eq_bind,
          Option.bind_some, Option.pure_def, Option.some.injEq, exists_eq_left', true_and,
          BitVec.toNat_not]
        exact ⟨hk1, hρ1⟩
      | _ => trivial
  · -- `!b`
    obtain ⟨t1, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨rfl, ht⟩ := asBool_ok h3
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at ht; subst ht
    obtain ⟨rfl, rfl⟩ := pure_ok h4
    refine ⟨x1, fun A ρ m hS hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m =>
    have o := o1 A ρ m (by sat) hρ hok
    simp only [CoreSem.eval]
    cases hv : CoreSem.eval m cx.prog ρ a with
    | err => trivial
    | trap =>
      simp only [hv, OutE, rOk, vOk_s, kOk] at o
      simp only [CoreSem.trap_bind, OutE, rOk, vOk_s, kOk, den]
      intro ⟨hk, hr⟩; apply o ⟨hk, ?_⟩
      revert hr; rw [den_eq A tv]; cases ok A tv <;> simp
    | ok p =>
      obtain ⟨u, ρ1⟩ := p
      simp only [hv, OutE, RelO, VRel_s] at o
      obtain ⟨hk1, hr1, hρ1⟩ := o
      simp only [CoreSem.ok_bind]
      cases u with
      | bool b =>
        have := rel_bool.1 hr1
        simp only [CoreSem.pure_ok, OutE, RelO, VRel_s, rel_bool, den, this, Option.bind_eq_bind,
          Option.bind_some, Option.pure_def]
        exact ⟨hk1, trivial, hρ1⟩
      | _ => trivial

theorem eval_binary {m : Nat} {p : Program} {ρ : VEnv} {t : Core.Ty} {pos : Pos} {op : BinOp}
    {a b : Expr} (hop : op ≠ .and ∧ op ≠ .or) :
    CoreSem.eval (m + 1) p ρ (.binary t pos op a b) = (do
      let (x, ρ1) ← CoreSem.eval m p ρ a
      let (y, ρ2) ← CoreSem.eval m p ρ1 b
      let r ← CoreSem.evalBin op x y
      pure (r, ρ2)) := by
  cases op <;> first | rfl | (exfalso; simp at hop)

theorem andor_false {op : BinOp} (hop : op ≠ .and ∧ op ≠ .or) : (op == .and || op == .or) = false := by
  cases op <;> first | rfl | (exfalso; simp at hop)

theorem pe_binary_gen {n : Nat} (ih : All n) {cx : Ctx} {t : Core.Ty} {pos : Pos} {op : BinOp}
    {l r0 : Expr} (hop : op ≠ .and ∧ op ≠ .or) : PE1 n cx (.binary t pos op l r0) := by
  intro s s' r h
  simp only [exprC] at h
  obtain ⟨ra?, s1, h1, h2⟩ := bind_ok h
  obtain ⟨x1, o1⟩ := ih.e cx l s s1 ra? h1
  cases ra? with
  | none => exact absurd h2 refuse_ne
  | some ka =>
  simp only at h2
  replace h2 := scalar_bind h2; obtain ⟨ka, rfl, h2⟩ := h2
  have hop' := andor_false hop
  simp only [hop', Bool.false_eq_true, ite_false] at h2
  obtain ⟨rb?, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨x2, o2⟩ := ih.e cx r0 s1 s2 rb? h3
  cases rb? with
  | none => exact absurd h4 refuse_ne
  | some kb =>
  simp only at h4
  replace h4 := scalar_bind h4; obtain ⟨kb, rfl, h4⟩ := h4
  obtain ⟨k, h5, rfl⟩ := map_ok h4
  simp only [Function.comp_apply]
  obtain ⟨rfl, hb⟩ := binop_ok h5 hop
  refine ⟨x1.trans x2, fun A ρ m hS hρ hok => ?_⟩
  cases m with
  | zero => trivial
  | succ m =>
  rw [eval_binary hop]
  have p1 := o1 A ρ m (by sat) hρ hok
  have hstrict := (hb A).1
  cases hv : CoreSem.eval m cx.prog ρ l with
  | err => trivial
  | trap =>
    simp only [hv, OutE, rOk, vOk_s] at p1
    simp only [CoreSem.trap_bind, OutE, rOk, vOk_s]
    exact fun ⟨hk, hr⟩ => p1 ⟨x2.effOk hk, (hstrict hr).1⟩
  | ok q =>
    obtain ⟨x, ρ1⟩ := q
    simp only [hv, OutE, RelO, VRel_s] at p1
    obtain ⟨hk1, hr1, hρ1⟩ := p1
    have p2 := o2 A ρ1 m (by sat) hρ1 hk1
    simp only [CoreSem.ok_bind]
    cases hw : CoreSem.eval m cx.prog ρ1 r0 with
    | err => trivial
    | trap =>
      simp only [hw, OutE, rOk, vOk_s] at p2
      simp only [CoreSem.trap_bind, OutE, rOk, vOk_s]
      exact fun ⟨hk, hr⟩ => p2 ⟨hk, (hstrict hr).2⟩
    | ok q2 =>
      obtain ⟨y, ρ2⟩ := q2
      simp only [hw, OutE, RelO, VRel_s] at p2
      obtain ⟨hk2, hr2, hρ2⟩ := p2
      have := (hb A).2 x y hr1 hr2
      simp only [CoreSem.ok_bind]
      cases he : CoreSem.evalBin op x y with
      | err => trivial
      | trap =>
        simp only [he, OutV_trap] at this
        simp only [CoreSem.trap_bind, OutE, rOk, vOk_s, this]
        simp
      | ok v =>
        simp only [he, OutV_ok] at this
        simp only [CoreSem.ok_bind, CoreSem.pure_ok, OutE, RelO, VRel_s]
        exact ⟨hk2, this, hρ2⟩

/-! ### Joining two paths -/

theorem EnvRel.of_lookup {A : Env} {ρ ρ' : VEnv} {env : List (String × KVal)}
    (h : EnvRel A ρ env) (he : ∀ x, ρ'.lookup x = ρ.lookup x) : EnvRel A ρ' env := by
  intro x; rw [he x]; exact h x

theorem restore_self (ρ : VEnv) (x : String) : (CoreSem.restore ρ ρ).lookup x = ρ.lookup x := by
  rw [restoreV_lookup]; cases ρ.lookup x <;> rfl

/-- After `mergeEnv c ea eb saved`, the locals are those of the path `c` chose. -/
theorem EnvRel.merge {A : Env} {c : Tm .bool} {cb : Bool} {ρs ρa ρb : VEnv}
    {saved ea eb res : List (String × KVal)} {s s' : St}
    (hs : EnvRel A ρs saved) (ha : cb = true → EnvRel A ρa ea) (hb : cb = false → EnvRel A ρb eb)
    (hm : mergeEnv c ea eb saved s = .ok (res, s')) (hS : Sat A s') (hc : den A c = some cb) :
    EnvRel A (CoreSem.restore ρs (if cb then ρa else ρb)) res := by
  obtain ⟨-, -, -, hr⟩ := mergeEnv_ok hm
  intro x
  obtain ⟨hdom, hval⟩ := hr x
  have h1 := hs x
  rw [restoreV_lookup]
  cases hsx : saved.lookup x with
  | none =>
    rw [hsx] at h1 hdom
    have : res.lookup x = none := by simpa using hdom
    rw [this]
    cases hρ : ρs.lookup x <;> simp_all [ER]
  | some v0 =>
    rw [hsx] at h1
    cases hρ : ρs.lookup x with
    | none => rw [hρ] at h1; exact h1.elim
    | some w0 =>
      rw [hρ] at h1
      cases hrx : res.lookup x with
      | none => simp [hrx, hsx] at hdom
      | some k =>
        have hk := hval k v0 hrx hsx A cb hS hc
        simp only [Option.map_some, ER]
        apply vrel_congr hk.symm
        cases cb with
        | true =>
          have := ha rfl x
          simp only [ite_true]
          cases hax : ρa.lookup x <;> cases hex : ea.lookup x <;> simp_all [ER]
        | false =>
          have := hb rfl x
          simp only [Bool.false_eq_true, ite_false]
          cases hax : ρb.lookup x <;> cases hex : eb.lookup x <;> simp_all [ER]

theorem pe_and {n : Nat} (ih : All n) {cx : Ctx} {t : Core.Ty} {pos : Pos} {l r0 : Expr} :
    PE1 n cx (.binary t pos .and l r0) := by
  intro s s' r h
  simp only [exprC] at h
  obtain ⟨ra?, s1, h1, h2⟩ := bind_ok h
  obtain ⟨x1, o1⟩ := ih.e cx l s s1 ra? h1
  cases ra? with
  | none => exact absurd h2 refuse_ne
  | some ka =>
  simp only at h2
  replace h2 := scalar_bind h2; obtain ⟨ka, rfl, h2⟩ := h2
  have e1 : (BinOp.and == BinOp.and || BinOp.and == BinOp.or) = true := rfl
  have e2 : (BinOp.and == BinOp.and) = true := rfl
  simp only [e1, e2, ite_true] at h2
  obtain ⟨x, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨rfl, hx⟩ := asBool_ok h3
  subst hx
  obtain ⟨saved, s3, h5, h6⟩ := bind_ok h4
  obtain ⟨rfl, rfl⟩ := get_ok h5
  obtain ⟨_, s4, h7, h8⟩ := bind_ok h6
  have := set_ok h7; subst this
  obtain ⟨rb?, s5, h9, h10⟩ := bind_ok h8
  obtain ⟨x2, o2⟩ := ih.e cx r0 _ s5 rb? h9
  cases rb? with
  | none =>
    simp only at h10
    exact absurd h10 refuse_bind_ne
  | some kb =>
  simp only at h10
  replace h10 := scalar_bind h10; obtain ⟨kb, rfl, h10⟩ := h10
  obtain ⟨y, s6, h11, h12⟩ := bind_ok h10
  obtain ⟨rfl, hy⟩ := asBool_ok h11
  subst hy
  obtain ⟨sr, s7, h13, h14⟩ := bind_ok h12
  obtain ⟨rfl, rfl⟩ := get_ok h13
  obtain ⟨env, s8, h15, h16⟩ := bind_ok h14
  obtain ⟨-, -, xm, -⟩ := mergeEnv_ok h15
  obtain ⟨_, s9, h17, h18⟩ := bind_ok h16
  have := modify_ok h17; subst this
  obtain ⟨rfl, rfl⟩ := pure_ok h18
  refine ⟨x1.trans ⟨⟨[], by simp⟩, fun d hd => xm.2 d (x2.2 d hd)⟩, fun A ρ m hS hρ hok => ?_⟩
  have hS8 : Sat A s8 := hS
  have hS7 := xm.sat hS8
  have hS3 : Sat A s3 := x2.sat hS7
  cases m with
  | zero => trivial
  | succ m =>
  have p1 := o1 A ρ m (by sat) hρ hok
  simp only [CoreSem.eval]
  cases hv : CoreSem.eval m cx.prog ρ l with
  | err => trivial
  | trap =>
    simp only [hv, OutE, rOk, vOk_s, kOk] at p1
    simp only [CoreSem.trap_bind, OutE, rOk, vOk_s, kOk, den]
    intro ⟨hk, hr⟩; apply p1 ⟨hk, ?_⟩
    revert hr; rw [den_eq A x]; cases ok A x <;> simp
  | ok q =>
    obtain ⟨u, ρ1⟩ := q
    simp only [hv, OutE, RelO, VRel_s] at p1
    obtain ⟨hk1, hr1, hρ1⟩ := p1
    simp only [CoreSem.ok_bind]
    cases u with
    | bool b =>
      have hxb := rel_bool.1 hr1
      cases b with
      | false =>
        simp only [CoreSem.pure_ok, OutE, RelO, VRel_s, rel_bool, den, hxb, Option.bind_eq_bind,
          Option.bind_some, Bool.false_eq_true, ite_false]
        refine ⟨hk1, by simp, ?_⟩
        have := EnvRel.merge (cb := false) (ρa := ρ1) hρ1 (fun h => nomatch h) (fun _ => hρ1) h15 hS8 hxb
        simp only [Bool.false_eq_true, ite_false] at this
        exact this.of_lookup (fun z => (restore_self ρ1 z).symm)
      | true =>
        simp only
        have hok2 : effOk A ({ s3 with eff := #[] } : St) := by simp [effOk, allOk]
        have p2 := o2 A ρ1 m (by sat) hρ1 hok2
        cases hw : CoreSem.eval m cx.prog ρ1 r0 with
        | err => trivial
        | trap =>
          simp only [hw, OutE, rOk, vOk_s, kOk] at p2
          simp only [CoreSem.trap_bind, OutE, rOk, vOk_s, kOk, den, hxb, Option.bind_eq_bind,
            Option.bind_some, ite_true, den_seqs]
          intro ⟨_, hr⟩
          apply p2
          revert hr
          split
          · rename_i hall
            intro hr
            refine ⟨hall, ?_⟩
            revert hr; rw [den_eq A y]; cases ok A y <;> simp
          · simp
        | ok q2 =>
          obtain ⟨u2, ρ2⟩ := q2
          simp only [hw, OutE, RelO, VRel_s] at p2
          obtain ⟨hk2, hr2, hρ2⟩ := p2
          simp only [CoreSem.ok_bind]
          cases u2 with
          | bool c =>
            have hyc := rel_bool.1 hr2
            simp only [CoreSem.pure_ok, OutE, RelO, VRel_s, rel_bool, den, hxb, Option.bind_eq_bind,
              Option.bind_some, ite_true, den_seqs]
            simp only [effOk] at hk2
            refine ⟨hk1, by simp [hk2, hyc], ?_⟩
            have := EnvRel.merge (cb := true) (ρb := ρ1) hρ1 (fun _ => hρ2) (fun h => nomatch h) h15 hS8 hxb
            simpa using this
          | _ => trivial
    | _ => trivial

theorem pe_or {n : Nat} (ih : All n) {cx : Ctx} {t : Core.Ty} {pos : Pos} {l r0 : Expr} :
    PE1 n cx (.binary t pos .or l r0) := by
  intro s s' r h
  simp only [exprC] at h
  obtain ⟨ra?, s1, h1, h2⟩ := bind_ok h
  obtain ⟨x1, o1⟩ := ih.e cx l s s1 ra? h1
  cases ra? with
  | none => exact absurd h2 refuse_ne
  | some ka =>
  simp only at h2
  replace h2 := scalar_bind h2; obtain ⟨ka, rfl, h2⟩ := h2
  have e1 : (BinOp.or == BinOp.and || BinOp.or == BinOp.or) = true := rfl
  have e2 : (BinOp.or == BinOp.and) = false := rfl
  simp only [e1, e2, ite_true, Bool.false_eq_true, ite_false] at h2
  obtain ⟨x, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨rfl, hx⟩ := asBool_ok h3
  subst hx
  obtain ⟨saved, s3, h5, h6⟩ := bind_ok h4
  obtain ⟨rfl, rfl⟩ := get_ok h5
  obtain ⟨_, s4, h7, h8⟩ := bind_ok h6
  have := set_ok h7; subst this
  obtain ⟨rb?, s5, h9, h10⟩ := bind_ok h8
  obtain ⟨x2, o2⟩ := ih.e cx r0 _ s5 rb? h9
  cases rb? with
  | none =>
    simp only at h10
    exact absurd h10 refuse_bind_ne
  | some kb =>
  simp only at h10
  replace h10 := scalar_bind h10; obtain ⟨kb, rfl, h10⟩ := h10
  obtain ⟨y, s6, h11, h12⟩ := bind_ok h10
  obtain ⟨rfl, hy⟩ := asBool_ok h11
  subst hy
  obtain ⟨sr, s7, h13, h14⟩ := bind_ok h12
  obtain ⟨rfl, rfl⟩ := get_ok h13
  obtain ⟨env, s8, h15, h16⟩ := bind_ok h14
  obtain ⟨-, -, xm, -⟩ := mergeEnv_ok h15
  obtain ⟨_, s9, h17, h18⟩ := bind_ok h16
  have := modify_ok h17; subst this
  obtain ⟨rfl, rfl⟩ := pure_ok h18
  refine ⟨x1.trans ⟨⟨[], by simp⟩, fun d hd => xm.2 d (x2.2 d hd)⟩, fun A ρ m hS hρ hok => ?_⟩
  have hS8 : Sat A s8 := hS
  have hS7 := xm.sat hS8
  have hS3 : Sat A s3 := x2.sat hS7
  cases m with
  | zero => trivial
  | succ m =>
  have p1 := o1 A ρ m (by sat) hρ hok
  simp only [CoreSem.eval]
  cases hv : CoreSem.eval m cx.prog ρ l with
  | err => trivial
  | trap =>
    simp only [hv, OutE, rOk, vOk_s, kOk] at p1
    simp only [CoreSem.trap_bind, OutE, rOk, vOk_s, kOk, den]
    intro ⟨hk, hr⟩; apply p1 ⟨hk, ?_⟩
    revert hr; rw [den_eq A x]; cases ok A x <;> simp
  | ok q =>
    obtain ⟨u, ρ1⟩ := q
    simp only [hv, OutE, RelO, VRel_s] at p1
    obtain ⟨hk1, hr1, hρ1⟩ := p1
    simp only [CoreSem.ok_bind]
    cases u with
    | bool b =>
      have hxb := rel_bool.1 hr1
      cases b with
      | true =>
        simp only [CoreSem.pure_ok, OutE, RelO, VRel_s, rel_bool, den, hxb, Option.bind_eq_bind,
          Option.bind_some, ite_true]
        refine ⟨hk1, by simp, ?_⟩
        have := EnvRel.merge (cb := true) (ρb := ρ1) hρ1 (fun _ => hρ1) (fun h => nomatch h) h15 hS8 hxb
        simp only [ite_true] at this
        exact this.of_lookup (fun z => (restore_self ρ1 z).symm)
      | false =>
        simp only
        have hok2 : effOk A ({ s3 with eff := #[] } : St) := by simp [effOk, allOk]
        have p2 := o2 A ρ1 m (by sat) hρ1 hok2
        cases hw : CoreSem.eval m cx.prog ρ1 r0 with
        | err => trivial
        | trap =>
          simp only [hw, OutE, rOk, vOk_s, kOk] at p2
          simp only [CoreSem.trap_bind, OutE, rOk, vOk_s, kOk, den, hxb, Option.bind_eq_bind,
            Option.bind_some, Bool.false_eq_true, ite_false, den_seqs]
          intro ⟨_, hr⟩
          apply p2
          revert hr
          split
          · rename_i hall
            intro hr
            refine ⟨hall, ?_⟩
            revert hr; rw [den_eq A y]; cases ok A y <;> simp
          · simp
        | ok q2 =>
          obtain ⟨u2, ρ2⟩ := q2
          simp only [hw, OutE, RelO, VRel_s] at p2
          obtain ⟨hk2, hr2, hρ2⟩ := p2
          simp only [CoreSem.ok_bind]
          cases u2 with
          | bool c =>
            have hyc := rel_bool.1 hr2
            simp only [CoreSem.pure_ok, OutE, RelO, VRel_s, rel_bool, den, hxb, Option.bind_eq_bind,
              Option.bind_some, Bool.false_eq_true, ite_false, den_seqs]
            simp only [effOk] at hk2
            refine ⟨hk1, by simp [hk2, hyc], ?_⟩
            have := EnvRel.merge (cb := false) (ρa := ρ1) hρ1 (fun h => nomatch h) (fun _ => hρ2) h15 hS8 hxb
            simpa using this
          | _ => trivial
    | _ => trivial

/-! ### `if` -/

theorem ite_value {ct : Tm .bool} {va vb r : Option KVal} {st st' : St}
    (h : (match va, vb with
      | some x, some y => some <$> mkIteV ct x y
      | none, none => pure none
      | _, _ => throw "kernel translation: branches of different types" : M (Option KVal)) st =
        .ok (r, st')) :
    st' = st ∧ ((va = none ∧ vb = none ∧ r = none) ∨
      ∃ x y k, va = some x ∧ vb = some y ∧ r = some k ∧
        ∀ A cb, den A ct = some cb → denV A k = denV A (if cb then x else y)) := by
  cases va <;> cases vb <;> simp only at h
  · obtain ⟨rfl, rfl⟩ := pure_ok h; exact ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  · exact absurd h throw_ne
  · exact absurd h throw_ne
  · obtain ⟨k, h1, rfl⟩ := map_ok h
    obtain ⟨rfl, hk⟩ := mkIteV_ok h1
    exact ⟨rfl, .inr ⟨_, _, k, rfl, rfl, rfl, hk⟩⟩

/-- The effects after an `if`: the condition's state, then the branch taken's effects. -/
theorem ite_effs {A : Env} {ct : Tm .bool} {cb : Bool} {saved sa sb : St} {e : List (String × KVal)}
    {ds : Option Defs} (hc : den A ct = some cb) :
    effOk A ({ env := e, eff := if sa.eff.isEmpty && sb.eff.isEmpty then saved.eff
        else saved.eff.push ⟨.bool, .ite ct (effTerm sa.eff) (effTerm sb.eff)⟩, defs := ds } : St) ↔
      effOk A saved ∧ effOk A (if cb then sa else sb) := by
  split
  · rename_i he
    simp only [Bool.and_eq_true, Array.isEmpty_iff] at he
    have ha : effOk A sa := by simp [effOk, allOk, he.1]
    have hb : effOk A sb := by simp [effOk, allOk, he.2]
    cases cb <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;>
      exact ⟨fun h => ⟨h, by assumption⟩, fun h => h.1⟩
  · rw [effOk_push]
    simp only [kOk, den, hc, Option.bind_eq_bind, Option.bind_some]
    cases cb <;> simp [den_effTerm] <;> split <;> simp_all

theorem ite_effs_saved {A : Env} {x : KT} {saved t : St} {c : Bool}
    (ht : t.eff = if c then saved.eff else saved.eff.push x) (h : effOk A t) : effOk A saved := by
  simp only [effOk, ht] at h
  revert h; split
  · exact id
  · intro h; exact (effOk_push.1 h).1

theorem pe_ite {n : Nat} (ih : All n) {cx : Ctx} {t : Core.Ty} {c a b : Expr} :
    PE1 n cx (.ite t c a b) := by
  intro s s' r h
  simp only [exprC] at h
  obtain ⟨rc?, s1, h1, h2⟩ := bind_ok h
  obtain ⟨x1, o1⟩ := ih.e cx c s s1 rc? h1
  cases rc? with
  | none => exact absurd h2 refuse_ne
  | some cv =>
  simp only at h2
  replace h2 := scalar_bind h2; obtain ⟨cv, rfl, h2⟩ := h2
  obtain ⟨ct, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨hs2, hcv⟩ := asBool_ok h3
  subst hcv
  rw [hs2] at h4
  obtain ⟨_, s3, h5, h6⟩ := bind_ok h4
  obtain ⟨renv, rext, reff⟩ := record_ok h5
  obtain ⟨saved, s4, h7, h8⟩ := bind_ok h6
  obtain ⟨rfl, rfl⟩ := get_ok h7
  obtain ⟨_, s5, h9, h10⟩ := bind_ok h8
  have := set_ok h9; subst this
  obtain ⟨va, sa, h11, h12⟩ := bind_ok h10
  obtain ⟨xa, oa⟩ := ih.e cx a _ sa va h11
  obtain ⟨sa', s6, h13, h14⟩ := bind_ok h12
  obtain ⟨rfl, rfl⟩ := get_ok h13
  obtain ⟨_, s7, h15, h16⟩ := bind_ok h14
  have := modify_ok h15; subst this
  obtain ⟨vb, sb, h17, h18⟩ := bind_ok h16
  obtain ⟨xb, ob⟩ := ih.e cx b _ sb vb h17
  obtain ⟨sb', s8, h19, h20⟩ := bind_ok h18
  obtain ⟨rfl, rfl⟩ := get_ok h19
  obtain ⟨env, s9, h21, h22⟩ := bind_ok h20
  obtain ⟨-, -, xm, -⟩ := mergeEnv_ok h21
  obtain ⟨_, s10, h23, h24⟩ := bind_ok h22
  have := modify_ok h23; subst this
  obtain ⟨rfl, hv⟩ := ite_value h24
  have xn : ∀ d ∈ St.named s4, d ∈ St.named s9 := fun d hd => xm.2 d (xb.2 d (xa.2 d hd))
  refine ⟨x1.trans (rext.trans ?_), fun A ρ m hS hρ hok => ?_⟩
  · refine ⟨?_, xn⟩
    simp only
    split
    · exact ⟨[], by simp⟩
    · exact ⟨_, Array.toList_push ..⟩
  have hS9 : Sat A s9 := hS
  have hS8 := xm.sat hS9
  have hS6 : Sat A s6 := xb.sat hS8
  have hS4 : Sat A s4 := xa.sat hS6
  cases m with
  | zero => trivial
  | succ m =>
  have p1 := o1 A ρ m (by sat) hρ hok
  simp only [CoreSem.eval]
  cases hc : CoreSem.eval m cx.prog ρ c with
  | err => trivial
  | trap =>
    simp only [hc, OutE, rOk, vOk_s] at p1
    simp only [CoreSem.trap_bind, OutE]
    intro ⟨hk, _⟩
    have := (reff A).1 (ite_effs_saved rfl hk)
    exact p1 ⟨this.1, this.2⟩
  | ok q =>
    obtain ⟨v, ρ1⟩ := q
    simp only [hc, OutE, RelO, VRel_s] at p1
    obtain ⟨hk1, hr1, hρ1⟩ := p1
    simp only [CoreSem.ok_bind]
    cases v with
    | bool cb =>
      have hcb := rel_bool.1 hr1
      have hk4 : effOk A s4 := (reff A).2 ⟨hk1, by simp [kOk, hcb]⟩
      have hρ4 : EnvRel A ρ1 s4.env := renv ▸ hρ1
      have hok0 : effOk A ({ s4 with eff := #[] } : St) := by simp [effOk, allOk]
      have hok0b : effOk A ({ s6 with env := s4.env, eff := #[] } : St) := by simp [effOk, allOk]
      have hfin := ite_effs (e := env) (ds := s9.defs) (saved := s4) (sa := s6) (sb := s8) hcb
      cases cb with
      | true =>
        simp only [ite_true] at hfin
        have p2 := oa A ρ1 m (by sat) hρ4 hok0
        simp only
        cases hw : CoreSem.eval m cx.prog ρ1 a with
        | err => trivial
        | trap =>
          simp only [hw, OutE] at p2
          simp only [CoreSem.trap_bind, OutE]
          intro ⟨hk, hr⟩
          have hk6 := (hfin.1 hk).2
          rcases hv with ⟨rfl, rfl, rfl⟩ | ⟨x, y, k, rfl, rfl, rfl, hkx⟩
          · exact p2 ⟨hk6, rfl⟩
          · apply p2 ⟨hk6, ?_⟩
            have := hkx A true hcb
            simp only [ite_true] at this
            simp only [rOk, vOk] at hr ⊢
            rw [this] at hr; exact hr
        | ok q2 =>
          obtain ⟨u, ρ2⟩ := q2
          simp only [hw, OutE] at p2
          obtain ⟨hk6, hr6, hρ6⟩ := p2
          simp only [CoreSem.ok_bind, CoreSem.pure_ok, OutE]
          refine ⟨hfin.2 ⟨hk4, hk6⟩, ?_, ?_⟩
          · rcases hv with ⟨rfl, rfl, rfl⟩ | ⟨x, y, k, rfl, rfl, rfl, hkx⟩
            · exact hr6
            · have := hkx A true hcb
              simp only [ite_true] at this
              exact vrel_congr this.symm hr6
          · have := EnvRel.merge (cb := true) (ρb := ρ1) hρ4 (fun _ => hρ6) (fun h => nomatch h) h21 hS9 hcb
            simpa using this
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hfin
        have p2 := ob A ρ1 m (by sat) hρ4 hok0b
        simp only
        cases hw : CoreSem.eval m cx.prog ρ1 b with
        | err => trivial
        | trap =>
          simp only [hw, OutE] at p2
          simp only [CoreSem.trap_bind, OutE]
          intro ⟨hk, hr⟩
          have hk9 := (hfin.1 hk).2
          rcases hv with ⟨rfl, rfl, rfl⟩ | ⟨x, y, k, rfl, rfl, rfl, hkx⟩
          · exact p2 ⟨hk9, rfl⟩
          · apply p2 ⟨hk9, ?_⟩
            have := hkx A false hcb
            simp only [Bool.false_eq_true, ite_false] at this
            simp only [rOk, vOk] at hr ⊢
            rw [this] at hr; exact hr
        | ok q2 =>
          obtain ⟨u, ρ2⟩ := q2
          simp only [hw, OutE] at p2
          obtain ⟨hk9, hr9, hρ9⟩ := p2
          simp only [CoreSem.ok_bind, CoreSem.pure_ok, OutE]
          refine ⟨hfin.2 ⟨hk4, hk9⟩, ?_, ?_⟩
          · rcases hv with ⟨rfl, rfl, rfl⟩ | ⟨x, y, k, rfl, rfl, rfl, hkx⟩
            · exact hr9
            · have := hkx A false hcb
              simp only [Bool.false_eq_true, ite_false] at this
              exact vrel_congr this.symm hr9
          · have := EnvRel.merge (cb := false) (ρa := ρ1) hρ4 (fun h => nomatch h) (fun _ => hρ9) h21 hS9 hcb
            simpa using this
    | _ => trivial

/-! ### Conversions -/

/-- An operation of one operand: strict in it, and `f` of its value. -/
theorem lift1 {p : Program} {a : Expr} {s1 : St} {v k : KT} {A : Env} {ρ : VEnv} {m : Nat}
    {f : Value → R Value} (o : OutE A (CoreSem.eval m p ρ a) s1 (some (.s v)))
    (hstrict : kOk A k = true → kOk A v = true) (hval : ∀ x, Rel A x v → OutV A (f x) k) :
    OutE A (do let (x, ρ1) ← CoreSem.eval m p ρ a; let r ← f x; pure (r, ρ1)) s1 (some (.s k)) := by
  cases hv : CoreSem.eval m p ρ a with
  | err => trivial
  | trap =>
    simp only [hv, OutE, rOk, vOk_s] at o
    simp only [CoreSem.trap_bind, OutE, rOk, vOk_s]
    exact fun ⟨hk, hr⟩ => o ⟨hk, hstrict hr⟩
  | ok q =>
    obtain ⟨x, ρ1⟩ := q
    simp only [hv, OutE, RelO, VRel_s] at o
    obtain ⟨hk1, hr1, hρ1⟩ := o
    have := hval x hr1
    simp only [CoreSem.ok_bind]
    cases he : f x with
    | err => trivial
    | trap =>
      simp only [he, OutV_trap] at this
      simp only [CoreSem.trap_bind, OutE, rOk, vOk_s, this]; simp
    | ok u =>
      simp only [he, OutV_ok] at this
      simp only [CoreSem.ok_bind, CoreSem.pure_ok, OutE, RelO, VRel_s]
      exact ⟨hk1, this, hρ1⟩

theorem ok_of_kOk {A : Env} {ty : Ty} {t : Tm ty} : kOk A ⟨ty, t⟩ = ok A t := by
  simp [kOk, ok_isSome]

theorem pe_cast {n : Nat} (ih : All n) {cx : Ctx} {t : Core.Ty} {ck : CastKind} {a : Expr} :
    PE1 n cx (.cast t ck a) := by
  intro s s' r h
  simp only [exprC] at h
  obtain ⟨r?, s1, h1, h2⟩ := bind_ok h
  obtain ⟨x1, o1⟩ := ih.e cx a s s1 r? h1
  cases r? with
  | none => exact absurd h2 refuse_ne
  | some v =>
  simp only at h2
  replace h2 := scalar_bind h2; obtain ⟨v, rfl, h2⟩ := h2
  obtain ⟨ty?, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨rfl, hty⟩ := tyOf_ok h3
  rcases hty with ⟨rfl, rfl⟩ | ⟨wt, rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals try (exact absurd h4 refuse_ne)
  obtain ⟨vty, tv⟩ := v
  have hev : ∀ m ρ, CoreSem.eval (m + 1) cx.prog ρ (.cast (.uint wt) ck a) = (do
      let (x, ρ1) ← CoreSem.eval m cx.prog ρ a
      let r ← CoreSem.evalCast (.uint wt) ck x
      pure (r, ρ1)) := fun _ _ => rfl
  cases ck <;> cases vty <;> simp only at h4 <;> try exact absurd h4 refuse_ne
  · -- zext
    rename_i fw
    obtain ⟨x, s3, h5, h6⟩ := bind_ok h4
    obtain ⟨rfl, hx⟩ := asBV_ok h5
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hx; subst hx
    obtain ⟨rfl, rfl⟩ := pure_ok h6
    refine ⟨x1, fun A ρ m hS hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m =>
    rw [hev]
    refine lift1 (o1 A ρ m (by sat) hρ hok) (fun hk => by simpa [ok_of_kOk, Kernel.ok] using hk) (fun u hu => ?_)
    cases u with
    | uint wf nf =>
      obtain ⟨X, hX, rfl, rfl⟩ := rel_uint.1 hu
      simp only [CoreSem.evalCast]
      by_cases hn : X.toNat < 2 ^ wt.bits
      · simp only [hn, ite_true, OutV_ok, rel_uint, den, hX, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq, exists_eq_left', true_and, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt hn]
      · simp only [hn, ite_false, OutV_err]
    | _ => simp [CoreSem.evalCast]
  · -- trunc
    rename_i fw
    obtain ⟨x, s3, h5, h6⟩ := bind_ok h4
    obtain ⟨rfl, hx⟩ := asBV_ok h5
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hx; subst hx
    obtain ⟨rfl, rfl⟩ := pure_ok h6
    refine ⟨x1, fun A ρ m hS hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m =>
    rw [hev]
    refine lift1 (o1 A ρ m (by sat) hρ hok) (fun hk => by simpa [ok_of_kOk, Kernel.ok] using hk) (fun u hu => ?_)
    cases u with
    | uint wf nf =>
      obtain ⟨X, hX, rfl, rfl⟩ := rel_uint.1 hu
      simp only [CoreSem.evalCast, OutV_ok, rel_uint, den, hX, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq, exists_eq_left', true_and, BitVec.toNat_setWidth]
    | _ => simp [CoreSem.evalCast]
  · -- Bool to a word
    obtain ⟨x, s3, h5, h6⟩ := bind_ok h4
    obtain ⟨rfl, hx⟩ := asBool_ok h5
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hx; subst hx
    obtain ⟨rfl, rfl⟩ := pure_ok h6
    refine ⟨x1, fun A ρ m hS hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m =>
    rw [hev]
    refine lift1 (o1 A ρ m (by sat) hρ hok) (fun hk => by
      simp only [ok_of_kOk, Kernel.ok, Bool.and_eq_true] at hk ⊢; exact hk.1) (fun u hu => ?_)
    cases u with
    | bool b =>
      have hb := rel_bool.1 hu
      have h1w : 1 < 2 ^ wt.bits := Nat.one_lt_two_pow (by cases wt <;> simp [Width.bits])
      cases b <;> simp [CoreSem.evalCast, rel_uint, den, hb, Nat.mod_eq_of_lt h1w]
    | _ => simp [CoreSem.evalCast]
  · -- checked
    rename_i fw
    obtain ⟨x, s3, h5, h6⟩ := bind_ok h4
    obtain ⟨rfl, hx⟩ := asBV_ok h5
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hx; subst hx
    split at h6
    · obtain ⟨_, _, g, _⟩ := bind_ok h6; exact absurd g refuse_ne
    by_cases hlt : wt.bits < fw
    · simp only [hlt, ite_true] at h6
      obtain ⟨rfl, rfl⟩ := pure_ok h6
      refine ⟨x1, fun A ρ m hS hρ hok => ?_⟩
      cases m with
      | zero => trivial
      | succ m =>
      rw [hev]
      refine lift1 (o1 A ρ m (by sat) hρ hok) (fun hk => by
        simp only [ok_of_kOk, Kernel.ok, Bool.and_eq_true] at hk ⊢; exact hk.1.1.1) (fun u hu => ?_)
      cases u with
      | uint wf nf =>
        obtain ⟨X, hX, rfl, rfl⟩ := rel_uint.1 hu
        have hp : 2 ^ wt.bits - 1 < 2 ^ wf.bits := by
          have h2 : 2 ^ wt.bits ≤ 2 ^ wf.bits := Nat.pow_le_pow_right (by decide) (by omega)
          have h3 : 0 < 2 ^ wt.bits := Nat.two_pow_pos _
          omega
        simp only [CoreSem.evalCast]
        by_cases hn : X.toNat < 2 ^ wt.bits
        · have hle : X.toNat ≤ 2 ^ wt.bits - 1 := by omega
          simp only [hn, ite_true, OutV_ok, rel_uint, den, hX, Option.bind_eq_bind, Option.bind_some,
            COp.eval, BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp, hle, decide_true,
            ite_true, Option.some.injEq, exists_eq_left', true_and, BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt hn, Option.pure_def]
        · have hle : ¬ X.toNat ≤ 2 ^ wt.bits - 1 := by have := Nat.two_pow_pos wt.bits; omega
          simp only [hn, ite_false, OutV_trap, kOk, den, hX, Option.bind_eq_bind, Option.bind_some,
            COp.eval, BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp, hle, decide_false,
            Bool.false_eq_true, ite_false, Option.isSome_none, Option.pure_def]
      | _ => simp [CoreSem.evalCast]
    · simp only [hlt, ite_false] at h6
      obtain ⟨rfl, rfl⟩ := pure_ok h6
      refine ⟨x1, fun A ρ m hS hρ hok => ?_⟩
      cases m with
      | zero => trivial
      | succ m =>
      rw [hev]
      refine lift1 (o1 A ρ m (by sat) hρ hok) (fun hk => by simpa [ok_of_kOk, Kernel.ok] using hk) (fun u hu => ?_)
      cases u with
      | uint wf nf =>
        obtain ⟨X, hX, rfl, rfl⟩ := rel_uint.1 hu
        have hn : X.toNat < 2 ^ wt.bits :=
          Nat.lt_of_lt_of_le X.isLt (Nat.pow_le_pow_right (by decide) (by omega))
        simp only [CoreSem.evalCast, hn, ite_true, OutV_ok, rel_uint, den, hX, Option.bind_eq_bind,
          Option.bind_some, Option.pure_def, Option.some.injEq, exists_eq_left', true_and,
          BitVec.toNat_setWidth, Nat.mod_eq_of_lt hn]
      | _ => simp [CoreSem.evalCast]

/-! ### Intrinsics -/

theorem bv_rotl_val {w : Nat} (hw : 0 < w) (X K : BitVec w) :
    ((X <<< (K % BitVec.ofNat w w)) ||| (X >>> (BitVec.ofNat w w - K % BitVec.ofNat w w))).toNat =
      CoreSem.rotl w X.toNat K.toNat := by
  have hwl : w < 2 ^ w := Nat.lt_two_pow_self
  have hm : (K % BitVec.ofNat w w).toNat = K.toNat % w := by
    simp [BitVec.toNat_umod, Nat.mod_eq_of_lt hwl]
  have hml : K.toNat % w < w := Nat.mod_lt _ hw
  have hr : (BitVec.ofNat w w - K % BitVec.ofNat w w).toNat = w - K.toNat % w := by
    rw [BitVec.toNat_sub, hm]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwl]
    rw [show 2 ^ w - K.toNat % w + w = (w - K.toNat % w) + 2 ^ w by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_or, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_shiftLeft,
    BitVec.toNat_ushiftRight, hm, hr]
  unfold CoreSem.rotl
  simp only
  by_cases h0 : K.toNat % w = 0
  · simp only [h0, ite_true, Nat.shiftLeft_zero, Nat.sub_zero, Nat.mod_eq_of_lt X.isLt]
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt X.isLt, Nat.or_zero]
  · simp only [h0, ite_false]

theorem bv_rotr_val {w : Nat} (hw : 0 < w) (X K : BitVec w) :
    ((X >>> (K % BitVec.ofNat w w)) ||| (X <<< (BitVec.ofNat w w - K % BitVec.ofNat w w))).toNat =
      CoreSem.rotl w X.toNat (w - K.toNat % w) := by
  have hwl : w < 2 ^ w := Nat.lt_two_pow_self
  have hm : (K % BitVec.ofNat w w).toNat = K.toNat % w := by
    simp [BitVec.toNat_umod, Nat.mod_eq_of_lt hwl]
  have hml : K.toNat % w < w := Nat.mod_lt _ hw
  have hr : (BitVec.ofNat w w - K % BitVec.ofNat w w).toNat = w - K.toNat % w := by
    rw [BitVec.toNat_sub, hm]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwl]
    rw [show 2 ^ w - K.toNat % w + w = (w - K.toNat % w) + 2 ^ w by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_or, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_shiftLeft,
    BitVec.toNat_ushiftRight, hm, hr]
  unfold CoreSem.rotl
  simp only
  by_cases h0 : K.toNat % w = 0
  · have : (w - 0) % w = 0 := by simp
    simp only [h0, Nat.sub_zero, Nat.mod_self, ite_true, Nat.shiftRight_zero]
    rw [Nat.shiftLeft_eq, Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod, Nat.or_zero]
  · have hk : (w - K.toNat % w) % w = w - K.toNat % w := Nat.mod_eq_of_lt (by omega)
    have hne : w - K.toNat % w ≠ 0 := by omega
    simp only [hk, hne, ite_false, show w - (w - K.toNat % w) = K.toNat % w by omega]
    exact Nat.or_comm _ _

theorem bv_mulhi_val {w : Nat} (X Y : BitVec w) :
    (BitVec.extractLsb' w w (BitVec.setWidth (2 * w) X * BitVec.setWidth (2 * w) Y)).toNat =
      (X.toNat * Y.toNat) >>> w := by
  have hx := X.isLt; have hy := Y.isLt
  have hm : X.toNat * Y.toNat < 2 ^ (2 * w) := by
    rw [show 2 * w = w + w by omega, Nat.pow_add]; exact Nat.mul_lt_mul'' hx hy
  have h2 : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_mul, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega : X.toNat < 2 ^ (2*w)), Nat.mod_eq_of_lt (by omega : Y.toNat < 2 ^ (2*w)),
    Nat.mod_eq_of_lt hm]
  apply Nat.mod_eq_of_lt
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, show w + w = 2 * w by omega]; exact hm)

theorem bv_mulwide_val {w v : Nat} (X Y : BitVec w) (h : X.toNat * Y.toNat < 2 ^ v) :
    (BitVec.setWidth v X * BitVec.setWidth v Y).toNat = X.toNat * Y.toNat := by
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth, ← Nat.mul_mod,
    Nat.mod_eq_of_lt h]

/-- An operation of two operands evaluated left to right. -/
theorem lift2 {p : Program} {args : List Expr} {s1 : St} {a b k : KT} {A : Env} {ρ : VEnv} {m : Nat}
    {f : List Value → R Value} (o : OutEs A (CoreSem.evals m p ρ args) s1 [some (.s a), some (.s b)])
    (hstrict : kOk A k = true → kOk A a = true ∧ kOk A b = true)
    (hval : ∀ x y, Rel A x a → Rel A y b → OutV A (f [x, y]) k) :
    OutE A (do let (vs, ρ1) ← CoreSem.evals m p ρ args; let r ← f vs; pure (r, ρ1)) s1 (some (.s k)) := by
  cases hv : CoreSem.evals m p ρ args with
  | err => trivial
  | trap =>
    simp only [hv, OutEs, List.all_cons, List.all_nil, rOk, vOk_s, Bool.and_true, Bool.and_eq_true] at o
    simp only [CoreSem.trap_bind, OutE, rOk, vOk_s]
    exact fun ⟨hk, hr⟩ => o ⟨hk, hstrict hr⟩
  | ok q =>
    obtain ⟨vs, ρ1⟩ := q
    simp only [hv, OutEs] at o
    obtain ⟨hk1, hr1, hρ1⟩ := o
    match vs, hr1 with
    | [x, y], ⟨hx, hy, _⟩ =>
      have := hval x y (by simpa only [RelO, VRel_s] using hx) (by simpa only [RelO, VRel_s] using hy)
      simp only [CoreSem.ok_bind]
      cases he : f [x, y] with
      | err => trivial
      | trap =>
        simp only [he, OutV_trap] at this
        simp only [CoreSem.trap_bind, OutE, rOk, vOk_s, this]; simp
      | ok u =>
        simp only [he, OutV_ok] at this
        simp only [CoreSem.ok_bind, CoreSem.pure_ok, OutE, RelO, VRel_s]
        exact ⟨hk1, this, hρ1⟩

theorem Width.bits_pos (w : Width) : 0 < w.bits := by cases w <;> simp [Width.bits]

theorem pe_intrinsic {n : Nat} (ih : All n) {cx : Ctx} {t : Core.Ty} {op : Intrinsic}
    {args : List Expr} : PE1 n cx (.intrinsic t op args) := by
  intro s s' r h
  simp only [exprC] at h
  obtain ⟨vs, s1, h1, h2⟩ := bind_ok h
  obtain ⟨x1, o1⟩ := ih.es cx args s s1 vs h1
  obtain ⟨ty?, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨rfl, hty⟩ := tyOf_ok h3
  rcases hty with ⟨rfl, rfl⟩ | ⟨wt, rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals try (exact absurd h4 refuse_ne)
  have hev : ∀ m ρ, CoreSem.eval (m + 1) cx.prog ρ (.intrinsic (.uint wt) op args) = (do
      let (xs, ρ1) ← CoreSem.evals m cx.prog ρ args
      let r ← CoreSem.evalIntrinsic (.uint wt) op xs
      pure (r, ρ1)) := fun _ _ => rfl
  cases op <;> rcases vs with _ | ⟨_ | (a | _), _ | ⟨_ | (b | _), _ | ⟨c, rest⟩⟩⟩ <;> simp only at h4 <;>
    try exact absurd h4 refuse_ne
  · -- mulHi
    obtain ⟨x, s3, h5, h6⟩ := bind_ok h4
    obtain ⟨rfl, hx⟩ := asBV_ok h5
    obtain ⟨y, s4, h7, h8⟩ := bind_ok h6
    obtain ⟨rfl, hy⟩ := asBV_ok h7
    subst hx hy
    obtain ⟨rfl, rfl⟩ := pure_ok h8
    refine ⟨x1, fun A ρ m hS hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m =>
    rw [hev]
    refine lift2 (o1 A ρ m (by sat) hρ hok) (fun hk => by
      simp only [ok_of_kOk, Kernel.ok, Bool.and_eq_true] at hk ⊢; exact hk) (fun u1 u2 hu1 hu2 => ?_)
    cases u1 with
    | uint w1 n1 =>
      cases u2 with
      | uint w2 n2 =>
        obtain ⟨X, hX, hw1, rfl⟩ := rel_uint.1 hu1
        obtain ⟨Y, hY, hw2, rfl⟩ := rel_uint.1 hu2
        have e1 := Width.bits_inj hw1; have e2 := Width.bits_inj hw2
        subst e1 e2
        simp only [CoreSem.evalIntrinsic, and_self, ite_true, OutV_ok, rel_uint, den, hX, hY,
          Option.bind_eq_bind, Option.bind_some, Option.pure_def, BOp.eval, Option.some.injEq,
          exists_eq_left', true_and, bv_mulhi_val]
      | _ => simp [CoreSem.evalIntrinsic]
    | _ => simp [CoreSem.evalIntrinsic]
  · -- mulWide
    obtain ⟨w, s3, h5, h6⟩ := bind_ok h4
    obtain ⟨rfl, haw⟩ := widthOf_ok h5
    obtain ⟨x, s4, h7, h8⟩ := bind_ok h6
    obtain ⟨rfl, hx⟩ := asBV_ok h7
    obtain ⟨y, s5, h9, h10⟩ := bind_ok h8
    obtain ⟨rfl, hy⟩ := asBV_ok h9
    subst hx hy
    obtain ⟨rfl, rfl⟩ := pure_ok h10
    refine ⟨x1, fun A ρ m hS hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m =>
    rw [hev]
    refine lift2 (o1 A ρ m (by sat) hρ hok) (fun hk => by
      simp only [ok_of_kOk, Kernel.ok, Bool.and_eq_true] at hk ⊢; exact hk) (fun u1 u2 hu1 hu2 => ?_)
    cases u1 with
    | uint w1 n1 =>
      cases u2 with
      | uint w2 n2 =>
        obtain ⟨X, hX, hw1, rfl⟩ := rel_uint.1 hu1
        obtain ⟨Y, hY, hw2, rfl⟩ := rel_uint.1 hu2
        subst hw1
        have e2 := Width.bits_inj hw2
        subst e2
        simp only [CoreSem.evalIntrinsic, true_and]
        by_cases hl : X.toNat * Y.toNat < 2 ^ wt.bits
        · simp only [hl, ite_true, OutV_ok, rel_uint, den, hX, hY,
            Option.bind_eq_bind, Option.bind_some, Option.pure_def, BOp.eval, Option.some.injEq,
            exists_eq_left', true_and, bv_mulwide_val X Y hl]
        · simp only [hl, ite_false, OutV_err]
      | _ => simp [CoreSem.evalIntrinsic]
    | _ => simp [CoreSem.evalIntrinsic]
  · -- rotl
    obtain ⟨x, s3, h5, h6⟩ := bind_ok h4
    obtain ⟨rfl, hx⟩ := asBV_ok h5
    obtain ⟨y, s4, h7, h8⟩ := bind_ok h6
    obtain ⟨rfl, hy⟩ := asBV_ok h7
    subst hx hy
    obtain ⟨rfl, rfl⟩ := pure_ok h8
    refine ⟨x1, fun A ρ m hS hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m =>
    rw [hev]
    refine lift2 (o1 A ρ m (by sat) hρ hok) (fun hk => by
      simp only [rot, ite_true, ok_of_kOk, Kernel.ok, Bool.and_eq_true, Bool.and_true] at hk ⊢
      exact ⟨hk.1.1, hk.1.2⟩) (fun u1 u2 hu1 hu2 => ?_)
    cases u1 with
    | uint w1 n1 =>
      cases u2 with
      | uint w2 n2 =>
        obtain ⟨X, hX, hw1, rfl⟩ := rel_uint.1 hu1
        obtain ⟨Y, hY, hw2, rfl⟩ := rel_uint.1 hu2
        have e1 := Width.bits_inj hw1; have e2 := Width.bits_inj hw2
        subst e1 e2
        simp only [CoreSem.evalIntrinsic, and_self, ite_true, OutV_ok, rel_uint, rot, den, hX, hY,
          Option.bind_eq_bind, Option.bind_some, Option.pure_def, BOp.eval, Option.some.injEq,
          exists_eq_left', true_and]
        exact bv_rotl_val (Width.bits_pos _) X Y
      | _ => simp [CoreSem.evalIntrinsic]
    | _ => simp [CoreSem.evalIntrinsic]
  · -- rotr
    obtain ⟨x, s3, h5, h6⟩ := bind_ok h4
    obtain ⟨rfl, hx⟩ := asBV_ok h5
    obtain ⟨y, s4, h7, h8⟩ := bind_ok h6
    obtain ⟨rfl, hy⟩ := asBV_ok h7
    subst hx hy
    obtain ⟨rfl, rfl⟩ := pure_ok h8
    refine ⟨x1, fun A ρ m hS hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m =>
    rw [hev]
    refine lift2 (o1 A ρ m (by sat) hρ hok) (fun hk => by
      simp only [rot, Bool.false_eq_true, ite_false, ok_of_kOk, Kernel.ok, Bool.and_eq_true,
        Bool.and_true] at hk ⊢
      exact ⟨hk.1.1, hk.1.2⟩) (fun u1 u2 hu1 hu2 => ?_)
    cases u1 with
    | uint w1 n1 =>
      cases u2 with
      | uint w2 n2 =>
        obtain ⟨X, hX, hw1, rfl⟩ := rel_uint.1 hu1
        obtain ⟨Y, hY, hw2, rfl⟩ := rel_uint.1 hu2
        have e1 := Width.bits_inj hw1; have e2 := Width.bits_inj hw2
        subst e1 e2
        simp only [CoreSem.evalIntrinsic, and_self, ite_true, OutV_ok, rel_uint, rot,
          Bool.false_eq_true, ite_false, den, hX, hY,
          Option.bind_eq_bind, Option.bind_some, Option.pure_def, BOp.eval, Option.some.injEq,
          exists_eq_left', true_and]
        exact bv_rotr_val (Width.bits_pos _) X Y
      | _ => simp [CoreSem.evalIntrinsic]
    | _ => simp [CoreSem.evalIntrinsic]

/-! ### Primitives -/

theorem bit_eq_one {w : Nat} (X : BitVec w) (i : Nat) :
    (X.extractLsb' i 1 == 1#1) = X.toNat.testBit i := by
  have h : ∀ y : BitVec 1, (y == 1#1) = y.getLsbD 0 := by decide
  rw [h, BitVec.getLsbD_extractLsb']
  simp [BitVec.getLsbD]

theorem den_firstBit {A : Env} {w : Nat} {x : Tm (.bv w)} {X : BitVec w} (hX : den A x = some X)
    (pos : Nat → Nat) (is : List Nat) :
    den A (firstBit pos x is) =
      some (BitVec.ofNat w ((is.find? fun i => X.toNat.testBit (pos i)).getD w)) := by
  induction is with
  | nil => simp [firstBit, den]
  | cons i is ih =>
    simp only [firstBit, List.foldr_cons] at ih ⊢
    simp only [den, hX, COp.eval, Option.bind_eq_bind, Option.bind_some, Option.pure_def, ih,
      List.find?_cons, show BitVec.ofNat 1 1 = 1#1 from rfl, bit_eq_one]
    cases X.toNat.testBit (pos i) <;> rfl

theorem ok_firstBit {A : Env} {w : Nat} {x : Tm (.bv w)} {pos : Nat → Nat} {is : List Nat}
    (hne : is ≠ []) (h : ok A (firstBit pos x is) = true) : ok A x = true := by
  cases is with
  | nil => exact absurd rfl hne
  | cons i is =>
    simp only [firstBit, List.foldr_cons, Kernel.ok, Bool.and_eq_true] at h
    exact h.1.1

theorem find_getD_le {w : Nat} (p : Nat → Bool) : ((List.range w).find? p).getD w ≤ w := by
  cases h : (List.range w).find? p with
  | none => exact Nat.le_refl _
  | some i =>
    have := List.mem_of_find?_eq_some h
    simp only [List.mem_range] at this
    exact Nat.le_of_lt this

theorem pe_prim {n : Nat} (ih : All n) {cx : Ctx} {t : Core.Ty} {p : Prim} {args : List Expr} :
    PE1 n cx (.prim t p args) := by
  intro s s' r h
  cases p with
  | scalar op =>
    rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp only [exprC] at h; exact absurd h refuse_ne
    · simp only [exprC] at h
      obtain ⟨r?, s1, h1, h2⟩ := bind_ok h
      obtain ⟨x1, o1⟩ := ih.e cx a s s1 r? h1
      cases r? with
      | none => exact absurd h2 refuse_ne
      | some v =>
      simp only at h2
      replace h2 := scalar_bind h2; obtain ⟨v, rfl, h2⟩ := h2
      obtain ⟨ty?, s2, h3, h4⟩ := bind_ok h2
      obtain ⟨rfl, hty⟩ := tyOf_ok h3
      rcases hty with ⟨rfl, rfl⟩ | ⟨wt, rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals try (exact absurd h4 refuse_ne)
      obtain ⟨x, s3, h5, h6⟩ := bind_ok h4
      obtain ⟨rfl, hx⟩ := asBV_ok h5
      subst hx
      have hev : ∀ m ρ, CoreSem.eval (m + 1) cx.prog ρ (.prim (.uint wt) (.scalar op) [a]) = (do
          let (x, ρ1) ← CoreSem.eval m cx.prog ρ a
          let r ← CoreSem.evalPrim (.uint wt) op x
          pure (r, ρ1)) := fun _ _ => rfl
      have hne : List.range wt.bits ≠ [] := by
        have := Width.bits_pos wt
        simp [List.range_eq_nil]; omega
      have hw : wt.bits < 2 ^ wt.bits := Nat.lt_two_pow_self
      cases op <;> simp only at h6 <;> try exact absurd h6 refuse_ne
      all_goals
        obtain ⟨rfl, rfl⟩ := pure_ok h6
        refine ⟨x1, fun A ρ m hS hρ hok => ?_⟩
        cases m with
        | zero => trivial
        | succ m =>
        rw [hev]
        refine lift1 (o1 A ρ m (by sat) hρ hok) (fun hk => by
          rw [ok_of_kOk] at hk ⊢; exact ok_firstBit hne hk) (fun u hu => ?_)
        cases u with
        | uint w1 n1 =>
          obtain ⟨X, hX, hw1, rfl⟩ := rel_uint.1 hu
          have e1 := Width.bits_inj hw1
          subst e1
          have hle := fun p => find_getD_le (w := wt.bits) p
          simp only [CoreSem.evalPrim, ite_true, OutV_ok, rel_uint, den_firstBit hX,
            Option.some.injEq, exists_eq_left', true_and, BitVec.toNat_ofNat,
            ScalarPrim.leadingZeros, ScalarPrim.trailingZeros, id]
          exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (hle _) hw)
        | _ => simp [CoreSem.evalPrim]
    · simp only [exprC] at h; exact absurd h refuse_ne
  | _ => simp only [exprC] at h; exact absurd h refuse_ne

/-! ## The induction -/

theorem punrollBrk_succ {n : Nat} (ih : All n) : PUnrollBrk (n + 1) := by
  intro cx x w pre c ss ks s s' u h
  cases ks with
  | nil =>
    simp only [unrollBrk] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨Ext.refl _, fun A ρ m k hi hks _ hS hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m =>
      have : ¬ k < hi := by
        intro hk; have := hks.symm; rw [List.range'_eq_nil_iff] at this; omega
      simp only [CoreSem.loopBrk, this, ite_false]
      exact ⟨hok, hρ⟩
  | cons k1 ks =>
    simp only [unrollBrk] at h
    obtain ⟨_, s1, h1, h2⟩ := bind_ok h
    have := bindVar_ok h1; subst this
    obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨e1, ih1⟩ := ih.stmts cx pre _ s2 () h3
    obtain ⟨cv?, s3, h5, h6⟩ := bind_ok h4
    obtain ⟨e2, ih2⟩ := ih.e cx c s2 s3 cv? h5
    cases cv? with
    | none => exact absurd h6 refuse_ne
    | some cv =>
    simp only at h6
    replace h6 := scalar_bind h6; obtain ⟨cv, rfl, h6⟩ := h6
    obtain ⟨ct, s4, h7, h8⟩ := bind_ok h6
    obtain ⟨hs4, hcv⟩ := asBool_ok h7
    subst hcv
    rw [hs4] at h8
    obtain ⟨_, s5, h9, h10⟩ := bind_ok h8
    obtain ⟨renv, rext, reff⟩ := record_ok h9
    obtain ⟨sa, sb, sm, env, ha, hb, hm, rfl⟩ := branch_eq h10
    obtain ⟨xa, iha⟩ := ih.stmts cx ss _ sa () ha
    obtain ⟨xb0, ihb⟩ := ih.unrollBrk cx x w pre c ss ks _ sb () hb
    obtain ⟨-, -, xm, -⟩ := mergeEnv_ok hm
    have xb : Ext s5 ({ sm with
        env, eff := if sa.eff.isEmpty && sb.eff.isEmpty then s5.eff
          else s5.eff.push ⟨.bool, .ite ct (effTerm sa.eff) (effTerm sb.eff)⟩ } : St) := by
      refine ⟨?_, fun d hd => xm.2 d (xb0.2 d (xa.2 d hd))⟩
      simp only
      split
      · exact ⟨[], by simp⟩
      · exact ⟨_, Array.toList_push ..⟩
    refine ⟨(show Ext s _ from .same [] (by simp) rfl).trans (e1.trans (e2.trans (rext.trans xb))),
      fun A ρ m k hi hks hhi hS hρ hok => ?_⟩
    have hSm : Sat A sm := hS
    have hSb : Sat A sb := xm.sat hSm
    have hSa : Sat A sa := xb0.sat hSb
    have hS5 : Sat A s5 := xa.sat hSa
    have hks' := hks.symm
    rw [List.range'_eq_cons_iff] at hks'
    obtain ⟨rfl, hlt0, hks⟩ := hks'
    have hlt : k < hi := by omega
    cases m with
    | zero => trivial
    | succ m =>
      simp only [CoreSem.loopBrk, hlt, ite_true]
      have hρ1 : EnvRel A (CoreSem.setVar ρ x (.uint w k)) ((x, .s (lit w.bits k)) :: s.env.filter (·.1 != x)) :=
        hρ.set (by simp only [VRel_s, Rel]; exact denK_lit A _ _ (by omega))
      have o1 := ih1 A _ m (by sat) hρ1 hok
      cases hv : CoreSem.execs m cx.prog (CoreSem.setVar ρ x (.uint w k)) pre with
      | err => trivial
      | trap =>
        simp only [hv, OutS] at o1
        exact fun hk => o1 (e2.effOk (rext.effOk (xb.effOk hk)))
      | ok ρ1 =>
        simp only [hv, OutS] at o1
        simp only [CoreSem.ok_bind]
        have o2 := ih2 A ρ1 m (by sat) o1.2 o1.1
        cases hc : CoreSem.eval m cx.prog ρ1 c with
        | err => trivial
        | trap =>
          simp only [hc, OutE, rOk, vOk_s] at o2
          exact fun hk => o2 ((reff A).1 (xb.effOk hk))
        | ok q =>
          obtain ⟨v, ρ2⟩ := q
          simp only [hc, OutE, RelO, VRel_s] at o2
          obtain ⟨hk2, hr2, hρ2⟩ := o2
          simp only [CoreSem.ok_bind]
          cases v with
          | bool cb =>
            have hcb := rel_bool.1 hr2
            have hk5 : effOk A s5 := (reff A).2 ⟨hk2, by simp [kOk, hcb]⟩
            have hρ5 : EnvRel A ρ2 s5.env := renv ▸ hρ2
            have hok0 : effOk A ({ s5 with eff := #[] } : St) := by simp [effOk, allOk]
            have hok0b : effOk A ({ sa with env := s5.env, eff := #[] } : St) := by simp [effOk, allOk]
            have hfin := ite_effs (e := env) (ds := sm.defs) (saved := s5) (sa := sa) (sb := sb) hcb
            cases cb with
            | true =>
              simp only [ite_true] at hfin
              have p := iha A ρ2 m (by sat) hρ5 hok0
              simp only
              cases hw : CoreSem.execs m cx.prog ρ2 ss with
              | err => trivial
              | trap => simp only [hw, OutS] at p; exact fun hk => p (hfin.1 hk).2
              | ok ρ3 =>
                simp only [hw, OutS] at p
                refine ⟨hfin.2 ⟨hk5, p.1⟩, ?_⟩
                have := EnvRel.merge (cb := true) (ρb := ρ2) hρ5 (fun _ => p.2) (fun h => nomatch h) hm hSm hcb
                simpa using this
            | false =>
              simp only [Bool.false_eq_true, ite_false] at hfin
              have p := ihb A ρ2 m (k + 1) hi (by rw [hks]; congr 1) hhi (by sat) hρ5 hok0b
              simp only
              cases hw : CoreSem.loopBrk m cx.prog ρ2 x w pre c ss (k + 1) hi with
              | err => trivial
              | trap => simp only [hw, OutS] at p; exact fun hk => p (hfin.1 hk).2
              | ok ρ3 =>
                simp only [hw, OutS] at p
                refine ⟨hfin.2 ⟨hk5, p.1⟩, ?_⟩
                have := EnvRel.merge (cb := false) (ρa := ρ2) hρ5 (fun h => nomatch h) (fun _ => p.2) hm hSm hcb
                simpa using this
          | _ => trivial

theorem pe_field {n : Nat} (ih : All n) {cx : Ctx} {t : Core.Ty} {a : Expr} {r0 f : String} {i : Nat} :
    PE1 n cx (.field t a r0 f i) := by
  intro s s' r h
  simp only [exprC] at h
  obtain ⟨v?, s1, h1, h2⟩ := bind_ok h
  obtain ⟨x1, o1⟩ := ih.e cx a s s1 v? h1
  cases v? with
  | none => exact absurd h2 refuse_ne
  | some v =>
  simp only at h2
  obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨renv, rext, reff⟩ := recordV_ok h3
  obtain ⟨k, h5, rfl⟩ := map_ok h4
  obtain ⟨rfl, hg⟩ := getStep_ok h5
  refine ⟨x1.trans rext, fun A ρ m hS hρ hok => ?_⟩
  cases m with
  | zero => trivial
  | succ m =>
  simp only [CoreSem.eval]
  have o := o1 A ρ m (by sat) hρ hok
  cases hv : CoreSem.eval m cx.prog ρ a with
  | err => trivial
  | trap =>
    simp only [hv, OutE, rOk] at o
    exact fun hk => o ((reff A).1 hk.1)
  | ok q =>
    obtain ⟨w, ρ1⟩ := q
    simp only [hv, OutE, RelO] at o
    obtain ⟨hk1, hw, hρ1⟩ := o
    simp only [CoreSem.ok_bind]
    cases w <;> try trivial
    rename_i nm vs
    simp only
    cases hx : vs[i]? with
    | none => trivial
    | some x =>
      exact ⟨(reff A).2 ⟨hk1, hw.ok⟩, hg A _ vs i x rfl hw rfl hx, renv ▸ hρ1⟩

theorem pe_index {n : Nat} (ih : All n) {cx : Ctx} {t : Core.Ty} {pos : Pos} {a i : Expr}
    {checked : Bool} : PE1 n cx (.index t pos a i checked) := by
  intro s s' r h
  simp only [exprC] at h
  obtain ⟨v?, s1, h1, h2⟩ := bind_ok h
  obtain ⟨x1, o1⟩ := ih.e cx a s s1 v? h1
  cases v? with
  | none => exact absurd h2 refuse_ne
  | some v =>
  simp only at h2
  obtain ⟨k?, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨x2, o2⟩ := ih.e cx i s1 s2 k? h3
  cases k? with
  | none => exact absurd h4 refuse_ne
  | some k =>
  simp only at h4
  replace h4 := scalar_bind h4; obtain ⟨k, rfl, h4⟩ := h4
  obtain ⟨_, s3, h5, h6⟩ := bind_ok h4
  obtain ⟨renv, rext, reff⟩ := recordV_ok h5
  obtain ⟨ks, s4, h7, h8⟩ := bind_ok h6
  obtain ⟨rfl, rfl⟩ := kidsOf_ok h7
  obtain ⟨st, s5, h9, h10⟩ := bind_ok h8
  obtain ⟨ienv, iext, ieff⟩ := idxStep_ok h9
  obtain ⟨u, h11, rfl⟩ := map_ok h10
  obtain ⟨rfl, hg⟩ := getStep_ok h11
  refine ⟨x1.trans (x2.trans (rext.trans iext)), fun A ρ m hS hρ hok => ?_⟩
  cases m with
  | zero => trivial
  | succ m =>
  simp only [CoreSem.eval]
  have o := o1 A ρ m (by sat) hρ hok
  cases hv : CoreSem.eval m cx.prog ρ a with
  | err => trivial
  | trap =>
    simp only [hv, OutE, rOk] at o
    intro hk
    have := (reff A).1 ((ieff A).1 hk.1).1
    exact o ⟨x2.effOk this.1, this.2⟩
  | ok q =>
    obtain ⟨w, ρ1⟩ := q
    simp only [hv, OutE, RelO] at o
    obtain ⟨hk1, hw, hρ1⟩ := o
    simp only [CoreSem.ok_bind]
    have p := o2 A ρ1 m (by sat) hρ1 hk1
    cases hj : CoreSem.eval m cx.prog ρ1 i with
    | err => trivial
    | trap =>
      simp only [hj, OutE, rOk, vOk_s] at p
      intro hk
      have := (ieff A).1 hk.1
      exact p ⟨((reff A).1 this.1).1, this.2⟩
    | ok q2 =>
      obtain ⟨j, ρ2⟩ := q2
      simp only [hj, OutE, RelO, VRel_s] at p
      obtain ⟨hk2, hj2, hρ2⟩ := p
      simp only [CoreSem.ok_bind]
      cases w <;> try trivial
      rename_i e vs
      cases j <;> try trivial
      rename_i wd j
      obtain ⟨vs', e1, hvs⟩ := VRel_agg.1 hw
      cases e1
      have hf := (ieff A).2 wd j hj2 ((reff A).2 ⟨hk2, hw.ok⟩)
      rw [← hvs.length] at hf
      simp only
      cases hx : vs[j]? with
      | none =>
        have hlt : ¬ j < vs.length := by simpa using hx
        cases checked with
        | true => exact fun hk => hf.2 rfl hlt hk.1
        | false => trivial
      | some x =>
        have hlt : j < vs.length := (List.getElem?_eq_some_iff.1 hx).1
        exact ⟨(hf.1 hlt).1, hg A _ vs j x (hf.1 hlt).2 hw rfl hx, (ienv.trans renv) ▸ hρ2⟩

/-- A new aggregate of the values of `es`. -/
theorem pack_ok {n : Nat} (ih : All n) {cx : Ctx} {es : List Expr} {mk : List Value → Value}
    (hmk : ∀ vs, CoreSem.kids? (mk vs) = some vs) {s s' : St} {r : Option KVal}
    (h : (do
      needAggs cx
      let vs ← exprs n cx es
      if vs.length > maxUnroll then refuse s!"aggregates of more than {maxUnroll} components"
      (some ∘ .agg) <$> packVals vs : M (Option KVal)) s = .ok (r, s')) :
    Ext s s' ∧ ∀ A ρ m, Sat A s' → EnvRel A ρ s.env → effOk A s →
      OutE A (do let (vs, ρ1) ← CoreSem.evals m cx.prog ρ es; pure (mk vs, ρ1)) s' r := by
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  obtain rfl := needAggs_ok h1
  obtain ⟨vs, s2, h3, h4⟩ := bind_ok h2
  split at h4
  · exact absurd h4 refuse_bind_ne
  obtain ⟨ks, h5, rfl⟩ := map_ok h4
  obtain ⟨x1, o1⟩ := ih.es cx es _ s2 vs h3
  obtain ⟨renv, rext, reff⟩ := packVals_ok h5
  refine ⟨x1.trans rext, fun A ρ m hS hρ hok => ?_⟩
  have o := o1 A ρ m (by sat) hρ hok
  cases hv : CoreSem.evals m cx.prog ρ es with
  | err => trivial
  | trap =>
    simp only [hv, OutEs] at o
    exact fun hk => o ((reff A).1.1 hk.1)
  | ok q =>
    obtain ⟨us, ρ1⟩ := q
    simp only [hv, OutEs] at o
    obtain ⟨hk1, hus, hρ1⟩ := o
    have hks := (reff A).2 us hus
    exact ⟨(reff A).1.2 ⟨hk1, rOk_all hus⟩, VRel_agg.2 ⟨us, hmk us, hks⟩, renv ▸ hρ1⟩

theorem pe_record {n : Nat} (ih : All n) {cx : Ctx} {t : Core.Ty} {r0 : String} {es : List Expr} :
    PE1 n cx (.record t r0 es) := by
  intro s s' r h
  simp only [exprC] at h
  obtain ⟨ex, o⟩ := pack_ok ih (mk := .record r0) (fun _ => rfl) h
  refine ⟨ex, fun A ρ m hS hρ hok => ?_⟩
  cases m with
  | zero => trivial
  | succ m => exact o A ρ m (by sat) hρ hok

theorem pe_tuple {n : Nat} (ih : All n) {cx : Ctx} {t : Core.Ty} {es : List Expr} :
    PE1 n cx (.tuple t es) := by
  intro s s' r h
  simp only [exprC] at h
  obtain ⟨ex, o⟩ := pack_ok ih (mk := .tuple) (fun _ => rfl) h
  refine ⟨ex, fun A ρ m hS hρ hok => ?_⟩
  cases m with
  | zero => trivial
  | succ m => exact o A ρ m (by sat) hρ hok

theorem pe_arrayLit {n : Nat} (ih : All n) {cx : Ctx} {t : Core.Ty} {es : List Expr} :
    PE1 n cx (.arrayLit t es) := by
  intro s s' r h
  simp only [exprC] at h
  refine ⟨(pack_ok ih (mk := .tuple) (fun _ => rfl) h).1, fun A ρ m hS hρ hok => ?_⟩
  cases m with
  | zero => trivial
  | succ m =>
    cases t <;> try trivial
    rename_i e k
    exact (pack_ok ih (mk := .array e) (fun _ => rfl) h).2 A ρ m hS hρ hok

theorem pe_arrayRepeat {n : Nat} (ih : All n) {cx : Ctx} {t : Core.Ty} {a : Expr} {k : Nat} :
    PE1 n cx (.arrayRepeat t a k) := by
  intro s s' r h
  simp only [exprC] at h
  replace h := bind_ok h
  obtain ⟨_, s0, h0, h⟩ := h
  obtain rfl := needAggs_ok h0
  split at h
  · exact absurd h refuse_bind_ne
  obtain ⟨v?, s1, h1, h2⟩ := bind_ok h
  obtain ⟨x1, o1⟩ := ih.e cx a _ s1 v? h1
  cases v? with
  | none => exact absurd h2 refuse_ne
  | some v =>
  simp only at h2
  obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨renv, rext, reff⟩ := recordV_ok h3
  obtain ⟨rfl, rfl⟩ := pure_ok h4
  refine ⟨x1.trans rext, fun A ρ m hS hρ hok => ?_⟩
  cases m with
  | zero => trivial
  | succ m =>
  cases t <;> try trivial
  rename_i e k'
  simp only [CoreSem.eval]
  have o := o1 A ρ m (by sat) hρ hok
  cases hv : CoreSem.eval m cx.prog ρ a with
  | err => trivial
  | trap =>
    simp only [hv, OutE, rOk] at o
    exact fun hk => o ((reff A).1 hk.1)
  | ok q =>
    obtain ⟨w, ρ1⟩ := q
    simp only [hv, OutE, RelO] at o
    obtain ⟨hk1, hw, hρ1⟩ := o
    exact ⟨(reff A).2 ⟨hk1, hw.ok⟩, VRel_agg.2 ⟨_, rfl, Forall2.replicate hw.clean k⟩, renv ▸ hρ1⟩


theorem pe_unreachable {n : Nat} {cx : Ctx} {t : Core.Ty} : PE1 n cx (.unreachable t) := by
  intro s s' r h
  simp only [exprC] at h
  split at h
  · obtain ⟨sh, s1, h1, h2⟩ := bind_ok h
    obtain rfl := shapeOf_ok h1
    obtain ⟨_, s2, hp, h3⟩ := bind_ok h2
    obtain rfl := pushEff_ok hp
    obtain ⟨-, rfl⟩ := pure_ok h3
    refine ⟨.same [⟨.bool, .assert (.blit false) (.blit true)⟩] (by simp) rfl, fun A ρ m _ _ _ => ?_⟩
    cases m with
    | zero => trivial
    | succ m =>
      simp only [CoreSem.eval, OutE]
      intro ⟨heff, _⟩
      rw [effOk_push] at heff
      simp [kOk, den] at heff
  obtain ⟨ty?, s1, h1, h2⟩ := bind_ok h
  obtain ⟨hs1, -⟩ := tyOf_ok h1
  subst hs1
  obtain ⟨_, s2, hp, h3⟩ := bind_ok h2
  have hs2 := pushEff_ok hp
  subst hs2
  have hs' : s' = { s1 with eff := s1.eff.push ⟨.bool, .assert (.blit false) (.blit true)⟩ } := by
    revert h3
    cases ty? with
    | none => intro h3; exact (pure_ok h3).2
    | some ty => cases ty <;> intro h3 <;> exact (pure_ok h3).2
  subst hs'
  refine ⟨.same [⟨.bool, .assert (.blit false) (.blit true)⟩] (by simp) rfl, fun A ρ m _ _ _ => ?_⟩
  cases m with
  | zero => trivial
  | succ m =>
    simp only [CoreSem.eval, OutE]
    intro ⟨heff, _⟩
    rw [effOk_push] at heff
    simp [kOk, den] at heff

theorem pec_succ {n : Nat} (ih : All n) : PEC (n + 1) := by
  intro cx e
  cases e with
  | lit => exact pe_lit
  | boolLit => exact pe_boolLit
  | unit => exact pe_unit
  | var => exact pe_var
  | const => exact pe_const
  | unary => exact pe_unary ih
  | binary t pos op l r0 =>
    by_cases ha : op = .and
    · subst ha; exact pe_and ih
    by_cases ho : op = .or
    · subst ho; exact pe_or ih
    exact pe_binary_gen ih ⟨ha, ho⟩
  | cast => exact pe_cast ih
  | intrinsic => exact pe_intrinsic ih
  | prim => exact pe_prim ih
  | call => exact pe_call ih
  | ite => exact pe_ite ih
  | block => exact pe_block ih
  | unreachable => exact pe_unreachable
  | field => exact pe_field ih
  | index => exact pe_index ih
  | record => exact pe_record ih
  | tuple => exact pe_tuple ih
  | arrayLit => exact pe_arrayLit ih
  | arrayRepeat => exact pe_arrayRepeat ih
  | _ => intro s s' r h; simp only [exprC] at h; exact absurd h refuse_ne

/-- Naming an expression's value: its trap is an effect, its value the same. -/
theorem pe_succ {n : Nat} (ih : All n) : PE (n + 1) := by
  intro cx e s s' r h
  simp only [expr] at h
  obtain ⟨r0, s1, h1, h2⟩ := bind_ok h
  obtain ⟨x1, o1⟩ := ih.ec cx e s s1 r0 h1
  cases r0 with
  | none => obtain ⟨rfl, rfl⟩ := pure_ok h2; exact ⟨x1, o1⟩
  | some k =>
  obtain ⟨k', h3, rfl⟩ := map_ok h2
  obtain ⟨henv, x2, hk⟩ := shareV_ok h3
  refine ⟨x1.trans x2, fun A ρ m hS hρ hok => ?_⟩
  have o := o1 A ρ m (x2.sat hS) hρ hok
  obtain ⟨hb, hf⟩ := hk A hS
  cases hv : CoreSem.eval m cx.prog ρ e with
  | err => trivial
  | trap =>
    simp only [hv, OutE, rOk] at o ⊢
    exact fun ⟨a, b⟩ => o (hb a b)
  | ok q =>
    obtain ⟨v, ρ1⟩ := q
    simp only [hv, OutE, RelO] at o ⊢
    obtain ⟨hk1, hr1, hρ1⟩ := o
    obtain ⟨hk2, hd⟩ := hf hk1 hr1.ok
    exact ⟨hk2, vrel_congr hd.symm hr1, henv ▸ hρ1⟩

theorem all_succ {n : Nat} (ih : All n) : All (n + 1) :=
  ⟨pe_succ ih, pec_succ ih, pes_succ ih, pargs_succ ih, parg_succ ih, pcall_succ ih, preqs_succ ih,
   pbody_succ ih, pstmts_succ ih, pstmt_succ ih, punroll_succ ih,
   pplace_succ ih, punrollBrk_succ ih⟩

/-- The translation agrees with `CoreSem` at every budget. -/
theorem all (n : Nat) : All n := by
  induction n with
  | zero => exact all_zero
  | succ n ih => exact all_succ ih

/-! ## Laws -/

/-- The parameters whose scalars are the variables from `i` on, and the arguments: related
values. -/
def ArgsRel (A : Env) : Nat → List (String × Shape) → List Value → Prop
  | _, [], [] => True
  | i, (_, sh) :: out, v :: vs => VRel A v (sh.val i) ∧ ArgsRel A (i + sh.size) out vs
  | _, _, _ => False

theorem bindParams_ok {A : Env} {cx : Ctx} : ∀ (ps : List Param) (i : Nat) (s s' : St)
    (out : List (String × Shape)) (ρ : VEnv) (args : List Value),
    bindParamsFrom cx i ps s = .ok (out, s') → ArgsRel A i out args →
    EnvRel A ρ s.env → s'.eff = s.eff ∧ EnvRel A (CoreSem.bindArgs ps args ρ) s'.env
  | [], i, s, s', out, ρ, args, h, ha, hρ => by
    simp only [bindParamsFrom] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    cases args with
    | nil => exact ⟨rfl, by simpa [CoreSem.bindArgs] using hρ⟩
    | cons => simp [ArgsRel] at ha
  | q :: ps, i, s, s', out, ρ, args, h, ha, hρ => by
    simp only [bindParamsFrom] at h
    split at h
    · exact absurd h refuse_bind_ne
    split at h
    · exact absurd h refuse_bind_ne
    obtain ⟨sh, s1, h1, h2⟩ := bind_ok h
    obtain rfl := shapeOf_ok h1
    split at h2
    · exact absurd h2 refuse_bind_ne
    obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
    have := bindVar_ok h3; subst this
    obtain ⟨rest, s3, h5, h6⟩ := bind_ok h4
    obtain ⟨rfl, rfl⟩ := pure_ok h6
    cases args with
    | nil => simp [ArgsRel] at ha
    | cons v vs =>
      obtain ⟨hv, hrest⟩ := ha
      obtain ⟨he, hρ'⟩ := bindParams_ok ps (i + sh.size) _ _ rest (CoreSem.setVar ρ q.name v) vs h5
        hrest (hρ.set hv)
      exact ⟨he, by simpa [CoreSem.bindArgs] using hρ'⟩

/-! ### The named values around a finished term -/

/-- The assignment under the binders of `bindDefs ds`. -/
def under (A : Env) : List Def → Env
  | [] => A
  | d :: ds => (under A ds).set d.i (val (under A ds) d.rhs)

theorem val_congr_lt {A B : Env} {ty : Ty} (x : Tm ty) (n : Nat) (hb : x.varBound ≤ n)
    (ht : x.total = true) (h : ∀ j, j < n → A.get j = B.get j) : val A x = val B x := by
  have := den_congr_reads A B x (fun j w r => by
    have := reads_lt x r
    simp only [read]; rw [h j (by omega)])
  rw [den_total A x ht, den_total B x ht] at this
  exact Option.some.inj this

theorem under_ok (A : Env) (base : Nat) : ∀ (ds : List Def) (n : Nat), wellScoped base n ds = true →
    (∀ j, j < base → (under A ds).get j = A.get j) ∧
    (∀ d ∈ ds, d.i < n ∧ d.rhs.varBound ≤ d.i ∧ d.rhs.total = true) ∧
    (∀ d ∈ ds, (under A ds).get d.i = ⟨val (under A ds) d.rhs⟩) ∧
    ∀ {ty : Ty} (t : Tm ty), den A (bindDefs ds t) = den (under A ds) t
  | [], _, _ => ⟨fun _ _ => rfl, by simp, by simp, fun _ => rfl⟩
  | d :: ds, n, h => by
    simp only [wellScoped, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hn, hbase⟩, ht⟩, hv⟩, hr⟩ := h
    obtain ⟨h1, h2, h3, h4⟩ := under_ok A base ds d.i hr
    have hlt : ∀ j, j < d.i → (under A (d :: ds)).get j = (under A ds).get j := fun j hj => by
      simp only [under]; rw [Env.set_get]; simp [Nat.ne_of_lt hj]
    refine ⟨fun j hj => by rw [hlt j (by omega)]; exact h1 j hj, ?_, ?_, fun t => ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨hn, hv, ht⟩
      · have := h2 e he; exact ⟨by omega, this.2⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · rw [val_congr_lt e.rhs e.i hv ht hlt]
        simp only [under]; rw [Env.set_get]; simp
      · obtain ⟨g1, g2, g3⟩ := h2 e he
        rw [hlt e.i g1, val_congr_lt e.rhs e.i g2 g3 (fun j hj => hlt j (by omega))]
        exact h3 e he
    · show den A (bindDefs ds (.letE d.i d.rhs t)) = _
      rw [h4]
      simp only [den, den_total _ _ ht, under]; rfl

theorem scopedDefs_ok {base : Nat} {ds : List Def} {s s' : St} (h : scopedDefs base s = .ok (ds, s')) :
    s' = s ∧ St.named s = ds ∧ ∃ n, wellScoped base n ds = true := by
  unfold scopedDefs at h
  obtain ⟨s0, s1, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := get_ok h1
  cases hd : s1.defs with
  | none =>
    simp only [hd] at h2
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    exact ⟨rfl, by simp [St.named, hd], 0, rfl⟩
  | some d =>
    simp only [hd] at h2
    split at h2
    · exact absurd h2 throw_bind_ne
    rename_i hw
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    exact ⟨rfl, by simp [St.named, hd], d.next, by simpa using hw⟩

/-- A finished term means what the term inside means where the named values have their values. -/
theorem finish_ok {base : Nat} {ty : Ty} {t t' : Tm ty} {s s' : St}
    (h : finish base t s = .ok (t', s')) (A : Env) :
    ∃ B : Env, (∀ j, j < base → B.get j = A.get j) ∧ Sat B s ∧ den A t' = den B t := by
  unfold finish at h
  obtain ⟨ds, s1, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, hn, n, hw⟩ := scopedDefs_ok h1
  obtain ⟨_, s2, _, h4⟩ := bind_ok h2
  obtain ⟨rfl, -⟩ := pure_ok h4
  obtain ⟨h1, -, h3, h4⟩ := under_ok A base ds n hw
  exact ⟨under A ds, h1, by simpa only [Sat, hn] using h3, h4 t⟩

theorem orShared_ok {α} {f : Bool → Except String α} {a : α} (h : orShared f = .ok a) :
    ∃ share, f share = .ok a := by
  unfold orShared at h
  split at h
  · exact ⟨false, by rename_i hf; rw [hf]; exact h⟩
  · split at h
    · exact ⟨true, h⟩
    · cases h

theorem startSharing_ok {share : Bool} {base : Nat} {s s' : St} {u : Unit}
    (h : startSharing share base s = .ok (u, s')) : s'.env = s.env ∧ s'.eff = s.eff := by
  unfold startSharing at h
  have := modify_ok h; subst this; exact ⟨rfl, rfl⟩

mutual
/-- A parameter's value reads only the parameter's own variables. -/
theorem denV_val_congr {A B : Env} : ∀ (sh : Shape) (i : Nat),
    (∀ j, j < i + sh.size → B.get j = A.get j) → denV B (sh.val i) = denV A (sh.val i)
  | .bool, i, h => by
    simp only [Shape.val, denV, paramTerm, denK, den]; rw [h i (by simp [Shape.size])]
  | .word w, i, h => by
    simp only [Shape.val, denV, paramTerm, denK, den]; rw [h i (by simp [Shape.size])]
  | .agg _ ss, i, h => by
    simp only [Shape.size] at h
    simp only [Shape.val, denV, denL_val_congr ss i h]

theorem denL_val_congr {A B : Env} : ∀ (ss : List Shape) (i : Nat),
    (∀ j, j < i + Shape.sizeL ss → B.get j = A.get j) →
    denL B (Shape.valL ss i) = denL A (Shape.valL ss i)
  | [], _, _ => rfl
  | sh :: ss, i, h => by
    simp only [Shape.sizeL] at h
    simp only [Shape.valL, denL, denV_val_congr sh i (fun j hj => h j (by omega)),
      denL_val_congr ss (i + sh.size) (fun j hj => h j (by omega))]
end

theorem argsRel_congr {A B : Env} : ∀ (out : List (String × Shape)) (i : Nat) (args : List Value),
    (∀ j, j < i + scalarCount out → B.get j = A.get j) → ArgsRel A i out args → ArgsRel B i out args
  | [], _, [], _, _ => trivial
  | (_, sh) :: out, i, v :: vs, h, ⟨hv, hr⟩ => by
    simp only [scalarCount, List.map_cons, Shape.sizeL] at h
    refine ⟨?_, argsRel_congr out (i + sh.size) vs
      (fun j hj => h j (by simp only [scalarCount] at hj; omega)) hr⟩
    unfold VRel at hv ⊢
    rw [denV_val_congr sh i (fun j hj => h j (by omega))]; exact hv
  | [], _, _ :: _, _, h => h.elim
  | _ :: _, _, [], _, h => h.elim

/-- **Soundness of `fromCore` for a law** (SPEC-v3 §9.6): if the translation of law `l`
succeeds, then for every assignment `A` and arguments related to it, evaluating the claim in
`CoreSem` and the kernel term `den A kl.claim` agree: the same Boolean, or both trap. -/
theorem law_sound {p : Program} {l : Law} {aggs : Bool} {kl : KLaw} (h : law p l aggs = .ok kl)
    (A : Env) (args : List Value) (hargs : ArgsRel A 0 kl.shapes args) (m : Nat) :
    match CoreSem.law m p l args with
    | .ok b => den A kl.claim = some b
    | .trap => den A kl.claim = none
    | .err => True := by
  obtain ⟨share, h⟩ := orShared_ok h
  unfold lawWith at h
  simp only [Functor.map, Except.map] at h
  split at h
  · cases h
  rename_i q hq
  obtain ⟨kl', s'⟩ := q
  simp only [Except.ok.injEq] at h
  subst h
  simp only [StateT.run] at hq
  obtain ⟨ps, s0, h1, h2⟩ := bind_ok hq
  obtain ⟨_, s1, h0, h2⟩ := bind_ok h2
  obtain ⟨henv0, heff0⟩ := startSharing_ok h0
  obtain ⟨v?, s2, h3, h4⟩ := bind_ok h2
  cases v? with
  | none => exact absurd h4 refuse_ne
  | some v =>
  simp only at h4
  replace h4 := scalar_bind h4; obtain ⟨v, rfl, h4⟩ := h4
  obtain ⟨c, s3, h5, h6⟩ := bind_ok h4
  obtain ⟨rfl, hc⟩ := asBool_ok h5
  subst hc
  obtain ⟨st, s4, h7, h8⟩ := bind_ok h6
  obtain ⟨rfl, rfl⟩ := get_ok h7
  obtain ⟨claim, s5, h9, h10⟩ := bind_ok h8
  obtain ⟨rfl, rfl⟩ := pure_ok h10
  simp only at hargs ⊢
  obtain ⟨B, hB, hS, hden⟩ := finish_ok h9 A
  rw [hden]
  replace hargs := argsRel_congr ps 0 args (fun j hj => hB j (by omega)) hargs
  clear hden hB
  revert hargs hS
  generalize B = A
  intro hS hargs
  have hρ0 : EnvRel A [] ([] : List (String × KVal)) := fun x => by simp [ER, List.lookup]
  obtain ⟨he1, hρ1⟩ := bindParams_ok l.params 0 {} s0 ps [] args h1 hargs hρ0
  rw [← henv0] at hρ1
  have hok1 : effOk A s1 := by simp [effOk, allOk, heff0, he1]
  obtain ⟨-, o⟩ := (all fuel).e { prog := p, aggs } _ s1 _ _ h3
  have o' := o A _ m hS hρ1 hok1
  simp only [CoreSem.law]
  cases hv : CoreSem.eval m p (CoreSem.bindArgs l.params args [])
      (CoreSem.guarded p l.params l.claim) with
  | err => trivial
  | trap =>
    simp only [hv, OutE, rOk, vOk_s, kOk] at o'
    simp only [den_seqs]
    split
    · rename_i hall
      rw [den_eq]
      have : ok A c = false := by
        rw [← ok_isSome]; cases hd : den A c <;> simp_all
      simp [this]
    · rfl
  | ok q =>
    obtain ⟨u, ρ'⟩ := q
    simp only [hv, OutE, RelO, VRel_s] at o'
    obtain ⟨hk, hr, -⟩ := o'
    cases u with
    | bool b =>
      simp only [den_seqs]
      simp only [effOk] at hk
      simp only [hk, ite_true]
      exact rel_bool.1 hr
    | _ => trivial

/-! ## Valid kernel laws hold in `CoreSem` -/

mutual
/-- An argument of a parameter of shape `sh`: a word of its width, a Boolean, or an aggregate of
such components. -/
def ArgOk : Shape → Value → Prop
  | .bool, v => ∃ b, v = .bool b
  | .word w, v => ∃ n, v = .uint w n ∧ n < 2 ^ w.bits
  | .agg _ ss, v => match CoreSem.kids? v with
    | some vs => ArgOkL ss vs
    | none => False

def ArgOkL : List Shape → List Value → Prop
  | [], [] => True
  | sh :: ss, v :: vs => ArgOk sh v ∧ ArgOkL ss vs
  | _, _ => False
end

open Std.Tactic.BVDecide in
mutual
/-- The values of the variables that stand for an argument, in order. -/
def pack : Shape → Value → List BVExpr.PackedBitVec
  | .bool, v => [match v with
    | .bool true => ⟨BitVec.ofNat 1 1⟩
    | _ => ⟨BitVec.ofNat 1 0⟩]
  | .word w, v => [match v with
    | .uint _ n => ⟨BitVec.ofNat w.bits n⟩
    | _ => ⟨BitVec.ofNat w.bits 0⟩]
  | .agg _ ss, v => packL ss ((CoreSem.kids? v).getD [])

def packL : List Shape → List Value → List BVExpr.PackedBitVec
  | sh :: ss, v :: vs => pack sh v ++ packL ss vs
  | _, _ => []
end

open Std.Tactic.BVDecide in
/-- The assignment giving variable `i + j` the `j`-th value. -/
def mkAssign : List BVExpr.PackedBitVec → Nat → Env
  | [], _ => .leaf ⟨BitVec.ofNat 0 0⟩
  | [x], _ => .leaf x
  | x :: y :: xs, i => .branch (i + 1) (.leaf x) (mkAssign (y :: xs) (i + 1))

open Std.Tactic.BVDecide in
theorem mkAssign_get : ∀ (l : List BVExpr.PackedBitVec) (i j : Nat) (h : j < l.length),
    (mkAssign l i).get (i + j) = l[j]
  | [], _, _, h => by simp at h
  | [x], i, j, h => by
    have : j = 0 := by simp at h; omega
    subst this; rfl
  | x :: y :: xs, i, 0, _ => by
    have hb : (i + 1).ble i = false := by
      cases h : (i + 1).ble i
      · rfl
      · exact absurd (Nat.ble_eq.mp h) (by omega)
    simp only [BVExpr.Assignment.get, mkAssign, Nat.add_zero]
    show (Lean.RArray.branch (i + 1) (.leaf x) (mkAssign (y :: xs) (i + 1))).get i = _
    simp only [Lean.RArray.get, hb]
    rfl
  | x :: y :: xs, i, j + 1, h => by
    have := mkAssign_get (y :: xs) (i + 1) j (by simp at h ⊢; omega)
    have hb : (i + 1).ble (i + (j + 1)) = true := Nat.ble_eq.mpr (by omega)
    simp only [BVExpr.Assignment.get] at this ⊢
    simp only [mkAssign]
    show (Lean.RArray.branch (i + 1) (.leaf x) (mkAssign (y :: xs) (i + 1))).get (i + (j + 1)) = _
    simp only [Lean.RArray.get, hb]
    simpa [show i + 1 + j = i + (j + 1) by omega] using this

mutual
theorem pack_length : ∀ {sh : Shape} {v : Value}, ArgOk sh v → (pack sh v).length = sh.size
  | .bool, _, _ => rfl
  | .word _, _, _ => rfl
  | .agg _ ss, v, h => by
    simp only [ArgOk] at h
    split at h
    · rename_i vs hvs
      simp only [pack, hvs, Option.getD_some, Shape.size]; exact packL_length h
    · exact h.elim

theorem packL_length : ∀ {ss : List Shape} {vs : List Value}, ArgOkL ss vs →
    (packL ss vs).length = Shape.sizeL ss
  | [], [], _ => rfl
  | sh :: ss, v :: vs, h => by
    simp only [ArgOkL] at h
    simp only [packL, List.length_append, Shape.sizeL, pack_length h.1, packL_length h.2]
  | [], _ :: _, h => absurd h (by simp [ArgOkL])
  | _ :: _, [], h => absurd h (by simp [ArgOkL])
end

open Std.Tactic.BVDecide in
/-- The variables from `i` on have the values `l`. -/
def Holds (A : Env) (i : Nat) (l : List BVExpr.PackedBitVec) : Prop :=
  ∀ j (h : j < l.length), A.get (i + j) = l[j]

open Std.Tactic.BVDecide in
theorem Holds.append {A : Env} {i : Nat} {l r : List BVExpr.PackedBitVec} (h : Holds A i (l ++ r)) :
    Holds A i l ∧ Holds A (i + l.length) r := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := h j (by simp; omega)
    rwa [List.getElem_append_left hj] at this
  · have := h (l.length + j) (by simp; omega)
    rw [List.getElem_append_right (by omega)] at this
    simpa [Nat.add_assoc] using this

mutual
theorem rel_pack {A : Env} : ∀ {sh : Shape} {v : Value} {i : Nat}, ArgOk sh v →
    Holds A i (pack sh v) → VRel A v (sh.val i)
  | .bool, v, i, h, hA => by
    simp only [ArgOk] at h
    obtain ⟨b, rfl⟩ := h
    have := hA 0 (by simp [pack])
    simp only [pack, Nat.add_zero, List.getElem_cons_zero] at this
    simp only [Shape.val, VRel_s, paramTerm, rel_bool, den]
    rw [this]
    cases b <;> rfl
  | .word w, v, i, h, hA => by
    simp only [ArgOk] at h
    obtain ⟨n, rfl, hn⟩ := h
    have := hA 0 (by simp [pack])
    simp only [pack, Nat.add_zero, List.getElem_cons_zero] at this
    simp only [Shape.val, VRel_s, paramTerm, rel_uint, den]
    rw [this]
    simp [BitVec.truncate, Nat.mod_eq_of_lt hn]
  | .agg _ ss, v, i, h, hA => by
    simp only [ArgOk] at h
    split at h
    · rename_i vs hvs
      simp only [pack, hvs, Option.getD_some] at hA
      simp only [Shape.val]
      exact VRel_agg.2 ⟨vs, hvs, rel_packL h hA⟩
    · exact h.elim

theorem rel_packL {A : Env} : ∀ {ss : List Shape} {vs : List Value} {i : Nat}, ArgOkL ss vs →
    Holds A i (packL ss vs) → Forall2 (VRel A) vs (Shape.valL ss i)
  | [], [], _, _, _ => by simp [Shape.valL, Forall2]
  | sh :: ss, v :: vs, i, h, hA => by
    simp only [ArgOkL] at h
    simp only [packL] at hA
    obtain ⟨h1, h2⟩ := hA.append
    rw [pack_length h.1] at h2
    simp only [Shape.valL, Forall2]
    exact ⟨rel_pack h.1 h1, rel_packL h.2 h2⟩
  | [], _ :: _, _, h, _ => absurd h (by simp [ArgOkL])
  | _ :: _, [], _, h, _ => absurd h (by simp [ArgOkL])
end

theorem argsRel_of {A : Env} : ∀ (out : List (String × Shape)) (args : List Value) (i : Nat),
    ArgOkL (out.map (·.2)) args → Holds A i (packL (out.map (·.2)) args) → ArgsRel A i out args
  | [], [], _, _, _ => trivial
  | (_, sh) :: out, v :: vs, i, h, hA => by
    simp only [List.map_cons, ArgOkL] at h
    simp only [List.map_cons, packL] at hA
    obtain ⟨h1, h2⟩ := hA.append
    rw [pack_length h.1] at h2
    exact ⟨rel_pack h.1 h1, argsRel_of out vs _ h.2 h2⟩
  | [], _ :: _, _, h, _ => absurd h (by simp [ArgOkL])
  | _ :: _, [], _, h, _ => absurd h (by simp [ArgOkL])

theorem holds_mkAssign (l : List Std.Tactic.BVDecide.BVExpr.PackedBitVec) : Holds (mkAssign l 0) 0 l :=
  fun j hj => mkAssign_get l 0 j hj

/-- **A law the kernel proves holds of the Core program** (SPEC-v3 §9.6): if `fromCore`
translates law `l` to `kl` and `kl.claim` is valid (what every kernel proof establishes), then
for all arguments of the parameters' types and every fuel, `CoreSem` evaluates the claim to
`true` — it neither traps nor is false — or the run is not described (`err`). -/
theorem law_valid {p : Program} {l : Law} {aggs : Bool} {kl : KLaw} (h : law p l aggs = .ok kl)
    (hv : Valid kl.claim) (args : List Value) (hargs : ArgOkL (kl.shapes.map (·.2)) args) (m : Nat) : CoreSem.law m p l args = .ok true ∨ CoreSem.law m p l args = .err := by
  let A := mkAssign (packL (kl.shapes.map (·.2)) args) 0
  have hs := law_sound h A args (argsRel_of kl.shapes args 0 hargs (holds_mkAssign _)) m
  have hd := hv A
  revert hs
  cases CoreSem.law m p l args with
  | ok b => intro hs; rw [hd] at hs; cases hs; exact .inl rfl
  | trap => intro hs; rw [hd] at hs; cases hs
  | err => intro _; exact .inr rfl

/-! ## `ensures` clauses -/

theorem den_seqs_ok {A : Env} {l : List KT} {t : Tm ty} (h : allOk A l = true) :
    den A (seqs l t) = den A t := by
  rw [den_seqs, h]; rfl

mutual
theorem allOk_leaves {A : Env} : ∀ {k : KVal}, allOk A k.leaves = vOk A k
  | .s k => by simp [KVal.leaves, allOk, vOk_s]
  | .agg ks => by simp only [KVal.leaves, vOk, denV, DV.ok]; exact allOk_leavesL

theorem allOk_leavesL {A : Env} : ∀ {ks : List KVal},
    allOk A (KVal.leavesL ks) = DV.okL (denL A ks)
  | [] => rfl
  | k :: ks => by
    have h1 := allOk_leaves (A := A) (k := k)
    have h2 := allOk_leavesL (A := A) (ks := ks)
    simp only [allOk, vOk] at h1 h2
    simp only [KVal.leavesL, allOk, List.all_append, denL, DV.okL, h1, h2]
end

theorem ok_seqs {A : Env} {l : List KT} {t : Tm ty} : ok A (seqs l t) = (allOk A l && ok A t) := by
  rw [← ok_isSome, den_seqs]; cases allOk A l <;> simp [ok_isSome]

theorem den_retOk {A : Env} {effs : List KT} : ∀ {r : KVal},
    den A (retOk effs r) = some (allOk A effs && vOk A r)
  | .s ⟨_, _⟩ => by simp only [retOk, den_okTm, ok_seqs, vOk_s, ok_of_kOk]
  | .agg ks => by
    simp only [retOk, den_okTm, ok_seqs, Kernel.ok, Bool.and_true, allOk_leavesL, vOk, denV, DV.ok]

/-- The result of a call that does not trap. -/
theorem retVal_rel {A : Env} {effs : List KT} {v : Value} : ∀ {r : KVal}, allOk A effs = true →
    VRel A v r → VRel A v (retVal effs r)
  | .s ⟨ty, t⟩, he, h => by
    have ht : ok A t = true := by have := h.ok; rwa [vOk_s, ok_of_kOk] at this
    refine vrel_congr ?_ h
    simp only [retVal, denV, DV.s.injEq]
    rw [denK_strip (by rw [ok_seqs, he, ht]; rfl)]
    cases ty <;> simp only [denK, den_seqs_ok he]
  | .agg ks, _, h => h.clean

/-- `result`, and `result.k` for a tuple. -/
theorem bindResult_ok {t : Core.Ty} {v : KVal} {s s' : St} {u : Unit}
    (h : bindResult t v s = .ok (u, s')) : s'.eff = s.eff ∧ s'.defs = s.defs ∧ ∀ A ρ w, VRel A w v →
      EnvRel A ρ s.env → EnvRel A (CoreSem.setResult ρ t w) s'.env := by
  unfold bindResult at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  have := bindVar_ok h1; subst this
  split at h2
  · rename_i ts ks
    obtain ⟨he, hd, hb⟩ := bindVars_ok h2
    refine ⟨he, hd, fun A ρ w hw hρ => ?_⟩
    obtain ⟨vs, e1, hvs⟩ := VRel_agg.1 hw
    simp only [CoreSem.setResult, e1, hvs.length]
    exact hb A _ vs hvs (hρ.set hw)
  · rename_i hne
    obtain ⟨-, rfl⟩ := pure_ok h2
    refine ⟨rfl, rfl, fun A ρ w hw hρ => ?_⟩
    have : CoreSem.setResult ρ t w = CoreSem.setVar ρ "result" w := by
      unfold CoreSem.setResult
      split
      · rename_i ts vs hk
        cases v with
        | agg ks => exact absurd rfl (hne ts ks rfl)
        | s k =>
          exfalso
          rw [VRel_s] at hw
          cases w <;> simp [CoreSem.kids?] at hk <;> exact hw
      · rfl
    rw [this]; exact hρ.set hw

theorem callE_fst {m : Nat} {p : Program} {ρ : VEnv} {f : String} {args : List CallArg} :
    (do let (vs, _) ← CoreSem.evalArgs m p ρ args; CoreSem.callFn m p f vs : R Value) =
      match callE m p ρ f args with
      | .ok (v, _) => .ok v
      | .trap => .trap
      | .err => .err := by
  simp only [callE]
  cases CoreSem.evalArgs m p ρ args with
  | ok q => obtain ⟨vs, ρ1⟩ := q; simp only [CoreSem.ok_bind]; cases CoreSem.callFn m p f vs <;> rfl
  | trap => rfl
  | err => rfl

/-- **Soundness of `fromCore` for an `ensures` clause**: if the translation of clause `k` of
`f` succeeds, its claim denotes what `CoreSem.ensures` gives (the clause's Boolean, `true`
when the call traps), or traps with it. -/
theorem ensures_sound {p : Program} {fname : String} {k : Nat} {aggs : Bool} {kl : KLaw}
    (h : ensuresLaw p fname k aggs = .ok kl) (A : Env) (args : List Value)
    (hargs : ArgsRel A 0 kl.shapes args) (m : Nat) :
    match CoreSem.ensures m p fname k args with
    | .ok b => den A kl.claim = some b
    | .trap => den A kl.claim = none
    | .err => True := by
  obtain ⟨share, h⟩ := orShared_ok h
  unfold ensuresLawWith at h
  cases hf : p.findFunc? fname with
  | none => simp only [hf] at h; cases h
  | some f =>
  simp only [hf] at h
  cases he : f.ensures[k]? with
  | none => simp only [he] at h; cases h
  | some e =>
  simp only [he] at h
  simp only [Functor.map, Except.map] at h
  split at h
  · cases h
  rename_i q hq
  obtain ⟨kl', s'⟩ := q
  simp only [Except.ok.injEq] at h
  subst h
  simp only [StateT.run] at hq
  obtain ⟨ps, s0, h1, h2⟩ := bind_ok hq
  obtain ⟨_, s1, h0, h2a⟩ := bind_ok h2
  obtain ⟨henv0, heff0⟩ := startSharing_ok h0
  obtain ⟨start, s1', hst, h2b⟩ := bind_ok h2a
  obtain ⟨hst1, hst2⟩ := get_ok hst
  subst hst1
  subst hst2
  obtain ⟨r?, s2, h3, h4⟩ := bind_ok h2b
  cases r? with
  | none => exact absurd h4 refuse_ne
  | some r =>
  simp only at h4
  obtain ⟨st2, s3, h5, h6⟩ := bind_ok h4
  obtain ⟨rfl, rfl⟩ := get_ok h5
  obtain ⟨_, s4, h7, h8⟩ := bind_ok h6
  have := modify_ok h7; subst this
  obtain ⟨_, s6, h11, h12⟩ := bind_ok h8
  obtain ⟨he11, hd11, hb11⟩ := bindResult_ok h11
  obtain ⟨v?, s7, h13, h14⟩ := bind_ok h12
  cases v? with
  | none => exact absurd h14 refuse_ne
  | some v =>
  simp only at h14
  replace h14 := scalar_bind h14; obtain ⟨v, rfl, h14⟩ := h14
  obtain ⟨c, s8, h15, h16⟩ := bind_ok h14
  obtain ⟨rfl, hc⟩ := asBool_ok h15
  subst hc
  obtain ⟨st8, s9, h17, h18⟩ := bind_ok h16
  obtain ⟨rfl, rfl⟩ := get_ok h17
  obtain ⟨claim, s10, h19, h20⟩ := bind_ok h18
  obtain ⟨rfl, rfl⟩ := pure_ok h20
  simp only at hargs ⊢
  obtain ⟨B, hB, hS, hden⟩ := finish_ok h19 A
  rw [hden]
  replace hargs := argsRel_congr ps 0 args (fun j hj => hB j (by omega)) hargs
  clear hden hB
  revert hargs hS
  generalize B = A
  intro hS hargs
  have hρ0 : EnvRel A [] ([] : List (String × KVal)) := fun x => by simp [ER, List.lookup]
  obtain ⟨he1, hρ1⟩ := bindParams_ok f.params 0 {} s0 ps [] args h1 hargs hρ0
  rw [← henv0] at hρ1
  have hok1 : effOk A s1' := by simp [effOk, allOk, heff0, he1]
  obtain ⟨-, oc⟩ := (all fuel).call { prog := p, aggs } fname _ s1' _ _ h3
  obtain ⟨xcl, ocl⟩ := (all fuel).e { prog := p, aggs } _ _ _ _ h13
  have hS6 := xcl.sat hS
  have hS3 : Sat A s3 := by simpa [Sat, St.named, hd11] using hS6
  have oc' := oc A _ m hS3 hρ1 hok1
  simp only [CoreSem.ensures, hf, he]
  rw [callE_fst]
  cases hce : callE m p (CoreSem.bindArgs f.params args []) fname
      (f.params.map fun q => .val (.var q.ty q.name .own)) with
  | err => trivial
  | trap =>
    simp only [hce, OutE, rOk] at oc'
    -- the call traps: `!ok(f(x̄))` holds
    have hnok : (allOk A s3.eff.toList && vOk A r) = false := by
      cases hb : (allOk A s3.eff.toList && vOk A r)
      · rfl
      · exact absurd (by simpa [effOk] using hb) oc'
    simp only [den, den_retOk, hnok, Option.bind_eq_bind, Option.bind_some, Bool.not_false,
      ite_true, Option.pure_def]
  | ok q =>
    obtain ⟨vr, ρ1⟩ := q
    simp only [hce, OutE, RelO] at oc'
    obtain ⟨hk2, hr2, -⟩ := oc'
    simp only [effOk] at hk2
    have hok : (allOk A s3.eff.toList && vOk A r) = true := by rw [hk2, hr2.ok]; rfl
    have hρ6 := hb11 A _ vr (retVal_rel hk2 hr2) hρ1
    have hok6 : effOk A s6 := by simp [effOk, allOk, he11]
    have ocl' := ocl A _ m hS hρ6 hok6
    simp only
    cases hcl : CoreSem.eval m p (CoreSem.setResult (CoreSem.bindArgs f.params args []) f.ret vr)
        (CoreSem.guarded p f.params e.claim) with
    | err => trivial
    | trap =>
      simp only [hcl, OutE, rOk, vOk_s, kOk] at ocl'
      simp only [den, den_retOk, hok, Option.bind_eq_bind, Option.bind_some, Bool.not_true,
        Bool.false_eq_true, ite_false, Option.pure_def, den_seqs]
      split
      · rename_i hall
        rw [den_eq]
        have : ok A c = false := by
          rw [← ok_isSome]; cases hd : den A c <;> simp_all
        simp [this]
      · rfl
    | ok q2 =>
      obtain ⟨u, ρ2⟩ := q2
      simp only [hcl, OutE, RelO, VRel_s] at ocl'
      obtain ⟨hk3, hr3, -⟩ := ocl'
      cases u with
      | bool b =>
        simp only [effOk] at hk3
        simp only [den, den_retOk, hok, Option.bind_eq_bind, Option.bind_some, Bool.not_true,
          Bool.false_eq_true, ite_false, Option.pure_def, den_seqs, hk3, ite_true]
        exact rel_bool.1 hr3
      | _ => trivial

/-- A valid kernel `ensures` law: the clause holds of every call of `f` at well-typed
arguments that returns (or `CoreSem` does not describe the run). -/
theorem ensures_valid {p : Program} {fname : String} {k : Nat} {aggs : Bool} {kl : KLaw}
    (h : ensuresLaw p fname k aggs = .ok kl) (hv : Valid kl.claim) (args : List Value)
    (hargs : ArgOkL (kl.shapes.map (·.2)) args) (m : Nat) :
    CoreSem.ensures m p fname k args = .ok true ∨ CoreSem.ensures m p fname k args = .err := by
  let A := mkAssign (packL (kl.shapes.map (·.2)) args) 0
  have hs := ensures_sound h A args (argsRel_of kl.shapes args 0 hargs (holds_mkAssign _)) m
  have hd := hv A
  revert hs
  cases CoreSem.ensures m p fname k args with
  | ok b => intro hs; rw [hd] at hs; cases hs; exact .inl rfl
  | trap => intro hs; rw [hd] at hs; cases hs
  | err => intro _; exact .inr rfl

end Clever.Kernel.FromCoreSound
