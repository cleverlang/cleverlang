import Clever.Kernel.Rec.Sem
import Clever.Kernel.BV
import Clever.Kernel.Rules

/-!
# Clever.Kernel.Rec.Word — the bridge to the word kernel

A claim over words, Booleans, `Unit`, finite products (records and tuples), and non-recursive
finite datatypes (bounded enums, `Option`, `Result`, ...) — with no calls — is translated into
a term of the word kernel (`Clever/Kernel/Term.lean`), which the word kernel's `bv` rule
decides by certificate-checked bit-blasting (`Clever/Kernel/BV.lean`).

* Flat product types (`data` records and tuples, arbitrarily nested) are flattened into trees
  of total word/Boolean terms;
* Non-recursive finite datatypes (`enum` with non-empty constructor list and flat payloads) are
  encoded as a tag bit-vector of width `tagWidth k` plus one payload tree per constructor, with
  in-bounds tag constraints `tag < k` attached as premises of the resulting Boolean claim;
* Recursive datatypes (lists, trees, `Buf`, `Bytes`, `String`, arrays, slices) are rejected
  (`toWord` returns `none`);
* Traps (`trap`, checked arithmetic, `untag` on a wrong constructor, `seq`) are tracked in an
  explicit total Boolean guard `WRes.guard`, so projections and conditionals over records and
  enums preserve exact trap semantics.

`toWord_correct` proves that for any assignment agreeing with the flattened word assignment,
the translated claim has the same meaning (value or trap) as `denWith`, so a `bv` certificate
proves the claim (`Clever/Kernel/Rec/Sound.lean`, `valid_bv`).
-/

namespace Clever.Kernel.Rec

open Std.Tactic.BVDecide

/-- A word-kernel term of some type. -/
abbrev WTm := Σ t : Clever.Kernel.Ty, Clever.Kernel.Tm t

/-- Minimum bit width `w ≥ 1` such that `k ≤ 2 ^ w` (tags `0 .. k-1` fit). -/
def tagWidth (k : Nat) : Nat := if k ≤ 1 then 1 else Nat.log2 (k - 1) + 1

theorem le_two_pow_tagWidth {k : Nat} (hk : k > 0) : k ≤ 2 ^ tagWidth k := by
  unfold tagWidth
  split
  · omega
  · have h2 := @Nat.lt_log2_self (k - 1)
    omega

/-- Fuel sufficient to traverse every non-recursive datatype chain in `S`. -/
def flatFuel (S : Sig) : Nat := S.datas.length + 1

mutual
/-- Does `T` flatten to a finite set of bit-vectors in `S` (no recursive or empty datatypes)? -/
def tyFlat (S : Sig) : Nat → Ty → Bool
  | _, .bool | _, .bv _ | _, .unit => true
  | fuel, .pair a b => tyFlat S fuel a && tyFlat S fuel b
  | 0, .data _ => false
  | fuel + 1, .data d =>
    match S.datas[d]? with
    | some cs => !cs.isEmpty && tyFlats S fuel cs
    | none => false

def tyFlats (S : Sig) : Nat → List Ty → Bool
  | _, [] => true
  | fuel, T :: ts => tyFlat S fuel T && tyFlats S fuel ts
end

/-- Does `T` flatten to a finite set of bit-vectors in `S`? -/
def Ty.flat (S : Sig) (T : Ty) : Bool := tyFlat S (flatFuel S) T

/-- Smart total Boolean conjunction (avoids redundant `true` gates). -/
def mkBand (a b : Clever.Kernel.Tm .bool) : Clever.Kernel.Tm .bool :=
  match a, b with
  | .blit true, _ => b
  | _, .blit true => a
  | .blit false, _ => .blit false
  | _, _ => .band a b

/-- Smart total Boolean conditional. -/
def mkIteBool (c a b : Clever.Kernel.Tm .bool) : Clever.Kernel.Tm .bool :=
  if a == b then a else .ite c a b

/-- Smart total word conditional (avoids mux gates on unchanged record fields). -/
def mkIteBV {w : Nat} (c : Clever.Kernel.Tm .bool) (a b : Clever.Kernel.Tm (.bv w)) :
    Clever.Kernel.Tm (.bv w) :=
  if a == b then a else .ite c a b

/-- Smart assertion wrapper. -/
def mkAssert {t : Clever.Kernel.Ty} (g : Clever.Kernel.Tm .bool) (a : Clever.Kernel.Tm t) :
    Clever.Kernel.Tm t :=
  match g with
  | .blit true => a
  | _ => .assert g a

/-- Smart implication `!dom || claim`. -/
def mkImp (dom claim : Clever.Kernel.Tm .bool) : Clever.Kernel.Tm .bool :=
  match dom with
  | .blit true => claim
  | _ => .bor (.bnot dom) claim

theorem ok_mkBand (Aw : Clever.Kernel.Env) {a b : Clever.Kernel.Tm .bool}
    (ha : Clever.Kernel.ok Aw a = true) (hb : Clever.Kernel.ok Aw b = true) :
    Clever.Kernel.ok Aw (mkBand a b) = true := by
  unfold mkBand
  split <;> simp [Clever.Kernel.ok, ha, hb]

theorem val_mkBand (Aw : Clever.Kernel.Env) (a b : Clever.Kernel.Tm .bool) :
    Clever.Kernel.val Aw (mkBand a b) = (Clever.Kernel.val Aw a && Clever.Kernel.val Aw b) := by
  unfold mkBand
  split <;> simp [Clever.Kernel.val]

theorem ok_mkIteBool (Aw : Clever.Kernel.Env) {c a b : Clever.Kernel.Tm .bool}
    (hc : Clever.Kernel.ok Aw c = true) (ha : Clever.Kernel.ok Aw a = true)
    (hb : Clever.Kernel.ok Aw b = true) :
    Clever.Kernel.ok Aw (mkIteBool c a b) = true := by
  unfold mkIteBool
  split
  · exact ha
  · cases Clever.Kernel.val Aw c <;> simp [Clever.Kernel.ok, hc, ha, hb]

theorem val_mkIteBool (Aw : Clever.Kernel.Env) (c a b : Clever.Kernel.Tm .bool) :
    Clever.Kernel.val Aw (mkIteBool c a b) =
      if Clever.Kernel.val Aw c then Clever.Kernel.val Aw a else Clever.Kernel.val Aw b := by
  unfold mkIteBool
  split
  · rename_i h; simp only [beq_iff_eq] at h; subst h; cases Clever.Kernel.val Aw c <;> rfl
  · rfl

theorem ok_mkIteBV (Aw : Clever.Kernel.Env) {w : Nat} {c : Clever.Kernel.Tm .bool}
    {a b : Clever.Kernel.Tm (.bv w)} (hc : Clever.Kernel.ok Aw c = true)
    (ha : Clever.Kernel.ok Aw a = true) (hb : Clever.Kernel.ok Aw b = true) :
    Clever.Kernel.ok Aw (mkIteBV c a b) = true := by
  unfold mkIteBV
  split
  · exact ha
  · cases Clever.Kernel.val Aw c <;> simp [Clever.Kernel.ok, hc, ha, hb]

theorem val_mkIteBV (Aw : Clever.Kernel.Env) {w : Nat} (c : Clever.Kernel.Tm .bool)
    (a b : Clever.Kernel.Tm (.bv w)) :
    Clever.Kernel.val Aw (mkIteBV c a b) =
      if Clever.Kernel.val Aw c then Clever.Kernel.val Aw a else Clever.Kernel.val Aw b := by
  unfold mkIteBV
  split
  · rename_i h; simp only [beq_iff_eq] at h; subst h; cases Clever.Kernel.val Aw c <;> rfl
  · rfl

/-! ## Flattened word values (`WVal`) and guarded results (`WRes`) -/

/-- A flattened word-kernel representation of a flat `Rec.Val`.
Every `Clever.Kernel.Tm` inside a `WVal` is total (`ok Aw t = true`); traps live in `WRes.guard`. -/
inductive WVal where
  | bool (t : Clever.Kernel.Tm .bool)
  | bv (w : Nat) (t : Clever.Kernel.Tm (.bv w))
  | unit
  | pair (a b : WVal)
  | enum (d : Nat) (tw : Nat) (tag : Clever.Kernel.Tm (.bv tw)) (payloads : List WVal)

/-- A translated `Rec.Tm`: evaluates to `val` iff `guard` is `true`, and traps otherwise. -/
structure WRes where
  guard : Clever.Kernel.Tm .bool
  val : WVal

/-- The `Rec.Ty` that a `WVal` represents. -/
def WVal.ty : WVal → Ty
  | .bool _ => .bool
  | .bv w _ => .bv w
  | .unit => .unit
  | .pair a b => .pair a.ty b.ty
  | .enum d _ _ _ => .data d

mutual
/-- Evaluate a total `WVal` under a word assignment `Aw`. -/
def WVal.eval (Aw : Clever.Kernel.Env) : WVal → Val
  | .bool t => .bool (Clever.Kernel.val Aw t)
  | .bv w t => .bv w (Clever.Kernel.val Aw t)
  | .unit => .unit
  | .pair a b => .pair (a.eval Aw) (b.eval Aw)
  | .enum d _ tag ps =>
    let k := (Clever.Kernel.val Aw tag).toNat
    .tag d k (evalAt Aw ps k)

def evalAt (Aw : Clever.Kernel.Env) : List WVal → Nat → Val
  | [], _ => .unit
  | p :: _, 0 => p.eval Aw
  | _ :: ps, k + 1 => evalAt Aw ps k
end

theorem evalAt_getElem? (Aw : Clever.Kernel.Env) :
    ∀ (ps : List WVal) (k : Nat) (p : WVal), ps[k]? = some p → evalAt Aw ps k = p.eval Aw
  | [], _, _, h => by simp at h
  | p :: ps, 0, p', h => by simp at h; subst h; rfl
  | _ :: ps, k + 1, p', h => by simp at h; exact evalAt_getElem? Aw ps k p' h

/-- Denotation of a guarded word result `WRes`. -/
def WRes.den (Aw : Clever.Kernel.Env) (r : WRes) : Res :=
  if Clever.Kernel.val Aw r.guard then .ok (r.val.eval Aw) else .trap

/-- Well-formedness of a `WVal` at type `T` under `Aw`: all embedded word terms are total
and all enum tags are in bounds for their constructor lists. -/
inductive WVal.WF (S : Sig) (Aw : Clever.Kernel.Env) : WVal → Ty → Prop where
  | bool {t : Clever.Kernel.Tm .bool} : Clever.Kernel.ok Aw t = true → WF S Aw (.bool t) .bool
  | bv {w : Nat} {t : Clever.Kernel.Tm (.bv w)} : Clever.Kernel.ok Aw t = true → WF S Aw (.bv w t) (.bv w)
  | unit : WF S Aw .unit .unit
  | pair {a b A B} : WF S Aw a A → WF S Aw b B → WF S Aw (.pair a b) (.pair A B)
  | enum {d tw : Nat} {tag : Clever.Kernel.Tm (.bv tw)} {ps : List WVal} {cs : List Ty} :
      S.datas[d]? = some cs →
      cs.length > 0 →
      tw = tagWidth cs.length →
      ps.length = cs.length →
      Clever.Kernel.ok Aw tag = true →
      (Clever.Kernel.val Aw tag).toNat < cs.length →
      (∀ (k : Nat) (p : WVal) (T : Ty), ps[k]? = some p → cs[k]? = some T → WF S Aw p T) →
      WF S Aw (.enum d tw tag ps) (.data d)

theorem WVal.WF.ty_eq {S : Sig} {Aw : Clever.Kernel.Env} {w : WVal} {T : Ty}
    (h : WVal.WF S Aw w T) : w.ty = T := by
  induction h with
  | bool => rfl
  | bv => rfl
  | unit => rfl
  | pair _ _ iha ihb => simp [WVal.ty, iha, ihb]
  | enum => rfl

/-- Well-formedness of a `WRes`. -/
def WRes.WF (S : Sig) (Aw : Clever.Kernel.Env) (r : WRes) : Prop :=
  Clever.Kernel.ok Aw r.guard = true ∧ ∃ T, WVal.WF S Aw r.val T

/-! ## Defaults, tags, and literals -/

mutual
/-- Default total `WVal` of a flat type `T` (used for unused enum slots and `trap`). -/
def defaultWVal (S : Sig) : Nat → Ty → Option WVal
  | _, .bool => some (.bool (.blit false))
  | _, .bv w => some (.bv w (.lit w 0))
  | _, .unit => some .unit
  | fuel, .pair a b => do
    let wa ← defaultWVal S fuel a
    let wb ← defaultWVal S fuel b
    pure (.pair wa wb)
  | 0, .data _ => none
  | fuel + 1, .data d => do
    let cs ← S.datas[d]?
    if cs.isEmpty then none
    let tw := tagWidth cs.length
    let ps ← defaultWVals S fuel cs
    pure (.enum d tw (.lit tw 0) ps)

def defaultWVals (S : Sig) : Nat → List Ty → Option (List WVal)
  | _, [] => some []
  | fuel, T :: ts => do
    let w ← defaultWVal S fuel T
    let ws ← defaultWVals S fuel ts
    pure (w :: ws)
end

mutual
theorem defaultWVal_wf (S : Sig) (Aw : Clever.Kernel.Env) :
    ∀ (fuel : Nat) (T : Ty) (w : WVal), defaultWVal S fuel T = some w → WVal.WF S Aw w T
  | _, .bool, w, h => by simp [defaultWVal] at h; subst h; exact .bool rfl
  | _, .bv v, w, h => by simp [defaultWVal] at h; subst h; exact .bv rfl
  | _, .unit, w, h => by simp [defaultWVal] at h; subst h; exact .unit
  | fuel, .pair a b, w, h => by
    simp only [defaultWVal, Option.bind_eq_bind] at h
    cases ha : defaultWVal S fuel a with
    | none => simp [ha] at h
    | some wa =>
      cases hb : defaultWVal S fuel b with
      | none => simp [ha, hb] at h
      | some wb =>
        simp [ha, hb] at h; subst h
        exact .pair (defaultWVal_wf S Aw fuel a wa ha) (defaultWVal_wf S Aw fuel b wb hb)
  | 0, .data _, _, h => by simp [defaultWVal] at h
  | fuel + 1, .data d, w, h => by
    simp only [defaultWVal, Option.bind_eq_bind] at h
    cases hcs : S.datas[d]? with
    | none => simp [hcs] at h
    | some cs =>
      simp only [hcs, Option.bind_some] at h
      by_cases hemp : cs.isEmpty = true
      · simp [hemp] at h
      · have hpos : cs.length > 0 := by
          cases cs with
          | nil => simp at hemp
          | cons _ _ => simp
        simp only [hemp, Bool.false_eq_true, ite_false] at h
        cases hps : defaultWVals S fuel cs with
        | none => simp [hps] at h
        | some ps =>
          simp only [hps, Option.bind_some, Option.pure_def, Option.some.injEq] at h
          subst h
          obtain ⟨hlen, hmem⟩ := defaultWVals_wf S Aw fuel cs ps hps
          exact .enum hcs hpos rfl hlen rfl (by simp [Clever.Kernel.val, hpos]) hmem

theorem defaultWVals_wf (S : Sig) (Aw : Clever.Kernel.Env) :
    ∀ (fuel : Nat) (ts : List Ty) (ws : List WVal),
      defaultWVals S fuel ts = some ws →
      ws.length = ts.length ∧ (∀ (k : Nat) (w : WVal) (T : Ty), ws[k]? = some w → ts[k]? = some T → WVal.WF S Aw w T)
  | _, [], ws, h => by
    simp [defaultWVals] at h; subst h; exact ⟨rfl, fun _ _ _ hw => by simp at hw⟩
  | fuel, T :: ts, ws, h => by
    simp only [defaultWVals, Option.bind_eq_bind] at h
    cases hw : defaultWVal S fuel T with
    | none => simp [hw] at h
    | some w =>
      cases hws : defaultWVals S fuel ts with
      | none => simp [hw, hws] at h
      | some ws' =>
        simp only [hw, hws, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hmem⟩ := defaultWVals_wf S Aw fuel ts ws' hws
        refine ⟨by simp [hlen], fun k w' T' hk hT => ?_⟩
        cases k with
        | zero =>
          simp at hk hT; subst hk; subst hT
          exact defaultWVal_wf S Aw fuel T w hw
        | succ k =>
          simp at hk hT
          exact hmem k w' T' hk hT
end

/-- Build constructor payload list: slot `k` holds `w`, all others hold `defaultWVal`. -/
def tagPayloads (S : Sig) (fuel : Nat) (k : Nat) (w : WVal) :
    Nat → List Ty → Option (List WVal)
  | _, [] => some []
  | j, T :: ts => do
    let p ← if j == k then (if w.ty == T then some w else none) else defaultWVal S fuel T
    let rest ← tagPayloads S fuel k w (j + 1) ts
    pure (p :: rest)

theorem tagPayloads_ok (S : Sig) (Aw : Clever.Kernel.Env) (fuel : Nat) (k : Nat) (w : WVal)
    {Tw : Ty} (hw : WVal.WF S Aw w Tw) :
    ∀ (j : Nat) (ts : List Ty) (ps : List WVal),
      tagPayloads S fuel k w j ts = some ps →
      ps.length = ts.length ∧
      (∀ (i : Nat) (p : WVal) (T : Ty), ps[i]? = some p → ts[i]? = some T → WVal.WF S Aw p T) ∧
      (∀ (i : Nat), j + i = k → i < ps.length → ps[i]? = some w)
  | _, [], ps, h => by
    simp [tagPayloads] at h; subst h
    exact ⟨rfl, fun _ _ _ hp => by simp at hp, fun _ _ hi => by simp at hi⟩
  | j, T :: ts, ps, h => by
    simp only [tagPayloads, Option.bind_eq_bind] at h
    by_cases hjk : j = k
    · have hbeq : (j == k) = true := by simp [hjk]
      simp only [hbeq, ite_true] at h
      split at h
      · rename_i hty
        simp only [Option.bind_some] at h
        cases hrest : tagPayloads S fuel k w (j + 1) ts with
        | none => simp [hrest] at h
        | some rest =>
          simp only [hrest, Option.bind_some, Option.pure_def, Option.some.injEq] at h
          subst h
          obtain ⟨hlen, hwf, hhit⟩ := tagPayloads_ok S Aw fuel k w hw (j + 1) ts rest hrest
          simp only [beq_iff_eq] at hty
          rw [hw.ty_eq] at hty; subst hty
          refine ⟨by simp [hlen], ?_, ?_⟩
          · intro i p' T' hi hT
            cases i with
            | zero => simp at hi hT; subst hi; subst hT; exact hw
            | succ i => simp at hi hT; exact hwf i p' T' hi hT
          · intro i hij hi
            cases i with
            | zero => simp
            | succ i => omega
      · simp at h
    · have hbeq : (j == k) = false := by simpa using hjk
      simp only [hbeq, Bool.false_eq_true, ite_false] at h
      cases hp : defaultWVal S fuel T with
      | none => simp [hp] at h
      | some p =>
        cases hrest : tagPayloads S fuel k w (j + 1) ts with
        | none => simp [hp, hrest] at h
        | some rest =>
          simp only [hp, hrest, Option.bind_some, Option.pure_def, Option.some.injEq] at h
          subst h
          obtain ⟨hlen, hwf, hhit⟩ := tagPayloads_ok S Aw fuel k w hw (j + 1) ts rest hrest
          have hp_wf := defaultWVal_wf S Aw fuel T p hp
          refine ⟨by simp [hlen], ?_, ?_⟩
          · intro i p' T' hi hT
            cases i with
            | zero => simp at hi hT; subst hi; subst hT; exact hp_wf
            | succ i => simp at hi hT; exact hwf i p' T' hi hT
          · intro i hij hi
            cases i with
            | zero => omega
            | succ i =>
              simp only [List.getElem?_cons_succ]
              exact hhit i (by omega) (by simp at hi; omega)

/-- Build a `WVal` for `.op1 (.tag d k) w`. -/
def mkTag (S : Sig) (d k : Nat) (w : WVal) : Option WVal := do
  let cs ← S.datas[d]?
  if k < cs.length then
    let ps ← tagPayloads S (flatFuel S) k w 0 cs
    let tw := tagWidth cs.length
    pure (.enum d tw (.lit tw k) ps)
  else none

theorem mkTag_ok (S : Sig) (Aw : Clever.Kernel.Env) (d k : Nat) (w res : WVal) {Tw : Ty}
    (hw : WVal.WF S Aw w Tw) (h : mkTag S d k w = some res) :
    WVal.WF S Aw res (.data d) ∧ res.eval Aw = .tag d k (w.eval Aw) := by
  unfold mkTag at h
  simp only [Option.bind_eq_bind] at h
  cases hcs : S.datas[d]? with
  | none => simp [hcs] at h
  | some cs =>
    simp only [hcs, Option.bind_some] at h
    split at h
    · rename_i hk
      cases hps : tagPayloads S (flatFuel S) k w 0 cs with
      | none => simp [hps] at h
      | some ps =>
        simp only [hps, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hwf, hhit⟩ := tagPayloads_ok S Aw (flatFuel S) k w hw 0 cs ps hps
        have hpos : cs.length > 0 := by omega
        have hpow := le_two_pow_tagWidth hpos
        have hmod : k % 2 ^ tagWidth cs.length = k := Nat.mod_eq_of_lt (by omega)
        have htag : (Clever.Kernel.val Aw (.lit (tagWidth cs.length) k)).toNat = k := by
          simp [Clever.Kernel.val, hmod]
        have hget : ps[k]? = some w := hhit k (by omega) (by omega)
        refine ⟨.enum hcs hpos rfl hlen rfl (by rw [htag]; exact hk) hwf, ?_⟩
        simp only [WVal.eval, htag]
        rw [evalAt_getElem? Aw ps k w hget]
    · cases h

/-- Translate a `Rec.Val` literal into a `WVal`. -/
def litWVal (S : Sig) : Val → Option WVal
  | .bool b => some (.bool (.blit b))
  | .bv w x => some (.bv w (.lit w x.toNat))
  | .unit => some .unit
  | .pair a b => do pure (.pair (← litWVal S a) (← litWVal S b))
  | .tag d k v => do mkTag S d k (← litWVal S v)

theorem litWVal_ok (S : Sig) (Aw : Clever.Kernel.Env) :
    ∀ (v : Val) (w : WVal), litWVal S v = some w →
      (∃ T, WVal.WF S Aw w T) ∧ w.eval Aw = v
  | .bool b, w, h => by
    simp [litWVal] at h; subst h; exact ⟨⟨.bool, .bool rfl⟩, rfl⟩
  | .bv width x, w, h => by
    simp [litWVal] at h; subst h
    refine ⟨⟨.bv width, .bv rfl⟩, ?_⟩
    simp [WVal.eval, Clever.Kernel.val]
  | .unit, w, h => by
    simp [litWVal] at h; subst h; exact ⟨⟨.unit, .unit⟩, rfl⟩
  | .pair a b, w, h => by
    simp only [litWVal, Option.bind_eq_bind] at h
    cases ha : litWVal S a with
    | none => simp [ha] at h
    | some wa =>
      cases hb : litWVal S b with
      | none => simp [ha, hb] at h
      | some wb =>
        simp [ha, hb] at h; subst h
        obtain ⟨⟨Ta, hwfa⟩, heva⟩ := litWVal_ok S Aw a wa ha
        obtain ⟨⟨Tb, hwfb⟩, hevb⟩ := litWVal_ok S Aw b wb hb
        exact ⟨⟨.pair Ta Tb, .pair hwfa hwfb⟩, by simp [WVal.eval, heva, hevb]⟩
  | .tag d k v, w, h => by
    simp only [litWVal, Option.bind_eq_bind] at h
    cases hv : litWVal S v with
    | none => simp [hv] at h
    | some wv =>
      simp only [hv, Option.bind_some] at h
      obtain ⟨⟨Tv, hwfv⟩, hevv⟩ := litWVal_ok S Aw v wv hv
      obtain ⟨hwf, hev⟩ := mkTag_ok S Aw d k wv w hwfv h
      exact ⟨⟨.data d, hwf⟩, by rw [hev, hevv]⟩

/-! ## Structural equality of `WVal` -/

theorem bv_beq (w : Nat) (a b : BitVec w) : (Val.bv w a == Val.bv w b) = (a == b) := by
  rw [Bool.eq_iff_iff]; simp

theorem bool_beq (a b : Bool) : (Val.bool a == Val.bool b) = (a == b) := by
  rw [Bool.eq_iff_iff]; simp

theorem pair_beq (a1 a2 b1 b2 : Val) :
    (Val.pair a1 a2 == Val.pair b1 b2) = ((a1 == b1) && (a2 == b2)) := by
  rw [Bool.eq_iff_iff]; simp

theorem tag_beq (d k1 k2 : Nat) (v1 v2 : Val) :
    (Val.tag d k1 v1 == Val.tag d k2 v2) = ((k1 == k2) && (v1 == v2)) := by
  rw [Bool.eq_iff_iff]; simp

mutual
/-- Structural equality of two `WVal`s of the same shape, as a total `Clever.Kernel.Tm .bool`. -/
def eqWVal : WVal → WVal → Option (Clever.Kernel.Tm .bool)
  | .bool a, .bool b => some (.beq a b)
  | .bv w a, .bv w' b =>
    if h : w' = w then some (.cmp .eq a (h ▸ b)) else none
  | .unit, .unit => some (.blit true)
  | .pair a1 a2, .pair b1 b2 => do
    let e1 ← eqWVal a1 b1
    let e2 ← eqWVal a2 b2
    pure (mkBand e1 e2)
  | .enum d tw tagA psA, .enum d' tw' tagB psB =>
    if h : d' = d ∧ tw' = tw then
      match eqPayloads tw tagA 0 psA psB with
      | some pe => some (mkBand (.cmp .eq tagA (h.2 ▸ tagB)) pe)
      | none => none
    else none
  | _, _ => none

def eqPayloads (tw : Nat) (tagA : Clever.Kernel.Tm (.bv tw)) :
    Nat → List WVal → List WVal → Option (Clever.Kernel.Tm .bool)
  | _, [], [] => some (.blit true)
  | j, a :: as, b :: bs => do
    let ej ← eqWVal a b
    let rest ← eqPayloads tw tagA (j + 1) as bs
    pure (if ej == .blit true then rest else .ite (.cmp .eq tagA (.lit tw j)) ej rest)
  | _, _, _ => none
end

theorem bitvec_eq_iff_toNat_eq {w : Nat} (a b : BitVec w) : a = b ↔ a.toNat = b.toNat :=
  ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩

theorem cmp_eq_lit_nat {w : Nat} (x : BitVec w) {j : Nat} (hj : j < 2 ^ w) :
    Clever.Kernel.COp.eval .eq x (BitVec.ofNat w j) = (x.toNat == j) := by
  simp only [Clever.Kernel.COp.eval]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, bitvec_eq_iff_toNat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj]

mutual
theorem eqWVal_ok (S : Sig) (Aw : Clever.Kernel.Env) :
    ∀ (a b : WVal) (Ta Tb : Ty) (e : Clever.Kernel.Tm .bool),
      WVal.WF S Aw a Ta → WVal.WF S Aw b Tb → eqWVal a b = some e →
      Clever.Kernel.ok Aw e = true ∧ Clever.Kernel.val Aw e = (a.eval Aw == b.eval Aw)
  | .bool x, .bool y, _, _, e, .bool hx, .bool hy, h => by
    simp [eqWVal] at h; subst h
    exact ⟨by simp [Clever.Kernel.ok, hx, hy], by simp [WVal.eval, Clever.Kernel.val, bool_beq]⟩
  | .bv w x, .bv w' y, _, _, e, .bv hx, .bv hy, h => by
    simp only [eqWVal] at h
    split at h
    · rename_i hw; subst hw; simp at h; subst h
      exact ⟨by simp [Clever.Kernel.ok, hx, hy],
        by simp [WVal.eval, Clever.Kernel.val, Clever.Kernel.COp.eval, bv_beq]⟩
    · cases h
  | .unit, .unit, _, _, e, .unit, .unit, h => by
    simp [eqWVal] at h; subst h
    exact ⟨rfl, by simp [WVal.eval, Clever.Kernel.val]⟩
  | .pair a1 a2, .pair b1 b2, _, _, e, .pair ha1 ha2, .pair hb1 hb2, h => by
    simp only [eqWVal, Option.bind_eq_bind] at h
    cases h1 : eqWVal a1 b1 with
    | none => simp [h1] at h
    | some e1 =>
      cases h2 : eqWVal a2 b2 with
      | none => simp [h1, h2] at h
      | some e2 =>
        simp [h1, h2] at h; subst h
        obtain ⟨hok1, hv1⟩ := eqWVal_ok S Aw a1 b1 _ _ e1 ha1 hb1 h1
        obtain ⟨hok2, hv2⟩ := eqWVal_ok S Aw a2 b2 _ _ e2 ha2 hb2 h2
        exact ⟨ok_mkBand Aw hok1 hok2,
          by rw [val_mkBand, hv1, hv2]; simp [WVal.eval, pair_beq]⟩
  | .enum d tw tagA psA, .enum d' tw' tagB psB, _, _, e,
      @WVal.WF.enum _ _ _ _ _ _ csA hcsA hposA htwA hlenA hokA hltA hpsA,
      @WVal.WF.enum _ _ _ _ _ _ csB hcsB hposB htwB hlenB hokB hltB hpsB, h => by
    simp only [eqWVal] at h
    split at h
    · rename_i hdt
      obtain ⟨rfl, rfl⟩ := hdt
      rw [hcsA] at hcsB; cases hcsB
      cases hpe : eqPayloads tw' tagA 0 psA psB with
      | none => simp [hpe] at h
      | some pe =>
        simp only [hpe, Option.some.injEq] at h; subst h
        have hpow := le_two_pow_tagWidth hposA
        rw [← htwA] at hpow
        obtain ⟨hokP, _, hvP⟩ := eqPayloads_ok S Aw tw' tagA hokA 0 psA psB csA
          (by rw [hlenA]; omega) (by rw [hlenA, hlenB]) (by omega)
          (fun i p1 p2 T h1 h2 hT => ⟨hpsA i p1 T h1 hT, hpsB i p2 T h2 hT⟩)
          pe hpe
        have hokT : Clever.Kernel.ok Aw (.cmp .eq tagA tagB) = true := by
          simp [Clever.Kernel.ok, hokA, hokB]
        refine ⟨ok_mkBand Aw hokT hokP, ?_⟩
        rw [val_mkBand]
        simp only [WVal.eval, tag_beq, Clever.Kernel.val, Clever.Kernel.COp.eval]
        have htagEq : (Clever.Kernel.val Aw tagA == Clever.Kernel.val Aw tagB) =
            ((Clever.Kernel.val Aw tagA).toNat == (Clever.Kernel.val Aw tagB).toNat) := by
          rw [Bool.eq_iff_iff]; simp [bitvec_eq_iff_toNat_eq]
        rw [htagEq]
        cases hcmp : ((Clever.Kernel.val Aw tagA).toNat == (Clever.Kernel.val Aw tagB).toNat) with
        | false => simp
        | true =>
          simp only [beq_iff_eq] at hcmp
          simp only [Bool.true_and]
          rw [← hcmp]
          simpa using hvP (Clever.Kernel.val Aw tagA).toNat (Nat.zero_le _) (by omega) rfl
    · cases h
  | .bool _, .bv .., _, _, _, _, _, h | .bool _, .unit, _, _, _, _, _, h
  | .bool _, .pair .., _, _, _, _, _, h | .bool _, .enum .., _, _, _, _, _, h
  | .bv .., .bool _, _, _, _, _, _, h | .bv .., .unit, _, _, _, _, _, h
  | .bv .., .pair .., _, _, _, _, _, h | .bv .., .enum .., _, _, _, _, _, h
  | .unit, .bool _, _, _, _, _, _, h | .unit, .bv .., _, _, _, _, _, h
  | .unit, .pair .., _, _, _, _, _, h | .unit, .enum .., _, _, _, _, _, h
  | .pair .., .bool _, _, _, _, _, _, h | .pair .., .bv .., _, _, _, _, _, h
  | .pair .., .unit, _, _, _, _, _, h | .pair .., .enum .., _, _, _, _, _, h
  | .enum .., .bool _, _, _, _, _, _, h | .enum .., .bv .., _, _, _, _, _, h
  | .enum .., .unit, _, _, _, _, _, h | .enum .., .pair .., _, _, _, _, _, h => by
    simp [eqWVal] at h

theorem eqPayloads_ok (S : Sig) (Aw : Clever.Kernel.Env) (tw : Nat)
    (tagA : Clever.Kernel.Tm (.bv tw)) (hokA : Clever.Kernel.ok Aw tagA = true) :
    ∀ (j : Nat) (as bs : List WVal) (ts : List Ty),
      j + as.length ≤ 2 ^ tw → as.length = bs.length → as.length = ts.length →
      (∀ (i : Nat) (a b : WVal) (T : Ty), as[i]? = some a → bs[i]? = some b → ts[i]? = some T →
        WVal.WF S Aw a T ∧ WVal.WF S Aw b T) →
      ∀ (pe : Clever.Kernel.Tm .bool), eqPayloads tw tagA j as bs = some pe →
        Clever.Kernel.ok Aw pe = true ∧
        ((Clever.Kernel.val Aw tagA).toNat < j → Clever.Kernel.val Aw pe = true) ∧
        (∀ k, j ≤ k → k < j + as.length →
          (Clever.Kernel.val Aw tagA).toNat = k →
          Clever.Kernel.val Aw pe = (evalAt Aw as (k - j) == evalAt Aw bs (k - j)))
  | _, [], [], _, _, _, _, _, pe, h => by
    simp [eqPayloads] at h; subst h
    exact ⟨rfl, fun _ => rfl, fun k hj hlt _ => by simp at hlt; omega⟩
  | j, a :: as, b :: bs, ts, hpow, hlen, htslen, hwf, pe, h => by
    cases ts with
    | nil => simp at htslen
    | cons T0 ts' =>
      simp only [eqPayloads, Option.bind_eq_bind] at h
      cases hej : eqWVal a b with
      | none => simp [hej] at h
      | some ej =>
        cases hrest : eqPayloads tw tagA (j + 1) as bs with
        | none => simp [hej, hrest] at h
        | some rest =>
          simp only [hej, hrest, Option.bind_some, Option.pure_def, Option.some.injEq] at h
          subst h
          have ⟨ha0, hb0⟩ := hwf 0 a b T0 (by simp) (by simp) (by simp)
          obtain ⟨hokE, hvE⟩ := eqWVal_ok S Aw a b T0 T0 ej ha0 hb0 hej
          have hlen' : as.length = bs.length := by simp at hlen; exact hlen
          have htslen' : as.length = ts'.length := by simp at htslen; exact htslen
          have hpow' : j + 1 + as.length ≤ 2 ^ tw := by simp at hpow; omega
          have hwf' : ∀ i a' b' T, as[i]? = some a' → bs[i]? = some b' → ts'[i]? = some T →
              WVal.WF S Aw a' T ∧ WVal.WF S Aw b' T := fun i a' b' T ha hb hT =>
            hwf (i + 1) a' b' T (by simp [ha]) (by simp [hb]) (by simp [hT])
          obtain ⟨hokR, hltR, hvR⟩ := eqPayloads_ok S Aw tw tagA hokA (j + 1) as bs ts'
            hpow' hlen' htslen' hwf' rest hrest
          have hjlt : j < 2 ^ tw := by simp at hpow; omega
          by_cases htriv : ej = .blit true
          · subst htriv
            simp only [beq_self_eq_true, ite_true]
            refine ⟨hokR, fun hlt => hltR (by omega), fun k hjk hklt htag => ?_⟩
            by_cases hkj : k = j
            · subst hkj
              have hval : (a.eval Aw == b.eval Aw) = true := hvE.symm
              simpa [evalAt, hval] using hltR (by omega)
            · have hsub : k - j = (k - (j + 1)) + 1 := by omega
              rw [hsub]
              simp only [evalAt]
              exact hvR k (by omega) (by simp at hklt; omega) htag
          · have hne : (ej == .blit true) = false := by simpa using htriv
            simp only [hne, Bool.false_eq_true, ite_false]
            have hokIte : Clever.Kernel.ok Aw (.ite (.cmp .eq tagA (.lit tw j)) ej rest) = true := by
              simp only [Clever.Kernel.ok, hokA, Bool.and_true]
              cases Clever.Kernel.val Aw (.cmp .eq tagA (.lit tw j)) <;> simp [hokE, hokR]
            refine ⟨hokIte, fun hlt => ?_, fun k hjk hklt htag => ?_⟩
            · simp only [Clever.Kernel.val, cmp_eq_lit_nat _ hjlt]
              have hne2 : ((Clever.Kernel.val Aw tagA).toNat == j) = false := by
                simp; omega
              simp [hne2, hltR (by omega)]
            · simp only [Clever.Kernel.val, cmp_eq_lit_nat _ hjlt, htag]
              by_cases hkj : k = j
              · subst hkj; simp [evalAt, hvE]
              · have hne2 : (k == j) = false := by simpa using hkj
                have hsub : k - j = (k - (j + 1)) + 1 := by omega
                rw [hsub]
                simp only [hne2, Bool.false_eq_true, ite_false, evalAt]
                exact hvR k (by omega) (by simp at hklt; omega) htag
  | _, [], _ :: _, _, _, _, _, _, _, h | _, _ :: _, [], _, _, _, _, _, _, h => by
    simp [eqPayloads] at h
end

/-! ## Conditional (`ite`) over `WVal` -/

mutual
/-- Pointwise conditional of two `WVal`s of the same shape. -/
def iteWVal (c : Clever.Kernel.Tm .bool) : WVal → WVal → Option WVal
  | .bool a, .bool b => some (.bool (mkIteBool c a b))
  | .bv w a, .bv w' b =>
    if h : w' = w then some (.bv w (mkIteBV c a (h ▸ b))) else none
  | .unit, .unit => some .unit
  | .pair a1 a2, .pair b1 b2 => do
    pure (.pair (← iteWVal c a1 b1) (← iteWVal c a2 b2))
  | .enum d tw tagA psA, .enum d' tw' tagB psB =>
    if h : d' = d ∧ tw' = tw then do
      let ps ← iteWVals c psA psB
      pure (.enum d tw (mkIteBV c tagA (h.2 ▸ tagB)) ps)
    else none
  | _, _ => none

def iteWVals (c : Clever.Kernel.Tm .bool) : List WVal → List WVal → Option (List WVal)
  | [], [] => some []
  | a :: as, b :: bs => do
    pure ((← iteWVal c a b) :: (← iteWVals c as bs))
  | _, _ => none
end

mutual
theorem iteWVal_ok (S : Sig) (Aw : Clever.Kernel.Env) (c : Clever.Kernel.Tm .bool)
    (hc : Clever.Kernel.ok Aw c = true) :
    ∀ (a b : WVal) (Ta Tb : Ty) (res : WVal),
      WVal.WF S Aw a Ta → WVal.WF S Aw b Tb → iteWVal c a b = some res →
      Ta = Tb ∧ WVal.WF S Aw res Ta ∧
        res.eval Aw = if Clever.Kernel.val Aw c then a.eval Aw else b.eval Aw
  | .bool x, .bool y, _, _, res, .bool hx, .bool hy, h => by
    simp [iteWVal] at h; subst h
    refine ⟨rfl, .bool (ok_mkIteBool Aw hc hx hy), ?_⟩
    cases hcv : Clever.Kernel.val Aw c <;> simp [WVal.eval, val_mkIteBool, hcv]
  | .bv w x, .bv w' y, _, _, res, .bv hx, .bv hy, h => by
    simp only [iteWVal] at h
    split at h
    · rename_i hw; subst hw; simp at h; subst h
      refine ⟨rfl, .bv (ok_mkIteBV Aw hc hx hy), ?_⟩
      cases hcv : Clever.Kernel.val Aw c <;> simp [WVal.eval, val_mkIteBV, hcv]
    · cases h
  | .unit, .unit, _, _, res, .unit, .unit, h => by
    simp [iteWVal] at h; subst h
    cases Clever.Kernel.val Aw c <;> exact ⟨rfl, .unit, rfl⟩
  | .pair a1 a2, .pair b1 b2, _, _, res, .pair ha1 ha2, .pair hb1 hb2, h => by
    simp only [iteWVal, Option.bind_eq_bind] at h
    cases h1 : iteWVal c a1 b1 with
    | none => simp [h1] at h
    | some r1 =>
      cases h2 : iteWVal c a2 b2 with
      | none => simp [h1, h2] at h
      | some r2 =>
        simp [h1, h2] at h; subst h
        obtain ⟨rfl, hwf1, hev1⟩ := iteWVal_ok S Aw c hc a1 b1 _ _ r1 ha1 hb1 h1
        obtain ⟨rfl, hwf2, hev2⟩ := iteWVal_ok S Aw c hc a2 b2 _ _ r2 ha2 hb2 h2
        refine ⟨rfl, .pair hwf1 hwf2, ?_⟩
        cases hcv : Clever.Kernel.val Aw c <;> simp [WVal.eval, hev1, hev2, hcv]
  | .enum d tw tagA psA, .enum d' tw' tagB psB, _, _, res,
      @WVal.WF.enum _ _ _ _ _ _ csA hcsA hposA htwA hlenA hokA hltA hpsA,
      @WVal.WF.enum _ _ _ _ _ _ csB hcsB hposB htwB hlenB hokB hltB hpsB, h => by
    simp only [iteWVal, Option.bind_eq_bind] at h
    split at h
    · rename_i hdt
      obtain ⟨rfl, rfl⟩ := hdt
      rw [hcsA] at hcsB; cases hcsB
      cases hps : iteWVals c psA psB with
      | none => simp [hps] at h
      | some ps =>
        simp only [hps, Option.bind_some, Option.pure_def, Option.some.injEq] at h; subst h
        obtain ⟨hlen, hwfP, hevP⟩ := iteWVals_ok S Aw c hc psA psB csA (by rw [hlenA, hlenB])
          (by omega) (fun i p1 p2 T h1 h2 hT => ⟨hpsA i p1 T h1 hT, hpsB i p2 T h2 hT⟩) ps hps
        have hokT := ok_mkIteBV Aw hc hokA hokB
        have hltT : (Clever.Kernel.val Aw (mkIteBV c tagA tagB)).toNat < csA.length := by
          rw [val_mkIteBV]; cases Clever.Kernel.val Aw c <;> assumption
        refine ⟨rfl, .enum hcsA hposA htwA (by rw [hlen, hlenA]) hokT hltT hwfP, ?_⟩
        simp only [WVal.eval, val_mkIteBV]
        cases hcv : Clever.Kernel.val Aw c <;> simp [hevP, hcv]
    · cases h
  | .bool _, .bv .., _, _, _, _, _, h | .bool _, .unit, _, _, _, _, _, h
  | .bool _, .pair .., _, _, _, _, _, h | .bool _, .enum .., _, _, _, _, _, h
  | .bv .., .bool _, _, _, _, _, _, h | .bv .., .unit, _, _, _, _, _, h
  | .bv .., .pair .., _, _, _, _, _, h | .bv .., .enum .., _, _, _, _, _, h
  | .unit, .bool _, _, _, _, _, _, h | .unit, .bv .., _, _, _, _, _, h
  | .unit, .pair .., _, _, _, _, _, h | .unit, .enum .., _, _, _, _, _, h
  | .pair .., .bool _, _, _, _, _, _, h | .pair .., .bv .., _, _, _, _, _, h
  | .pair .., .unit, _, _, _, _, _, h | .pair .., .enum .., _, _, _, _, _, h
  | .enum .., .bool _, _, _, _, _, _, h | .enum .., .bv .., _, _, _, _, _, h
  | .enum .., .unit, _, _, _, _, _, h | .enum .., .pair .., _, _, _, _, _, h => by
    simp [iteWVal] at h

theorem iteWVals_ok (S : Sig) (Aw : Clever.Kernel.Env) (c : Clever.Kernel.Tm .bool)
    (hc : Clever.Kernel.ok Aw c = true) :
    ∀ (as bs : List WVal) (ts : List Ty),
      as.length = bs.length → as.length = ts.length →
      (∀ (i : Nat) (a b : WVal) (T : Ty), as[i]? = some a → bs[i]? = some b → ts[i]? = some T →
        WVal.WF S Aw a T ∧ WVal.WF S Aw b T) →
      ∀ (ps : List WVal), iteWVals c as bs = some ps →
        ps.length = as.length ∧
        (∀ (i : Nat) (p : WVal) (T : Ty), ps[i]? = some p → ts[i]? = some T → WVal.WF S Aw p T) ∧
        (∀ k, evalAt Aw ps k = if Clever.Kernel.val Aw c then evalAt Aw as k else evalAt Aw bs k)
  | [], [], _, _, _, _, ps, h => by
    simp [iteWVals] at h; subst h
    exact ⟨rfl, fun _ _ _ hp => by simp at hp, fun _ => by cases Clever.Kernel.val Aw c <;> rfl⟩
  | a :: as, b :: bs, ts, hlen, htslen, hwf, ps, h => by
    cases ts with
    | nil => simp at htslen
    | cons T0 ts' =>
      simp only [iteWVals, Option.bind_eq_bind] at h
      cases h1 : iteWVal c a b with
      | none => simp [h1] at h
      | some r =>
        cases h2 : iteWVals c as bs with
        | none => simp [h1, h2] at h
        | some rs =>
          simp [h1, h2] at h; subst h
          have ⟨ha0, hb0⟩ := hwf 0 a b T0 (by simp) (by simp) (by simp)
          obtain ⟨_, hwfr, hevr⟩ := iteWVal_ok S Aw c hc a b T0 T0 r ha0 hb0 h1
          obtain ⟨hlen', hwf', hev'⟩ := iteWVals_ok S Aw c hc as bs ts'
            (by simp at hlen; exact hlen) (by simp at htslen; exact htslen)
            (fun i a' b' T ha hb hT => hwf (i + 1) a' b' T (by simp [ha]) (by simp [hb]) (by simp [hT]))
            rs h2
          refine ⟨by simp [hlen'], ?_, ?_⟩
          · intro i p T hp hT
            cases i with
            | zero => simp at hp hT; subst hp; subst hT; exact hwfr
            | succ i => simp at hp hT; exact hwf' i p T hp hT
          · intro k
            cases k with
            | zero => simpa [evalAt] using hevr
            | succ k => simpa [evalAt] using hev' k
  | [], _ :: _, _, _, _, _, _, h | _ :: _, [], _, _, _, _, _, h => by
    simp [iteWVals] at h
end

/-! ## Allocating word-kernel variables for flat types in `Γ` -/

mutual
/-- Allocate word-kernel variables for a flat type `T`, starting at variable index `next`.
Returns `(wval, domainConstraint, nextIndex)`. -/
def allocTy (S : Sig) : Nat → Ty → Nat → Option (WVal × Clever.Kernel.Tm .bool × Nat)
  | _, .bool, next =>
    some (.bool (.cmp .eq (.var next 1) (.lit 1 1)), .blit true, next + 1)
  | _, .bv w, next =>
    some (.bv w (.var next w), .blit true, next + 1)
  | _, .unit, next =>
    some (.unit, .blit true, next)
  | fuel, .pair a b, next => do
    let (wa, da, n1) ← allocTy S fuel a next
    let (wb, db, n2) ← allocTy S fuel b n1
    pure (.pair wa wb, mkBand da db, n2)
  | 0, .data _, _ => none
  | fuel + 1, .data d, next => do
    let cs ← S.datas[d]?
    if cs.isEmpty then none
    let tw := tagWidth cs.length
    let tagV : Clever.Kernel.Tm (.bv tw) := .var next tw
    let tagDom : Clever.Kernel.Tm .bool :=
      if cs.length < 2 ^ tw then .cmp .ult tagV (.lit tw cs.length) else .blit true
    let (ps, pdom, n1) ← allocTys S fuel cs (next + 1)
    pure (.enum d tw tagV ps, mkBand tagDom pdom, n1)

def allocTys (S : Sig) : Nat → List Ty → Nat → Option (List WVal × Clever.Kernel.Tm .bool × Nat)
  | _, [], next => some ([], .blit true, next)
  | fuel, T :: ts, next => do
    let (w, d, n1) ← allocTy S fuel T next
    let (ws, ds, n2) ← allocTys S fuel ts n1
    pure (w :: ws, mkBand d ds, n2)
end

/-- Allocate word-kernel variables for every flat entry of `Γ` (non-flat entries become `none`
and allocate 0 variables, so claims that do not touch them still translate). -/
def allocCtxGo (S : Sig) (fuel : Nat) :
    List Ty → Nat → List (Option (WVal × Clever.Kernel.Tm .bool)) × Nat
  | [], next => ([], next)
  | T :: rest, next =>
    match allocTy S fuel T next with
    | some (w, dom, n1) =>
      let (slots, n2) := allocCtxGo S fuel rest n1
      (some (w, dom) :: slots, n2)
    | none =>
      let (slots, n2) := allocCtxGo S fuel rest next
      (none :: slots, n2)

def allocCtx (S : Sig) (Γ : List Ty) : List (Option (WVal × Clever.Kernel.Tm .bool)) × Nat :=
  allocCtxGo S (flatFuel S) Γ 0

/-- Does `t` mention variable `i`? -/
def Tm.usesVar (i : Nat) : Tm → Bool
  | .var j => j == i
  | .lit _ | .trap _ => false
  | .op1 _ a | .call _ a => a.usesVar i
  | .op2 _ a b => a.usesVar i || b.usesVar i
  | .ite c a b => c.usesVar i || a.usesVar i || b.usesVar i

/-- Conjunction of domain constraints for every flat variable in `slots` used by `t`. -/
def domOf (slots : List (Option (WVal × Clever.Kernel.Tm .bool))) (t : Tm) :
    Clever.Kernel.Tm .bool :=
  go 0 slots (.blit true)
where
  go (i : Nat) : List (Option (WVal × Clever.Kernel.Tm .bool)) → Clever.Kernel.Tm .bool →
      Clever.Kernel.Tm .bool
    | [], acc => acc
    | some (_, d) :: rest, acc => go (i + 1) rest (if t.usesVar i then mkBand acc d else acc)
    | none :: rest, acc => go (i + 1) rest acc

/-! ## Translating `Rec.Tm` to `WRes` and `WTm` -/

/-- Translate a call-free `Rec.Tm` over flat values into a guarded word-kernel value `WRes`. -/
def toWRes (S : Sig) (slots : List (Option (WVal × Clever.Kernel.Tm .bool))) : Tm → Option WRes
  | .var i =>
    match slots[i]? with
    | some (some (w, _)) => some { guard := .blit true, val := w }
    | _ => none
  | .lit v => (litWVal S v).map fun w => { guard := .blit true, val := w }
  | .trap T => (defaultWVal S (flatFuel S) T).map fun w => { guard := .blit false, val := w }
  | .op1 o a =>
    match toWRes S slots a with
    | none => none
    | some ra =>
      match o, ra.val with
      | .not, .bv w x => some { guard := ra.guard, val := .bv w (.not x) }
      | .bnot, .bool x => some { guard := ra.guard, val := .bool (.bnot x) }
      | .cast v, .bv _ x => some { guard := ra.guard, val := .bv v (.cast v x) }
      | .extract lo len, .bv _ x => some { guard := ra.guard, val := .bv len (.extract lo len x) }
      | .fst, .pair x _ => some { guard := ra.guard, val := x }
      | .snd, .pair _ y => some { guard := ra.guard, val := y }
      | .tag d k, w => (mkTag S d k w).map fun w' => { guard := ra.guard, val := w' }
      | .isTag k, .enum _ tw tag ps =>
        let b : Clever.Kernel.Tm .bool :=
          if k < ps.length then .cmp .eq tag (.lit tw k) else .blit false
        some { guard := ra.guard, val := .bool b }
      | .untag k, .enum _ tw tag ps =>
        match ps[k]? with
        | some p => some { guard := mkBand ra.guard (.cmp .eq tag (.lit tw k)), val := p }
        | none => none
      | _, _ => none
  | .op2 o a b =>
    match toWRes S slots a, toWRes S slots b with
    | some ra, some rb =>
      let g := mkBand ra.guard rb.guard
      match o, ra.val, rb.val with
      | .bin op, .bv w x, .bv w' y =>
        if h : w' = w then some { guard := g, val := .bv w (.bin op x (h ▸ y)) } else none
      | .cmp op, .bv w x, .bv w' y =>
        if h : w' = w then some { guard := g, val := .bool (.cmp op x (h ▸ y)) } else none
      | .eq, wa, wb => (eqWVal wa wb).map fun e => { guard := g, val := .bool e }
      | .pair, wa, wb => some { guard := g, val := .pair wa wb }
      | _, _, _ => none
    | _, _ => none
  | .ite c a b =>
    match toWRes S slots c with
    | some { guard := gc, val := .bool vc } =>
      match b with
      | .trap _ =>
        match toWRes S slots a with
        | some ra => some { guard := mkBand gc (mkBand vc ra.guard), val := ra.val }
        | none => none
      | _ =>
        match a with
        | .trap _ =>
          match toWRes S slots b with
          | some rb => some { guard := mkBand gc (mkBand (.bnot vc) rb.guard), val := rb.val }
          | none => none
        | _ =>
          match toWRes S slots a, toWRes S slots b with
          | some ra, some rb =>
            (iteWVal vc ra.val rb.val).map fun v =>
              { guard := mkBand gc (mkIteBool vc ra.guard rb.guard), val := v }
          | _, _ => none
    | _ => none
  | .call .. => none

/-- The word-kernel term of a call-free term over flat types (words, Booleans, `Unit`, records,
tuples, and non-recursive finite enums); `none` outside that fragment. -/
def toWord (S : Sig) (Γ : List Ty) (t : Tm) : Option WTm :=
  let slots := (allocCtx S Γ).1
  match toWRes S slots t with
  | some { guard := g, val := .bool v } =>
    some ⟨.bool, mkImp (domOf slots t) (mkAssert g v)⟩
  | some { guard := g, val := .bv w v } =>
    if domOf slots t == .blit true then some ⟨.bv w, mkAssert g v⟩ else none
  | _ => none

/-! ## Correctness of `toWRes` and `toWord` -/

/-- A word-kernel result as a result of this kernel. -/
def embed : (t : Clever.Kernel.Ty) → Option t.den → Res
  | _, none => .trap
  | .bool, some b => .ok (.bool b)
  | .bv w, some x => .ok (.bv w x)

/-- Agreement between a `Rec.Env` `A` and a word assignment `Aw` at the allocated slots of `Γ`:
each flat variable `i` evaluates in `Aw` to `A i`, is well-formed at `Γ[i]`, and satisfies
its domain constraint. -/
def Agree (S : Sig) (Γ : List Ty) (A : Env) (Aw : Clever.Kernel.Env) : Prop :=
  let slots := (allocCtx S Γ).1
  ∀ i w d, slots[i]? = some (some (w, d)) →
    (∃ T, Γ[i]? = some T ∧ WVal.WF S Aw w T) ∧
    w.eval Aw = A i ∧
    Clever.Kernel.ok Aw d = true ∧
    Clever.Kernel.val Aw d = true

theorem domOf_go_ok (S : Sig) (Γ : List Ty) (A : Env) (Aw : Clever.Kernel.Env) (t : Tm) :
    ∀ (i : Nat) (slots : List (Option (WVal × Clever.Kernel.Tm .bool))) (acc : Clever.Kernel.Tm .bool),
      (∀ (k : Nat) (w : WVal) (d : Clever.Kernel.Tm .bool), slots[k]? = some (some (w, d)) →
        Clever.Kernel.ok Aw d = true ∧ Clever.Kernel.val Aw d = true) →
      Clever.Kernel.ok Aw acc = true → Clever.Kernel.val Aw acc = true →
      Clever.Kernel.ok Aw (domOf.go t i slots acc) = true ∧
      Clever.Kernel.val Aw (domOf.go t i slots acc) = true
  | _, [], acc, _, hok, hv => ⟨hok, hv⟩
  | i, none :: rest, acc, hall, hok, hv =>
    domOf_go_ok S Γ A Aw t (i + 1) rest acc
      (fun k w d hk => hall (k + 1) w d (by simp [hk])) hok hv
  | i, some (w0, d0) :: rest, acc, hall, hok, hv => by
    simp only [domOf.go]
    have ⟨hd_ok, hd_v⟩ := hall 0 w0 d0 (by simp)
    apply domOf_go_ok S Γ A Aw t (i + 1) rest _ (fun k w d hk => hall (k + 1) w d (by simp [hk]))
    · split
      · exact ok_mkBand Aw hok hd_ok
      · exact hok
    · split
      · rw [val_mkBand, hv, hd_v]; rfl
      · exact hv

theorem domOf_ok {S : Sig} {Γ : List Ty} {A : Env} {Aw : Clever.Kernel.Env}
    (hA : Agree S Γ A Aw) (t : Tm) :
    Clever.Kernel.ok Aw (domOf (allocCtx S Γ).1 t) = true ∧
    Clever.Kernel.val Aw (domOf (allocCtx S Γ).1 t) = true :=
  domOf_go_ok S Γ A Aw t 0 (allocCtx S Γ).1 (.blit true)
    (fun k w d hk => let h := hA k w d hk; ⟨h.2.2.1, h.2.2.2⟩) rfl rfl

theorem toWRes_correct (S : Sig) (Γ : List Ty) (c : Nat → Val → Res) (A : Env)
    (Aw : Clever.Kernel.Env) (hA : Agree S Γ A Aw) :
    ∀ (t : Tm) (r : WRes), toWRes S (allocCtx S Γ).1 t = some r →
      WRes.WF S Aw r ∧ denWith c A t = r.den Aw := by
  intro t
  induction t with
  | var i =>
    intro r h
    simp only [toWRes] at h
    cases hs : (allocCtx S Γ).1[i]? with
    | none => simp [hs] at h
    | some opt =>
      cases opt with
      | none => simp [hs] at h
      | some wd =>
        obtain ⟨w, d⟩ := wd
        simp [hs] at h; subst h
        obtain ⟨⟨T, _, hwf⟩, hev, _, _⟩ := hA i w d hs
        exact ⟨⟨rfl, T, hwf⟩, by simp [denWith, WRes.den, Clever.Kernel.val, hev]⟩
  | lit v =>
    intro r h
    simp only [toWRes, Option.map_eq_some_iff] at h
    obtain ⟨w, hw, rfl⟩ := h
    obtain ⟨hT, hev⟩ := litWVal_ok S Aw v w hw
    exact ⟨⟨rfl, hT⟩, by simp [denWith, WRes.den, Clever.Kernel.val, hev]⟩
  | trap T =>
    intro r h
    simp only [toWRes, Option.map_eq_some_iff] at h
    obtain ⟨w, hw, rfl⟩ := h
    exact ⟨⟨rfl, T, defaultWVal_wf S Aw (flatFuel S) T w hw⟩,
      by simp [denWith, WRes.den, Clever.Kernel.val]⟩
  | op1 o a ih =>
    intro r h
    simp only [toWRes] at h
    cases ha : toWRes S (allocCtx S Γ).1 a with
    | none => simp [ha] at h
    | some ra =>
      simp only [ha] at h
      obtain ⟨⟨hokG, Ta, hwfA⟩, hdenA⟩ := ih ra ha
      cases o with
      | not =>
        cases hval : ra.val with
        | bv w x =>
          rw [hval] at h hwfA
          simp only [Option.some.injEq] at h; subst h
          cases hwfA with
          | bv hokX =>
            refine ⟨⟨hokG, .bv w, .bv (by simp [Clever.Kernel.ok, hokX])⟩, ?_⟩
            simp only [denWith, hdenA, WRes.den, hval]
            cases Clever.Kernel.val Aw ra.guard <;>
              simp [Res.bind, WVal.eval, Op1.eval, Res.ofOption, Clever.Kernel.val]
        | _ => rw [hval] at h; simp at h
      | bnot =>
        cases hval : ra.val with
        | bool x =>
          rw [hval] at h hwfA
          simp only [Option.some.injEq] at h; subst h
          cases hwfA with
          | bool hokX =>
            refine ⟨⟨hokG, .bool, .bool (by simp [Clever.Kernel.ok, hokX])⟩, ?_⟩
            simp only [denWith, hdenA, WRes.den, hval]
            cases Clever.Kernel.val Aw ra.guard <;>
              simp [Res.bind, WVal.eval, Op1.eval, Res.ofOption, Clever.Kernel.val]
        | _ => rw [hval] at h; simp at h
      | cast v =>
        cases hval : ra.val with
        | bv w x =>
          rw [hval] at h hwfA
          simp only [Option.some.injEq] at h; subst h
          cases hwfA with
          | bv hokX =>
            refine ⟨⟨hokG, .bv v, .bv (by simp [Clever.Kernel.ok, hokX])⟩, ?_⟩
            simp only [denWith, hdenA, WRes.den, hval]
            cases Clever.Kernel.val Aw ra.guard <;>
              simp [Res.bind, WVal.eval, Op1.eval, Res.ofOption, Clever.Kernel.val]
        | _ => rw [hval] at h; simp at h
      | extract lo len =>
        cases hval : ra.val with
        | bv w x =>
          rw [hval] at h hwfA
          simp only [Option.some.injEq] at h; subst h
          cases hwfA with
          | bv hokX =>
            refine ⟨⟨hokG, .bv len, .bv (by simp [Clever.Kernel.ok, hokX])⟩, ?_⟩
            simp only [denWith, hdenA, WRes.den, hval]
            cases Clever.Kernel.val Aw ra.guard <;>
              simp [Res.bind, WVal.eval, Op1.eval, Res.ofOption, Clever.Kernel.val]
        | _ => rw [hval] at h; simp at h
      | fst =>
        cases hval : ra.val with
        | pair x y =>
          rw [hval] at h hwfA
          simp only [Option.some.injEq] at h; subst h
          cases hwfA with
          | pair hwfX _ =>
            refine ⟨⟨hokG, _, hwfX⟩, ?_⟩
            simp only [denWith, hdenA, WRes.den, hval]
            cases Clever.Kernel.val Aw ra.guard <;>
              simp [Res.bind, WVal.eval, Op1.eval, Res.ofOption]
        | _ => rw [hval] at h; simp at h
      | snd =>
        cases hval : ra.val with
        | pair x y =>
          rw [hval] at h hwfA
          simp only [Option.some.injEq] at h; subst h
          cases hwfA with
          | pair _ hwfY =>
            refine ⟨⟨hokG, _, hwfY⟩, ?_⟩
            simp only [denWith, hdenA, WRes.den, hval]
            cases Clever.Kernel.val Aw ra.guard <;>
              simp [Res.bind, WVal.eval, Op1.eval, Res.ofOption]
        | _ => rw [hval] at h; simp at h
      | tag d k =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨w', hw', rfl⟩ := h
        obtain ⟨hwf', hev'⟩ := mkTag_ok S Aw d k ra.val w' hwfA hw'
        refine ⟨⟨hokG, .data d, hwf'⟩, ?_⟩
        simp only [denWith, hdenA, WRes.den]
        cases Clever.Kernel.val Aw ra.guard <;>
          simp [Res.bind, Op1.eval, Res.ofOption, hev']
      | isTag k =>
        cases hval : ra.val with
        | enum d tw tag ps =>
          rw [hval] at h hwfA
          simp only [Option.some.injEq] at h; subst h
          cases hwfA with
          | enum hcs hpos htw hlen hokT hltT _ =>
            have hpow := le_two_pow_tagWidth hpos
            rw [← htw] at hpow
            by_cases hk : k < ps.length
            · have hk2 : k < 2 ^ tw := by omega
              refine ⟨⟨hokG, .bool, .bool (by simp [hk, Clever.Kernel.ok, hokT])⟩, ?_⟩
              simp only [denWith, hdenA, WRes.den, hval, hk, ite_true]
              cases Clever.Kernel.val Aw ra.guard <;>
                simp [Res.bind, WVal.eval, Op1.eval, Res.ofOption, Clever.Kernel.val,
                  cmp_eq_lit_nat _ hk2]
            · refine ⟨⟨hokG, .bool, .bool (by simp [hk, Clever.Kernel.ok])⟩, ?_⟩
              simp only [denWith, hdenA, WRes.den, hval, hk, ite_false]
              have hne : ((Clever.Kernel.val Aw tag).toNat == k) = false := by simp; omega
              cases Clever.Kernel.val Aw ra.guard <;>
                simp [Res.bind, WVal.eval, Op1.eval, Res.ofOption, Clever.Kernel.val, hne]
        | _ => rw [hval] at h; simp at h
      | untag k =>
        cases hval : ra.val with
        | enum d tw tag ps =>
          rw [hval] at h hwfA
          cases hpk : ps[k]? with
          | none => simp [hpk] at h
          | some p =>
            simp only [hpk, Option.some.injEq] at h; subst h
            cases hwfA with
            | @enum _ _ _ _ cs hcs hpos htw hlen hokT hltT hps =>
              have hklt : k < ps.length := (List.getElem?_eq_some_iff.mp hpk).1
              have hkcs : k < cs.length := by omega
              obtain ⟨Tk, hTk⟩ : ∃ Tk, cs[k]? = some Tk :=
                ⟨cs[k], List.getElem?_eq_getElem hkcs⟩
              have hwfP := hps k p Tk hpk hTk
              have hpow := le_two_pow_tagWidth hpos
              rw [← htw] at hpow
              have hk2 : k < 2 ^ tw := by omega
              have hokCmp : Clever.Kernel.ok Aw (.cmp .eq tag (.lit tw k)) = true := by
                simp [Clever.Kernel.ok, hokT]
              refine ⟨⟨ok_mkBand Aw hokG hokCmp, Tk, hwfP⟩, ?_⟩
              simp only [denWith, hdenA, WRes.den, hval, val_mkBand]
              cases hga : Clever.Kernel.val Aw ra.guard with
              | false => simp [Res.bind]
              | true =>
                simp only [Bool.true_and, Res.bind, WVal.eval, Op1.eval, Clever.Kernel.val,
                  cmp_eq_lit_nat _ hk2]
                by_cases heq : (Clever.Kernel.val Aw tag).toNat = k
                · rw [heq]
                  simp [evalAt_getElem? Aw ps k p hpk, Res.ofOption]
                · have hne : ((Clever.Kernel.val Aw tag).toNat == k) = false := by simpa using heq
                  simp [heq, hne, Res.ofOption]
        | _ => rw [hval] at h; simp at h
  | op2 o a b iha ihb =>
    intro r h
    simp only [toWRes] at h
    cases ha : toWRes S (allocCtx S Γ).1 a with
    | none => simp [ha] at h
    | some ra =>
      cases hb : toWRes S (allocCtx S Γ).1 b with
      | none => simp [ha, hb] at h
      | some rb =>
        simp only [ha, hb] at h
        obtain ⟨⟨hokGa, Ta, hwfA⟩, hdenA⟩ := iha ra ha
        obtain ⟨⟨hokGb, Tb, hwfB⟩, hdenB⟩ := ihb rb hb
        have hokG := ok_mkBand Aw hokGa hokGb
        cases o with
        | bin op =>
          cases hva : ra.val <;> cases hvb : rb.val <;> rw [hva, hvb] at h <;> try (simp at h)
          rename_i w x w' y
          rw [hva] at hwfA; rw [hvb] at hwfB
          obtain ⟨hw, rfl⟩ := h
          subst hw
          cases hwfA with
          | bv hokX =>
            cases hwfB with
            | bv hokY =>
              refine ⟨⟨hokG, .bv w', .bv (by simp [Clever.Kernel.ok, hokX, hokY])⟩, ?_⟩
              simp only [denWith, hdenA, hdenB, WRes.den, hva, hvb, val_mkBand]
              cases Clever.Kernel.val Aw ra.guard <;> cases Clever.Kernel.val Aw rb.guard <;>
                simp [Res.bind, WVal.eval, Op2.eval, Res.ofOption, Clever.Kernel.val]
        | cmp op =>
          cases hva : ra.val <;> cases hvb : rb.val <;> rw [hva, hvb] at h <;> try (simp at h)
          rename_i w x w' y
          rw [hva] at hwfA; rw [hvb] at hwfB
          obtain ⟨hw, rfl⟩ := h
          subst hw
          cases hwfA with
          | bv hokX =>
            cases hwfB with
            | bv hokY =>
              refine ⟨⟨hokG, .bool, .bool (by simp [Clever.Kernel.ok, hokX, hokY])⟩, ?_⟩
              simp only [denWith, hdenA, hdenB, WRes.den, hva, hvb, val_mkBand]
              cases Clever.Kernel.val Aw ra.guard <;> cases Clever.Kernel.val Aw rb.guard <;>
                simp [Res.bind, WVal.eval, Op2.eval, Res.ofOption, Clever.Kernel.val]
        | eq =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨e, he, rfl⟩ := h
          obtain ⟨hokE, hvE⟩ := eqWVal_ok S Aw ra.val rb.val Ta Tb e hwfA hwfB he
          refine ⟨⟨hokG, .bool, .bool hokE⟩, ?_⟩
          simp only [denWith, hdenA, hdenB, WRes.den, val_mkBand]
          cases Clever.Kernel.val Aw ra.guard <;> cases Clever.Kernel.val Aw rb.guard <;>
            simp [Res.bind, WVal.eval, Op2.eval, Res.ofOption, hvE]
        | pair =>
          simp only [Option.some.injEq] at h; subst h
          refine ⟨⟨hokG, .pair Ta Tb, .pair hwfA hwfB⟩, ?_⟩
          simp only [denWith, hdenA, hdenB, WRes.den, val_mkBand]
          cases Clever.Kernel.val Aw ra.guard <;> cases Clever.Kernel.val Aw rb.guard <;>
            simp [Res.bind, WVal.eval, Op2.eval, Res.ofOption]
  | ite cnd a b ihc iha ihb =>
    intro r h
    simp only [toWRes] at h
    cases hc : toWRes S (allocCtx S Γ).1 cnd with
    | none => simp [hc] at h
    | some rc =>
      obtain ⟨gc, vc0⟩ := rc
      simp only [hc] at h
      obtain ⟨⟨hokGc, Tc, hwfC⟩, hdenC⟩ := ihc ⟨gc, vc0⟩ hc
      cases vc0 with
      | bool vc =>
        cases hwfC with
        | bool hokVc =>
          simp only at h
          split at h
          · -- b = .trap _
            cases ha : toWRes S (allocCtx S Γ).1 a with
            | none => simp [ha] at h
            | some ra =>
              simp only [ha, Option.some.injEq] at h; subst h
              obtain ⟨⟨hokGa, Ta, hwfA⟩, hdenA⟩ := iha ra ha
              refine ⟨⟨ok_mkBand Aw hokGc (ok_mkBand Aw hokVc hokGa), Ta, hwfA⟩, ?_⟩
              simp only [denWith, hdenC, hdenA, WRes.den, val_mkBand]
              cases Clever.Kernel.val Aw gc with
              | false => simp [Res.bind]
              | true =>
                cases hvc : Clever.Kernel.val Aw vc <;> cases Clever.Kernel.val Aw ra.guard <;>
                  simp [Res.bind, WVal.eval, Res.sel, hvc]
          · split at h
            · -- a = .trap _
              cases hb : toWRes S (allocCtx S Γ).1 b with
              | none => simp [hb] at h
              | some rb =>
                simp only [hb, Option.some.injEq] at h; subst h
                obtain ⟨⟨hokGb, Tb, hwfB⟩, hdenB⟩ := ihb rb hb
                have hokNot : Clever.Kernel.ok Aw (.bnot vc) = true := by
                  simp [Clever.Kernel.ok, hokVc]
                refine ⟨⟨ok_mkBand Aw hokGc (ok_mkBand Aw hokNot hokGb), Tb, hwfB⟩, ?_⟩
                simp only [denWith, hdenC, hdenB, WRes.den, val_mkBand]
                cases Clever.Kernel.val Aw gc with
                | false => simp [Res.bind]
                | true =>
                  cases hvc : Clever.Kernel.val Aw vc <;> cases Clever.Kernel.val Aw rb.guard <;>
                    simp [Res.bind, WVal.eval, Res.sel, Clever.Kernel.val, hvc]
            · -- general a, b
              cases ha : toWRes S (allocCtx S Γ).1 a with
              | none => simp [ha] at h
              | some ra =>
                cases hb : toWRes S (allocCtx S Γ).1 b with
                | none => simp [ha, hb] at h
                | some rb =>
                  simp only [ha, hb, Option.map_eq_some_iff] at h
                  obtain ⟨v, hv, rfl⟩ := h
                  obtain ⟨⟨hokGa, Ta, hwfA⟩, hdenA⟩ := iha ra ha
                  obtain ⟨⟨hokGb, Tb, hwfB⟩, hdenB⟩ := ihb rb hb
                  obtain ⟨rfl, hwfV, hevV⟩ := iteWVal_ok S Aw vc hokVc ra.val rb.val Ta Tb v hwfA hwfB hv
                  refine ⟨⟨ok_mkBand Aw hokGc (ok_mkIteBool Aw hokVc hokGa hokGb), Ta, hwfV⟩, ?_⟩
                  simp only [denWith, hdenC, hdenA, hdenB, WRes.den, val_mkBand, val_mkIteBool, hevV]
                  cases Clever.Kernel.val Aw gc with
                  | false => simp [Res.bind]
                  | true =>
                    cases hvc : Clever.Kernel.val Aw vc <;> simp [Res.bind, WVal.eval, Res.sel, hvc]
      | _ => simp at h
  | call f a _ => intro r h; simp [toWRes] at h

theorem den_mkAssert {ty : Clever.Kernel.Ty} (Aw : Clever.Kernel.Env)
    {g : Clever.Kernel.Tm .bool} {v : Clever.Kernel.Tm ty}
    (hg : Clever.Kernel.ok Aw g = true) (hv : Clever.Kernel.ok Aw v = true) :
    Clever.Kernel.den Aw (mkAssert g v) =
      if Clever.Kernel.val Aw g then some (Clever.Kernel.val Aw v) else none := by
  unfold mkAssert
  split
  · rw [Clever.Kernel.den_eq]; simp [hv, Clever.Kernel.val]
  · rw [Clever.Kernel.den_eq]
    cases hgv : Clever.Kernel.val Aw g <;> simp [Clever.Kernel.ok, Clever.Kernel.val, hg, hv, hgv]

theorem den_mkImp (Aw : Clever.Kernel.Env) {dom claim : Clever.Kernel.Tm .bool}
    (hok : Clever.Kernel.ok Aw dom = true) (hv : Clever.Kernel.val Aw dom = true) :
    Clever.Kernel.den Aw (mkImp dom claim) = Clever.Kernel.den Aw claim := by
  unfold mkImp
  split
  · rfl
  · simp only [Clever.Kernel.den, Clever.Kernel.den_eq Aw dom, hok, hv, ite_true]
    simp

theorem toWord_correct (S : Sig) (Γ : List Ty) (c : Nat → Val → Res) (A : Env)
    (Aw : Clever.Kernel.Env) (hA : Agree S Γ A Aw) :
    ∀ (t : Tm) (ty : Clever.Kernel.Ty) (t' : Clever.Kernel.Tm ty),
      toWord S Γ t = some ⟨ty, t'⟩ → denWith c A t = embed ty (Clever.Kernel.den Aw t') := by
  intro t ty t' h
  unfold toWord at h
  cases hr : toWRes S (allocCtx S Γ).1 t with
  | none => simp [hr] at h
  | some r =>
    obtain ⟨rg, rv⟩ := r
    simp only [hr] at h
    obtain ⟨⟨hokG, Tr, hwfR⟩, hden⟩ := toWRes_correct S Γ c A Aw hA t ⟨rg, rv⟩ hr
    cases rv with
    | bool v =>
      simp only [Option.some.injEq, Sigma.mk.injEq] at h
      obtain ⟨rfl, ht'⟩ := h
      cases ht'
      cases hwfR with
      | bool hokV =>
        obtain ⟨hdok, hdv⟩ := domOf_ok hA t
        rw [den_mkImp Aw hdok hdv, den_mkAssert Aw hokG hokV]
        rw [hden, WRes.den]
        cases Clever.Kernel.val Aw rg <;> simp [embed, WVal.eval]
    | bv w v =>
      simp only at h
      split at h
      · simp only [Option.some.injEq, Sigma.mk.injEq] at h
        obtain ⟨rfl, ht'⟩ := h
        cases ht'
        cases hwfR with
        | bv hokV =>
          rw [den_mkAssert Aw hokG hokV]
          rw [hden, WRes.den]
          cases Clever.Kernel.val Aw rg <;> simp [embed, WVal.eval]
      · cases h
    | _ => simp at h

/-! ## Packing `Rec.Env` into a word assignment `Clever.Kernel.Env` -/

mutual
/-- Default packed bit-vectors (all zeros) for a flat type `T`, matching `allocTy`. -/
def packDefault (S : Sig) : Nat → Ty → List BVExpr.PackedBitVec
  | _, .bool => [⟨0#1⟩]
  | _, .bv w => [⟨0#w⟩]
  | _, .unit => []
  | fuel, .pair a b => packDefault S fuel a ++ packDefault S fuel b
  | 0, .data _ => []
  | fuel + 1, .data d =>
    match S.datas[d]? with
    | some cs =>
      if cs.isEmpty then []
      else ⟨BitVec.ofNat (tagWidth cs.length) 0⟩ :: packDefaults S fuel cs
    | none => []

def packDefaults (S : Sig) : Nat → List Ty → List BVExpr.PackedBitVec
  | _, [] => []
  | fuel, T :: ts => packDefault S fuel T ++ packDefaults S fuel ts
end

mutual
/-- Pack a `Rec.Val` of flat type `T` into bit-vectors matching `allocTy`. -/
def packVal (S : Sig) : Nat → Ty → Val → List BVExpr.PackedBitVec
  | _, .bool, .bool b => [⟨BitVec.ofBool b⟩]
  | _, .bv w, .bv w' x => if h : w' = w then [⟨h ▸ x⟩] else [⟨0#w⟩]
  | _, .unit, .unit => []
  | fuel, .pair a b, .pair va vb => packVal S fuel a va ++ packVal S fuel b vb
  | fuel + 1, .data d, .tag _ k u =>
    match S.datas[d]? with
    | some cs =>
      if cs.isEmpty then []
      else ⟨BitVec.ofNat (tagWidth cs.length) k⟩ :: packPayloads S fuel 0 cs k u
    | none => []
  | fuel, T, _ => packDefault S fuel T

def packPayloads (S : Sig) (fuel : Nat) : Nat → List Ty → Nat → Val → List BVExpr.PackedBitVec
  | _, [], _, _ => []
  | j, T :: ts, k, u =>
    (if j == k then packVal S fuel T u else packDefault S fuel T) ++
      packPayloads S fuel (j + 1) ts k u
end

/-- Pack every flat variable of `Γ` under `B` into one list of `PackedBitVec`s. -/
def packCtxGo (S : Sig) (fuel : Nat) (B : Env) (i : Nat) : List Ty → List BVExpr.PackedBitVec
  | [] => []
  | T :: rest =>
    if tyFlat S fuel T then packVal S fuel T (B i) ++ packCtxGo S fuel B (i + 1) rest
    else packCtxGo S fuel B (i + 1) rest

def packCtx (S : Sig) (Γ : List Ty) (B : Env) : List BVExpr.PackedBitVec :=
  packCtxGo S (flatFuel S) B 0 Γ

def wordEnvOf (ps : List BVExpr.PackedBitVec) : Clever.Kernel.Env :=
  Lean.RArray.ofFn (n := ps.length + 1) (fun j => (ps[j.val]?).getD ⟨0#0⟩) (by omega)

/-- The word kernel's assignment of the flattened variables of `Γ` with the values of `B`. -/
def wordEnv (S : Sig) (Γ : List Ty) (B : Env) : Clever.Kernel.Env :=
  wordEnvOf (packCtx S Γ B)

theorem wordEnvOf_get (ps : List BVExpr.PackedBitVec) (k : Nat) (hk : k < ps.length) :
    (wordEnvOf ps).get k = ps[k] := by
  simp only [wordEnvOf, BVExpr.Assignment.get]
  rw [Lean.RArray.get_ofFn (n := ps.length + 1) (fun j : Fin (ps.length + 1) => (ps[j.val]?).getD ⟨0#0⟩)
    (by omega) ⟨k, by omega⟩]
  simp [List.getElem?_eq_getElem hk]

theorem ofBool_eq_one (b : Bool) : (BitVec.ofBool b == 1#1) = b := by cases b <;> rfl

mutual
theorem allocTy_flat (S : Sig) :
    ∀ (fuel : Nat) (T : Ty) (next : Nat),
      (allocTy S fuel T next).isSome = tyFlat S fuel T
  | _, .bool, _ => by simp [allocTy, tyFlat]
  | _, .bv _, _ => by simp [allocTy, tyFlat]
  | _, .unit, _ => by simp [allocTy, tyFlat]
  | fuel, .pair a b, next => by
    simp only [allocTy, tyFlat, Option.bind_eq_bind]
    have ha := allocTy_flat S fuel a next
    cases h1 : allocTy S fuel a next with
    | none => simp [h1] at ha; simp [ha]
    | some x =>
      obtain ⟨wa, da, n1⟩ := x
      simp [h1] at ha
      have hb := allocTy_flat S fuel b n1
      cases h2 : allocTy S fuel b n1 with
      | none => simp [h2] at hb; simp [h2, ha, hb]
      | some y =>
        obtain ⟨wb, db, n2⟩ := y
        simp [h2] at hb; simp [h2, ha, hb]
  | 0, .data _, _ => by simp [allocTy, tyFlat]
  | fuel + 1, .data d, next => by
    simp only [allocTy, tyFlat, Option.bind_eq_bind]
    cases hcs : S.datas[d]? with
    | none => rfl
    | some cs =>
      simp only [Option.bind_some]
      by_cases hemp : cs.isEmpty = true
      · simp [hemp]
      · simp only [hemp, Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and]
        have hps := allocTys_flat S fuel cs (next + 1)
        cases h1 : allocTys S fuel cs (next + 1) with
        | none => simp [h1] at hps; simp [hps]
        | some x =>
          obtain ⟨ps, pdom, n1⟩ := x
          simp [h1] at hps; simp [hps]

theorem allocTys_flat (S : Sig) :
    ∀ (fuel : Nat) (ts : List Ty) (next : Nat),
      (allocTys S fuel ts next).isSome = tyFlats S fuel ts
  | _, [], _ => by simp [allocTys, tyFlats]
  | fuel, T :: ts, next => by
    simp only [allocTys, tyFlats, Option.bind_eq_bind]
    have h1 := allocTy_flat S fuel T next
    cases ha : allocTy S fuel T next with
    | none => simp [ha] at h1; simp [h1]
    | some x =>
      obtain ⟨w, d, n1⟩ := x
      simp [ha] at h1
      have h2 := allocTys_flat S fuel ts n1
      cases hb : allocTys S fuel ts n1 with
      | none => simp [hb] at h2; simp [hb, h1, h2]
      | some y =>
        obtain ⟨ws, ds, n2⟩ := y
        simp [hb] at h2; simp [hb, h1, h2]
end

mutual
theorem allocTy_packDefault (S : Sig) (Aw : Clever.Kernel.Env) :
    ∀ (fuel : Nat) (T : Ty) (next : Nat) (w : WVal) (dom : Clever.Kernel.Tm .bool) (next' : Nat),
      allocTy S fuel T next = some (w, dom, next') →
      next' = next + (packDefault S fuel T).length ∧
      ((∀ k (hk : k < (packDefault S fuel T).length), Aw.get (next + k) = (packDefault S fuel T)[k]) →
        WVal.WF S Aw w T ∧ Clever.Kernel.ok Aw dom = true ∧ Clever.Kernel.val Aw dom = true)
  | _, .bool, next, w, dom, next', h => by
    simp [allocTy] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by simp [packDefault], fun _ => ⟨.bool rfl, rfl, rfl⟩⟩
  | _, .bv width, next, w, dom, next', h => by
    simp [allocTy] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by simp [packDefault], fun _ => ⟨.bv rfl, rfl, rfl⟩⟩
  | _, .unit, next, w, dom, next', h => by
    simp [allocTy] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by simp [packDefault], fun _ => ⟨.unit, rfl, rfl⟩⟩
  | fuel, .pair a b, next, w, dom, next', h => by
    simp only [allocTy, Option.bind_eq_bind] at h
    cases ha : allocTy S fuel a next with
    | none => simp [ha] at h
    | some xa =>
      obtain ⟨wa, da, n1⟩ := xa
      cases hb : allocTy S fuel b n1 with
      | none => simp [ha, hb] at h
      | some xb =>
        obtain ⟨wb, db, n2⟩ := xb
        simp [ha, hb] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨hn1, hA⟩ := allocTy_packDefault S Aw fuel a next wa da n1 ha
        obtain ⟨hn2, hB⟩ := allocTy_packDefault S Aw fuel b n1 wb db n2 hb
        refine ⟨by simp [packDefault, hn1, hn2, Nat.add_assoc], fun hget => ?_⟩
        have ⟨hwfA, hokA, hvA⟩ := hA fun k hk => by
          have := hget k (by simp [packDefault]; omega)
          simpa [packDefault, List.getElem_append_left hk] using this
        have ⟨hwfB, hokB, hvB⟩ := hB fun k hk => by
          have hlt : (packDefault S fuel a).length + k < (packDefault S fuel (.pair a b)).length := by
            simp [packDefault]; omega
          have := hget ((packDefault S fuel a).length + k) hlt
          rw [hn1, Nat.add_assoc]
          simpa [packDefault, List.getElem_append_right (Nat.le_add_right _ _)] using this
        exact ⟨.pair hwfA hwfB, ok_mkBand Aw hokA hokB, by rw [val_mkBand, hvA, hvB]; rfl⟩
  | 0, .data _, _, _, _, _, h => by simp [allocTy] at h
  | fuel + 1, .data d, next, w, dom, next', h => by
    simp only [allocTy, Option.bind_eq_bind] at h
    cases hcs : S.datas[d]? with
    | none => simp [hcs] at h
    | some cs =>
      simp only [hcs, Option.bind_some] at h
      by_cases hemp : cs.isEmpty = true
      · simp [hemp] at h
      · have hpos : cs.length > 0 := by
          cases cs with
          | nil => simp at hemp
          | cons _ _ => simp
        simp only [hemp, Bool.false_eq_true, ite_false] at h
        cases hps : allocTys S fuel cs (next + 1) with
        | none => simp [hps] at h
        | some xp =>
          obtain ⟨ps, pdom, n1⟩ := xp
          simp only [hps, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨hn1, hlen, hP⟩ := allocTys_packDefaults S Aw fuel cs (next + 1) ps pdom n1 hps
          refine ⟨by simp [packDefault, hcs, hemp, hn1]; omega, fun hget => ?_⟩
          have hget0 := hget 0 (by simp [packDefault, hcs, hemp])
          simp only [Nat.add_zero, packDefault, hcs, hemp, Bool.false_eq_true, ite_false,
            List.getElem_cons_zero] at hget0
          have htagVal : (Clever.Kernel.val Aw (.var next (tagWidth cs.length))).toNat = 0 := by
            simp only [Clever.Kernel.val]
            rw [hget0]
            simp
          have ⟨hwfP, hokP, hvP⟩ := hP fun k hk => by
            have := hget (k + 1) (by simp [packDefault, hcs, hemp]; omega)
            rw [show next + 1 + k = next + (k + 1) by omega]
            simpa [packDefault, hcs, hemp] using this
          have hokTD : Clever.Kernel.ok Aw
              (if cs.length < 2 ^ tagWidth cs.length then
                .cmp .ult (.var next (tagWidth cs.length)) (.lit (tagWidth cs.length) cs.length)
              else .blit true) = true := by
            split <;> rfl
          have hvTD : Clever.Kernel.val Aw
              (if cs.length < 2 ^ tagWidth cs.length then
                .cmp .ult (.var next (tagWidth cs.length)) (.lit (tagWidth cs.length) cs.length)
              else .blit true) = true := by
            split
            · rename_i hlt
              simp only [Clever.Kernel.val, Clever.Kernel.COp.eval, BitVec.ult,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, decide_eq_true_eq]
              have htv : (BitVec.truncate (tagWidth cs.length) (Aw.get next).bv).toNat = 0 := htagVal
              rw [htv]; exact hpos
            · rfl
          exact ⟨.enum hcs hpos rfl hlen rfl (by rw [htagVal]; exact hpos) hwfP,
            ok_mkBand Aw hokTD hokP, by rw [val_mkBand, hvTD, hvP]; rfl⟩

theorem allocTys_packDefaults (S : Sig) (Aw : Clever.Kernel.Env) :
    ∀ (fuel : Nat) (ts : List Ty) (next : Nat) (ws : List WVal) (dom : Clever.Kernel.Tm .bool) (next' : Nat),
      allocTys S fuel ts next = some (ws, dom, next') →
      next' = next + (packDefaults S fuel ts).length ∧
      ws.length = ts.length ∧
      ((∀ k (hk : k < (packDefaults S fuel ts).length), Aw.get (next + k) = (packDefaults S fuel ts)[k]) →
        (∀ (i : Nat) (w : WVal) (T : Ty), ws[i]? = some w → ts[i]? = some T → WVal.WF S Aw w T) ∧
        Clever.Kernel.ok Aw dom = true ∧ Clever.Kernel.val Aw dom = true)
  | _, [], next, ws, dom, next', h => by
    simp [allocTys] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by simp [packDefaults], rfl, fun _ => ⟨fun _ _ _ hw => by simp at hw, rfl, rfl⟩⟩
  | fuel, T :: ts, next, ws, dom, next', h => by
    simp only [allocTys, Option.bind_eq_bind] at h
    cases ha : allocTy S fuel T next with
    | none => simp [ha] at h
    | some xa =>
      obtain ⟨w0, d0, n1⟩ := xa
      cases hb : allocTys S fuel ts n1 with
      | none => simp [ha, hb] at h
      | some xb =>
        obtain ⟨ws', ds, n2⟩ := xb
        simp [ha, hb] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨hn1, hA⟩ := allocTy_packDefault S Aw fuel T next w0 d0 n1 ha
        obtain ⟨hn2, hlen, hB⟩ := allocTys_packDefaults S Aw fuel ts n1 ws' ds n2 hb
        refine ⟨by simp [packDefaults, hn1, hn2, Nat.add_assoc], by simp [hlen], fun hget => ?_⟩
        have ⟨hwf0, hok0, hv0⟩ := hA fun k hk => by
          have := hget k (by simp [packDefaults]; omega)
          simpa [packDefaults, List.getElem_append_left hk] using this
        have ⟨hwfR, hokR, hvR⟩ := hB fun k hk => by
          have := hget ((packDefault S fuel T).length + k) (by simp [packDefaults]; omega)
          rw [hn1, Nat.add_assoc]
          simpa [packDefaults, List.getElem_append_right (Nat.le_add_right _ _)] using this
        refine ⟨?_, ok_mkBand Aw hok0 hokR, by rw [val_mkBand, hv0, hvR]; rfl⟩
        intro i w' T' hw' hT'
        cases i with
        | zero => simp at hw' hT'; subst hw'; subst hT'; exact hwf0
        | succ i => simp at hw' hT'; exact hwfR i w' T' hw' hT'
end

mutual
theorem allocTy_packVal (S : Sig) (Aw : Clever.Kernel.Env) :
    ∀ (fuel : Nat) (T : Ty) (v : Val) (next : Nat) (w : WVal) (dom : Clever.Kernel.Tm .bool) (next' : Nat),
      HasTy S v T → allocTy S fuel T next = some (w, dom, next') →
      next' = next + (packVal S fuel T v).length ∧
      ((∀ k (hk : k < (packVal S fuel T v).length), Aw.get (next + k) = (packVal S fuel T v)[k]) →
        WVal.WF S Aw w T ∧ w.eval Aw = v ∧
        Clever.Kernel.ok Aw dom = true ∧ Clever.Kernel.val Aw dom = true)
  | _, .bool, .bool b, next, w, dom, next', .bool _, h => by
    simp [allocTy] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨by simp [packVal], fun hget => ?_⟩
    have h0 := hget 0 (by simp [packVal])
    simp only [Nat.add_zero, packVal, List.getElem_cons_zero] at h0
    refine ⟨.bool rfl, ?_, rfl, rfl⟩
    simp only [WVal.eval, Clever.Kernel.val, Clever.Kernel.COp.eval]
    rw [h0]
    simp [ofBool_eq_one]
  | _, .bv width, .bv _ x, next, w, dom, next', .bv _ _, h => by
    simp [allocTy] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨by simp [packVal], fun hget => ?_⟩
    have h0 := hget 0 (by simp [packVal])
    simp only [Nat.add_zero, packVal, dite_true, List.getElem_cons_zero] at h0
    refine ⟨.bv rfl, ?_, rfl, rfl⟩
    simp only [WVal.eval, Clever.Kernel.val]
    rw [h0]
    simp
  | _, .unit, .unit, next, w, dom, next', .unit, h => by
    simp [allocTy] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by simp [packVal], fun _ => ⟨.unit, rfl, rfl, rfl⟩⟩
  | fuel, .pair a b, .pair va vb, next, w, dom, next', .pair hva hvb, h => by
    simp only [allocTy, Option.bind_eq_bind] at h
    cases ha : allocTy S fuel a next with
    | none => simp [ha] at h
    | some xa =>
      obtain ⟨wa, da, n1⟩ := xa
      cases hb : allocTy S fuel b n1 with
      | none => simp [ha, hb] at h
      | some xb =>
        obtain ⟨wb, db, n2⟩ := xb
        simp [ha, hb] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨hn1, hA⟩ := allocTy_packVal S Aw fuel a va next wa da n1 hva ha
        obtain ⟨hn2, hB⟩ := allocTy_packVal S Aw fuel b vb n1 wb db n2 hvb hb
        refine ⟨by simp [packVal, hn1, hn2, Nat.add_assoc], fun hget => ?_⟩
        have ⟨hwfA, hevA, hokA, hvA⟩ := hA fun k hk => by
          have := hget k (by simp [packVal]; omega)
          simpa [packVal, List.getElem_append_left hk] using this
        have ⟨hwfB, hevB, hokB, hvB⟩ := hB fun k hk => by
          have := hget ((packVal S fuel a va).length + k) (by simp [packVal]; omega)
          rw [hn1, Nat.add_assoc]
          simpa [packVal, List.getElem_append_right (Nat.le_add_right _ _)] using this
        exact ⟨.pair hwfA hwfB, by simp [WVal.eval, hevA, hevB],
          ok_mkBand Aw hokA hokB, by rw [val_mkBand, hvA, hvB]; rfl⟩
  | 0, .data _, _, _, _, _, _, _, h => by simp [allocTy] at h
  | fuel + 1, .data d, .tag _ k u, next, w, dom, next', @HasTy.tag _ _ _ cs _ _ hcs' hck hu, h => by
    simp only [allocTy, Option.bind_eq_bind] at h
    rw [hcs'] at h
    simp only [Option.bind_some] at h
    have hklt : k < cs.length := (List.getElem?_eq_some_iff.mp hck).1
    have hpos : cs.length > 0 := Nat.lt_of_le_of_lt (Nat.zero_le k) hklt
    have hemp : cs.isEmpty = false := by
      cases cs with
      | nil => simp at hpos
      | cons _ _ => rfl
    simp only [hemp, Bool.false_eq_true, ite_false] at h
    cases hps : allocTys S fuel cs (next + 1) with
    | none => simp [hps] at h
    | some xp =>
      obtain ⟨ps, pdom, n1⟩ := xp
      simp only [hps, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨hn1, hlen, hP⟩ := allocTys_packPayloads S Aw fuel 0 cs k u (next + 1) ps pdom n1
        (fun i Ti hi heq => by rw [show i = k by omega, hck] at hi; cases hi; exact hu) hps
      refine ⟨by simp [packVal, hcs', hemp, hn1]; omega, fun hget => ?_⟩
      have hget0 := hget 0 (by simp [packVal, hcs', hemp])
      simp only [Nat.add_zero, packVal, hcs', hemp, Bool.false_eq_true, ite_false,
        List.getElem_cons_zero] at hget0
      have hpow := le_two_pow_tagWidth hpos
      have hmod : k % 2 ^ tagWidth cs.length = k := Nat.mod_eq_of_lt (by omega)
      have htagVal : (Clever.Kernel.val Aw (.var next (tagWidth cs.length))).toNat = k := by
        simp only [Clever.Kernel.val]
        rw [hget0]
        simp [hmod]
      have ⟨hwfP, hevP, hokP, hvP⟩ := hP fun m hm => by
        have := hget (m + 1) (by simp [packVal, hcs', hemp]; omega)
        rw [show next + 1 + m = next + (m + 1) by omega]
        simpa [packVal, hcs', hemp] using this
      have hokTD : Clever.Kernel.ok Aw
          (if cs.length < 2 ^ tagWidth cs.length then
            .cmp .ult (.var next (tagWidth cs.length)) (.lit (tagWidth cs.length) cs.length)
          else .blit true) = true := by
        split <;> rfl
      have hvTD : Clever.Kernel.val Aw
          (if cs.length < 2 ^ tagWidth cs.length then
            .cmp .ult (.var next (tagWidth cs.length)) (.lit (tagWidth cs.length) cs.length)
          else .blit true) = true := by
        split
        · rename_i hlt
          simp only [Clever.Kernel.val, Clever.Kernel.COp.eval, BitVec.ult,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, decide_eq_true_eq]
          have htv : (BitVec.truncate (tagWidth cs.length) (Aw.get next).bv).toNat = k := htagVal
          rw [htv]; exact hklt
        · rfl
      refine ⟨.enum hcs' hpos rfl hlen rfl (by rw [htagVal]; exact hklt) hwfP, ?_,
        ok_mkBand Aw hokTD hokP, by rw [val_mkBand, hvTD, hvP]; rfl⟩
      simp only [WVal.eval, htagVal]
      have hpk : ∃ pk, ps[k]? = some pk := ⟨ps[k], List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨pk, hpk⟩ := hpk
      rw [evalAt_getElem? Aw ps k pk hpk, hevP k pk (by omega) hpk]

theorem allocTys_packPayloads (S : Sig) (Aw : Clever.Kernel.Env) (fuel : Nat) :
    ∀ (j : Nat) (ts : List Ty) (k : Nat) (u : Val) (next : Nat)
      (ws : List WVal) (dom : Clever.Kernel.Tm .bool) (next' : Nat),
      (∀ i T, ts[i]? = some T → j + i = k → HasTy S u T) →
      allocTys S fuel ts next = some (ws, dom, next') →
      next' = next + (packPayloads S fuel j ts k u).length ∧
      ws.length = ts.length ∧
      ((∀ m (hm : m < (packPayloads S fuel j ts k u).length),
          Aw.get (next + m) = (packPayloads S fuel j ts k u)[m]) →
        (∀ (i : Nat) (w : WVal) (T : Ty), ws[i]? = some w → ts[i]? = some T → WVal.WF S Aw w T) ∧
        (∀ (i : Nat) (w : WVal), j + i = k → ws[i]? = some w → w.eval Aw = u) ∧
        Clever.Kernel.ok Aw dom = true ∧ Clever.Kernel.val Aw dom = true)
  | _, [], _, _, next, ws, dom, next', _, h => by
    simp [allocTys] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by simp [packPayloads], rfl, fun _ =>
      ⟨fun _ _ _ hw => by simp at hw, fun _ _ _ hw => by simp at hw, rfl, rfl⟩⟩
  | j, T :: ts, k, u, next, ws, dom, next', hu, h => by
    simp only [allocTys, Option.bind_eq_bind] at h
    cases ha : allocTy S fuel T next with
    | none => simp [ha] at h
    | some xa =>
      obtain ⟨w0, d0, n1⟩ := xa
      cases hb : allocTys S fuel ts n1 with
      | none => simp [ha, hb] at h
      | some xb =>
        obtain ⟨ws', ds, n2⟩ := xb
        simp [ha, hb] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨hn2, hlen, hB⟩ := allocTys_packPayloads S Aw fuel (j + 1) ts k u n1 ws' ds n2
          (fun i Ti hi heq => hu (i + 1) Ti (by simp [hi]) (by omega)) hb
        by_cases hjk : j = k
        · have hu0 : HasTy S u T := hu 0 T (by simp) (by omega)
          obtain ⟨hn1, hA⟩ := allocTy_packVal S Aw fuel T u next w0 d0 n1 hu0 ha
          have hbeq : (j == k) = true := by simp [hjk]
          refine ⟨by simp [packPayloads, hbeq, hn1, hn2, Nat.add_assoc], by simp [hlen], fun hget => ?_⟩
          have ⟨hwf0, hev0, hok0, hv0⟩ := hA fun m hm => by
            have := hget m (by simp [packPayloads, hbeq]; omega)
            simpa [packPayloads, hbeq, List.getElem_append_left hm] using this
          have ⟨hwfR, hevR, hokR, hvR⟩ := hB fun m hm => by
            have := hget ((packVal S fuel T u).length + m) (by simp [packPayloads, hbeq]; omega)
            rw [hn1, Nat.add_assoc]
            simpa [packPayloads, hbeq, List.getElem_append_right (Nat.le_add_right _ _)] using this
          refine ⟨?_, ?_, ok_mkBand Aw hok0 hokR, by rw [val_mkBand, hv0, hvR]; rfl⟩
          · intro i w' T' hw' hT'
            cases i with
            | zero => simp at hw' hT'; subst hw'; subst hT'; exact hwf0
            | succ i => simp at hw' hT'; exact hwfR i w' T' hw' hT'
          · intro i w' heq hw'
            cases i with
            | zero => simp at hw'; subst hw'; exact hev0
            | succ i => omega
        · obtain ⟨hn1, hA⟩ := allocTy_packDefault S Aw fuel T next w0 d0 n1 ha
          have hbeq : (j == k) = false := by simpa using hjk
          refine ⟨by simp [packPayloads, hbeq, hn1, hn2, Nat.add_assoc], by simp [hlen], fun hget => ?_⟩
          have ⟨hwf0, hok0, hv0⟩ := hA fun m hm => by
            have := hget m (by simp [packPayloads, hbeq]; omega)
            simpa [packPayloads, hbeq, List.getElem_append_left hm] using this
          have ⟨hwfR, hevR, hokR, hvR⟩ := hB fun m hm => by
            have := hget ((packDefault S fuel T).length + m) (by simp [packPayloads, hbeq]; omega)
            rw [hn1, Nat.add_assoc]
            simpa [packPayloads, hbeq, List.getElem_append_right (Nat.le_add_right _ _)] using this
          refine ⟨?_, ?_, ok_mkBand Aw hok0 hokR, by rw [val_mkBand, hv0, hvR]; rfl⟩
          · intro i w' T' hw' hT'
            cases i with
            | zero => simp at hw' hT'; subst hw'; subst hT'; exact hwf0
            | succ i => simp at hw' hT'; exact hwfR i w' T' hw' hT'
          · intro i w' heq hw'
            cases i with
            | zero => omega
            | succ i => simp at hw'; exact hevR i w' (by omega) hw'
end

theorem allocCtxGo_agree (S : Sig) (fuel : Nat) (B : Env) (Aw : Clever.Kernel.Env) :
    ∀ (i0 next : Nat) (Γ : List Ty),
      (∀ j T, Γ[j]? = some T → HasTy S (B (i0 + j)) T) →
      (∀ m (hm : m < (packCtxGo S fuel B i0 Γ).length),
        Aw.get (next + m) = (packCtxGo S fuel B i0 Γ)[m]) →
      ∀ j w d, (allocCtxGo S fuel Γ next).1[j]? = some (some (w, d)) →
        (∃ T, Γ[j]? = some T ∧ WVal.WF S Aw w T) ∧
        w.eval Aw = B (i0 + j) ∧
        Clever.Kernel.ok Aw d = true ∧
        Clever.Kernel.val Aw d = true
  | _, _, [], _, _, _, _, _, h => by simp [allocCtxGo] at h
  | i0, next, T :: rest, hB, hget, j, w, d, h => by
    simp only [allocCtxGo] at h
    have hflat := allocTy_flat S fuel T next
    cases ha : allocTy S fuel T next with
    | none =>
      rw [ha] at h hflat
      simp only [Option.isSome_none] at hflat
      have htf : tyFlat S fuel T = false := hflat.symm
      cases j with
      | zero => simp at h
      | succ j =>
        simp only [List.getElem?_cons_succ] at h
        have ih := allocCtxGo_agree S fuel B Aw (i0 + 1) next rest
          (fun m Tm hm => by
            have := hB (m + 1) Tm (by simp [hm])
            rwa [show i0 + (m + 1) = i0 + 1 + m by omega] at this)
          (fun m hm => by simpa [packCtxGo, htf] using hget m (by simpa [packCtxGo, htf] using hm))
          j w d h
        obtain ⟨⟨Tm, hTm, hwf⟩, hev, hok, hv⟩ := ih
        refine ⟨⟨Tm, by simp [hTm], hwf⟩, ?_, hok, hv⟩
        rwa [show i0 + 1 + j = i0 + (j + 1) by omega] at hev
    | some xa =>
      obtain ⟨w0, d0, n1⟩ := xa
      rw [ha] at h hflat
      simp only [Option.isSome_some] at hflat
      have htf : tyFlat S fuel T = true := hflat.symm
      have hB0 : HasTy S (B i0) T := by simpa using hB 0 T (by simp)
      obtain ⟨hn1, hA⟩ := allocTy_packVal S Aw fuel T (B i0) next w0 d0 n1 hB0 ha
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have ⟨hwf0, hev0, hok0, hv0⟩ := hA fun m hm => by
          have := hget m (by simp [packCtxGo, htf]; omega)
          simpa [packCtxGo, htf, List.getElem_append_left hm] using this
        exact ⟨⟨T, by simp, hwf0⟩, by simpa using hev0, hok0, hv0⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at h
        have ih := allocCtxGo_agree S fuel B Aw (i0 + 1) n1 rest
          (fun m Tm hm => by
            have := hB (m + 1) Tm (by simp [hm])
            rwa [show i0 + (m + 1) = i0 + 1 + m by omega] at this)
          (fun m hm => by
            have := hget ((packVal S fuel T (B i0)).length + m) (by simp [packCtxGo, htf]; omega)
            rw [hn1, Nat.add_assoc]
            simpa [packCtxGo, htf, List.getElem_append_right (Nat.le_add_right _ _)] using this)
          j w d h
        obtain ⟨⟨Tm, hTm, hwf⟩, hev, hok, hv⟩ := ih
        refine ⟨⟨Tm, by simp [hTm], hwf⟩, ?_, hok, hv⟩
        rwa [show i0 + 1 + j = i0 + (j + 1) by omega] at hev

theorem agree_wordEnv (S : Sig) (Γ : List Ty) (B : Env) (hB : Typed S B Γ) :
    Agree S Γ B (wordEnv S Γ B) := by
  intro j w d h
  have := allocCtxGo_agree S (flatFuel S) B (wordEnv S Γ B) 0 0 Γ
    (fun m Tm hm => by simpa using hB m Tm hm)
    (fun m hm => by simpa [wordEnv, packCtx] using wordEnvOf_get (packCtx S Γ B) m hm)
    j w d h
  simpa using this

/-! ## Counterexample support: bit widths and structured value decoding -/

mutual
/-- Bit widths of the word variables allocated for a flat type `T` (in `allocTy` order). -/
def widthsOfTy (S : Sig) : Nat → Ty → Option (List Nat)
  | _, .bool => some [1]
  | _, .bv w => some [w]
  | _, .unit => some []
  | fuel, .pair a b => do pure ((← widthsOfTy S fuel a) ++ (← widthsOfTy S fuel b))
  | 0, .data _ => none
  | fuel + 1, .data d => do
    let cs ← S.datas[d]?
    if cs.isEmpty then none
    pure (tagWidth cs.length :: (← widthsOfTys S fuel cs))

def widthsOfTys (S : Sig) : Nat → List Ty → Option (List Nat)
  | _, [] => some []
  | fuel, T :: ts => do pure ((← widthsOfTy S fuel T) ++ (← widthsOfTys S fuel ts))
end

/-- Bit widths of all word variables allocated by `allocCtx S Γ`. -/
def flatWidths (S : Sig) (Γ : List Ty) : List Nat :=
  Γ.flatMap fun T => (widthsOfTy S (flatFuel S) T).getD []

mutual
/-- Decode a `Rec.Val` of flat type `T` from a stream of word values (inverse of `packVal`). -/
def unpackVal (S : Sig) : Nat → Ty → List ((w : Nat) × BitVec w) →
    Option (Val × List ((w : Nat) × BitVec w))
  | _, .bool, ⟨_, x⟩ :: rest => some (.bool (x.toNat == 1), rest)
  | _, .bv w, ⟨w', x⟩ :: rest =>
    if h : w' = w then some (.bv w (h ▸ x), rest) else none
  | _, .unit, rest => some (.unit, rest)
  | fuel, .pair a b, xs => do
    let (va, xs1) ← unpackVal S fuel a xs
    let (vb, xs2) ← unpackVal S fuel b xs1
    pure (.pair va vb, xs2)
  | 0, .data _, _ => none
  | fuel + 1, .data d, ⟨_, tag⟩ :: rest => do
    let cs ← S.datas[d]?
    if cs.isEmpty then none
    let (ps, rest') ← unpackVals S fuel cs rest
    let k := tag.toNat
    let pay ← ps[k]?
    pure (.tag d k pay, rest')
  | _, _, _ => none

def unpackVals (S : Sig) : Nat → List Ty → List ((w : Nat) × BitVec w) →
    Option (List Val × List ((w : Nat) × BitVec w))
  | _, [], xs => some ([], xs)
  | fuel, T :: ts, xs => do
    let (v, xs1) ← unpackVal S fuel T xs
    let (vs, xs2) ← unpackVals S fuel ts xs1
    pure (v :: vs, xs2)
end

/-- Decode every parameter of `Γ` (all must be flat) from the solver's flat witness `vals`. -/
def unpackCtx (S : Sig) (Γ : List Ty) (vals : List ((w : Nat) × BitVec w)) : Option (List Val) := do
  let (vs, rest) ← unpackVals S (flatFuel S) Γ vals
  if rest.isEmpty then some vs else none

mutual
/-- First non-flat datatype index found inside `T`, for diagnostics. -/
def nonFlatData? (S : Sig) : Nat → Ty → Option Nat
  | _, .bool | _, .bv _ | _, .unit => none
  | fuel, .pair a b => (nonFlatData? S fuel a).orElse fun _ => nonFlatData? S fuel b
  | 0, .data d => some d
  | fuel + 1, .data d =>
    match S.datas[d]? with
    | some cs => if cs.isEmpty then some d else nonFlatDatas? S fuel cs
    | none => some d

def nonFlatDatas? (S : Sig) : Nat → List Ty → Option Nat
  | _, [] => none
  | fuel, T :: ts => (nonFlatData? S fuel T).orElse fun _ => nonFlatDatas? S fuel ts
end

end Clever.Kernel.Rec
