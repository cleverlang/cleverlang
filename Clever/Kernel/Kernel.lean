import Clever.Kernel.Calculus
import Clever.Kernel.BV
import Clever.Kernel.Linear
import Clever.Kernel.Nonlinear
import Clever.Kernel.Ring
import Clever.Kernel.ModP
import Clever.Kernel.Rules
import Clever.Kernel.Tauto
import Clever.Kernel.Simp

/-!
# Clever.Kernel.Kernel — Clever's kernel as a `LawfulCalculus` (SPEC-v3 §9.2, §9.3 K2, §9.6)

Terms of the calculus are laws (`KTerm.law claim`: "for every assignment, `claim` evaluates
to `true` without trapping") and proofs (`KTerm.proof claim p`). The declarative rules are
`Derives`; the executable kernel is `inferP`. A **context** `Γ` is a list of laws proven
before (laws used as lemmas, SPEC-v3 §9.3): `clever prove` checks the laws of a file in
dependency order and puts each one the kernel accepts into the context of the next
(`checkLaws`).

The rules (each proved valid in the set model, `derives_valid`):

* `bv c cert` — `cert` is an LRAT refutation of the negated claim `c`, bit-blasted by Lean's
  verified bit-blaster (`Clever/Kernel/BV.lean`);
* `hyp k` — the `k`-th law of the context (a lemma);
* `mp imp h` — from `!H || C` and `H`, `C` (modus ponens: hypotheses);
* `inst p y s` — from `P`, `P` with variable `y` replaced by `s`, a term that cannot trap
  (instantiating a lemma at arguments; `den_replace`);
* `rw P y s₁ s₂ eq body` — from `s₁ == s₂` and `P[y := s₂]`, `P[y := s₁]` (rewriting with an
  equational law; `den_replace_congr`);
* `cases b neg pos` — from `!b || C` and `b || C`, `C`, for a `b` that cannot trap;
* `enum P y w ps` — from `P[y := n]` for every `w`-bit `n`, `P` (finite case analysis, the
  core of `decide`), when `P` reads `y` only at width `w`;
* `induct P y w base step` — from `P[y := 0]` and `!P || P[y := y +% 1]`, `P` (induction over
  a `w`-bit word);
* `eval P` — a closed `P` that evaluates to `true` (`den_closed`);
* `refl s` — `s == s` for an `s` that cannot trap;
* `ac c` — an equation whose sides cannot trap and are equal up to associativity and
  commutativity of `&`, `|`, `^`, `+%`, `*%`, `&&`, `||` (`Clever/Kernel/AC.lean`);
* `tauto c` — a claim that cannot trap and is a propositional tautology over its atoms
  (`Clever/Kernel/Tauto.lean`);
* `contra C p` — from `!(!C) || false` (assume `!C`, derive `false`), `C` (`by_contra`);
* `simp c p` — from the built-in simplifier's form of `c`, `c` (`Clever/Kernel/Simp.lean`).

Consistency is the semantic argument of Gate 0 (`docs/spec/GATE0.md`, "Consistency"): every rule
is valid in the set model, and the false law does not hold in it. The kernel admits **no
axioms** (`Axioms Γ := Γ = []`): a context only holds laws the kernel proved. `#print axioms`
of `sound`, `consistent` and `checkLaws_sound` lists only `propext`, `Classical.choice` and
`Quot.sound` (checked by `tests/kernel/run.sh`).
-/

namespace Clever.Kernel

private instance : Repr ByteArray := ⟨fun b _ => s!"<ByteArray {b.size}B>"⟩

/-- Proof objects. -/
inductive Proof where
  /-- An LRAT refutation of `goal c` (the negated claim, bit-blasted). -/
  | bv (c : Tm .bool) (cert : String)
  /-- A binary (or textual) LRAT refutation of `goal c` as raw bytes. -/
  | bvBin (c : Tm .bool) (cert : ByteArray)
  /-- A Farkas linear-arithmetic certificate refuting every negated/trapping branch of `c`. -/
  | linear (c : Tm .bool) (cert : LinearCert)
  /-- `nlinarith`: products of branch facts (degree-2 Positivstellensatz), then Farkas. -/
  | nlinear (c : Tm .bool) (cert : NlCert)
  /-- A polynomial ring / ideal-membership certificate for modular word identities. -/
  | ring (c : Tm .bool) (cert : RingCert)
  /-- A modular / quotient-witness arithmetic certificate refuting every negated/trapping branch. -/
  | modp (c : Tm .bool) (cert : ModPCert)
  | hyp (k : Nat)
  | mp (imp h : Proof)
  | inst (p : Proof) (y v : Nat) (s : Tm (.bv v))
  | rw (P : Tm .bool) (y v : Nat) (s₁ s₂ : Tm (.bv v)) (eq body : Proof)
  | cases (b : Tm .bool) (neg pos : Proof)
  | enum (P : Tm .bool) (y w : Nat) (ps : List Proof)
  | induct (P : Tm .bool) (y w : Nat) (base step : Proof)
  | eval (P : Tm .bool)
  | refl (v : Nat) (s : Tm (.bv v))
  /-- Equality up to associativity and commutativity (`ac_rfl`). -/
  | ac (c : Tm .bool)
  /-- A propositional tautology (`tauto`). -/
  | tauto (c : Tm .bool)
  /-- Proof by contradiction: `p` proves `!(!C) || false`. -/
  | contra (C : Tm .bool) (p : Proof)
  /-- The built-in rewrite rules: `p` proves `simpNorm c`. -/
  | simp (c : Tm .bool) (p : Proof)
  deriving Repr, Inhabited

/-- Terms of the calculus. -/
inductive KTerm where
  | law (claim : Tm .bool)
  | proof (claim : Tm .bool) (p : Proof)
  deriving Repr

/-- An assignment exists (so a valid law is true somewhere). -/
def someEnv : Env := .leaf ⟨0#0⟩

/-- The step formula of `induct`. -/
def inductStep (P : Tm .bool) (y w : Nat) : Tm .bool :=
  .bor (.bnot P) (P.replace y (.bin .add (.var y w) (.lit w 1)))

/-- The declarative rules: `Derives Γ p c`, proof `p` derives law `c` from context `Γ`. -/
inductive Derives (Γ : List (Tm .bool)) : Proof → Tm .bool → Prop where
  | bv (c : Tm .bool) (cert : String) : checkBV c cert = true → Derives Γ (.bv c cert) c
  | bvBin (c : Tm .bool) (cert : ByteArray) : checkBVBin c cert = true → Derives Γ (.bvBin c cert) c
  | linear (c : Tm .bool) (cert : LinearCert) :
      checkLinear c cert = true → Derives Γ (.linear c cert) c
  | nlinear (c : Tm .bool) (cert : NlCert) :
      checkNonlinear c cert = true → Derives Γ (.nlinear c cert) c
  | ring (c : Tm .bool) (cert : RingCert) :
      checkRing c cert = true → Derives Γ (.ring c cert) c
  | modp (c : Tm .bool) (cert : ModPCert) :
      checkModP c cert = true → Derives Γ (.modp c cert) c
  | hyp (k : Nat) (c : Tm .bool) : Γ[k]? = some c → Derives Γ (.hyp k) c
  | mp (imp h : Proof) (H C : Tm .bool) :
      Derives Γ imp (.bor (.bnot H) C) → Derives Γ h H → Derives Γ (.mp imp h) C
  | inst (p : Proof) (P : Tm .bool) (y v : Nat) (s : Tm (.bv v)) :
      Derives Γ p P → s.total = true → Derives Γ (.inst p y v s) (P.replace y s)
  | rw (P : Tm .bool) (y v : Nat) (s₁ s₂ : Tm (.bv v)) (eq body : Proof) :
      Derives Γ eq (.cmp .eq s₁ s₂) → Derives Γ body (P.replace y s₂) →
      Derives Γ (.rw P y v s₁ s₂ eq body) (P.replace y s₁)
  | cases (b C : Tm .bool) (neg pos : Proof) :
      b.total = true → Derives Γ neg (.bor (.bnot b) C) → Derives Γ pos (.bor b C) →
      Derives Γ (.cases b neg pos) C
  | enum (P : Tm .bool) (y w : Nat) (ps : List Proof) :
      P.readsOnlyAt y w = true → ps.length = 2 ^ w →
      (∀ n (h : n < ps.length), Derives Γ ps[n] (P.replace y (.lit w n))) →
      Derives Γ (.enum P y w ps) P
  | induct (P : Tm .bool) (y w : Nat) (base step : Proof) :
      P.readsOnlyAt y w = true → Derives Γ base (P.replace y (.lit w 0)) →
      Derives Γ step (inductStep P y w) → Derives Γ (.induct P y w base step) P
  | eval (P : Tm .bool) : P.closedIn [] = true → den someEnv P = some true → Derives Γ (.eval P) P
  | refl (v : Nat) (s : Tm (.bv v)) : s.total = true → Derives Γ (.refl v s) (.cmp .eq s s)
  | ac (c : Tm .bool) : checkAC c = true → Derives Γ (.ac c) c
  | tauto (c : Tm .bool) : checkTauto c = true → Derives Γ (.tauto c) c
  | contra (C : Tm .bool) (p : Proof) : Derives Γ p (contraGoal C) → Derives Γ (.contra C p) C
  | simp (c : Tm .bool) (p : Proof) : Derives Γ p (simpNorm c) → Derives Γ (.simp c p) c

/-! ## The kernel -/

mutual
/-- The kernel: the law a proof derives in context `Γ`. -/
def inferP (Γ : List (Tm .bool)) : Proof → Except String (Tm .bool)
  | .bv c cert =>
    if checkBV c cert then .ok c else .error "the bv certificate does not refute the negated claim"
  | .bvBin c cert =>
    if checkBVBin c cert then .ok c else .error "the bv certificate does not refute the negated claim"
  | .linear c cert =>
    if checkLinear c cert then .ok c else .error "the linear certificate does not refute the negated claim"
  | .nlinear c cert =>
    if checkNonlinear c cert then .ok c
    else .error "the nlinarith certificate does not refute the negated claim"
  | .ring c cert =>
    if checkRing c cert then .ok c else .error "the ring certificate does not verify the polynomial identity"
  | .modp c cert =>
    if checkModP c cert then .ok c else .error "the modp certificate does not refute the negated claim"
  | .hyp k => match Γ[k]? with
    | some c => .ok c
    | none => .error s!"no law {k} in the context"
  | .mp imp h => match inferP Γ imp, inferP Γ h with
    | .ok (.bor (.bnot H) C), .ok H' => if H = H' then .ok C else .error "mp: the hypothesis does not match"
    | .ok _, .ok _ => .error "mp: the first premise is not an implication `!H || C`"
    | .error e, _ => .error e
    | _, .error e => .error e
  | .inst p y _ s => match inferP Γ p with
    | .ok P => if s.total then .ok (P.replace y s) else .error "inst: the argument may trap"
    | .error e => .error e
  | .rw P y _ s₁ s₂ eq body => match inferP Γ eq, inferP Γ body with
    | .ok e, .ok b =>
      if e = .cmp .eq s₁ s₂ then
        if b = P.replace y s₂ then .ok (P.replace y s₁) else .error "rw: the rewritten law does not match"
      else .error "rw: the equation does not match"
    | .error e, _ => .error e
    | _, .error e => .error e
  | .cases b neg pos => match inferP Γ neg, inferP Γ pos with
    | .ok (.bor (.bnot b₁) C), .ok p =>
      if b.total then
        if b₁ = b then
          if p = .bor b C then .ok C else .error "cases: the second case does not match"
        else .error "cases: the first case does not match"
      else .error "cases: the condition may trap"
    | .ok _, .ok _ => .error "cases: the first case is not `!b || C`"
    | .error e, _ => .error e
    | _, .error e => .error e
  | .enum P y w ps =>
    if P.readsOnlyAt y w then
      if ps.length = 2 ^ w then
        if enumOk Γ P y w 0 ps then .ok P else .error "enum: a case does not match"
      else .error "enum: wrong number of cases"
    else .error "enum: the variable is read at another width"
  | .induct P y w base step => match inferP Γ base, inferP Γ step with
    | .ok b, .ok s =>
      if P.readsOnlyAt y w then
        if b = P.replace y (.lit w 0) then
          if s = inductStep P y w then .ok P else .error "induct: the step does not match"
        else .error "induct: the base case does not match"
      else .error "induct: the variable is read at another width"
    | .error e, _ => .error e
    | _, .error e => .error e
  | .eval P =>
    if P.closedIn [] then
      if den someEnv P = some true then .ok P else .error "eval: the claim is false"
    else .error "eval: the claim has variables"
  | .refl _ s => if s.total then .ok (.cmp .eq s s) else .error "refl: the term may trap"
  | .ac c =>
    if checkAC c then .ok c
    else .error "ac_rfl: the sides may trap or differ beyond associativity and commutativity"
  | .tauto c =>
    if checkTauto c then .ok c else .error "tauto: the claim may trap or is not a propositional tautology"
  | .contra C p => match inferP Γ p with
    | .ok c => if c = contraGoal C then .ok C else .error "by_contra: the proof is not of `!(!C) || false`"
    | .error e => .error e
  | .simp c p => match inferP Γ p with
    | .ok c' => if c' = simpNorm c then .ok c else .error "simp: the proof is not of the simplified claim"
    | .error e => .error e

/-- Every proof of the list derives the case `P[y := n]`, `n` counting from `i`. -/
def enumOk (Γ : List (Tm .bool)) (P : Tm .bool) (y w : Nat) : Nat → List Proof → Bool
  | _, [] => true
  | i, p :: ps =>
    (match inferP Γ p with
     | .ok c => decide (c = P.replace y (.lit w i))
     | .error _ => false) && enumOk Γ P y w (i + 1) ps
end

/-! ## Soundness of the kernel against the rules -/

mutual
theorem inferP_sound (Γ : List (Tm .bool)) : ∀ (p : Proof) (c : Tm .bool),
    inferP Γ p = .ok c → Derives Γ p c
  | .bv c' cert, c, h => by
    simp only [inferP] at h; split at h
    · cases h; exact .bv _ _ (by assumption)
    · cases h
  | .bvBin c' cert, c, h => by
    simp only [inferP] at h; split at h
    · cases h; exact .bvBin _ _ (by assumption)
    · cases h
  | .linear c' cert, c, h => by
    simp only [inferP] at h; split at h
    · cases h; exact .linear _ _ (by assumption)
    · cases h
  | .nlinear c' cert, c, h => by
    simp only [inferP] at h; split at h
    · cases h; exact .nlinear _ _ (by assumption)
    · cases h
  | .ring c' cert, c, h => by
    simp only [inferP] at h; split at h
    · cases h; exact .ring _ _ (by assumption)
    · cases h
  | .modp c' cert, c, h => by
    simp only [inferP] at h; split at h
    · cases h; exact .modp _ _ (by assumption)
    · cases h
  | .hyp k, c, h => by
    simp only [inferP] at h; split at h
    · cases h; exact .hyp _ _ (by assumption)
    · cases h
  | .mp imp hp, c, h => by
    simp only [inferP] at h
    split at h
    · rename_i H C H' hi hh
      split at h
      · cases h; rename_i he; subst he
        exact .mp _ _ _ _ (inferP_sound Γ imp _ hi) (inferP_sound Γ hp _ hh)
      · cases h
    all_goals cases h
  | .inst p y v s, c, h => by
    simp only [inferP] at h
    split at h
    · rename_i P hp
      split at h
      · cases h; exact .inst _ _ _ _ _ (inferP_sound Γ p _ hp) (by assumption)
      · cases h
    · cases h
  | .rw P y v s₁ s₂ eq body, c, h => by
    simp only [inferP] at h
    split at h
    · rename_i e b he hb
      split at h
      · rename_i hee
        split at h
        · cases h; rename_i hbb; subst hee; subst hbb
          exact .rw _ _ _ _ _ _ _ (inferP_sound Γ eq _ he) (inferP_sound Γ body _ hb)
        · cases h
      · cases h
    all_goals cases h
  | .cases b neg pos, c, h => by
    simp only [inferP] at h
    split at h
    · rename_i b₁ C p hn hp
      split at h
      · split at h
        · split at h
          · cases h; rename_i ht hb hpp; subst hb; subst hpp
            exact .cases _ _ _ _ ht (inferP_sound Γ neg _ hn) (inferP_sound Γ pos _ hp)
          · cases h
        · cases h
      · cases h
    all_goals cases h
  | .enum P y w ps, c, h => by
    simp only [inferP] at h
    split at h
    · split at h
      · split at h
        · cases h
          rename_i ho hl he
          refine .enum _ _ _ _ ho hl ?_
          intro n hn
          have := enumOk_sound Γ P y w 0 ps he n hn
          rwa [Nat.zero_add] at this
        · cases h
      · cases h
    · cases h
  | .induct P y w base step, c, h => by
    simp only [inferP] at h
    split at h
    · rename_i b s hb hs
      split at h
      · split at h
        · split at h
          · cases h; rename_i ho hbb hss; subst hbb; subst hss
            exact .induct _ _ _ _ _ ho (inferP_sound Γ base _ hb) (inferP_sound Γ step _ hs)
          · cases h
        · cases h
      · cases h
    all_goals cases h
  | .eval P, c, h => by
    simp only [inferP] at h
    split at h
    · split at h
      · cases h; exact .eval _ (by assumption) (by assumption)
      · cases h
    · cases h
  | .refl v s, c, h => by
    simp only [inferP] at h
    split at h
    · cases h; exact .refl _ _ (by assumption)
    · cases h
  | .ac c', c, h => by
    simp only [inferP] at h; split at h
    · cases h; exact .ac _ (by assumption)
    · cases h
  | .tauto c', c, h => by
    simp only [inferP] at h; split at h
    · cases h; exact .tauto _ (by assumption)
    · cases h
  | .contra C p, c, h => by
    simp only [inferP] at h
    split at h
    · rename_i c' hp
      split at h
      · cases h; rename_i he; subst he; exact .contra _ _ (inferP_sound Γ p _ hp)
      · cases h
    · cases h
  | .simp c' p, c, h => by
    simp only [inferP] at h
    split at h
    · rename_i c'' hp
      split at h
      · cases h; rename_i he; subst he; exact .simp _ _ (inferP_sound Γ p _ hp)
      · cases h
    · cases h

theorem enumOk_sound (Γ : List (Tm .bool)) (P : Tm .bool) (y w : Nat) :
    ∀ (i : Nat) (ps : List Proof), enumOk Γ P y w i ps = true →
    ∀ n (h : n < ps.length), Derives Γ ps[n] (P.replace y (.lit w (i + n)))
  | _, [], _, n, h => by simp at h
  | i, p :: ps, he, n, h => by
    simp only [enumOk, Bool.and_eq_true] at he
    obtain ⟨h1, h2⟩ := he
    cases n with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero]
      split at h1
      · rename_i c hc
        simp only [decide_eq_true_eq] at h1
        subst h1; exact inferP_sound Γ p _ hc
      · cases h1
    | succ n =>
      simp only [List.getElem_cons_succ]
      have := enumOk_sound Γ P y w (i + 1) ps h2 n (by simp at h; omega)
      rwa [show i + 1 + n = i + (n + 1) by omega] at this
end

/-! ## Validity of every rule in the set model -/

/-- Every derived law holds in the model, when the context does. -/
theorem derives_valid {Γ : List (Tm .bool)} (hΓ : ∀ c ∈ Γ, Valid c) {p : Proof} {c : Tm .bool}
    (h : Derives Γ p c) : Valid c := by
  induction h with
  | bv c cert hc => exact checkBV_sound c cert hc
  | bvBin c cert hc => exact checkBVBin_sound c cert hc
  | linear c cert hc => exact checkLinear_sound c cert hc
  | nlinear c cert hc => exact checkNonlinear_sound c cert hc
  | ring c cert hc => exact checkRing_sound c cert hc
  | modp c cert hc => exact checkModP_sound c cert hc
  | hyp k c hk => exact hΓ c (List.mem_of_getElem? hk)
  | mp imp h H C _ _ ihi ihh =>
    intro A
    have h1 := ihi A
    have h2 := ihh A
    simp only [den, h2] at h1
    simpa using h1
  | inst p P y v s _ hs ih =>
    intro A
    rw [den_replace A (max P.varBound (y + 1)) y s hs P (by omega) (by omega)]
    exact ih _
  | rw P y v s₁ s₂ eq body _ _ ihe ihb =>
    intro A
    have he := ihe A
    have hs : den A s₁ = den A s₂ := by
      simp only [den] at he
      revert he
      cases h1 : den A s₁ <;> cases h2 : den A s₂ <;> simp_all [COp.eval]
    rw [den_replace_congr A y s₁ s₂ hs]
    exact ihb A
  | cases b C neg pos ht _ _ ihn ihp =>
    intro A
    have hn := ihn A
    have hp := ihp A
    simp only [den, den_total A b ht] at hn hp
    cases hv : val A b <;> simp_all
  | enum P y w ps ho hl _ ih =>
    intro A
    let n := max P.varBound (y + 1)
    let v := read A y w
    have hv : v.toNat < ps.length := by rw [hl]; exact v.isLt
    have hc := ih v.toNat hv A
    rw [den_replace A n y (.lit w v.toNat) rfl P (by omega) (by omega)] at hc
    have : val A (Tm.lit w v.toNat) = v := by simp [val]
    rw [this, den_upd_same A n y w P (by omega) (by omega) ho] at hc
    exact hc
  | induct P y w base step ho _ _ ihb ihs =>
    intro A
    let n := max P.varBound (y + 1)
    have key : ∀ m, m < 2 ^ w → ∀ B : Env, read B y w = BitVec.ofNat w m → den B P = some true := by
      intro m
      induction m with
      | zero =>
        intro _ B hB
        have hc := ihb B
        rw [den_replace B n y (.lit w 0) rfl P (by omega) (by omega)] at hc
        have : val B (Tm.lit w 0) = read B y w := by simp [val, hB]
        rw [this, den_upd_same B n y w P (by omega) (by omega) ho] at hc
        exact hc
      | succ m ihm =>
        intro hm B hB
        let B' := B.upd n y (BitVec.ofNat w m)
        have hB' : read B' y w = BitVec.ofNat w m := by
          simp only [read, B']; rw [Env.upd_get_same B n y _ (by omega)]; simp
        have hP := ihm (by omega) B' hB'
        have hs := ihs B'
        simp only [inductStep, den, hP] at hs
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.not_true,
          Bool.false_eq_true, ite_false] at hs
        have hsum : Tm.total (Tm.bin .add (Tm.var y w) (Tm.lit w 1)) = true := rfl
        rw [den_replace B' n y _ hsum P (by omega) (by omega)] at hs
        have hval : val B' (Tm.bin .add (Tm.var y w) (Tm.lit w 1)) = read B y w := by
          simp only [val, BOp.eval]
          rw [show (B'.get y).bv.truncate w = read B' y w from rfl, hB', hB]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          have h1 : m % 2 ^ w = m := Nat.mod_eq_of_lt (by omega)
          have h2 : (m + 1) % 2 ^ w = m + 1 := Nat.mod_eq_of_lt hm
          have h3 : 1 % 2 ^ w = 1 ∨ 2 ^ w = 1 := by
            rcases Nat.lt_or_ge 1 (2 ^ w) with h | h
            · exact Or.inl (Nat.mod_eq_of_lt h)
            · right; have := Nat.one_le_two_pow (n := w); omega
          rcases h3 with h3 | h3
          · rw [h1, h3, h2]
          · omega
        rw [hval] at hs
        have : B'.upd n y (read B y w) = B.upd n y (read B y w) := by
          simp only [Env.upd]
          congr 1
          funext j
          split
          · rfl
          · rename_i hj
            rw [Env.upd_get_other B n y _ j.val (by omega) hj]
        rw [this, den_upd_same B n y w P (by omega) (by omega) ho] at hs
        exact hs
    exact key (read A y w).toNat (read A y w).isLt A
      (by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (read A y w).isLt])
  | eval P h0 hv =>
    intro A
    rw [den_closed A someEnv P h0]
    exact hv
  | refl v s ht =>
    intro A
    simp [den, den_total A s ht, COp.eval]
  | ac c hc => exact checkAC_sound c hc
  | tauto c hc => exact checkTauto_sound c hc
  | contra C p _ ih => exact contra_valid C ih
  | simp c p _ ih => exact simp_valid c ih

/-! ## The calculus -/

/-- The kernel on terms of the calculus. -/
def infer (Γ : List (Tm .bool)) : KTerm → Except KErr KTerm
  | .law _ => .error ⟨"a law is a statement, not a proof"⟩
  | .proof claim p =>
    match inferP Γ p with
    | .ok c => if c = claim then .ok (.law claim) else .error ⟨"the proof derives another law"⟩
    | .error e => .error ⟨e⟩

/-- The declarative typing of the calculus. -/
inductive Typing (Γ : List (Tm .bool)) : KTerm → KTerm → Prop where
  | proof (claim : Tm .bool) (p : Proof) : Derives Γ p claim → Typing Γ (.proof claim p) (.law claim)

def KTerm.render : KTerm → String
  | .law c => "law " ++ c.render
  | .proof c _ => "proof of " ++ c.render

theorem infer_sound (Γ : List (Tm .bool)) (t T : KTerm) (h : infer Γ t = .ok T) :
    Typing Γ t T := by
  cases t with
  | law c => simp [infer] at h
  | proof c p =>
    simp only [infer] at h
    split at h
    · rename_i c' hc
      split at h
      · cases h; rename_i he; subst he; exact .proof _ _ (inferP_sound Γ p _ hc)
      · cases h
    · cases h

theorem consistent_kernel (Γ : List (Tm .bool)) (hΓ : Γ = []) :
    ¬ ∃ t, Typing Γ t (.law (.blit false)) := by
  intro ⟨t, h⟩
  cases h with
  | proof _ p hd =>
    have := derives_valid (by simp [hΓ]) hd someEnv
    simp [den] at this

/-- Clever's kernel. -/
instance kernel : LawfulCalculus where
  Term := KTerm
  Ctx := List (Tm .bool)
  empty := []
  falseTy := .law (.blit false)
  Axioms Γ := Γ = []
  Typing := Typing
  infer := infer
  defEq _ a b := a.render == b.render
  sound := infer_sound
  consistent Γ hΓ := consistent_kernel Γ hΓ

/-- Check one law's proof with the kernel, in context `Γ`. -/
def checkLaw (Γ : List (Tm .bool)) (claim : Tm .bool) (p : Proof) : Except String Unit :=
  match inferP Γ p with
  | .ok c => if c = claim then .ok () else .error "the proof derives another law"
  | .error e => .error e

/-- What `checkLaw` accepting means: the law is valid, when the context is. -/
theorem checkLaw_sound (Γ : List (Tm .bool)) (hΓ : ∀ c ∈ Γ, Valid c) (claim : Tm .bool) (p : Proof)
    (h : checkLaw Γ claim p = .ok ()) : Valid claim := by
  unfold checkLaw at h
  split at h
  · split at h
    · rename_i c hc he; subst he; exact derives_valid hΓ (inferP_sound Γ p _ hc)
    · cases h
  · cases h

/-- Check laws in order, each with the laws before it as its context (laws used as lemmas). -/
def checkLaws : List (Tm .bool) → List (Tm .bool × Proof) → Except String Unit
  | _, [] => .ok ()
  | Γ, (c, p) :: rest => do checkLaw Γ c p; checkLaws (Γ ++ [c]) rest

/-- Every law `checkLaws` accepts is valid: the context only ever holds proven laws. -/
theorem checkLaws_sound : ∀ (Γ : List (Tm .bool)) (ls : List (Tm .bool × Proof)),
    (∀ c ∈ Γ, Valid c) → checkLaws Γ ls = .ok () → ∀ c ∈ ls.map (·.1), Valid c
  | _, [], _, _ => by simp
  | Γ, (c, p) :: rest, hΓ, h => by
    simp only [checkLaws] at h
    cases hc : checkLaw Γ c p with
    | error e => rw [hc] at h; cases h
    | ok u =>
      rw [hc] at h
      have vc := checkLaw_sound Γ hΓ c p hc
      have hr := checkLaws_sound (Γ ++ [c]) rest (by
        intro d hd; simp at hd; rcases hd with hd | hd
        · exact hΓ d hd
        · subst hd; exact vc) h
      intro d hd
      simp at hd
      rcases hd with hd | ⟨q, hq⟩
      · subst hd; exact vc
      · exact hr d (by simp; exact ⟨q, hq⟩)

end Clever.Kernel
