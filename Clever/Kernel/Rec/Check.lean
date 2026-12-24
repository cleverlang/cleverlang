import Clever.Kernel.Rec.Typing
import Clever.Kernel.Rec.Norm
import Clever.Kernel.Rec.Word
import Clever.Kernel.Rec.Frame
import Clever.Kernel.Linear

/-!
# Clever.Kernel.Rec.Check — proofs over data and recursive functions, and their checker

A **goal** is a sequent: lemmas `Δ`, variable types `Γ`, hypotheses `H` and a claim `c`. It
is valid when, under every assignment that gives the variables of `Γ` values of their types,
satisfies the lemmas and makes every hypothesis hold, the claim holds (`Goal.Valid`).

`check` decides whether a proof object proves a goal. The rules:

* `hyp i` — the claim is hypothesis `i`;
* `cut a pa pc` — prove `a`, then the claim with `a` as a hypothesis;
* `eval fuel` — a closed claim that evaluates to `true` with this fuel;
* `simpleDef` — `t == t` ("`t` evaluates") or `if b then true else true` ("`b` is a
  Boolean") for a well-typed term without calls, traps and `untag`;
* `defSub P y p` — `s == s`, from a proof of `P[y := s]` where `y` is evaluated in `P`;
* `cases b pd pt pf` — case split on a term shown to be a Boolean;
* `intro pd p` — `h` implies `c` (`if h then c else true`), from `c` with hypothesis `h`;
* `mp h pimp ph` — modus ponens;
* `absurd p` — anything, from a proof of `false`;
* `inst k σ pds phs` — lemma `k` at the terms `σ`, each well typed and shown to evaluate,
  with proofs of the lemma's hypotheses;
* `rw rev P y s₁ s₂ peq pbody` — rewriting with a proved equation `s₁ == s₂`;
* `rwBool rev val P y b pb pbody` — replacing a proved (or refuted) condition by its value;
* `unfold rev P y f a pd pbody` — a call `f(a)`, `a` shown to evaluate, is its body at `a`;
* `norm c' p` — two claims with the same normal form (`Tm.norm`);
* `gen P T s pd p` — generalization: `P[z := s]`, for a well-typed `s` shown to evaluate, from
  `P` over a new variable `z` of `s`'s type;
* `gnorm P ss pds p` — `norm` around subterms `ss` shown to evaluate: they are treated as
  values while the rest is simplified;
* `bv cert` — a claim over words and Booleans alone, by the word kernel's certificate-checked
  bit-blasting (`Clever/Kernel/Rec/Word.lean`); the hypotheses are not used;
* `linear cert` — the same translation, with a Farkas certificate checked by the word kernel;
* `induct x G ps` — structural induction on a variable of a datatype, generalizing the
  variables `G`: one case per constructor, its fields new variables, with the claim at each
  field of the datatype itself as a lemma.
* `measure m w G pd p` — well-founded induction on a `w`-bit measure `m` (shown to evaluate),
  generalizing `G`: the claim, with the measure's value a new variable `z` (`m == z` a
  hypothesis) and the claim at every assignment whose measure is below `z` as a lemma.
  `m = x` is induction over a word. The goal's hypotheses stay hypotheses, and the lemma
  holds where they hold (2026-11-15: an induction under hypotheses, for loop invariants);
* `minduct x G fam ps` — mutual structural induction: `fam` pairs datatypes with claims (the
  goal's among them), one case per constructor of each, with each member's claim at every
  field of a member datatype as a lemma (an enum that reaches itself through another);
* `ecases e pd ps` — case analysis of a term of a datatype shown to evaluate: one case per
  constructor, its fields new variables and `e == C(fields)` a hypothesis;
* `arr h r σ pds phs` — built-in array law `r` (read over write, `Clever/Kernel/Rec/Array.lean`)
  for the functions `h` (checked to be the translation's `$get`, `$set`, `$len`) at the terms
  `σ`, each well typed and shown to evaluate, with proofs of the law's hypotheses;
* `frame h f r σ pds phs` — a range law for the checked array functions and the canonical
  range comparison function `f` (`Clever/Kernel/Rec/Frame.lean`).
* `ext h pa pb pel` — `a == b` for two chains of writes over the same base array, both shown to
  evaluate, from `a[z] == b[z]` at a new index `z` where the base can be read.

A lemma (`Law`) is a claim over its own variables. Its `rigid` variables are not quantified:
they stand for the goal's variables of the same number (an induction hypothesis fixes the
variables that were not generalized).

Soundness is `Clever/Kernel/Rec/Sound.lean`.
-/

namespace Clever.Kernel.Rec

/-- A lemma: for all values of the non-rigid variables (of types `tys`), if the hypotheses
hold then the claim holds. -/
structure Law where
  tys : List Ty
  hyps : List Tm := []
  claim : Tm
  rigid : List Nat := []
  deriving Repr, Inhabited

/-- A built-in array law as a lemma (no rigid variables). -/
def ArrRule.law (h : ArrH) (r : ArrRule) : Law :=
  { tys := r.tys h, hyps := r.hyps h, claim := r.claim h }

/-- Checked laws for the canonical range comparison and array functions. -/
def Frame.Rule.law (h : ArrH) (f : Nat) (r : Frame.Rule) : Law :=
  let A := Ty.data h.d
  let W := Ty.bv 64
  let a := Tm.var 0
  let b := Tm.var 1
  let off := Tm.var 2
  let len := Tm.var 3
  let i := Tm.var 4
  let current := Frame.eq f a b off len
  match r with
  | .empty => { tys := [A, A, W, W], hyps := [Tm.eq len (Arr.u64 0)], claim := current }
  | .refl => { tys := [A, W, W], hyps := [Frame.fits b off (h.len a)], claim := Frame.eq f a a b off }
  | .write =>
    { tys := [A, A, W, W, W, h.E],
      hyps := [current, (h.get a i).defined, ((Frame.lower i off).band (Frame.upper i off len)).bnot],
      claim := Frame.eq f (h.set a i (.var 5)) b off len }
  | .read =>
    { tys := [A, A, W, W, W], hyps := [current, Frame.lower i off, Frame.upper i off len],
      claim := Tm.eq (h.get a i) (h.get b i) }
  | .symm => { tys := [A, A, W, W], hyps := [Frame.eq f b a off len], claim := current }
  | .defined => { tys := [A, A, W, W], claim := current.defined }

/-- The lemma is true when its rigid variables have the values `B` gives them. -/
def Law.HoldsAt (S : Sig) (L : Law) (B : Env) : Prop :=
  ∀ A, Typed S A L.tys → (∀ i ∈ L.rigid, A i = B i) → (∀ h ∈ L.hyps, Holds S A h) →
    Holds S A L.claim

/-- "`b` evaluates to a Boolean". -/
def Tm.isBool (b : Tm) : Tm := .ite b .tt .tt

/-- A goal. -/
structure Goal where
  lemmas : List Law
  tys : List Ty
  hyps : List Tm
  claim : Tm

def Goal.Valid (S : Sig) (g : Goal) : Prop :=
  ∀ B, Typed S B g.tys → (∀ L ∈ g.lemmas, L.HoldsAt S B) → (∀ h ∈ g.hyps, Holds S B h) →
    Holds S B g.claim

/-- Proof objects. -/
inductive Proof where
  | hyp (i : Nat)
  | cut (a : Tm) (pa pc : Proof)
  | eval (fuel : Nat)
  | simpleDef
  | defSub (P : Tm) (y : Nat) (p : Proof)
  | cases (b : Tm) (pd pt pf : Proof)
  | intro (pd p : Proof)
  | mp (h : Tm) (pimp ph : Proof)
  | absurd (p : Proof)
  | inst (k : Nat) (σ : List Tm) (pds phs : List Proof)
  | rw (rev : Bool) (P : Tm) (y : Nat) (s₁ s₂ : Tm) (peq pbody : Proof)
  | rwLaw (rev : Bool) (P : Tm) (y k : Nat) (σ : List Tm) (pds phs : List Proof) (pbody : Proof)
  | rwBool (rev val : Bool) (P : Tm) (y : Nat) (b : Tm) (pb pbody : Proof)
  | unfold (rev : Bool) (P : Tm) (y : Nat) (f : Nat) (a : Tm) (pd pbody : Proof)
  | norm (c' : Tm) (p : Proof)
  | gen (P : Tm) (T : Ty) (s : Tm) (pd p : Proof)
  | gnorm (P : Tm) (ss : List Tm) (pds : List Proof) (p : Proof)
  | bv (cert : String)
  | linear (cert : Clever.Kernel.LinearCert)
  | induct (x : Nat) (G : List Nat) (ps : List Proof)
  | measure (m : Tm) (w : Nat) (G : List Nat) (pd p : Proof)
  | minduct (x : Nat) (G : List Nat) (fam : List (Nat × Tm)) (ps : List Proof)
  | ecases (e : Tm) (pd : Proof) (ps : List Proof)
  | arr (h : ArrH) (r : ArrRule) (σ : List Tm) (pds phs : List Proof)
  | frame (h : ArrH) (f : Nat) (r : Frame.Rule) (σ : List Tm) (pds phs : List Proof)
  | ext (h : ArrH) (pa pb pel : Proof)
  deriving Repr, Inhabited

/-! ## The fields of a constructor's payload -/

/-- The fields of a payload type: the components of its tuple. -/
def spine : Ty → List Ty
  | .unit => []
  | .pair a b => a :: spine b
  | t => [t]

/-- The payload as the tuple of the variables `base, base + 1, ..`, one per field. -/
def spineTm (base : Nat) : Ty → Tm
  | .unit => .lit .unit
  | .pair _ b => .op2 .pair (.var base) (spineTm (base + 1) b)
  | _ => .var base

/-- The induction hypotheses of a case whose fields are the variables from `base`: the claim
at each field of the datatype itself. -/
def ihLaws (Γ' : List Ty) (G : List Nat) (c : Tm) (x d base : Nat) (T : Ty) : List Law :=
  ((spine T).zipIdx.filter fun p => p.1 == .data d).map fun p =>
    { tys := Γ', hyps := [], claim := c.subst1 x (.var (base + p.2)),
      rigid := (List.range Γ'.length).filter fun i => !G.contains i }

/-- The claim of constructor `k`'s case. -/
def caseClaim (c : Tm) (x d k base : Nat) (T : Ty) : Tm :=
  c.subst1 x (.op1 (.tag d k) (spineTm base T))

/-! ## Induction on a measure, mutual induction, case analysis of a term -/

/-- The induction hypothesis of `measure`: the claim at every assignment of the generalized
variables that satisfies the goal's hypotheses `H` and whose measure is below the current one,
which is variable `Γ.length` (rigid, like every variable not generalized). -/
def measureLaw (Γ : List Ty) (G : List Nat) (c m : Tm) (w : Nat) (H : List Tm := []) : Law :=
  { tys := Γ ++ [.bv w], hyps := H ++ [.op2 (.cmp .ult) m (.var Γ.length)], claim := c,
    rigid := (List.range (Γ.length + 1)).filter fun i => !G.contains i }

/-- The induction hypotheses of a case of a mutual induction: for each field of a datatype of
the family, that datatype's claim at the field. -/
def mihLaws (fam : List (Nat × Tm)) (Γ' : List Ty) (G : List Nat) (x base : Nat) (T : Ty) :
    List Law :=
  (spine T).zipIdx.filterMap fun p =>
    match p.1 with
    | .data d' =>
      (fam.find? (·.1 == d')).map fun q =>
        { tys := Γ', hyps := [], claim := q.2.subst1 x (.var (base + p.2)),
          rigid := (List.range Γ'.length).filter fun i => !G.contains i }
    | _ => none

/-- The cases of a mutual induction on variable `x`: for each member `(d, c)` of the family
(variable `x` of datatype `d` in claim `c`) and each constructor of `d`, the claim at that
constructor applied to new variables, with the hypotheses `mihLaws`. -/
def mcases (S : Sig) (Δ : List Law) (Γ : List Ty) (G : List Nat) (x : Nat)
    (fam : List (Nat × Tm)) : List Goal :=
  fam.flatMap fun q =>
    match S.datas[q.1]? with
    | some cs => cs.zipIdx.map fun p =>
        ⟨Δ ++ mihLaws fam (Γ.set x (.data q.1) ++ spine p.1) G x Γ.length p.1,
          Γ.set x (.data q.1) ++ spine p.1, [],
          q.2.subst1 x (.op1 (.tag q.1 p.2) (spineTm Γ.length p.1))⟩
    | none => []

/-- The cases of a term `e` of a datatype: one per constructor, its fields new variables and
`e == C(fields)` a new hypothesis. -/
def ecaseGoals (S : Sig) (Δ : List Law) (Γ : List Ty) (H : List Tm) (c e : Tm) : List Goal :=
  match wt S Γ e with
  | some (.data d) =>
    match S.datas[d]? with
    | some cs => cs.zipIdx.map fun p =>
        ⟨Δ, Γ ++ spine p.1, H ++ [.eq e (.op1 (.tag d p.2) (spineTm Γ.length p.1))], c⟩
    | none => []
  | _ => []

/-! ## The checker -/

mutual
/-- Does the proof prove claim `c` from hypotheses `H`, lemmas `Δ`, over variables `Γ`? -/
def check (S : Sig) (Δ : List Law) (Γ : List Ty) (H : List Tm) (c : Tm) : Proof → Bool
  | .hyp i => decide (H[i]? = some c)
  | .cut a pa pc => check S Δ Γ H a pa && check S Δ Γ (H ++ [a]) c pc
  | .eval fuel => decide (c.varBound = 0) && decide (den S fuel (fun _ => .unit) c = .ok (.bool true))
  | .simpleDef =>
    match c with
    | .op2 .eq t t' => decide (t = t') && t.simple && (wt S Γ t).isSome
    | .ite b (.lit (.bool true)) (.lit (.bool true)) => b.simple && decide (wt S Γ b = some .bool)
    | _ => false
  | .defSub P y p =>
    match c with
    | .op2 .eq s s' => decide (s = s') && P.strictIn y && check S Δ Γ H (P.subst1 y s) p
    | _ => false
  | .cases b pd pt pf =>
    check S Δ Γ H b.isBool pd && check S Δ Γ (H ++ [b]) c pt && check S Δ Γ (H ++ [b.bnot]) c pf
  | .intro pd p =>
    match c with
    | .ite h c₀ (.lit (.bool true)) => check S Δ Γ H h.isBool pd && check S Δ Γ (H ++ [h]) c₀ p
    | _ => false
  | .mp h pimp ph => check S Δ Γ H (h.imp c) pimp && check S Δ Γ H h ph
  | .absurd p => check S Δ Γ H .ff p
  | .inst k σ pds phs =>
    match Δ[k]? with
    | some L =>
      decide (σ.length = L.tys.length) &&
      L.rigid.all (fun i => decide (σ[i]? = some (.var i))) &&
      (σ.zip L.tys).all (fun st => decide (wt S Γ st.1 = some st.2)) &&
      decide (c = L.claim.subst σ) &&
      checkList S Δ Γ H (σ.map Tm.defined) pds &&
      checkList S Δ Γ H (L.hyps.map (Tm.subst σ)) phs
    | none => false
  | .rw rev P y s₁ s₂ peq pbody =>
    decide (c = P.subst1 y (if rev then s₂ else s₁)) &&
    check S Δ Γ H (.eq s₁ s₂) peq &&
    check S Δ Γ H (P.subst1 y (if rev then s₁ else s₂)) pbody
  | .rwLaw rev P y k σ pds phs pbody =>
    match Δ[k]? with
    | some L =>
      let sides? : Option (Tm × Tm) := match L.claim with
        | .op2 .eq s₁ s₂ => some (s₁, s₂)
        | .op2 (.cmp .eq) s₁ s₂ => some (s₁, s₂)
        | _ => none
      match sides? with
      | some (s₁, s₂) =>
        let lσ := s₁.subst σ
        let rσ := s₂.subst σ
        decide (σ.length = L.tys.length) &&
        L.rigid.all (fun i => decide (σ[i]? = some (.var i))) &&
        (σ.zip L.tys).all (fun st => decide (wt S Γ st.1 = some st.2)) &&
        decide (c = P.subst1 y (if rev then rσ else lσ)) &&
        checkList S Δ Γ H (σ.map Tm.defined) pds &&
        checkList S Δ Γ H (L.hyps.map (Tm.subst σ)) phs &&
        check S Δ Γ H (P.subst1 y (if rev then lσ else rσ)) pbody
      | none => false
    | none => false
  | .rwBool rev val P y b pb pbody =>
    decide (c = P.subst1 y (if rev then .lit (.bool val) else b)) &&
    check S Δ Γ H (if val then b else b.bnot) pb &&
    check S Δ Γ H (P.subst1 y (if rev then b else .lit (.bool val))) pbody
  | .unfold rev P y f a pd pbody =>
    match S.fns[f]? with
    | some fn =>
      decide (fn.body.varBound ≤ 1) &&
      decide (c = P.subst1 y (if rev then fn.body.subst [a] else .call f a)) &&
      check S Δ Γ H a.defined pd &&
      check S Δ Γ H (P.subst1 y (if rev then .call f a else fn.body.subst [a])) pbody
    | none => false
  | .norm c' p => decide (c.norm = c'.norm) && check S Δ Γ H c' p
  | .gen P T s pd p =>
    decide (c = P.subst1 Γ.length s) && decide (wt S Γ s = some T) &&
    H.all (fun h => decide (h.varBound ≤ Γ.length)) &&
    Δ.all (fun L => L.rigid.all fun i => decide (i < Γ.length)) &&
    check S Δ Γ H s.defined pd && check S Δ (Γ ++ [T]) H P p
  | .gnorm P ss pds p =>
    decide (c = P.subst ((List.range Γ.length).map Tm.var ++ ss)) &&
    checkList S Δ Γ H (ss.map Tm.defined) pds &&
    check S Δ Γ H (P.norm.subst ((List.range Γ.length).map Tm.var ++ ss)) p
  | .bv cert =>
    match toWord Γ c with
    | some ⟨.bool, t⟩ => Clever.Kernel.checkBV t cert
    | _ => false
  | .linear cert =>
    match toWord Γ c with
    | some ⟨.bool, t⟩ => Clever.Kernel.checkLinear t cert
    | _ => false
  | .induct x G ps =>
    H.isEmpty && G.contains x && G.all (fun i => decide (i < Γ.length)) &&
    Δ.all (fun L => L.rigid.all fun i => !G.contains i && decide (i < Γ.length)) &&
    decide (c.varBound ≤ Γ.length) &&
    (match Γ[x]? with
     | some (.data d) =>
       (match S.datas[d]? with
        | some cs => checkCases S Δ Γ G c x d 0 cs ps
        | none => false)
     | _ => false)
  | .measure m w G pd p =>
    H.all (fun h => decide (h.varBound ≤ Γ.length)) && G.all (fun i => decide (i < Γ.length)) &&
    Δ.all (fun L => L.rigid.all fun i => !G.contains i && decide (i < Γ.length)) &&
    decide (c.varBound ≤ Γ.length) && decide (m.varBound ≤ Γ.length) &&
    decide (wt S Γ m = some (.bv w)) &&
    check S Δ Γ H m.defined pd &&
    check S (Δ ++ [measureLaw Γ G c m w H]) (Γ ++ [.bv w]) (H ++ [.eq m (.var Γ.length)]) c p
  | .minduct x G fam ps =>
    H.isEmpty && G.contains x && G.all (fun i => decide (i < Γ.length)) &&
    Δ.all (fun L => L.rigid.all fun i => !G.contains i && decide (i < Γ.length)) &&
    fam.all (fun q => decide (q.2.varBound ≤ Γ.length)) &&
    (match Γ[x]? with
     | some (.data d) => decide ((d, c) ∈ fam)
     | _ => false) &&
    checkGoals S (mcases S Δ Γ G x fam) ps
  | .ecases e pd ps =>
    decide (c.varBound ≤ Γ.length) && H.all (fun h => decide (h.varBound ≤ Γ.length)) &&
    Δ.all (fun L => L.rigid.all fun i => decide (i < Γ.length)) &&
    decide (e.varBound ≤ Γ.length) &&
    (match wt S Γ e with
     | some (.data _) => true
     | _ => false) &&
    check S Δ Γ H e.defined pd &&
    checkGoals S (ecaseGoals S Δ Γ H c e) ps
  | .arr hA r σ pds phs =>
    hA.ok S &&
    decide (σ.length = (r.law hA).tys.length) &&
    (σ.zip (r.law hA).tys).all (fun st => decide (wt S Γ st.1 = some st.2)) &&
    decide (c = (r.law hA).claim.subst σ) &&
    checkList S Δ Γ H (σ.map Tm.defined) pds &&
    checkList S Δ Γ H ((r.law hA).hyps.map (Tm.subst σ)) phs
  | .frame hA f r σ pds phs =>
    let L := r.law hA f
    hA.ok S && Frame.ok S f &&
    decide (σ.length = L.tys.length) &&
    (σ.zip L.tys).all (fun st => decide (wt S Γ st.1 = some st.2)) &&
    decide (c = L.claim.subst σ) &&
    checkList S Δ Γ H (σ.map Tm.defined) pds &&
    checkList S Δ Γ H (L.hyps.map (Tm.subst σ)) phs
  | .ext hA pa pb pel =>
    match c with
    | .op2 .eq a b =>
      hA.ok S && decide (wt S Γ a = some (.data hA.d)) && decide (wt S Γ b = some (.data hA.d)) &&
      decide (setBase hA.s a = setBase hA.s b) &&
      decide (a.varBound ≤ Γ.length) && decide (b.varBound ≤ Γ.length) &&
      H.all (fun h => decide (h.varBound ≤ Γ.length)) &&
      Δ.all (fun L => L.rigid.all fun i => decide (i < Γ.length)) &&
      check S Δ Γ H a.defined pa && check S Δ Γ H b.defined pb &&
      check S Δ (Γ ++ [.bv 64]) (H ++ [extElemHyp hA a Γ.length]) (extElemClaim hA a b Γ.length) pel
    | _ => false

/-- Each proof proves the goal of the same position. -/
def checkList (S : Sig) (Δ : List Law) (Γ : List Ty) (H : List Tm) : List Tm → List Proof → Bool
  | [], [] => true
  | g :: gs, p :: ps => check S Δ Γ H g p && checkList S Δ Γ H gs ps
  | _, _ => false

/-- Each proof proves the goal of the same position (goals with their own context). -/
def checkGoals (S : Sig) : List Goal → List Proof → Bool
  | [], [] => true
  | g :: gs, p :: ps => check S g.lemmas g.tys g.hyps g.claim p && checkGoals S gs ps
  | _, _ => false

/-- One proof per constructor, counting from `k`. -/
def checkCases (S : Sig) (Δ : List Law) (Γ : List Ty) (G : List Nat) (c : Tm) (x d : Nat) :
    Nat → List Ty → List Proof → Bool
  | _, [], [] => true
  | k, T :: cs, p :: ps =>
    check S (Δ ++ ihLaws (Γ ++ spine T) G c x d Γ.length T) (Γ ++ spine T) []
        (caseClaim c x d k Γ.length T) p &&
      checkCases S Δ Γ G c x d (k + 1) cs ps
  | _, _, _ => false
end

end Clever.Kernel.Rec
