import Clever.Kernel.Kernel
import Clever.Proof.Tactic.Nlinarith
import Clever.Kernel.Script
import Clever.Kernel.FromCore

/-!
# Clever.Proof.Tactic.Script — running a Clever proof script (SPEC-v3 §9.3 K2)

The untrusted half of every tactic but `bv`'s solver: it turns a script
(`Clever/Kernel/Script.lean`) into a proof object of Clever's kernel (`Kernel.Proof`), which
`Kernel.checkLaws` then checks. Nothing here is trusted: a wrong match, a wrong abstraction or
a wrong instance makes the kernel refuse the proof, never accept it.

Matching and abstraction work on an erased, untyped copy of the terms (`UTm`), converted
back with `UTm.toTm?`, which rebuilds the typed term or fails.
-/

namespace Clever.Proof.Tactic

open Clever.Kernel
open Clever.Kernel.FromCore (KT)

/-! ## Untyped terms -/

inductive UTm where
  | var (i w : Nat)
  | lit (w n : Nat)
  | blit (b : Bool)
  | bin (op : BOp) (a b : UTm)
  | not (a : UTm)
  | cast (v : Nat) (a : UTm)
  | extract (lo len : Nat) (a : UTm)
  | cmp (op : COp) (a b : UTm)
  | bnot (a : UTm)
  | band (a b : UTm)
  | bor (a b : UTm)
  | beq (a b : UTm)
  | ite (c a b : UTm)
  | assert (c a : UTm)
  | seq (a b : UTm)
  | letE (i w : Nat) (a b : UTm)
  deriving BEq, Inhabited, Repr

def erase : Tm t → UTm
  | .var i w => .var i w
  | .lit w n => .lit w (n % 2 ^ w)
  | .blit b => .blit b
  | .bin op a b => .bin op (erase a) (erase b)
  | .not a => .not (erase a)
  | .cast v a => .cast v (erase a)
  | .extract lo len a => .extract lo len (erase a)
  | .cmp op a b => .cmp op (erase a) (erase b)
  | .bnot a => .bnot (erase a)
  | .band a b => .band (erase a) (erase b)
  | .bor a b => .bor (erase a) (erase b)
  | .beq a b => .beq (erase a) (erase b)
  | .ite c a b => .ite (erase c) (erase a) (erase b)
  | .assert c a => .assert (erase c) (erase a)
  | .seq a b => .seq (erase a) (erase b)
  | .letE (w := w) i a b => .letE i w (erase a) (erase b)

def UTm.ty : UTm → Option Ty
  | .var _ w | .lit w _ => some (.bv w)
  | .blit _ | .cmp .. | .bnot _ | .band .. | .bor .. | .beq .. => some .bool
  | .bin _ a _ | .not a => a.ty
  | .cast v _ => some (.bv v)
  | .extract _ len _ => some (.bv len)
  | .ite _ a _ | .assert _ a | .seq _ a | .letE _ _ _ a => a.ty

/-- Rebuild a typed term (`none` if `u` is not a term of type `t`). Literals keep the value
`erase` gave them, so `toTm? (erase x) t` is `x` with each literal reduced mod `2^w` (which
`den` does anyway); the kernel compares terms exactly, so the tactic keeps the original
literals by reducing them in the terms it starts from (`normLits`). -/
partial def UTm.toTm? : UTm → (t : Ty) → Option (Tm t)
  | .var i w, .bv v => if h : w = v then some (h ▸ .var i w) else none
  | .lit w n, .bv v => if h : w = v then some (h ▸ .lit w n) else none
  | .blit b, .bool => some (.blit b)
  | .bin op a b, .bv w => do pure (.bin op (← a.toTm? (.bv w)) (← b.toTm? (.bv w)))
  | .not a, .bv w => do pure (.not (← a.toTm? (.bv w)))
  | .cast v a, .bv v' => do
    if h : v = v' then
      let .bv w ← a.ty | none
      pure (h ▸ .cast v (← a.toTm? (.bv w)))
    else none
  | .extract lo len a, .bv v => do
    if h : len = v then
      let .bv w ← a.ty | none
      pure (h ▸ .extract lo len (← a.toTm? (.bv w)))
    else none
  | .cmp op a b, .bool => do
    let .bv w ← a.ty | none
    pure (.cmp op (← a.toTm? (.bv w)) (← b.toTm? (.bv w)))
  | .bnot a, .bool => do pure (.bnot (← a.toTm? .bool))
  | .band a b, .bool => do pure (.band (← a.toTm? .bool) (← b.toTm? .bool))
  | .bor a b, .bool => do pure (.bor (← a.toTm? .bool) (← b.toTm? .bool))
  | .beq a b, .bool => do pure (.beq (← a.toTm? .bool) (← b.toTm? .bool))
  | .ite c a b, t => do pure (.ite (← c.toTm? .bool) (← a.toTm? t) (← b.toTm? t))
  | .assert c a, t => do pure (.assert (← c.toTm? .bool) (← a.toTm? t))
  | .seq a b, t => do
    let s ← a.ty
    pure (.seq (← a.toTm? s) (← b.toTm? t))
  | .letE i w a b, t => do pure (.letE i (← a.toTm? (.bv w)) (← b.toTm? t))
  | _, _ => none

/-- Literals reduced mod `2^w` (meaning-preserving; makes `erase` and `toTm?` inverse). -/
def normLits : Tm t → Tm t
  | .lit w n => .lit w (n % 2 ^ w)
  | .var i w => .var i w
  | .blit b => .blit b
  | .bin op a b => .bin op (normLits a) (normLits b)
  | .not a => .not (normLits a)
  | .cast v a => .cast v (normLits a)
  | .extract lo len a => .extract lo len (normLits a)
  | .cmp op a b => .cmp op (normLits a) (normLits b)
  | .bnot a => .bnot (normLits a)
  | .band a b => .band (normLits a) (normLits b)
  | .bor a b => .bor (normLits a) (normLits b)
  | .beq a b => .beq (normLits a) (normLits b)
  | .ite c a b => .ite (normLits c) (normLits a) (normLits b)
  | .assert c a => .assert (normLits c) (normLits a)
  | .seq a b => .seq (normLits a) (normLits b)
  | .letE i a b => .letE i (normLits a) (normLits b)

/-- First-order matching: `pat`'s variables below `n` are pattern variables. -/
partial def mtch (n : Nat) (pat u : UTm) (σ : Array (Option UTm)) : Option (Array (Option UTm)) :=
  match pat, u with
  | .var i w, _ =>
    if i < n then
      if u.ty != some (.bv w) then none else
      match σ[i]? with
      | some (some v) => if v == u then some σ else none
      | _ => some (σ.set! i (some u))
    else if pat == u then some σ else none
  | .lit w a, .lit w' b => if w == w' && a == b then some σ else none
  | .blit a, .blit b => if a == b then some σ else none
  | .bin op a b, .bin op' a' b' => if op == op' then mtch n a a' σ >>= mtch n b b' else none
  | .not a, .not a' => mtch n a a' σ
  | .cast v a, .cast v' a' => if v == v' then mtch n a a' σ else none
  | .extract l k a, .extract l' k' a' => if l == l' && k == k' then mtch n a a' σ else none
  | .cmp op a b, .cmp op' a' b' => if op == op' then mtch n a a' σ >>= mtch n b b' else none
  | .bnot a, .bnot a' => mtch n a a' σ
  | .band a b, .band a' b' | .bor a b, .bor a' b' | .beq a b, .beq a' b'
  | .assert a b, .assert a' b' | .seq a b, .seq a' b' => mtch n a a' σ >>= mtch n b b'
  | .ite c a b, .ite c' a' b' => mtch n c c' σ >>= mtch n a a' >>= mtch n b b'
  | _, _ => none

/-- Every subterm, outermost first. A `letE` is one piece: the kernel's `Tm.replace` does not go
under the binder, so nothing inside it can be rewritten. -/
partial def subterms (u : UTm) : List UTm :=
  u :: match u with
  | .var .. | .lit .. | .blit _ | .letE .. => []
  | .bin _ a b | .cmp _ a b | .band a b | .bor a b | .beq a b | .assert a b | .seq a b =>
    subterms a ++ subterms b
  | .not a | .cast _ a | .extract _ _ a | .bnot a => subterms a
  | .ite c a b => subterms c ++ subterms a ++ subterms b

/-- Replace every occurrence of `s` by variable `y` (of `s`'s width `w`). -/
partial def abstr (s : UTm) (y w : Nat) (u : UTm) : UTm :=
  if u == s then .var y w else
  let f := abstr s y w
  match u with
  | .var .. | .lit .. | .blit _ | .letE .. => u
  | .bin op a b => .bin op (f a) (f b)
  | .not a => .not (f a)
  | .cast v a => .cast v (f a)
  | .extract lo len a => .extract lo len (f a)
  | .cmp op a b => .cmp op (f a) (f b)
  | .bnot a => .bnot (f a)
  | .band a b => .band (f a) (f b)
  | .bor a b => .bor (f a) (f b)
  | .beq a b => .beq (f a) (f b)
  | .ite c a b => .ite (f c) (f a) (f b)
  | .assert c a => .assert (f c) (f a)
  | .seq a b => .seq (f a) (f b)

/-- `(index, width)` of every (free) variable read. -/
def vars : Tm t → List (Nat × Nat)
  | .var i w => [(i, w)]
  | .lit .. | .blit _ => []
  | .bin _ a b | .cmp _ a b | .band a b | .bor a b | .beq a b | .seq a b | .assert a b =>
    vars a ++ vars b
  | .letE i a b => vars a ++ (vars b).filter (·.1 != i)
  | .not a | .cast _ a | .extract _ _ a | .bnot a => vars a
  | .ite c a b => vars c ++ vars a ++ vars b

/-! ## The engine -/

/-- A law usable as a lemma: its place in the kernel's context and its parameters. -/
structure Lemma where
  name : String
  idx : Nat
  claim : Tm .bool
  params : List (String × Ty)

structure Cx where
  /-- The parameters of the law being proven (variable `i` is parameter `i`). -/
  params : List (String × Ty)
  lemmas : List Lemma
  /-- A Clever expression over the parameters, translated (`Driver`-elaborated). -/
  elabExpr : String → IO (Except String KT)
  /-- Run `bv` on a claim with a time limit: the certificate. -/
  bv : Tm .bool → Nat → IO (Except String String)
  /-- Optional binary LRAT `bv` backend (avoids ASCII parsing/trimming). -/
  bvBin : Option (Tm .bool → Nat → IO (Except String ByteArray)) := none

abbrev EM := ExceptT String IO

def short (t : Tm .bool) : String :=
  let r := t.render
  if r.length > 200 then (r.take 200).toString ++ "…" else r

def lemma? (cx : Cx) (n : String) : EM Lemma :=
  match cx.lemmas.find? (·.name == n) with
  | some l => pure l
  | none => throw s!"`{n}` is not a law this proof can use (a law of this file proven before it)"

def asWord (w : Nat) (k : KT) : Option (Tm (.bv w)) :=
  if h : k.1 = .bv w then some (h ▸ k.2) else none

def asBoolT (k : KT) : Option (Tm .bool) :=
  if h : k.1 = .bool then some (h ▸ k.2) else none

/-- Law `L` at the given argument terms: its claim and a kernel proof of it. The lemma's
variables are first renamed above every variable in sight (`base`), then instantiated. -/
def instAt (L : Lemma) (args : List KT) (base : Nat) : EM (Tm .bool × Proof) := do
  if args.length != L.params.length then
    throw s!"`{L.name}` takes {L.params.length} arguments, given {args.length}"
  let n := max base (L.claim.varBound) + 1
  let mut c := L.claim
  let mut p : Proof := .hyp L.idx
  for ((_, t), i) in L.params.zip (List.range L.params.length) do
    let w := match t with | .bv w => w | .bool => 1
    let s : Tm (.bv w) := .var (n + i) w
    c := c.replace i s
    p := .inst p i w s
  for (((pn, t), a), i) in (L.params.zip args).zip (List.range args.length) do
    let ws : (w : Nat) × Tm (.bv w) ← match t with
      | .bv w => match asWord w a with
        | some s => pure ⟨w, s⟩
        | none => throw s!"argument {i + 1} of `{L.name}` ({pn}) has the wrong type"
      | .bool => match asBoolT a with
        | some b => pure ⟨1, (Tm.ite b (.lit 1 1) (.lit 1 0) : Tm (.bv 1))⟩
        | none => throw s!"argument {i + 1} of `{L.name}` ({pn}) is not a Bool"
    let ⟨w, s⟩ := ws
    if !s.total then throw s!"argument {i + 1} of `{L.name}` may trap (lemmas are used at arguments that cannot)"
    c := c.replace (n + i) s
    p := .inst p (n + i) w s
  pure (c, p)

def paramArgs (cx : Cx) : List KT :=
  (cx.params.zip (List.range cx.params.length)).map fun ((_, t), i) =>
    FromCore.paramTerm i t

def elabArgs (cx : Cx) (as : List String) : EM (List KT) :=
  as.mapM fun a => do
    match ← (ExceptT.lift (cx.elabExpr a) : EM _) with
    | .ok k => pure k
    | .error e => throw s!"in `{a}`: {e}"

/-- One rewrite with an equation law: the first instance of its left side. Returns the new
goal and how to build the old goal's proof from the new one's. -/
def rewriteOnce (L : Lemma) (g : Tm .bool) : EM (Option (Tm .bool × (Proof → Proof))) := do
  let .cmp .eq F _ := L.claim
    | throw s!"`{L.name}` is not an equation `f(..) == g(..)`, so it cannot rewrite"
  let k := L.params.length
  let pat := erase (normLits F)
  let ug := erase g
  let some (u, σ) := (subterms ug).findSome? fun u =>
      (mtch k pat u (Array.replicate k none)).map (u, ·)
    | return none
  let some .. := σ.toList.mapM id | throw s!"rewrite {L.name}: not every parameter occurs in the left side"
  let args ← (σ.toList.zip L.params).mapM fun (o, (_, t)) => do
    let some a := o | throw "unbound"
    let some ty := a.ty | throw "untyped"
    match t, ty with
    | .bv w, .bv _ => match a.toTm? (.bv w) with
      | some s => pure (⟨.bv w, s⟩ : KT)
      | none => throw "rewrite: argument rebuild failed"
    | _, _ => throw s!"rewrite {L.name}: Bool parameters cannot be matched"
  let (H, pH) ← instAt L args g.varBound
  let .cmp (w := v) .eq s₁ s₂ := H | throw "rewrite: instance is not an equation"
  if erase s₁ != u then
    throw s!"rewrite {L.name}: the instance does not reproduce the matched term"
  let y := max g.varBound (max H.varBound (L.claim.varBound + k)) + 2 * k + 1
  let some P := (abstr u y v ug).toTm? .bool | throw "rewrite: abstraction failed"
  if P.replace y s₁ != g then throw "rewrite: abstraction does not reproduce the goal"
  let g' := P.replace y s₂
  pure (some (g', fun body => .rw P y v s₁ s₂ pH body))

/-- Rewrite every instance (at most `limit` steps). -/
def rewriteAll (L : Lemma) (g : Tm .bool) (limit : Nat := 256) :
    EM (Tm .bool × (Proof → Proof) × Nat) := do
  let mut g := g
  let mut k : Proof → Proof := id
  let mut n := 0
  while n < limit do
    match ← rewriteOnce L g with
    | none => break
    | some (g', f) =>
      let k0 := k
      k := fun p => k0 (f p)
      g := g'
      n := n + 1
  pure (g, k, n)

/-- Close by evaluation or by splitting every input (at most `maxBits` bits in all). -/
partial def decideP (g : Tm .bool) (maxBits : Nat := 16) : EM Proof := do
  if g.closedIn [] then
    if den someEnv g == some true then return .eval g
    throw s!"decide: the claim is false: {short g}"
  let vs := (vars g).eraseDups
  let bits := (vs.map (·.2)).foldl (· + ·) 0
  if bits > maxBits then
    throw s!"decide: {bits} input bits (at most {maxBits}); use `bv`"
  let (y, w) := vs.headD (0, 0)
  if !g.readsOnlyAt y w then throw "decide: a variable is read at two widths"
  let ps ← (List.range (2 ^ w)).mapM fun n => decideP (g.replace y (.lit w n)) maxBits
  pure (.enum g y w ps)

def rflP? (g : Tm .bool) : Option Proof :=
  match g with
  | .cmp (w := v) .eq a b => if a == b && a.total then some (.refl v a) else none
  | _ => none

/-- Does `t` contain a non-linear word op (variable division/remainder or non-constant product)
where `nlinarith` may discharge it far faster than bit-blasting? -/
private def hasNonlinearOp : Tm t → Bool
  | .bin .udiv a b | .bin .urem a b =>
    (match b with | .lit .. => false | _ => true) || hasNonlinearOp a || hasNonlinearOp b
  | .bin .mul a b =>
    (match a, b with | .lit .., _ | _, .lit .. => false | _, _ => true) || hasNonlinearOp a || hasNonlinearOp b
  | .bin _ a b | .cmp _ a b | .band a b | .bor a b | .beq a b | .assert a b | .seq a b
  | .letE _ a b =>
    hasNonlinearOp a || hasNonlinearOp b
  | .not a | .cast _ a | .extract _ _ a | .bnot a => hasNonlinearOp a
  | .ite c a b => hasNonlinearOp c || hasNonlinearOp a || hasNonlinearOp b
  | .var .. | .lit .. | .blit _ => false

/-- Does `t` contain bitwise ops (`^`, `<<`, `~`) that linear arithmetic cannot reason about? -/
private def hasBitwiseOp : Tm t → Bool
  | .bin .xor .. | .not .. => true
  | .bin .shl a b =>
    (match b with | .lit .. => false | _ => true) || hasBitwiseOp a || hasBitwiseOp b
  | .bin .lshr a b =>
    (match b with | .lit .. => false | _ => true) || hasBitwiseOp a || hasBitwiseOp b
  | .bin _ a b | .cmp _ a b | .band a b | .bor a b | .beq a b | .assert a b | .seq a b
  | .letE _ a b =>
    hasBitwiseOp a || hasBitwiseOp b
  | .cast _ a | .extract _ _ a | .bnot a => hasBitwiseOp a
  | .ite c a b => hasBitwiseOp c || hasBitwiseOp a || hasBitwiseOp b
  | .var .. | .lit .. | .blit _ => false

/-- Fast kernel-verified proofs tried before bit-blasting (`proof by bv`): every proof returned
here is checked by `Kernel.checkLaw` (`checkLaws_sound`). -/
private def fastBV? (g : Tm .bool) : Option Proof := do
  -- simpNorm traverses the unfolded tree on each pass. Bound that work before
  -- the first pass and leave larger goals to the sharing-aware BV backend.
  let budget := 200
  guard (g.sizeUpTo budget ≤ budget)
  let g' := simpNorm g
  if g' == .blit true then some (.simp g (.eval g'))
  else match rflP? g' with
    | some p => some (.simp g p)
    | none =>
      if checkAC g' then some (.simp g (.ac g'))
      else if checkTauto g' then some (.simp g (.tauto g'))
      -- Branch enumeration and nonlinear product search can dominate even a small
      -- circuit. Keep these speculative steps within the bitwise fast path's budget.
      else if g'.sizeUpTo budget > budget then none
      else
        let wrap (p : Proof) : Proof := if g' == g then p else .simp g p
        if !hasBitwiseOp g' then
          match proveLinear? g' { elim := 48, rows := 3000 } 64 with
          | some cert => some (wrap (.linear g' cert))
          | none =>
            if hasNonlinearOp g' then
              match proveNonlinear? g' { elim := 48, rows := 3000 } 64 with
              | some cert => some (wrap (.nlinear g' cert))
              | none => none
            else none
        else
          match proveLinear? g' { elim := 24, rows := 600 } 64 with
          | some cert => some (wrap (.linear g' cert))
          | none => none

/-- Run a script on goal `g`; the proof of `g`. -/
partial def run (cx : Cx) : List Tactic → Tm .bool → EM Proof
  | [], g => throw s!"unsolved goal: {short g}"
  | t :: rest, g => do
    let closing (p : Proof) : EM Proof :=
      if rest.isEmpty then pure p
      else throw s!"`{t.render}` closes the goal; `{(rest.headD .rfl).render}` has nothing left to prove"
    match t with
    | .bv to =>
      if let some p := fastBV? g then
        closing p
      else
        match cx.bvBin with
        | some runBin =>
          match ← (ExceptT.lift (runBin g to) : EM _) with
          | .ok cert => closing (.bvBin g cert)
          | .error e => throw e
        | none =>
          match ← (ExceptT.lift (cx.bv g to) : EM _) with
          | .ok cert => closing (.bv g cert)
          | .error e => throw e
    | .linear =>
      match proveLinear? g with
      | some cert => closing (.linear g cert)
      | none =>
        -- products of facts (`nlinarith`) are tried automatically when Farkas alone fails
        match proveNonlinear? g with
        | some cert => closing (.nlinear g cert)
        | none => throw s!"linear: could not refute the negated claim with linear arithmetic: {short g}"
    | .nlinarith =>
      match proveNonlinear? g with
      | some cert => closing (.nlinear g cert)
      | none => throw s!"nlinarith: could not refute the negated claim with products of facts and linear arithmetic: {short g}"
    | .ring =>
      match proveRing? g with
      | some cert => closing (.ring g cert)
      | none => throw s!"ring: could not verify the polynomial ring identity: {short g}"
    | .modp =>
      match proveModP? g with
      | some cert => closing (.modp g cert)
      | none => throw s!"modp: could not refute the negated claim with modular arithmetic: {short g}"
    | .grind =>
      -- over words alone, every equation is decided by bit-blasting
      match cx.bvBin with
      | some runBin =>
        match ← (ExceptT.lift (runBin g 60) : EM _) with
        | .ok cert => closing (.bvBin g cert)
        | .error e => throw s!"grind: {e}"
      | none =>
        match ← (ExceptT.lift (cx.bv g 60) : EM _) with
        | .ok cert => closing (.bv g cert)
        | .error e => throw s!"grind: {e}"
    | .ext => throw "ext: arrays are proven by the data kernel; this law is over words alone"
    | .decide => closing (← decideP g)
    | .rfl =>
      match rflP? g with
      | some p => closing p
      | none => throw s!"rfl: the goal is not `s == s` for a term that cannot trap: {short g}"
    | .exact l as => do
      let L ← lemma? cx l
      let args ← match as with
        | some as => elabArgs cx as
        | none => pure (if L.params.isEmpty then [] else paramArgs cx)
      let (H, pH) ← instAt L args g.varBound
      if H == g then closing pH
      else throw s!"exact {l}: the law is `{short H}`, the goal is `{short g}`"
    | .use l as => do
      let L ← lemma? cx l
      let (H, pH) ← instAt L (← elabArgs cx as) g.varBound
      let p ← run cx rest (.bor (.bnot H) g)
      pure (.mp p pH)
    | .rewrite ls => do
      let mut g := g
      let mut k : Proof → Proof := id
      for l in ls do
        let L ← lemma? cx l
        let (g', f, n) ← rewriteAll L g
        if n == 0 then throw s!"rewrite {l}: no instance of its left side in the goal"
        let k0 := k
        k := fun p => k0 (f p)
        g := g'
      let p ← run cx rest g
      pure (k p)
    | .simp ls => do
      let Ls ← ls.mapM (lemma? cx)
      let mut g := g
      let mut k : Proof → Proof := id
      let mut changed := true
      let mut rounds := 0
      while changed && rounds < 32 do
        changed := false
        rounds := rounds + 1
        for L in Ls do
          let (g', f, n) ← rewriteAll L g
          if n > 0 then
            changed := true
            let k0 := k
            k := fun p => k0 (f p)
            g := g'
      -- close if `rfl` or `decide` can
      let close? : Option Proof ← match rflP? g with
        | some p => pure (some p)
        | none =>
          if (vars g).length == 0 || ((vars g).eraseDups.map (·.2)).foldl (· + ·) 0 ≤ 8 then
            (do pure (some (← decideP g 8))) <|> pure none
          else pure none
      -- else the built-in rules, if they close the goal
      let close? : Option Proof := match close? with
        | some p => some p
        | none =>
          let g' := simpNorm g
          if g' == .blit true then some (.simp g (.eval g'))
          else match rflP? g' with
            | some p => some (.simp g p)
            | none =>
              if checkAC g' then some (.simp g (.ac g'))
              else if checkTauto g' then some (.simp g (.tauto g'))
              else none
      match close? with
      | some p => if rest.isEmpty then pure (k p) else
          throw s!"simp closed the goal; `{(rest.headD .rfl).render}` has nothing left to prove"
      | none => pure (k (← run cx rest g))
    | .acRfl =>
      if checkAC g then closing (.ac g)
      else throw s!"ac_rfl: the goal is not an equation whose sides (which cannot trap) are equal up to associativity and commutativity: {short g}"
    | .tauto =>
      if checkTauto g then closing (.tauto g)
      else if !g.total then throw s!"tauto: the claim may trap: {short g}"
      else throw s!"tauto: not a propositional tautology (or more than {maxAtoms} atoms): {short g}"
    | .byContra => do
      let p ← run cx rest (contraGoal g)
      pure (.contra g p)
    | .intro =>
      match g with
      | .bor (.bnot _) _ => run cx rest g
      | _ => throw s!"intro: the goal is not an implication `!H || C`: {short g}"
    | .cases e => do
      let k ← match ← (ExceptT.lift (cx.elabExpr e) : EM _) with
        | .ok k => pure k
        | .error m => throw s!"cases {e}: {m}"
      let some b := asBoolT k | throw s!"cases {e}: not a Bool"
      if !b.total then throw s!"cases {e}: the condition may trap"
      let pn ← run cx rest (.bor (.bnot b) g)
      let pp ← run cx rest (.bor b g)
      pure (.cases b pn pp)
    | .induction x => do
      let some i := cx.params.findIdx? (·.1 == x) | throw s!"induction: `{x}` is not a parameter"
      let w := match (cx.params[i]!).2 with | .bv w => w | .bool => 1
      if !g.readsOnlyAt i w then throw s!"induction {x}: `{x}` is read at another width"
      let p0 ← run cx rest (g.replace i (.lit w 0))
      let ps ← run cx rest (inductStep g i w)
      pure (.induct g i w p0 ps)

end Clever.Proof.Tactic
