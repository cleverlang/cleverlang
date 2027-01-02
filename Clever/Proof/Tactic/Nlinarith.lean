import Clever.Kernel.Nonlinear

/-!
# Clever.Proof.Tactic.Nlinarith — finding `nlinarith` certificates (untrusted)

The kernel half is `Clever/Kernel/Nonlinear.lean`: it multiplies the pairs of branch facts a
certificate names and then checks a Farkas certificate. This file only chooses the pairs.
Nothing here is trusted: a useless or wrong pair makes the kernel refuse, never accept.

For every product atom `x·y` of a negated branch (a `*` of two non-constant words, or the
`q·d` of a variable division), the candidates are the products of a fact on `x` with a fact
on `y` (at most three atoms each, no product atoms, so the degree stays two). Small facts
(constants below `2^32`) come first. The search tries all candidates at once, then each one
alone, then each pair of them, and keeps the first set that the Farkas search refutes; a
larger Fourier–Motzkin budget is tried when the default one runs out.
-/

namespace Clever.Proof.Tactic

open Clever.Kernel
open Clever.Flow.Linear (Fact Cert)

/-- The atoms a fact mentions. -/
def factAtoms (f : Fact) : List Nat :=
  (f.coeffs.zipIdx.filter (·.1 != 0)).map (·.2)

def AtomDef.isProd : AtomDef → Bool
  | .prod .. => true
  | _ => false

/-- The pairs of atom indices `(i, j)` whose product is an atom of the branch. -/
def productPairs (b : Branch) : List (Nat × Nat) :=
  (b.atoms.filterMap fun d => match d with
    | .prod da db =>
      match b.atoms.findIdx? (fun x => decide (x = da)), b.atoms.findIdx? (fun x => decide (x = db)) with
      | some i, some j => some (i, j)
      | _, _ => none
    | _ => none).eraseDups

/-- A fact whose constants are all below `2^32` in magnitude (a hypothesis or a bound from
the claim rather than a word's range). -/
def factSmall (f : Fact) : Bool :=
  let lim : Int := 4294967296
  f.bound.natAbs < lim.natAbs && f.coeffs.all (·.natAbs < lim.natAbs)

/-- The facts (indices) usable as a factor for atom `k`. -/
def factorsOn (b : Branch) (k : Nat) (small : Bool) : List Nat :=
  (b.hyps.zipIdx.filter fun (f, _) =>
    let as := factAtoms f
    as.contains k && as.length ≤ 3 &&
      -- a product atom may appear only as the atom being multiplied (`k·(rows·cols)`)
      as.all (fun a => a == k || !((b.atoms[a]?.map AtomDef.isProd).getD false)) &&
      (!small || factSmall f)).map (·.2)

/-- Candidate fact pairs for a branch: small facts first, capped. -/
def productCandidates (b : Branch) (small : Bool) (cap : Nat := 48) : List (Nat × Nat) :=
  let ps := (productPairs b).flatMap fun (i, j) =>
    (factorsOn b i small).flatMap fun fi => (factorsOn b j small).map fun fj =>
      if fi ≤ fj then (fi, fj) else (fj, fi)
  (ps.eraseDups).take cap

/-- Try one set of products: the certificate if the extended branch is refuted. -/
def tryProducts (b : Branch) (ps : List (Nat × Nat)) (lim : Clever.Flow.Linear.Limits) :
    Option NlBranch := do
  let b' ← b.addProducts ps
  let cert ← proveBranch? b' lim
  let nb : NlBranch := { prods := ps, cert }
  if checkNlBranch b nb then some nb else none

/-- A larger Fourier–Motzkin budget, tried after the default one: exact quotient and carry
atoms (`P = 2^w·Q + r` with `P < 2^w`, so `Q = 0`) need several eliminations before the
integer tightening that pins them fires. -/
def bigLimits : Clever.Flow.Linear.Limits := { elim := 200, rows := 100000 }

/-- Search one branch: no products (default, then a larger budget), all candidates, each one
alone, each pair, and finally all candidates with the larger budget. -/
def proveNlBranch? (b : Branch) (lim : Clever.Flow.Linear.Limits := {}) : Option NlBranch := Id.run do
  if let some cert := proveBranch? b lim then return some { prods := [], cert }
  if let some cert := proveBranch? b bigLimits then return some { prods := [], cert }
  for small in [true, false] do
    let cs := productCandidates b small
    if cs.isEmpty then continue
    if let some nb := tryProducts b cs lim then return some nb
    for c in cs do
      if let some nb := tryProducts b [c] lim then return some nb
    if small && cs.length ≤ 16 then
      for c in cs do
        for d in cs do
          if c.1 < d.1 || (c.1 == d.1 && c.2 < d.2) then
            if let some nb := tryProducts b [c, d] lim then return some nb
  let cs := productCandidates b true
  if !cs.isEmpty then
    if let some nb := tryProducts b cs bigLimits then return some nb
  return none

/-- Search for an `nlinarith` certificate refuting every negated branch of `claim`. -/
def proveNonlinear? (claim : Tm .bool) (lim : Clever.Flow.Linear.Limits := {})
    (maxBranches : Nat := defaultMaxLinearBranches) : Option NlCert := do
  let bs ← negBranchesBounded? 4096 maxBranches claim
  let certs ← bs.mapM fun b => proveNlBranch? b lim
  if checkNonlinear claim certs then some certs else none

end Clever.Proof.Tactic
