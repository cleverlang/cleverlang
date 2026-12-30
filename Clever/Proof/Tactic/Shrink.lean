import Clever.Proof.Tactic.BV

/-!
# Clever.Proof.Tactic.Shrink — minimal counterexamples for `clever laws --cex` and `clever prove`

The solver's witness for a false law is whatever assignment CaDiCaL stumbled on: often
64-bit noise. `shrink` turns it into a small one, in two phases, under a time budget so that
it never slows anything but a failing law (it runs only after a counterexample was found):

1. **evaluation** (microseconds per try): for each input in turn, the smallest of `0`, `1`,
   `2`, half the value, the value with its top bit cleared, with any one set bit cleared, or
   minus one, that is still a counterexample, again and again until none is;
2. **solver** (only when the budget allows): for each input in turn, a binary search for the
   least bound `k` such that some counterexample has that input `≤ k` (first asking for one
   below the current value: when phase 1 found the minimum, one query proves it), with the inputs before
   it fixed at their minimal values (`x_j != v_j || x_i > k || claim` is false exactly at the
   counterexamples that keep them and respect the bound). An unanswered query ends the phase.

Nothing here is trusted: every candidate is accepted only if evaluating the claim with `den`
at those inputs gives `false` or a trap, so the reported counterexample is genuine (and the
original one is kept if nothing smaller is). The result is minimal input by input in the
lexicographic sense when phase 2 completes (`complete = true`).
-/

namespace Clever.Proof.Tactic

open Clever.Kernel

instance : Inhabited ((w : Nat) × BitVec w) := ⟨⟨0, 0#0⟩⟩

/-- Inputs at which the claim is false or traps. -/
def isCex (claim : Tm .bool) (vals : List ((w : Nat) × BitVec w)) : Bool :=
  den (envOf vals) claim != some true

def setVal (vals : List ((w : Nat) × BitVec w)) (i : Nat) (n : Nat) : List ((w : Nat) × BitVec w) :=
  vals.mapIdx fun j ⟨w, x⟩ => if j = i then ⟨w, BitVec.ofNat w n⟩ else ⟨w, x⟩

/-- Smaller candidates for the value `v` of a `w`-bit input, smallest first. -/
def candidates (w v : Nat) : List Nat :=
  let top := if v == 0 then 0 else 2 ^ (Nat.log2 v)
  let bits := (List.range w).filterMap fun b => if v.testBit b then some (v - 2 ^ b) else none
  ([0, 1, 2, v / 2, v - top, v - 1] ++ bits).filter (· < v) |>.eraseDups |>.mergeSort

structure ShrinkResult where
  vals : List ((w : Nat) × BitVec w)
  /-- Evaluations of the claim and solver queries spent. -/
  evals : Nat := 0
  queries : Nat := 0
  /-- Phase 2 ran to the end for every input. -/
  complete : Bool := false

/-- Phase 1: greedy shrinking by evaluation, until `deadline` (`IO.monoMsNow`; one evaluation of
a large claim can take milliseconds). -/
def shrinkEval (claim : Tm .bool) (vals : List ((w : Nat) × BitVec w)) (deadline : Nat)
    (maxEvals : Nat := 20000) : IO (List ((w : Nat) × BitVec w) × Nat) := do
  let mut vals := vals
  let mut evals := 0
  let mut progress := true
  let mut late := false
  while progress && !late && evals < maxEvals do
    progress := false
    for i in [0:vals.length] do
      let ⟨w, x⟩ := vals[i]!
      let mut v := x.toNat
      let mut more := true
      while more && !late && evals < maxEvals do
        more := false
        for c in candidates w v do
          if (← IO.monoMsNow) > deadline then
            late := true
            break
          evals := evals + 1
          let vs := setVal vals i c
          if isCex claim vs then
            vals := vs; v := c; more := true; progress := true
            break
  return (vals, evals)

/-- `x_j != v_j` for the inputs before `i`, and `x_i > k`, or the claim. -/
def boundedClaim (claim : Tm .bool) (vals : List ((w : Nat) × BitVec w)) (i k : Nat) : Tm .bool :=
  let guards : List (Tm .bool) := (vals.zipIdx.filter (·.2 < i)).map fun (⟨w, x⟩, j) =>
    .bnot (.cmp .eq (.var j w) (.lit w x.toNat))
  let ⟨wi, _⟩ := vals[i]!
  let g : Tm .bool := .cmp .ult (.lit wi k) (.var i wi)
  (guards ++ [g]).foldr (fun a b => .bor a b) claim

/-- Shrink a counterexample: phase 1, then phase 2, within `budgetMs`, then phase 1 again
(in at most a quarter of it more). -/
def shrink (claim : Tm .bool) (vals : List ((w : Nat) × BitVec w)) (budgetMs : Nat := 2000) :
    IO ShrinkResult := do
  let t0 ← IO.monoMsNow
  if !isCex claim vals then return { vals }
  let (vals1, e1) ← shrinkEval claim vals (t0 + budgetMs)
  let mut vals := vals1
  let mut evals := e1
  let mut queries := 0
  let mut complete := true
  let widths := vals.map (·.1)
  for i in [0:vals.length] do
    if !complete then break
    let mut lo := 0
    let mut hi := (vals[i]!).2.toNat
    -- phase 1 usually ends at the minimum: one query below it settles that
    let mut first := true
    while lo < hi do
      if (← IO.monoMsNow) - t0 > budgetMs then
        complete := false
        break
      let mid := if first then hi - 1 else (lo + hi) / 2
      first := false
      queries := queries + 1
      match ← searchCex (boundedClaim claim vals i mid) widths 1 (certify := false) with
      | .found vs =>
        -- a genuine counterexample that keeps the inputs before `i` and has `x_i ≤ mid`
        evals := evals + 1
        let ok := isCex claim vs && (vs.take i).map (·.2.toNat) == (vals.take i).map (·.2.toNat)
          && (vs[i]!).2.toNat ≤ mid
        if ok then
          vals := vs
          hi := (vs[i]!).2.toNat
        else
          complete := false
          break
      | .none _ => lo := mid + 1
      | .timeout | .error _ =>
        complete := false
        break
  let (vals2, e2) ← shrinkEval claim vals (t0 + budgetMs + budgetMs / 4)
  return { vals := vals2, evals := evals + e2, queries, complete }

end Clever.Proof.Tactic
