import Clever.Kernel.Kernel
import Clever.Kernel.FromCoreSound
import Clever.Proof.Tactic.Script
import Clever.Proof.Tactic.Shrink

/-! `Tm.letE`, handed to the kernel directly (SPEC-v3 §9.2): a strict binder in every rule, translated
once by `bv`. Run by tests/kernel/run.sh (no output allowed). -/

open Clever.Kernel Clever.Proof.Tactic

def x : Tm (.bv 8) := .var 0 8
def y : Tm (.bv 8) := .var 1 8
def boom : Tm (.bv 8) := .assert (.blit false) x
def A : Env := envOf [⟨8, 5#8⟩, ⟨8, 7#8⟩]
def ok? (Γ : List (Tm .bool)) (c : Tm .bool) (p : Proof) : Bool := (checkLaw Γ c p).isOk

-- the value is bound; the innermost binder wins; the right-hand side is outside the binder
#guard den A (.letE 9 (.bin .add x y) (.bin .mul (.var 9 8) (.var 9 8))) == some (144#8 : BitVec 8)
#guard den A (.letE 0 y (.letE 0 (.bin .add x x) x)) == some (14#8 : BitVec 8)
#guard den A (.letE 9 x (.bin .add (.letE 9 y (.var 9 8)) (.var 9 8))) == some (12#8 : BitVec 8)
-- A strict shared RHS can run even though a later assertion traps on the shift count.
def hugeShift : Tm (.bv 64) := .bin .shl (.lit 64 1) (.lit 64 (2^64 - 1))
#guard den A (.letE 9 hugeShift (.var 9 64)) == some (0#64 : BitVec 64)
#guard den A (.letE 9 hugeShift (.assert (.blit false) (.blit true))) == none
-- strict: an unused value that traps is a trap, for every reader of the term
def dead : Tm .bool := .letE 9 boom (.blit true)
#guard den A dead == none
#guard !ok A dead
#guard !dead.total && dead.mayTrap
example : ¬ Valid dead := fun h => by have := h someEnv; simp [dead, boom, den] at this
#guard (goal dead).eval A
#guard !ok? [] dead (.simp dead (.eval (simpNorm dead)))
#guard !ok? [] dead (.eval dead)
#guard !ok? [] dead (.tauto dead)
#guard !ok? [] dead (.linear dead [])
#guard !ok? [] dead (.nlinear dead [])
#guard !ok? [] dead (.modp dead [])
#guard !ok? [] dead (.ring dead [])
#guard !ok? [] (.cmp .eq (.letE 9 boom x) x) (.ac (.cmp .eq (.letE 9 boom x) x))
#guard ok? [] (.letE 9 (.lit 8 1) (.cmp .eq (.lit 8 1) (.lit 8 1)))
  (.eval (.letE 9 (.lit 8 1) (.cmp .eq (.lit 8 1) (.lit 8 1))))
-- a false claim under a binder gives no arithmetic rule a contradiction to work with
def wrong : Tm .bool := .letE 9 x (.cmp .ult (.var 9 8) (.lit 8 4))
#guard !ok? [] wrong (.linear wrong [])
#guard !ok? [] wrong (.linear wrong [[]])
#guard !ok? [] wrong (.modp wrong [])

-- instantiation does not capture: P(x) = let x9 = 1 in x + x9 == x + 1, at x := x9
def P : Tm .bool := .letE 9 (.lit 8 1) (.cmp .eq (.bin .add x (.var 9 8)) (.bin .add x (.lit 8 1)))
def B : Env := envOf ((List.range 10).map fun i => ⟨8, BitVec.ofNat 8 (20 + i)⟩)
#guard den B (P.replace 0 (.var 9 8 : Tm (.bv 8))) == some true
#guard den B ((Tm.letE 9 (.lit 8 1) (.cmp .eq x (.lit 8 29))).replace 0 (.var 9 8 : Tm (.bv 8))) == some true
#guard ok? [P] (P.replace 0 y) (.inst (.hyp 0) 0 8 y)
#guard !ok? [P] (.letE 9 (.lit 8 1) (.cmp .eq (.bin .add y (.var 9 8)) (.bin .add x (.lit 8 1))))
  (.inst (.hyp 0) 0 8 y)

-- 60 nested squarings: 2 ^ 60 nodes as a tree, linear work with names; another reader of the size
-- of the term or of its hash that expanded it would not come back
def tower (n : Nat) : Tm (.bv 8) :=
  (List.range n).foldr (fun i t => .letE (i + 1) (.bin .xor (.var i 8) (.bin .and (.var i 8) (.lit 8 254))) t)
    (.var n 8)
def low : Tm .bool := .cmp .ule (tower 60) (.lit 8 1)
#guard low.sizeUpTo 1000 < 400 && low.size < 400
#guard (claimHash low).isSome
#guard (translate? low).any (·.gates < 20000)
#guard claimHash low != claimHash (.cmp .ule (tower 59) (.lit 8 1))

-- `decide` and the `eval` rule: a claim is closed when every variable it reads is bound in it,
-- also when a parameter it does not read lies below the bound ones
def decided (c : Tm .bool) : IO Bool := do
  match ← (decideP c).run with
  | .ok p => pure (ok? [] c p)
  | .error _ => pure false
def shut (n : Nat) : Tm .bool := .letE 3 (.lit 8 n) (.letE 4 (.bin .add (.var 3 8) (.var 3 8)) (.cmp .eq (.var 4 8) (.lit 8 6)))
#guard ok? [] (shut 3) (.eval (shut 3))
#guard !ok? [] (shut 4) (.eval (shut 4))
#guard !ok? [] (.letE 3 (.var 3 8) (.cmp .eq (.var 3 8) (.var 3 8))) (.eval (.letE 3 (.var 3 8) (.cmp .eq (.var 3 8) (.var 3 8))))

def main : IO Unit := do
  unless ← decided (shut 3) do throw (IO.userError "decide: a closed letE")
  if ← decided (shut 4) then throw (IO.userError "decide: a false closed letE")
  unless ← decided low do throw (IO.userError "decide: the tower, over one input")
  unless ← decided (.letE 9 (.bin .and (.var 1 8) (.lit 8 1)) (.cmp .ule (.var 9 8) (.lit 8 1))) do
    throw (IO.userError "decide: a letE over input 1 of 2")

  -- proven through the kernel ..
  match ← solveFormulaBin (goal low) 20 with
  | .cert c =>
    unless ok? [] low (.bvBin low c) do throw (IO.userError "letE: certificate refused")
    -- .. by a certificate that proves nothing else
    if ok? [] dead (.bvBin dead c) then throw (IO.userError "letE: certificate accepted for a trap")
  | _ => throw (IO.userError "letE: not proven")
  -- .. a trap in an unused value and a false claim refuted, with inputs that `den` confirms
  let unused : Tm .bool := .letE 9 (.assert (.bnot (.cmp .eq x (.lit 8 77))) x) (.blit true)
  match ← searchCex unused [8] 20 with
  | .found vs => unless vs.map (·.2.toNat) == [77] do throw (IO.userError "letE: wrong witness")
  | _ => throw (IO.userError "letE: the trap of an unused value was not found")
  match ← searchCex wrong [8] 20 with
  | .found vs =>
    let r ← shrink wrong vs
    unless r.vals.map (·.2.toNat) == [4] do throw (IO.userError "letE: not shrunk to 4")
  | _ => throw (IO.userError "letE: false claim not refuted")

-- A nested tuple is one source parameter but consumes three scalar inputs.
-- Naming the resulting word and Boolean must preserve the middle literal and
-- keep an unused trap in the effects, outside the total definitions.
open Clever.Kernel.FromCore in
def sharedLeaves : M KVal := do
  startSharing true [("p", .agg .tuple [.word .w8, .agg .tuple [.word .w8, .bool]])]
  shareV (.agg [.s ⟨.bv 8, .assert (.blit false) (.bin .add x y)⟩,
    .agg [.s (lit 8 7), .s ⟨.bool, .cmp .eq x y⟩]])

#guard match sharedLeaves.run {} with
  | .ok (.agg [.s ⟨_, .var 3 8⟩, .agg [.s ⟨_, .lit 8 7⟩,
      .s ⟨_, .cmp .eq (.var 4 1) (.lit 1 1)⟩]], st) =>
    st.eff.size == 1 && st.defs.any fun d =>
      d.next == 5 && d.list.length == 2 && FromCore.wellScoped 3 d.next d.list
  | _ => false
