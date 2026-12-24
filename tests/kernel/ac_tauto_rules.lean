import Clever.Kernel.Kernel

/-! Hand-built proof objects for the `ac`, `tauto`, `contra` and `simp` rules
(`Clever/Kernel/AC.lean`, `Tauto.lean`, `Simp.lean`): the kernel accepts the right ones and
refuses every wrong one, whatever the tactics would have built. Run by
tests/kernel/ac_tauto_cex.sh; every `#guard` must hold. -/

open Clever.Kernel

def x : Tm (.bv 32) := .var 0 32
def y : Tm (.bv 32) := .var 1 32
def z : Tm (.bv 32) := .var 2 32
def add (a b : Tm (.bv 32)) : Tm (.bv 32) := .bin .add a b
def xor (a b : Tm (.bv 32)) : Tm (.bv 32) := .bin .xor a b
def sub (a b : Tm (.bv 32)) : Tm (.bv 32) := .bin .sub a b
def eq (a b : Tm (.bv 32)) : Tm .bool := .cmp .eq a b
def lt (a b : Tm (.bv 32)) : Tm .bool := .cmp .ult a b
/-- `100 / x`, trapping at `x = 0` (the checked division of Core). -/
def inv : Tm (.bv 32) := .assert (.bnot (eq x (.lit 32 0))) (.bin .udiv (.lit 32 100) x)

def ok (c : Tm .bool) (p : Proof) : Bool := (checkLaw [] c p).isOk

-- ac: accepted up to associativity and commutativity
#guard ok (eq (add (add x y) z) (add z (add y x))) (.ac (eq (add (add x y) z) (add z (add y x))))
-- ac: subtraction is not commutative
#guard !ok (eq (sub x y) (sub y x)) (.ac (eq (sub x y) (sub y x)))
-- ac: two different operators do not associate
#guard !ok (eq (xor (add x y) z) (add x (xor y z))) (.ac (eq (xor (add x y) z) (add x (xor y z))))
-- ac: a trapping side is refused even when both sides are the same term
#guard !ok (eq inv inv) (.ac (eq inv inv))
-- ac: the proof must be of the claim
#guard !ok (eq x y) (.ac (eq (add x y) (add y x)))

-- tauto: excluded middle over an atom, De Morgan
#guard ok (.bor (lt x y) (.bnot (lt x y))) (.tauto (.bor (lt x y) (.bnot (lt x y))))
#guard ok (.beq (.bnot (.band (lt x y) (lt y z))) (.bor (.bnot (lt x y)) (.bnot (lt y z))))
  (.tauto (.beq (.bnot (.band (lt x y) (lt y z))) (.bor (.bnot (lt x y)) (.bnot (lt y z)))))
-- tauto: not a tautology (true in the model needs arithmetic, not logic)
#guard !ok (.bor (lt x y) (lt y x)) (.tauto (.bor (lt x y) (lt y x)))
-- tauto: `p || !p` whose atom traps is no law
#guard !ok (.bor (eq inv x) (.bnot (eq inv x))) (.tauto (.bor (eq inv x) (.bnot (eq inv x))))
-- tauto: `false`
#guard !ok (.blit false) (.tauto (.blit false))

-- contra: from a proof of `!(!C) || false`, `C`
#guard ok (.bor (lt x y) (.bnot (lt x y)))
  (.contra (.bor (lt x y) (.bnot (lt x y))) (.tauto (contraGoal (.bor (lt x y) (.bnot (lt x y))))))
-- contra: the premise must be exactly the contradiction goal of `C`
#guard !ok (lt x y) (.contra (lt x y) (.tauto (.bor (lt x y) (.bnot (lt x y)))))
#guard !ok (lt x y) (.contra (lt x y) (.refl 32 x))

-- simp: `x ^ x == 0` simplifies to `true`
#guard simpNorm (eq (xor x x) (.lit 32 0)) == .blit true
#guard ok (eq (xor x x) (.lit 32 0)) (.simp (eq (xor x x) (.lit 32 0)) (.eval (.blit true)))
-- simp: `x ^ x == x` does not
#guard !ok (eq (xor x x) x) (.simp (eq (xor x x) x) (.eval (.blit true)))
-- simp: `inv & 0 == 0` keeps the trap: the rule needs an operand that cannot trap
#guard simpNorm (eq (.bin .and inv (.lit 32 0)) (.lit 32 0)) != .blit true
#guard !ok (eq (.bin .and inv (.lit 32 0)) (.lit 32 0))
  (.simp (eq (.bin .and inv (.lit 32 0)) (.lit 32 0)) (.eval (.blit true)))
-- simp: `false && inv` is `false` (lazy: `inv` never runs), `inv == inv` is not `true`
#guard simpNorm (.band (.blit false) (eq inv x)) == .blit false
#guard simpNorm (eq inv inv) != .blit true
-- simp: the proof must be of the simplified claim
#guard !ok (eq (xor x x) (.lit 32 0)) (.simp (eq (xor x x) (.lit 32 0)) (.refl 32 x))
