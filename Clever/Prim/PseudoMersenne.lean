import Std

/-!
Weak reduction modulo `n - c` for `n = 2^256`. The word modulus is `w = 2^64`.
Multiplication uses three folds. Add and subtract specialize the last fold to the
low word, which is sufficient for the public contract `0 < c < 2^40`. All formulas
also define a total result outside that contract.
-/

namespace Clever.PseudoMersenne

def fold (n c x : Nat) : Nat := x % n + c * (x / n)

def reduce (n c x : Nat) : Nat := fold n c (fold n c (fold n c x))

def add (w n a b c : Nat) : Nat :=
  let t := fold n c (a + b)
  let lo := t % n
  let k := c * (t / n)
  lo - lo % w + (lo % w + k) % w

def sub (w n a b c : Nat) : Nat :=
  let r := (a + n - b) % n
  let k := if a < b then c else 0
  let lo := (r + n - k) % n
  let k' := if r < k then c else 0
  lo - lo % w + (lo % w + w - k') % w

def half (n a c : Nat) : Nat := (a + (a % 2) * (n - c)) / 2

def sqrN (n a c count : Nat) : Nat :=
  Nat.repeat (fun x => reduce n c (x * x)) count a

end Clever.PseudoMersenne
