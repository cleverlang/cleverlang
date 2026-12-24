import Clever.Kernel.Rec.Typing

/-!
# Clever.Kernel.Rec.Array — the array theory of the data kernel (definitions)

Arrays, slices and `Buf<T>` are lists in the data kernel (`Clever/Kernel/Rec/FromCore.lean`,
"Sequences"): the datatype `[Nil, Cons(E, list)]` and three recursive functions of the
signature, `$len`, `$get` and `$set`, that walk the list. Proving a fact about one read after
one write by induction over the list, every time, is what made array proofs long. This file
gives the kernel the **read-over-write theory** of those functions instead, as five built-in
laws and one rule, each proved once in Lean (`Clever/Kernel/Rec/ArraySound.lean`):

* `inb`      — `i < len(a)` ⇒ `a[i]` evaluates;
* `setDef`   — `a[i]` evaluates ⇒ `set(a, i, v)` evaluates;
* `setLen`   — `a[i]` evaluates ⇒ `len(set(a, i, v)) == len(a)`;
* `rowSame`  — `a[i]` evaluates ⇒ `set(a, i, v)[i] == v`;
* `rowOther` — `a[i]`, `a[j]` evaluate and `!(i == j)` ⇒ `set(a, i, v)[j] == a[j]`;
* `ext` (a rule, `Proof.ext`) — two chains of writes over one base array are equal when they
  are equal at every index where the base can be read.

The kernel trusts nothing about the signature's functions: `ArrH.ok` checks that the three
functions named by a certificate have, node for node, the bodies below (the ones the
translation makes), and that the datatype is a list of the element type. A certificate naming
any other function is refused.

Why `ext` is about chains of writes over one base: the length of a list is a 64-bit word that
wraps, and the model has lists longer than `2^64` elements; two lists that agree at every
64-bit index can still differ there. Writes never reach an element at or past `2^64`, so two
chains of writes over the same base agree there, and the rule is sound for them (and those
are the equalities data-structure proofs need: commuting writes, a write of what is there,
a write over a write).
-/

namespace Clever.Kernel.Rec
namespace Arr

def v0 : Tm := .var 0
def u64 (n : Nat) : Tm := .bvLit 64 n
def isNil (xs : Tm) : Tm := .op1 (.isTag 0) xs
def head (xs : Tm) : Tm := .op1 .fst (.op1 (.untag 1) xs)
def tail (xs : Tm) : Tm := .op1 .snd (.op1 (.untag 1) xs)
def pr (a b : Tm) : Tm := .op2 .pair a b
def cons (d : Nat) (h t : Tm) : Tm := .op1 (.tag d 1) (.op2 .pair h t)

/-- The body of `$len` (function `me`), as `FromCore.lenFn` makes it. -/
def lenBody (me : Nat) : Tm :=
  .ite (isNil v0) (u64 0) (.op2 (.bin .add) (.call me (tail v0)) (u64 1))

/-- The body of `$get` (function `me`, elements of type `E`), as `FromCore.getFn` makes it. -/
def getBody (me : Nat) (E : Ty) : Tm :=
  .ite (isNil (.op1 .fst v0)) (.trap E)
    (.ite (.eq (.op1 .snd v0) (u64 0)) (head (.op1 .fst v0))
      (.call me (pr (tail (.op1 .fst v0)) (.op2 (.bin .sub) (.op1 .snd v0) (u64 1)))))

/-- The body of `$set` (function `me`, list datatype `d`), as `FromCore.setFn` makes it. -/
def setBody (me d : Nat) : Tm :=
  .ite (isNil (.op1 .fst v0)) (.trap (.data d))
    (.ite (.eq (.op1 .fst (.op1 .snd v0)) (u64 0))
      (cons d (.op1 .snd (.op1 .snd v0)) (tail (.op1 .fst v0)))
      (cons d (head (.op1 .fst v0))
        (.call me (pr (tail (.op1 .fst v0))
          (pr (.op2 (.bin .sub) (.op1 .fst (.op1 .snd v0)) (u64 1)) (.op1 .snd (.op1 .snd v0)))))))

end Arr

/-- The array functions of one list datatype, named by a certificate. -/
structure ArrH where
  /-- the list datatype `[Nil, Cons(E, list)]` -/
  d : Nat
  /-- the element type -/
  E : Ty
  /-- `$get`, `$set` and `$len` -/
  g : Nat
  s : Nat
  l : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The functions are the translation's `$get`, `$set` and `$len` for datatype `d`, and `d`
is a list of `E`. -/
def ArrH.ok (S : Sig) (h : ArrH) : Bool :=
  decide ((S.fns[h.g]?).map (·.body) = some (Arr.getBody h.g h.E)) &&
  decide ((S.fns[h.s]?).map (·.body) = some (Arr.setBody h.s h.d)) &&
  decide ((S.fns[h.l]?).map (·.body) = some (Arr.lenBody h.l)) &&
  decide (S.datas[h.d]? = some [.unit, .pair h.E (.data h.d)])

def ArrH.get (h : ArrH) (a i : Tm) : Tm := .call h.g (Arr.pr a i)
def ArrH.set (h : ArrH) (a i v : Tm) : Tm := .call h.s (Arr.pr a (Arr.pr i v))
def ArrH.len (h : ArrH) (a : Tm) : Tm := .call h.l a

/-- The built-in laws. -/
inductive ArrRule where
  | inb
  | setDef
  | setLen
  | rowSame
  | rowOther
  deriving DecidableEq, Repr, Inhabited

/-- `i < len(a)`. -/
def ArrH.inBounds (h : ArrH) (a i : Tm) : Tm := .op2 (.cmp .ult) i (h.len a)
/-- `!(i == j)` on words. -/
def wordNe (i j : Tm) : Tm := .op1 .bnot (.op2 (.cmp .eq) i j)

/-- The variable types of a built-in law: `a : list`, `i (, j) : U64`, `v : E`. -/
def ArrRule.tys (h : ArrH) : ArrRule → List Ty
  | .inb => [.data h.d, .bv 64]
  | .setDef | .setLen | .rowSame => [.data h.d, .bv 64, h.E]
  | .rowOther => [.data h.d, .bv 64, .bv 64, h.E]

/-- The hypotheses of a built-in law (over its variables `0, 1, ..`). -/
def ArrRule.hyps (h : ArrH) : ArrRule → List Tm
  | .inb => [h.inBounds (.var 0) (.var 1)]
  | .setDef | .setLen | .rowSame => [Tm.defined (h.get (.var 0) (.var 1))]
  | .rowOther =>
    [Tm.defined (h.get (.var 0) (.var 1)), Tm.defined (h.get (.var 0) (.var 2)),
     wordNe (.var 1) (.var 2)]

/-- The claim of a built-in law. -/
def ArrRule.claim (h : ArrH) : ArrRule → Tm
  | .inb => Tm.defined (h.get (.var 0) (.var 1))
  | .setDef => Tm.defined (h.set (.var 0) (.var 1) (.var 2))
  | .setLen => .eq (h.len (h.set (.var 0) (.var 1) (.var 2))) (h.len (.var 0))
  | .rowSame => .eq (h.get (h.set (.var 0) (.var 1) (.var 2)) (.var 1)) (.var 2)
  | .rowOther => .eq (h.get (h.set (.var 0) (.var 1) (.var 3)) (.var 2)) (h.get (.var 0) (.var 2))

/-- The array a chain of writes `set(set(..base.., i, v), j, w)` starts from. -/
def setBase (s : Nat) : Tm → Tm
  | .call f (.op2 .pair x (.op2 .pair i v)) =>
    if f = s then setBase s x else .call f (.op2 .pair x (.op2 .pair i v))
  | t => t

theorem setBase_varBound (s : Nat) (t : Tm) : (setBase s t).varBound ≤ t.varBound := by
  fun_induction setBase s t
  all_goals (try simp only [Tm.varBound] at *)
  all_goals omega

/-- The `ext` rule's subgoal: at a new index variable `z` (number `n`) where the base can be
read, the two arrays have the same element. -/
def extElemClaim (h : ArrH) (a b : Tm) (n : Nat) : Tm := .eq (h.get a (.var n)) (h.get b (.var n))
def extElemHyp (h : ArrH) (a : Tm) (n : Nat) : Tm := Tm.defined (h.get (setBase h.s a) (.var n))

end Clever.Kernel.Rec
