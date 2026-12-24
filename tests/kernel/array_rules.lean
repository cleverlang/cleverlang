import Clever.Kernel.Rec.Sound

/-! The data kernel's array theory (`Clever/Kernel/Rec/Array.lean`): proof objects handed to
it directly. Every correct use of a read-over-write law and of extensionality is accepted;
every wrong one (another law's claim, a missing or wrong premise, functions that are not the
translation's, writes over two different arrays) is refused. Run by tests/kernel/run.sh (no
output allowed). The signature is the translation's `$len`, `$get` and `$set` over a list of
bytes. -/

open Clever.Kernel.Rec

namespace ArrayRulesTest

def listT : Ty := .data 0
def u8 : Ty := .bv 8
def u64 : Ty := .bv 64

def S : Sig := {
  datas := [[.unit, .pair u8 listT]]
  fns := [
    { arg := listT, ret := u64, body := Arr.lenBody 0 },
    { arg := .pair listT u64, ret := u8, body := Arr.getBody 1 u8 },
    { arg := .pair listT (.pair u64 u8), ret := listT, body := Arr.setBody 2 0 }] }

def h : ArrH := { d := 0, E := u8, g := 1, s := 2, l := 0 }

def ok? (Γ : List Ty) (H : List Tm) (c : Tm) (p : Proof) : Bool :=
  checkLaw S [] { tys := Γ, hyps := H, claim := c } p

def a : Tm := .var 0
def i : Tm := .var 1
def j : Tm := .var 2
def x : Tm := .var 3
def y : Tm := .var 4
def sd : Proof := .simpleDef
/-- variables: `a : list`, `i j : U64`, `x y : U8` -/
def Γ : List Ty := [listT, u64, u64, u8, u8]

#guard S.ok
#guard h.ok S
-- functions that are not the translation's are refused: swapped roles, another body
#guard !({ h with g := 2, s := 1 } : ArrH).ok S
#guard !({ h with E := .bv 16 } : ArrH).ok S
def badGet : Fn := { arg := .pair listT u64, ret := u8, body := Arr.head (.op1 .fst (.var 0)) }
def S' : Sig := { S with fns := S.fns.set 1 badGet }
#guard !(h.ok S')

/-! ### `inb`: `i < len(a)` ⇒ `a[i]` evaluates -/

#guard ok? Γ [h.inBounds a i] (Tm.defined (h.get a i)) (.arr h .inb [a, i] [sd, sd] [.hyp 0])
-- without the bound: refused
#guard !ok? Γ [] (Tm.defined (h.get a i)) (.arr h .inb [a, i] [sd, sd] [.hyp 0])
-- `<=` is not enough
#guard !ok? Γ [.op2 (.cmp .ule) i (h.len a)] (Tm.defined (h.get a i)) (.arr h .inb [a, i] [sd, sd] [.hyp 0])

/-! ### `rowSame`: `set(a, i, v)[i] == v` -/

def Hi : List Tm := [Tm.defined (h.get a i)]
#guard ok? Γ Hi (.eq (h.get (h.set a i x) i) x) (.arr h .rowSame [a, i, x] [sd, sd, sd] [.hyp 0])
-- the read at another index is not the written value
#guard !ok? Γ Hi (.eq (h.get (h.set a i x) j) x) (.arr h .rowSame [a, i, x] [sd, sd, sd] [.hyp 0])
-- the instance must be the claim exactly
#guard !ok? Γ Hi (.eq (h.get (h.set a i x) i) y) (.arr h .rowSame [a, i, x] [sd, sd, sd] [.hyp 0])
-- the premise is needed (out of bounds, `set` traps)
#guard !ok? Γ [] (.eq (h.get (h.set a i x) i) x) (.arr h .rowSame [a, i, x] [sd, sd, sd] [])
#guard !ok? Γ [] (.eq (h.get (h.set a i x) i) x) (.arr h .rowSame [a, i, x] [sd, sd, sd] [.hyp 0])
-- arguments of the wrong type are refused (a byte as the index)
#guard !ok? Γ Hi (.eq (h.get (h.set a x x) x) x) (.arr h .rowSame [a, x, x] [sd, sd, sd] [.hyp 0])

/-! ### `rowOther`: `i != j` ⇒ `set(a, i, v)[j] == a[j]` -/

def Hij : List Tm := [Tm.defined (h.get a i), Tm.defined (h.get a j), wordNe i j]
#guard ok? Γ Hij (.eq (h.get (h.set a i x) j) (h.get a j))
  (.arr h .rowOther [a, i, j, x] [sd, sd, sd, sd] [.hyp 0, .hyp 1, .hyp 2])
-- without `i != j`: refused (the premise proved is another one)
#guard !ok? Γ (Hij.take 2) (.eq (h.get (h.set a i x) j) (h.get a j))
  (.arr h .rowOther [a, i, j, x] [sd, sd, sd, sd] [.hyp 0, .hyp 1, .hyp 1])
-- aliasing: with `i == j` as the "disequality" the law does not apply
#guard !ok? Γ [Tm.defined (h.get a i), Tm.defined (h.get a j), .op2 (.cmp .eq) i j]
  (.eq (h.get (h.set a i x) j) (h.get a j))
  (.arr h .rowOther [a, i, j, x] [sd, sd, sd, sd] [.hyp 0, .hyp 1, .hyp 2])

/-! ### `setLen`, `setDef` -/

#guard ok? Γ Hi (.eq (h.len (h.set a i x)) (h.len a)) (.arr h .setLen [a, i, x] [sd, sd, sd] [.hyp 0])
#guard !ok? Γ Hi (.eq (h.len (h.set a i x)) (h.len (h.set a i y)))
  (.arr h .setLen [a, i, x] [sd, sd, sd] [.hyp 0])
#guard ok? Γ Hi (Tm.defined (h.set a i x)) (.arr h .setDef [a, i, x] [sd, sd, sd] [.hyp 0])
#guard !ok? Γ [] (Tm.defined (h.set a i x)) (.arr h .setDef [a, i, x] [sd, sd, sd] [])

/-! ### `ext` -/

/-- `z`, the new index variable of the element goal -/
def z : Tm := .var 5

-- a write chain is equal to itself through its elements
def sAx : Tm := h.set a i x
def pSet : Proof := .arr h .setDef [a, i, x] [sd, sd, sd] [.hyp 0]
#guard ok? Γ Hi (.eq a a) (.ext h sd sd (.hyp 1))
-- writes over two different arrays are refused (`b` is another list)
#guard !ok? (Γ ++ [listT]) Hi (.eq a (.var 5)) (.ext h sd sd (.hyp 1))
-- the element goal must be proved: `a[z] == set(a, i, x)[z]` does not follow from `a[z]` evaluating
#guard !ok? Γ Hi (.eq a sAx) (.ext h sd pSet (.hyp 1))
-- overwriting: `set(set(a, i, x), i, y) == set(a, i, y)`, the element goal by cases on `i == z`
def sAxy : Tm := h.set sAx i y
def sAy : Tm := h.set a i y
/-- `set(a, i, x)[i]` evaluates (from `rowSame`). -/
def pGetSAx : Proof :=
  .defSub (.eq (.var 9) x) 9 (.arr h .rowSame [a, i, x] [sd, sd, sd] [.hyp 0])
def pSAxy : Proof := .arr h .setDef [sAx, i, y] [pSet, sd, sd] [pGetSAx]
def pSAy : Proof := .arr h .setDef [a, i, y] [sd, sd, sd] [.hyp 0]
-- element goal: hyps `a[i]` evaluates (0), `a[z]` evaluates (1); claim
-- `set(set(a, i, x), i, y)[z] == set(a, i, y)[z]`, by cases on `i == z`:
--   equal: both reads are `y` (rewrite `z` to `i`, `rowSame` twice);
--   not: both reads are `a[z]` (`rowOther` twice, the first through `set(a, i, x)[z] == a[z]`)
def eqIZ : Tm := .op2 (.cmp .eq) i z
def lhs (t : Tm) : Tm := h.get sAxy t
def rhs (t : Tm) : Tm := h.get sAy t
-- (the case `i == z` needs a word certificate for `.eq i z`: tests/kernel/array_grind.lean
-- runs `grind`, solver included, on whole `ext` goals.)
-- not-equal case only, as a closed check of the element reasoning without the solver:
def HneZ : List Tm := [Tm.defined (h.get a i), Tm.defined (h.get a z), wordNe i z]
def Γz : List Ty := Γ ++ [u64]
def pRowOtherSAx : Proof :=  -- set(a, i, x)[z] == a[z]
  .arr h .rowOther [a, i, z, x] [sd, sd, sd, sd] [.hyp 0, .hyp 1, .hyp 2]
def pGetSAxZ : Proof := .defSub (.eq (.var 9) (h.get a z)) 9 pRowOtherSAx
def pGetSAxI : Proof := pGetSAx
-- set(set(a,i,x),i,y)[z] == set(a,i,x)[z]
def pOuter : Proof :=
  .arr h .rowOther [sAx, i, z, y] [pSet, sd, sd, sd] [pGetSAxI, pGetSAxZ, .hyp 2]
-- set(a,i,y)[z] == a[z]
def pRight : Proof :=
  .arr h .rowOther [a, i, z, y] [sd, sd, sd, sd] [.hyp 0, .hyp 1, .hyp 2]
#guard ok? Γz HneZ (.eq (lhs z) (h.get sAx z)) pOuter
#guard ok? Γz HneZ (.eq (rhs z) (h.get a z)) pRight
-- the same with the disequality missing is refused
#guard !ok? Γz (HneZ.take 2) (.eq (rhs z) (h.get a z)) pRight

end ArrayRulesTest
