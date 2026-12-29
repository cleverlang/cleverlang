import Clever.Backend.LeanModel

/-!
# Tests for `Clever.Backend.LeanModel`

Not part of the main pipeline (imported by nothing). Run from the repo root:

```
lake env lean Clever/Tests/LeanModel.lean        # emits tests/leanmodel/*.lean, runs #guards
tests/leanmodel/check.sh                          # the above + checks every emitted model
```

Programs are hand-built Core (the frontend is developed in parallel). Each emitted model gets
`#guard` lines (built with `emitGuardCall`) whose expected strings are the `clever run` outputs
computed by hand from the interpreter semantics, plus laws proven with `decide`, `bv_decide`,
`simp` and `omega`. A Lean proof text starts with `lean:` (SPEC-v3 §9.3); any other text is a script
of Clever's kernel, which the model states as an axiom.
-/

namespace Clever.Tests.LeanModel

open Clever.Core
open Clever.Backend.LeanModel

/-! ## Core construction helpers -/

def u8 := Ty.u8
def u32 := Ty.u32
def u64 := Ty.u64
def u128 := Ty.u128
def arr (t : Ty) (n : Nat) : Ty := .array t n

def var (n : String) (t : Ty := u64) (m : BorrowMode := .own) : Expr := .var t n m
def lit (n : Nat) (t : Ty := u64) : Expr := .lit t n
def bin (op : BinOp) (l r : Expr) : Expr :=
  .binary (if op.isComparison then .bool else l.ty) {} op l r
def andE (l r : Expr) : Expr := .binary .bool {} .and l r
def call (t : Ty) (f : String) (args : List CallArg) : Expr := .call t {} f args
def idx (a : Expr) (i : Expr) (checked : Bool := true) : Expr :=
  match a.ty with
  | .array e _ => .index e {} a i checked
  | _ => .index .unit {} a i checked
def pvar (n : String) (t : Ty) (m : BorrowMode := .own) : Place := .var t n m
def pidx (p : Place) (i : Expr) (checked : Bool := true) : Place :=
  match p.ty with
  | .array e _ => .index e {} p i checked
  | _ => .index .unit {} p i checked
def letS (n : String) (t : Ty) (init : Expr) (mutable := false) : Stmt := .let {} n t mutable init
def assign (p : Place) (v : Expr) : Stmt := .assign {} p v
def forS (v : String) (w : Width) (lo hi : Expr) (body : List Stmt) : Stmt :=
  .forRange {} v w lo hi body
def ret (e : Expr) : Stmt := .ret {} e
def exprS (e : Expr) : Stmt := .expr {} e
def block (t : Ty) (ss : List Stmt) (r : Expr) : Expr := .block t ss r
def ite (t : Ty) (c a b : Expr) : Expr := .ite t c a b
def param (n : String) (t : Ty) (m : BorrowMode := .own) : Param := { name := n, ty := t, mode := m }
def func (n : String) (ps : List Param) (r : Ty) (body : Expr) (export_ := false) : Func :=
  { name := n, params := ps, ret := r, body := some body, isExport := export_ }
def law (n : String) (ps : List Param) (claim : Expr) (proof : Option String) : Law :=
  { name := n, params := ps, claim, proof }
def cast (t : Ty) (k : CastKind) (e : Expr) : Expr := .cast t k e
def uintV (w : Width) (n : Nat) : Value := .uint w n
def arrV (t : Ty) (xs : List Nat) : Value :=
  .array t (xs.map fun n => match t with | .uint w => .uint w n | _ => .unit)

def maxU64 : Nat := 2 ^ 64 - 1

/-! ## Program 1: Goldilocks-style scalar code, checked arithmetic, laws -/

def P : Nat := 2 ^ 64 - 2 ^ 32 + 1

/-- `fun canonical(x: U64): U64 = if (x >= P) x -% P else x` -/
def gCanonical : Func :=
  func "canonical" [param "x" u64] u64
    (ite u64 (bin .uge (var "x") (.const u64 "P")) (bin .subWrap (var "x") (.const u64 "P")) (var "x"))

/-- `fun addMod(a: U64, b: U64): U64` — Goldilocks addition, all wrapping, with an
`unreachable` tail exercising early returns. -/
def gAddMod : Func :=
  func "addMod" [param "a" u64, param "b" u64] u64
    (block u64 [
      letS "s" u64 (bin .addWrap (var "a") (var "b")),
      -- overflow: s < a  ⇒ s + (2^32 - 1) (wraps to the right value)
      exprS (ite .unit (bin .ult (var "s") (var "a"))
        (block .unit [ret (call u64 "canonical" [.val (bin .addWrap (var "s") (lit 0xFFFFFFFF))])] (.unit .unit))
        (block .unit [] (.unit .unit))),
      ret (call u64 "canonical" [.val (var "s")])
    ] (.unreachable u64))

/-- `fun mulParts(a: U64, b: U64): U64 = mulHi(a, b) ^ (a *% b)` -/
def gMulParts : Func :=
  func "mulParts" [param "a" u64, param "b" u64] u64
    (bin .bxor (.intrinsic u64 .mulHi [var "a", var "b"]) (bin .mulWrap (var "a") (var "b")))

/-- `fun addChk(a: U64, b: U64): U64 = a + b` (checked) -/
def gAddChk : Func :=
  func "addChk" [param "a" u64, param "b" u64] u64 (bin .addChecked (var "a") (var "b"))

/-- `fun subChk(a: U32, b: U32): U32 = a - b` -/
def gSubChk : Func :=
  func "subChk" [param "a" u32, param "b" u32] u32 (bin .subChecked (var "a" u32) (var "b" u32))

/-- `fun mulChk(a: U8, b: U8): U8 = a * b` -/
def gMulChk : Func :=
  func "mulChk" [param "a" u8, param "b" u8] u8 (bin .mulChecked (var "a" u8) (var "b" u8))

/-- `fun div(a: U64, b: U64): U64 = a / b` -/
def gDiv : Func := func "div" [param "a" u64, param "b" u64] u64 (bin .udivChecked (var "a") (var "b"))

/-- `fun rem(a: U64, b: U64): U64 = a % b` -/
def gRem : Func := func "rem" [param "a" u64, param "b" u64] u64 (bin .uremChecked (var "a") (var "b"))

/-- `fun shl(a: U32, b: U32): U32 = a << b` -/
def gShl : Func := func "shl" [param "a" u32, param "b" u32] u32 (bin .shlChecked (var "a" u32) (var "b" u32))

/-- `fun safeDiv(a: U64, b: U64): Bool = b != 0 && a / b > 1` (short-circuit: no trap). -/
def gSafeDiv : Func :=
  func "safeDiv" [param "a" u64, param "b" u64] .bool
    (andE (bin .ne (var "b") (lit 0)) (bin .ugt (bin .udivChecked (var "a") (var "b")) (lit 1)))

/-- `fun neg(x: U64): U64 = -x` ⇒ `0 - x` (checked). -/
def gNeg : Func := func "neg" [param "x" u64] u64 (bin .subChecked (lit 0) (var "x"))

/-- `fun rot(x: U32, k: U32): U32 = rotl(x, k) ^ rotr(x, k)` -/
def gRot : Func :=
  func "rot" [param "x" u32, param "k" u32] u32
    (bin .bxor (.intrinsic u32 .rotl [var "x" u32, var "k" u32]) (.intrinsic u32 .rotr [var "x" u32, var "k" u32]))

/-- `fun sel(c: Bool, x: U16): U16 = when { c -> x  else -> c.toU16() +% ~x }` -/
def gSel : Func :=
  func "sel" [param "c" .bool, param "x" Ty.u16] Ty.u16
    (ite Ty.u16 (var "c" .bool) (var "x" Ty.u16)
      (bin .addWrap (cast Ty.u16 .boolToUInt (var "c" .bool)) (.unary Ty.u16 .bnot (var "x" Ty.u16))))

def goldProg : Program := {
  consts := [{ name := "P", ty := u64, init := lit P, value := .uint .w64 P }]
  funcs := [gAddMod, gCanonical, gMulParts, gAddChk, gSubChk, gMulChk, gDiv, gRem, gShl,
            gSafeDiv, gNeg, gRot, gSel]
  laws := [
    law "canonical_lt" [param "x" u64]
      (bin .ult (call u64 "canonical" [.val (var "x")]) (.const u64 "P"))
      (some "lean: simp [canonical, P]\n    bv_decide"),
    law "addMod_comm" [param "a" u64, param "b" u64]
      (bin .eq (call u64 "addMod" [.val (var "a"), .val (var "b")])
               (call u64 "addMod" [.val (var "b"), .val (var "a")]))
      (some "lean: simp [addMod, canonical, P]\n  bv_decide"),
    law "addMod_example" []
      (bin .eq (call u64 "addMod" [.val (lit (P - 1)), .val (lit 5)]) (lit 4))
      (some "lean: decide"),
    -- the claim traps for some inputs (checked add) — stated over Except
    law "addChk_ge" [param "a" u32, param "b" u32]
      (bin .uge (call u64 "addChk" [.val (cast u64 .zext (var "a" u32)), .val (cast u64 .zext (var "b" u32))])
                (cast u64 .zext (var "a" u32)))
      (some "lean: intro a b\n  simp [addChk]\n  split <;> simp <;> bv_decide"),
    law "zext_lt" [param "x" u32]
      (bin .ult (cast u64 .zext (var "x" u32)) (lit 4294967296))
      (some "lean: intro x\n  simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt32.toNat_toUInt64]\n  have := x.toNat_lt\n  simp only [UInt64.reduceToNat]\n  omega"),
    law "safeDiv_zero" [param "a" u64]
      (bin .eq (call .bool "safeDiv" [.val (var "a"), .val (lit 0)]) (.boolLit .bool false))
      (some "lean: simp [safeDiv]"),
    law "rot_zero" [param "x" u32]
      (bin .eq (call u32 "rot" [.val (var "x" u32), .val (lit 0 u32)]) (lit 0 u32))
      (some "lean: simp only [rot, U32.rotl, U32.rotr]\n  bv_decide"),
    law "mulParts_one" [param "a" u64]
      (bin .eq (call u64 "mulParts" [.val (var "a"), .val (lit 1)]) (var "a"))
      (some "lean: simp only [mulParts, U64.mulHi]\n  bv_decide"),
    law "unproved_assoc" [param "a" u64, param "b" u64, param "c" u64]
      (bin .eq (call u64 "addMod" [.val (call u64 "addMod" [.val (var "a"), .val (var "b")]), .val (var "c")])
               (call u64 "addMod" [.val (var "a"), .val (call u64 "addMod" [.val (var "b"), .val (var "c")])]))
      none
  ]
}

/-- (function, arguments, expected `clever run` output) -/
def goldCalls : List (String × List Value × String) := [
  ("canonical", [uintV .w64 P], "0"),
  ("canonical", [uintV .w64 5], "5"),
  ("addMod", [uintV .w64 (P - 1), uintV .w64 5], "4"),
  ("addMod", [uintV .w64 (P - 1), uintV .w64 (P - 1)], toString (P - 2)),
  ("addMod", [uintV .w64 3, uintV .w64 4], "7"),
  ("mulParts", [uintV .w64 maxU64, uintV .w64 maxU64],
     toString (((maxU64 * maxU64) / 2 ^ 64) ^^^ ((maxU64 * maxU64) % 2 ^ 64))),
  ("addChk", [uintV .w64 maxU64, uintV .w64 1], "trap: overflow"),
  ("addChk", [uintV .w64 (maxU64 - 1), uintV .w64 1], toString maxU64),
  ("subChk", [uintV .w32 1, uintV .w32 2], "trap: overflow"),
  ("subChk", [uintV .w32 2, uintV .w32 2], "0"),
  ("mulChk", [uintV .w8 16, uintV .w8 16], "trap: overflow"),
  ("mulChk", [uintV .w8 15, uintV .w8 17], "255"),
  ("div", [uintV .w64 7, uintV .w64 0], "trap: division by zero"),
  ("div", [uintV .w64 7, uintV .w64 2], "3"),
  ("rem", [uintV .w64 7, uintV .w64 0], "trap: division by zero"),
  ("rem", [uintV .w64 7, uintV .w64 4], "3"),
  ("shl", [uintV .w32 1, uintV .w32 32], "trap: shift amount out of range"),
  ("shl", [uintV .w32 1, uintV .w32 31], "2147483648"),
  ("safeDiv", [uintV .w64 7, uintV .w64 0], "false"),
  ("safeDiv", [uintV .w64 7, uintV .w64 2], "true"),
  ("neg", [uintV .w64 0], "0"),
  ("neg", [uintV .w64 1], "trap: overflow"),
  -- rotl(0x80000001, 33) = rotl by 1 = 0x00000003; rotr by 1 = 0xC0000000
  ("rot", [uintV .w32 0x80000001, uintV .w32 33], toString (0x00000003 ^^^ 0xC0000000)),
  ("rot", [uintV .w32 0x12345678, uintV .w32 0], "0"),
  ("sel", [.bool true, uintV .w16 9], "9"),
  ("sel", [.bool false, uintV .w16 9], toString (65535 - 9))
]

/-! ## Program 2: arrays, loops, `&mut`, early return, trap order -/

def a4 := arr u64 4

/-- `fun sum(a: &Array<U64, 4>): U64 { var acc = 0; for (i in 0 until 4) { acc = acc + a[i] }; acc }` -/
def aSum : Func :=
  func "sum" [param "a" a4 .ref] u64
    (block u64 [
      letS "acc" u64 (lit 0) true,
      forS "i" .w32 (lit 0 u32) (lit 4 u32) [
        assign (pvar "acc" u64) (bin .addChecked (var "acc") (idx (var "a" a4 .ref) (var "i" u32) false))
      ]
    ] (var "acc"))

/-- `fun bump(s: &mut Array<U64, 4>, k: U32) { for (i in 0 until 4) { s[i] = s[i] +% k.toU64() } }` -/
def aBump : Func :=
  func "bump" [param "s" a4 .refMut, param "k" u32] .unit
    (block .unit [
      forS "i" .w32 (lit 0 u32) (lit 4 u32) [
        assign (pidx (pvar "s" a4 .refMut) (var "i" u32) false)
          (bin .addWrap (idx (var "s" a4 .refMut) (var "i" u32) false) (cast u64 .zext (var "k" u32)))
      ]
    ] (.unit .unit))

/-- `fun setAt(s: &mut Array<U64, 4>, i: U64, v: U64): U64 { s[i] = v; v }` -/
def aSetAt : Func :=
  func "setAt" [param "s" a4 .refMut, param "i" u64, param "v" u64] u64
    (block u64 [assign (pidx (pvar "s" a4 .refMut) (var "i")) (var "v")] (var "v"))

/-- `fun find(a: &Array<U64, 4>, x: U64): U32 { for (i in 0 until 4) { if (a[i] == x) { return i } }; 4 }` -/
def aFind : Func :=
  func "find" [param "a" a4 .ref, param "x" u64] u32
    (block u32 [
      forS "i" .w32 (lit 0 u32) (lit 4 u32) [
        exprS (ite .unit (bin .eq (idx (var "a" a4 .ref) (var "i" u32) false) (var "x"))
          (block .unit [ret (var "i" u32)] (.unit .unit)) (block .unit [] (.unit .unit)))
      ]
    ] (lit 4 u32))

/-- `fun caller(k: U32, j: U64): U64 { var a = [1, 2, 3, 4]; bump(&mut a, k); val r = setAt(&mut a, j, 0); sum(&a) +% r }` -/
def aCaller : Func :=
  func "caller" [param "k" u32, param "j" u64] u64
    (block u64 [
      letS "a" a4 (.arrayLit a4 [lit 1, lit 2, lit 3, lit 4]) true,
      exprS (call .unit "bump" [.refMut (pvar "a" a4), .val (var "k" u32)]),
      letS "r" u64 (call u64 "setAt" [.refMut (pvar "a" a4), .val (var "j"), .val (lit 0)]),
      ] (bin .addWrap (call u64 "sum" [.ref (pvar "a" a4)]) (var "r")))

def m22 := arr (arr u8 2) 2

/-- `fun nested(m: &mut Array<Array<U8, 2>, 2>, i: U64, j: U64) { m[i][j] = m[j][i] + 1 }` -/
def aNested : Func :=
  func "nested" [param "m" m22 .refMut, param "i" u64, param "j" u64] .unit
    (block .unit [
      assign (pidx (pidx (pvar "m" m22 .refMut) (var "i")) (var "j"))
        (bin .addChecked (idx (idx (var "m" m22 .refMut) (var "j")) (var "i")) (lit 1 u8))
    ] (.unit .unit))

def a2 := arr u64 2

/-- `fun order(a: &mut Array<U64, 2>, i: U64, x: U64) { a[i] = x + 1 }` — the place traps first. -/
def aOrder : Func :=
  func "order" [param "a" a2 .refMut, param "i" u64, param "x" u64] .unit
    (block .unit [assign (pidx (pvar "a" a2 .refMut) (var "i")) (bin .addChecked (var "x") (lit 1))]
      (.unit .unit))

/-- `fun readMod(a: Array<U64, 4>, i: U64): U64 { var b = a; b[0] = 9; b[i] + a[i] }` (left
operand read before the right one's trap). -/
def aReadMod : Func :=
  func "readMod" [param "a" a4, param "i" u64] u64
    (block u64 [
      letS "b" a4 (var "a" a4) true,
      assign (pidx (pvar "b" a4) (lit 0) false) (lit 9)
    ] (bin .addChecked (idx (var "b" a4) (var "i")) (idx (var "a" a4) (var "i"))))

/-- `fun rep(x: U8): Array<U8, 3> = [x +% 1; 3]` -/
def aRep : Func :=
  func "rep" [param "x" u8] (arr u8 3) (.arrayRepeat (arr u8 3) (bin .addWrap (var "x" u8) (lit 1 u8)) 3)

/-- `fun swapSum(p: &mut Array<U64, 2>, q: &mut Array<U64, 2>): U64` — two `&mut` params:
swaps element 0 and returns the old sum (checked). -/
def aSwap : Func :=
  func "swapSum" [param "p" a2 .refMut, param "q" a2 .refMut] u64
    (block u64 [
      letS "t" u64 (idx (var "p" a2 .refMut) (lit 0) false),
      assign (pidx (pvar "p" a2 .refMut) (lit 0) false) (idx (var "q" a2 .refMut) (lit 0) false),
      assign (pidx (pvar "q" a2 .refMut) (lit 0) false) (var "t")
    ] (bin .addChecked (var "t") (idx (var "p" a2 .refMut) (lit 0) false)))

/-- `fun useSwap(): U64 { var x = [1, 2]; var y = [10, 20]; val s = swapSum(&mut x, &mut y); s +% x[0] *% 100 +% y[0] *% 10000 }` -/
def aUseSwap : Func :=
  func "useSwap" [] u64
    (block u64 [
      letS "x" a2 (.arrayLit a2 [lit 1, lit 2]) true,
      letS "y" a2 (.arrayLit a2 [lit 10, lit 20]) true,
      letS "s" u64 (call u64 "swapSum" [.refMut (pvar "x" a2), .refMut (pvar "y" a2)])
    ] (bin .addWrap (bin .addWrap (var "s") (bin .mulWrap (idx (var "x" a2) (lit 0) false) (lit 100)))
                     (bin .mulWrap (idx (var "y" a2) (lit 0) false) (lit 10000))))

/-- `fun countUp(n: U64): U64 { var c = 0; for (i in 3 until n) { c = c +% i }; c }` -/
def aCountUp : Func :=
  func "countUp" [param "n" u64] u64
    (block u64 [
      letS "c" u64 (lit 0) true,
      forS "i" .w64 (lit 3) (var "n") [assign (pvar "c" u64) (bin .addWrap (var "c") (var "i"))]
    ] (var "c"))

/-- `fun frz(): U64 { var x = 1; val r = x +% { x = 5; x }; r }` — the left operand is read
before the right one assigns `x` (so 1 + 5). -/
def aFrz : Func :=
  func "frz" [] u64
    (block u64 [
      letS "x" u64 (lit 1) true,
      letS "r" u64 (bin .addWrap (var "x") (block u64 [assign (pvar "x" u64) (lit 5)] (var "x")))
    ] (var "r"))

/-- `fun firstOver(a: &Array<U64, 4>, t: U64): U64 { var acc = 0; for (i in 0 until 4) {
acc = acc + a[i]; if (acc > t) { return i.toU64() } }; acc }` — trap and early return inside a
loop of a trapping function. -/
def aFirstOver : Func :=
  func "firstOver" [param "a" a4 .ref, param "t" u64] u64
    (block u64 [
      letS "acc" u64 (lit 0) true,
      forS "i" .w32 (lit 0 u32) (lit 4 u32) [
        assign (pvar "acc" u64) (bin .addChecked (var "acc") (idx (var "a" a4 .ref) (var "i" u32) false)),
        exprS (ite .unit (bin .ugt (var "acc") (var "t"))
          (block .unit [ret (cast u64 .zext (var "i" u32))] (.unit .unit)) (block .unit [] (.unit .unit)))
      ]
    ] (var "acc"))

/-- `fun sumTo(n: U64): U64 decreases n = if (n == 0) 0 else n +% sumTo(n -% 1)` — recursion
justified by a measure (SPEC-v3 §3.7), as `Core.Recursion.check` leaves it: `recGroup` set. -/
def aSumTo : Func :=
  { func "sumTo" [param "n" u64] u64
      (ite u64 (bin .eq (var "n") (lit 0)) (lit 0)
        (bin .addWrap (var "n") (call u64 "sumTo" [.val (bin .subWrap (var "n") (lit 1))])))
    with decreases := [var "n"], recGroup := ["sumTo"] }

def arrProg : Program := {
  funcs := [aSum, aBump, aSetAt, aFind, aCaller, aNested, aOrder, aReadMod, aRep, aSwap,
            aUseSwap, aCountUp, aFrz, aFirstOver, aSumTo]
  laws := [
    law "sum_example" [] (bin .eq (call u64 "sum" [.refTemp (.arrayLit a4 [lit 1, lit 2, lit 3, lit 4])]) (lit 10))
      (some "lean: decide"),
    law "caller_example" [] (bin .eq (call u64 "caller" [.val (lit 1 u32), .val (lit 1)]) (lit 11))
      (some "lean: decide"),
    law "find_example" [] (bin .eq (call u32 "find" [.refTemp (.arrayLit a4 [lit 5, lit 6, lit 7, lit 8]), .val (lit 7)]) (lit 2 u32))
      (some "lean: decide"),
    law "countUp_example" [] (bin .eq (call u64 "countUp" [.val (lit 6)]) (lit 12))
      (some "lean: rfl"),
    law "rep_example" [param "x" u8]
      (bin .eq (idx (call (arr u8 3) "rep" [.val (var "x" u8)]) (lit 2) false) (bin .addWrap (var "x" u8) (lit 1 u8)))
      (some "lean: simp [rep]"),
    law "block_claim" [param "x" u64]
      (bin .eq (block u64 [letS "y" u64 (bin .addWrap (var "x") (lit 1))] (bin .subWrap (var "y") (lit 1))) (var "x"))
      (some "lean: simp"),
    law "firstOver_example" []
      (bin .eq (call u64 "firstOver" [.refTemp (.arrayLit a4 [lit 1, lit 2, lit 3, lit 4]), .val (lit 2)]) (lit 1))
      (some "lean: decide")
  ]
}

def arrCalls : List (String × List Value × String) := [
  ("sum", [arrV u64 [1, 2, 3, 4]], "10"),
  ("sum", [arrV u64 [maxU64, 1, 0, 0]], "trap: overflow"),
  ("bump", [arrV u64 [1, 2, 3, maxU64], uintV .w32 2], "()\ns = [3, 4, 5, 1]"),
  ("setAt", [arrV u64 [1, 2, 3, 4], uintV .w64 3, uintV .w64 9], "9\ns = [1, 2, 3, 9]"),
  ("setAt", [arrV u64 [1, 2, 3, 4], uintV .w64 4, uintV .w64 9], "trap: index out of bounds"),
  ("find", [arrV u64 [5, 6, 7, 8], uintV .w64 8], "3"),
  ("find", [arrV u64 [5, 6, 7, 8], uintV .w64 9], "4"),
  -- a = [2, 3, 4, 5] then a[1] = 0 → sum 11, r = 0
  ("caller", [uintV .w32 1, uintV .w64 1], "11"),
  ("caller", [uintV .w32 1, uintV .w64 7], "trap: index out of bounds"),
  ("nested", [.array (arr u8 2) [arrV u8 [1, 2], arrV u8 [3, 4]], uintV .w64 0, uintV .w64 1],
     "()\nm = [[1, 4], [3, 4]]"),
  ("nested", [.array (arr u8 2) [arrV u8 [1, 2], arrV u8 [255, 4]], uintV .w64 0, uintV .w64 1],
     "trap: overflow"),
  ("nested", [.array (arr u8 2) [arrV u8 [1, 2], arrV u8 [255, 4]], uintV .w64 0, uintV .w64 2],
     "trap: index out of bounds"),
  ("order", [arrV u64 [0, 0], uintV .w64 5, uintV .w64 maxU64], "trap: index out of bounds"),
  ("order", [arrV u64 [0, 0], uintV .w64 1, uintV .w64 maxU64], "trap: overflow"),
  ("order", [arrV u64 [0, 0], uintV .w64 1, uintV .w64 41], "()\na = [0, 42]"),
  ("readMod", [arrV u64 [1, 2, 3, 4], uintV .w64 0], "10"),
  ("readMod", [arrV u64 [1, 2, 3, 4], uintV .w64 4], "trap: index out of bounds"),
  ("rep", [uintV .w8 255], "[0, 0, 0]"),
  ("swapSum", [arrV u64 [1, 2], arrV u64 [10, 20]], "11\np = [10, 2]\nq = [1, 20]"),
  ("useSwap", [], toString (11 + 10 * 100 + 1 * 10000)),
  ("countUp", [uintV .w64 6], "12"),
  ("countUp", [uintV .w64 2], "0"),
  ("frz", [], "6"),
  ("sumTo", [uintV .w64 0], "0"),
  ("sumTo", [uintV .w64 100], "5050"),
  ("firstOver", [arrV u64 [1, 2, 3, 4], uintV .w64 2], "1"),
  ("firstOver", [arrV u64 [1, 2, 3, 4], uintV .w64 100], "10"),
  ("firstOver", [arrV u64 [maxU64, 1, 0, 0], uintV .w64 maxU64], "trap: overflow")
]

/-! ## Program 3: records, U128, intrinsics, externs, names that need mangling -/

def pairTy := Ty.record "Pair"
def boxTy := Ty.record "Box"

/-- `fun split(x: U128): Pair = Pair(x.truncU64(), (x >> 64).truncU64())` -/
def rSplit : Func :=
  func "split" [param "x" u128] pairTy
    (.record pairTy "Pair" [cast u64 .trunc (var "x" u128),
      cast u64 .trunc (bin .lshrInRange (var "x" u128) (lit 64 u128))])

/-- `fun join(p: Pair): U128 = (p.hi.toU128() << 64) | p.lo.toU128()` -/
def rJoin : Func :=
  func "join" [param "p" pairTy] u128
    (bin .bor (bin .shlInRange (cast u128 .zext (.field u64 (var "p" pairTy) "Pair" "hi" 1)) (lit 64 u128))
      (cast u128 .zext (.field u64 (var "p" pairTy) "Pair" "lo" 0)))

/-- `fun wide(a: U64, b: U64): U128 = mulWide(a, b) + 1` (checked at 128 bits) -/
def rWide : Func :=
  func "wide" [param "a" u64, param "b" u64] u128
    (bin .addChecked (.intrinsic u128 .mulWide [var "a", var "b"]) (lit 1 u128))

/-- `fun mul128(a: U128, b: U128): U128 = a * b` -/
def rMul128 : Func := func "mul128" [param "a" u128, param "b" u128] u128 (bin .mulChecked (var "a" u128) (var "b" u128))

/-- `fun shr128(a: U128, k: U128): U128 = a >> k` -/
def rShr128 : Func := func "shr128" [param "a" u128, param "k" u128] u128 (bin .lshrChecked (var "a" u128) (var "k" u128))

/-- `fun setHi(p: Pair): Pair = p.copy(hi = 0)` ⇒ `{ val tmp = p; Pair(tmp.lo, 0) }` -/
def rSetHi : Func :=
  func "setHi" [param "p" pairTy] pairTy
    (block pairTy [letS "tmp" pairTy (var "p" pairTy)]
      (.record pairTy "Pair" [.field u64 (var "tmp" pairTy) "Pair" "lo" 0, lit 0]))

/-- `data Box(val end: Array<Pair, 2>, val mk: U8)` (field names that need mangling).
`fun touch(b: &mut Box, i: U64, pure: U64) { b.end[i] = Pair(pure, pure) }` -/
def rTouch : Func :=
  let bp := pvar "b" boxTy .refMut
  let ends : Place := .field (arr pairTy 2) bp "Box" "end" 0
  func "touch" [param "b" boxTy .refMut, param "i" u64, param "pure" u64] .unit
    (block .unit [assign (pidx ends (var "i")) (.record pairTy "Pair" [var "pure", var "pure"])] (.unit .unit))

/-- `fun max(b: Box): U64 { val x = when { b.mk > 3 -> { val y = b.end[0].lo; y +% 1 } else -> b.end[1].hi }; x }` -/
def rMax : Func :=
  let ends : Expr := .field (arr pairTy 2) (var "b" boxTy) "Box" "end" 0
  func "max" [param "b" boxTy] u64
    (block u64 [
      letS "x" u64 (ite u64 (bin .ugt (.field u8 (var "b" boxTy) "Box" "mk" 1) (lit 3 u8))
        (block u64 [letS "y" u64 (.field u64 (idx ends (lit 0) false) "Pair" "lo" 0)] (bin .addWrap (var "y") (lit 1)))
        (.field u64 (idx ends (lit 1) false) "Pair" "hi" 1))
    ] (var "x"))

/-- `fun pick(c: Bool, a: U64): U64 = if (c) { a + 1 } else { a }` (trapping branch ⇒ mutable temp). -/
def rPick : Func :=
  func "pick" [param "c" .bool, param "a" u64] u64
    (ite u64 (var "c" .bool) (bin .addChecked (var "a") (lit 1)) (var "a"))

/-- `extern fun host(x: U64): U64` and `fun viaHost(x: U64): U64 = host(x)` -/
def rHost : Func := { name := "host", params := [param "x" u64], ret := u64, body := none, isExtern := true }
def rViaHost : Func := func "viaHost" [param "x" u64] u64 (call u64 "host" [.val (var "x")])

/-- `fun noop(x: U64) { }` and `fun callNoop(x: U64): U64 { noop(x); x }` -/
def rNoop : Func := func "noop" [param "x" u64] .unit (block .unit [] (.unit .unit))
def rCallNoop : Func :=
  func "callNoop" [param "x" u64] u64 (block u64 [exprS (call .unit "noop" [.val (var "x")])] (var "x"))

/-- `const ORIGIN: Pair = Pair(1, 2)`, `const TABLE: Array<U8, 3> = [7, 8, 9]` -/
def recProg : Program := {
  consts := [
    { name := "ORIGIN", ty := pairTy, init := .unit .unit, value := .record "Pair" [uintV .w64 1, uintV .w64 2] },
    { name := "TABLE", ty := arr u8 3, init := .unit .unit, value := .array u8 [uintV .w8 7, uintV .w8 8, uintV .w8 9] }]
  datas := [
    { name := "Box", fields := [{ name := "end", ty := arr pairTy 2 }, { name := "mk", ty := u8 }] },
    { name := "Pair", fields := [{ name := "lo", ty := u64 }, { name := "hi", ty := u64 }] }]
  funcs := [rSplit, rJoin, rWide, rMul128, rShr128, rSetHi, rTouch, rMax, rPick, rHost, rViaHost,
            rNoop, rCallNoop]
  laws := [
    law "split_join" [param "x" u128]
      (bin .eq (call u128 "join" [.val (call pairTy "split" [.val (var "x" u128)])]) (var "x" u128))
      (some "lean: simp only [join, split]\n  bv_decide"),
    law "setHi_lo" [param "p" pairTy]
      (bin .eq (.field u64 (call pairTy "setHi" [.val (var "p" pairTy)]) "Pair" "lo" 0) (.field u64 (var "p" pairTy) "Pair" "lo" 0))
      (some "lean: simp [setHi]"),
    law "origin_join" [] (bin .eq (call u128 "join" [.ref (.const pairTy "ORIGIN")]) (lit (2 * 2 ^ 64 + 1) u128))
      (some "lean: decide"),
    law "table_sum" [] (bin .eq (bin .addChecked (idx (.const (arr u8 3) "TABLE") (lit 0) false) (idx (.const (arr u8 3) "TABLE") (lit 2) false)) (lit 16 u8))
      (some "lean: decide")
  ]
}

def pairV (lo hi : Nat) : Value := .record "Pair" [uintV .w64 lo, uintV .w64 hi]
def boxV (a b c d : Nat) (mk : Nat) : Value :=
  .record "Box" [.array pairTy [pairV a b, pairV c d], uintV .w8 mk]

def recCalls : List (String × List Value × String) := [
  ("split", [uintV .w128 (5 * 2 ^ 64 + 7)], "Pair(7, 5)"),
  ("join", [pairV 7 5], toString (5 * 2 ^ 64 + 7)),
  ("wide", [uintV .w64 maxU64, uintV .w64 maxU64], toString (maxU64 * maxU64 + 1)),
  ("mul128", [uintV .w128 (2 ^ 64), uintV .w128 (2 ^ 64)], "trap: overflow"),
  ("mul128", [uintV .w128 (2 ^ 64), uintV .w128 (2 ^ 63)], toString (2 ^ 127)),
  ("shr128", [uintV .w128 (2 ^ 127), uintV .w128 127], "1"),
  ("shr128", [uintV .w128 (2 ^ 127), uintV .w128 128], "trap: shift amount out of range"),
  ("setHi", [pairV 3 4], "Pair(3, 0)"),
  ("touch", [boxV 1 2 3 4 5, uintV .w64 1, uintV .w64 9], "()\nb = Box([Pair(1, 2), Pair(9, 9)], 5)"),
  ("touch", [boxV 1 2 3 4 5, uintV .w64 2, uintV .w64 9], "trap: index out of bounds"),
  ("max", [boxV 1 2 3 4 5], "2"),
  ("max", [boxV 1 2 3 4 3], "4"),
  ("pick", [.bool true, uintV .w64 maxU64], "trap: overflow"),
  ("pick", [.bool false, uintV .w64 maxU64], toString maxU64),
  ("callNoop", [uintV .w64 3], "3")
]

/-! ## Program 4: helper-suffix names (`run`, `check`, `mk`) and `intro` proofs

User functions named like the generated helpers (`f.run`, `law.check`) must be renamed:
inside `def run.run` the name `run` resolves to `run.run` itself. Law theorems state their
parameters after the colon (`∀ x, …`), so proof text may start with `intro`. -/

def nRun := func "run" [param "x" u64] u64 (var "x")
def nCheck := func "check" [param "x" u64] u64 (bin .addWrap (var "x") (lit 1))
def nMk := func "mk" [param "run" u64, param "check" u64] u64 (bin .bxor (var "run") (var "check"))

def namesProg : Program := {
  funcs := [nRun, nCheck, nMk]
  laws := [
    law "xor_self" [param "x" u64] (bin .eq (bin .bxor (var "x") (var "x")) (lit 0))
      (some "lean: intro x; simp"),
    law "xor_self_bv" [param "x" u64] (bin .eq (bin .bxor (var "x") (var "x")) (lit 0))
      (some "lean: bv_decide"),
    law "xor_self_simp" [param "x" u64] (bin .eq (bin .bxor (var "x") (var "x")) (lit 0))
      (some "lean: simp"),
    law "check_succ" [param "x" u64]
      (bin .eq (call u64 "check" [.val (var "x")]) (bin .addWrap (call u64 "run" [.val (var "x")]) (lit 1)))
      (some "lean: intro y\n  simp [u_check, u_run]"),
    law "mk_self" [param "a" u64, param "b" u64]
      (bin .eq (call u64 "mk" [.val (var "a"), .val (var "a")]) (bin .bxor (var "b") (var "b")))
      (some "lean: intro a b\n  simp [u_mk]"),
    law "run_example" [] (bin .eq (call u64 "run" [.val (lit 4)]) (lit 4)) (some "lean: decide")
  ]
}

def namesCalls : List (String × List Value × String) := [
  ("run", [uintV .w64 7], "7"),
  ("check", [uintV .w64 maxU64], "0"),
  ("mk", [uintV .w64 6, uintV .w64 3], "5")
]

/-! ## Emission and checks -/

def models : List (String × Program × List (String × List Value × String)) :=
  [("Gold", goldProg, goldCalls), ("Arrays", arrProg, arrCalls), ("Records", recProg, recCalls),
   ("Names", namesProg, namesCalls)]

/-- Extra `#guard`s on `<law>.check` helpers (Lean names as emitted). -/
def lawGuards : String → List String
  | "Names" => ["#guard Names.check_succ.check 5", "#guard Names.check_succ.check 18446744073709551615",
                "#guard Names.mk_self.check 3 9", "#guard Names.xor_self.check 42",
                "#guard Names.run_example.check"]
  | _ => []

/-- The emitted model followed by the `#guard`s for its calls and its law checks. -/
def modelWithTests (name : String) (p : Program) (calls : List (String × List Value × String)) :
    Except String String := do
  let src ← emitLeanModel p name
  let guards ← calls.mapM fun (fn, args, exp) => emitGuardCall p name fn args exp
  let evals ← (calls.take 2).mapM fun (fn, args, _) => emitEvalCall p name fn args
  return src ++ "\n-- Tests appended by Clever/Tests/LeanModel.lean\n" ++
    "\n".intercalate (guards ++ evals ++ lawGuards name) ++ "\n"

def isOk : Except String α → Bool
  | .ok _ => true
  | .error _ => false

def contains (s pat : String) : Bool := (s.splitOn pat).length > 1

-- every model emits
#guard models.all fun (n, p, _) => isOk (emitLeanModel p n)

-- trap analysis: pure functions are plain Lean functions, trapping ones use Except
#guard match emitLeanModel goldProg "Gold" with
  | .ok s => contains s "def canonical (x : UInt64) : UInt64 :=" &&
             contains s "def addChk (a : UInt64) (b : UInt64) : Except Trap UInt64 :=" &&
             contains s "def safeDiv (a : UInt64) (b : UInt64) : Except Trap Bool :=" &&
             contains s "def canonical_lt.stmt : Prop := ∀ (x : UInt64), (decide ((canonical x) < P)) = true" &&
             contains s "theorem canonical_lt : canonical_lt.stmt := by\n  unfold canonical_lt.stmt" &&
             contains s "theorem unproved_assoc" && contains s "  sorry" &&
             contains s "def unprovedLaws : List String := [\"unproved_assoc\"]"
  | .error _ => false

-- `&mut` parameters are returned; `Unit` results are dropped
#guard match emitLeanModel arrProg "Arrays" with
  | .ok s => contains s "def bump (s : (Vector UInt64 4)) (k : UInt32) : (Vector UInt64 4) :=" &&
             contains s "def swapSum (p : (Vector UInt64 2)) (q : (Vector UInt64 2)) : Except Trap (UInt64 × (Vector UInt64 2) × (Vector UInt64 2)) :="
  | .error _ => false

-- mangling: reserved / keyword / constructor-clashing names
#guard match emitLeanModel recProg "Records" with
  | .ok s => contains s "def u_max " && contains s "«end» : (Vector Pair 2)" &&
             contains s "f_mk : UInt8" && contains s "(l_pure : UInt64)" &&
             contains s "opaque host (x : UInt64) : Except Trap UInt64"
  | .error _ => false

-- helper suffixes are reserved; law binders are after the colon
#guard match emitLeanModel namesProg "Names" with
  | .ok s => contains s "def u_run (x : UInt64) : UInt64 :=" &&
             contains s "def u_run.run (x : UInt64) : String :=" &&
             contains s "def u_check.run (x : UInt64) : String :=" &&
             contains s "def u_mk (l_run : UInt64) (l_check : UInt64) : UInt64 :=" &&
             contains s "def xor_self.stmt : Prop := ∀ (x : UInt64), " &&
             contains s "def mk_self.stmt : Prop := ∀ (a : UInt64) (b : UInt64), " &&
             contains s "theorem run_example : run_example.stmt := by" &&
             contains s "def xor_self.check (x : UInt64) : Bool :=" &&
             !contains s "def run " && !contains s "def check "
  | .error _ => false

-- recursion needs a measure (SPEC-v3 §3.7): with one, the definition ends with its termination
-- proof (`sumTo` in Arrays.lean, which Lean checks) and a call that does not decrease traps
#guard match emitLeanModel arrProg "Arrays" with
  | .ok s => contains s "def sumTo.measure (n : UInt64) : Nat :=" &&
             contains s "termination_by sumTo.measure n\ndecreasing_by all_goals assumption"
  | .error _ => false
-- a cycle that `Core.Recursion.check` did not justify (`recGroup` empty) is refused
#guard !isOk (emitLeanModel { funcs := [func "f" [param "x" u64] u64 (call u64 "g" [.val (var "x")]),
                                        func "g" [param "x" u64] u64 (call u64 "f" [.val (var "x")])] } "M")
-- ... and a function that calls itself is emitted without a termination proof, so Lean refuses
-- the model
#eval show IO Unit from do
  let p : Program := { funcs := [func "f" [param "x" u64] u64 (call u64 "f" [.val (var "x")])] }
  let .ok s := emitLeanModel p "M" | throw (IO.userError "unjustified recursion: not emitted")
  if contains s "termination_by" then throw (IO.userError "unjustified recursion: has a termination proof")
  IO.FS.withTempFile fun h path => do
    h.putStr s
    h.flush
    let out ← IO.Process.output { cmd := "lean", args := #[path.toString] }
    unless out.exitCode != 0 && contains out.stdout "fail to show termination" do
      throw (IO.userError s!"unjustified recursion: Lean says {out.exitCode}\n{out.stdout}{out.stderr}")
#guard !isOk (emitLeanModel { funcs := [func "f" [] u64 (call u64 "g" [])] } "M")

-- proof text re-indentation
#guard proofLines "simp [f]\n      bv_decide\n        <;> omega\n" == ["simp [f]", "bv_decide", "  <;> omega"]
#guard proofLines "  decide  " == ["decide"]
#guard proofLines "" == ["sorry"]

-- identifiers
#guard quoteIdent "x'1" == "x'1"
#guard quoteIdent "end" == "«end»"
#guard quoteIdent "a b" == "«a b»"

-- proof status
#guard unprovedLaws goldProg == ["unproved_assoc"]
#guard unprovedLaws { laws := [law "blank" [] Expr.tt (some "  \n ")] } == ["blank"]
#guard contains (proofStatus goldProg "Gold") "| `unproved_assoc` | **sorry** |"
#guard contains (proofStatus goldProg "Gold") "| `canonical_lt` | proof given |"

-- a proof without `lean:` is a Clever script (SPEC-v3 §9.3): the kernel's verdict, as an axiom named
-- after the law, and no `sorry`; text that is neither is unproved
def routed (proof : String) : Program := { laws := [law "l" [] Expr.tt (some proof)] }
#guard unprovedLaws (routed "decide") == []
#guard match emitLeanModel (routed "decide") "M" with
  | .ok s => contains s "axiom kernel.l : l.stmt" && contains s "theorem l : l.stmt := kernel.l" &&
             !contains s "  sorry"
  | .error _ => false
#guard match emitLeanModel (routed "lean: decide") "M" with
  | .ok s => contains s "theorem l : l.stmt := by\n  unfold l.stmt\n  decide" && !contains s "axiom"
  | .error _ => false
#guard unprovedLaws (routed "bv_decide") == ["l"]
-- Lean token words are quoted, including atoms of `syntax` declarations (fuzz regression
-- lean_keyword_identifiers); other words, and those that only look special, are not
#guard ["while", "repeat", "using", "hiding", "renaming", "nonrec", "generalizing",
        "elab_rules", "declare_syntax_cat", "binder_predicate", "at", "end"].all
  fun w => quoteIdent w == "«" ++ w ++ "»"
#guard leanTokenWords.all fun w => quoteIdent w != w
#guard ["x", "loop", "this", "lemma", "obtain"].all fun w => quoteIdent w == w
-- `rec` is no token, but `let mut rec : T := ..` reads it as `let rec`
#guard quoteIdent "rec" == "«rec»"

-- call helpers
#guard (emitGuardCall goldProg "Gold" "addChk" [uintV .w64 1, uintV .w64 2] "3").toOption ==
  some "open Gold in\n#guard (Gold.addChk.run (1 : UInt64) (2 : UInt64)) == \"3\""
#guard (emitEvalCall recProg "Records" "setHi" [pairV 1 2]).toOption ==
  some "open Records in\n#eval IO.println (Records.setHi.run (Pair.mk (1 : UInt64) (2 : UInt64)))"
#guard !isOk (emitGuardCall recProg "Records" "host" [uintV .w64 1] "")

/-- Write `tests/leanmodel/<Name>.lean` for every model (run from the repo root). -/
def writeModels : IO Unit := do
  for (name, p, calls) in models do
    match modelWithTests name p calls with
    | .ok s => IO.FS.writeFile s!"tests/leanmodel/{name}.lean" s
    | .error e => throw (IO.userError s!"{name}: {e}")
    let st := proofStatus p name
    IO.FS.writeFile s!"tests/leanmodel/{name}.PROOF_STATUS.md" st

#eval writeModels

end Clever.Tests.LeanModel
