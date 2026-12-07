import Clever.Prim.Limb

/-!
# Clever.Prim.Scalar — carry arithmetic and scalar builtins (SPEC-v1 §5)

Owner: Core. `addCarry`, `subBorrow`, `byteSwap`, `select`, `ctz`, `clz`, `likely`, `unlikely`. `eval` is the reference
semantics; `emitC`, `emitLean` and `expand?` are tested against it (`Clever/Tests/Carry.lean`).
-/

namespace Clever

open Clever.Flow (W VTy LocalId Operand BinOp)
open Clever.Prim

/-- The scalar primitives. -/
inductive ScalarPrim where
  /-- `addCarry(a, b, c)`: `(W, W, Bool) → (W, Bool)`, `W` is `U32` or `U64`. -/
  | addCarry (w : W)
  /-- `subBorrow(a, b, c)`: `(W, W, Bool) → (W, Bool)`. -/
  | subBorrow (w : W)
  /-- Four-word unsigned carry chains and full products. -/
  | limb (p : LimbPrim)
  /-- `byteSwap(x)` at `U16`, `U32` or `U64`. -/
  | byteSwap (w : W)
  /-- `select(c, x, y)`: `x` if `c` else `y`; both operands are already evaluated. -/
  | select (ty : VTy)
  /-- `ctz(x)`: the number of trailing zero bits of `x` (`U8` .. `U64`), the width for 0. -/
  | ctz (w : W)
  /-- `clz(x)`: the number of leading zero bits of `x` (`U8` .. `U64`), the width for 0. -/
  | clz (w : W)
  /-- `likely(c)` (`true`) and `unlikely(c)` (`false`): `c`, with the value a branch on it is
  expected to find (SPEC-v3 §6.13). `Lower` erases it (`Local.hint`), so no Flow module and
  no backend holds one. -/
  | expect (value : Bool)
  deriving Repr, BEq, Inhabited

namespace ScalarPrim

/-- Surface names (reserved like `mulHi`). -/
def names : List String := ["addCarry", "subBorrow", "byteSwap", "select", "ctz", "clz",
  "likely", "unlikely"] ++ LimbPrim.names

/-- An upper bound of result `k`, where it is below the type's: `ctz` and `clz` are at
most the width (SPEC-v1 §5). Used by the optimizer's intervals, the linear engine and the
translation validator; proven against `eval` in `Clever/Prim/BoundsProofs.lean`
(`resultMax_sound`) and tested by `Clever/Tests/PrimBounds.lean`. -/
def resultMax : ScalarPrim → Nat → Option Nat
  | .ctz w, 0 | .clz w, 0 => some w.bits
  | _, _ => none

def name : ScalarPrim → String
  | .addCarry _ => "addCarry" | .subBorrow _ => "subBorrow" | .byteSwap _ => "byteSwap"
  | .limb p => p.name
  | .select _ => "select" | .ctz _ => "ctz" | .clz _ => "clz"
  | .expect v => if v then "likely" else "unlikely"

private def firstTy (as : List ArgInfo) : Option Core.Ty := as.findSome? (·.ty)

/-- Type an application (`none`: not a scalar primitive). -/
def typeOf (name : String) (form : Form) (args : List ArgInfo) :
    Option (Except String (Typing ScalarPrim)) :=
  if form != .call || !names.contains name then none else
  if let some r := LimbPrim.typeOf name args then
    some (r.map fun t => { prim := .limb t.prim, argTys := t.argTys, constArgs := t.constArgs, ret := t.ret })
  else some <|
  match name with
  | "addCarry" | "subBorrow" =>
    if args.length != 3 then .error s!"`{name}` takes 3 arguments, got {args.length}" else
    match firstTy (args.take 2) with
    | some (.uint w) =>
      if w == .w32 || w == .w64 then
        let p := if name == "addCarry" then addCarry (wOf w) else subBorrow (wOf w)
        .ok { prim := p, argTys := [.uint w, .uint w, .bool], constArgs := [false, false, false],
              ret := .tuple [.uint w, .bool] }
      else .error s!"`{name}` needs U32 or U64 operands, found {Core.Ty.uint w}"
    | some t => .error s!"`{name}` needs U32 or U64 operands, found {t}"
    | none => .error s!"cannot infer the operand type of `{name}`; add a suffix (e.g. `0u64`)"
  | "byteSwap" =>
    if args.length != 1 then .error s!"`byteSwap` takes 1 argument, got {args.length}" else
    match firstTy args with
    | some (.uint w) =>
      if w == .w16 || w == .w32 || w == .w64 then
        .ok { prim := byteSwap (wOf w), argTys := [.uint w], constArgs := [false], ret := .uint w }
      else .error s!"`byteSwap` needs U16, U32 or U64, found {Core.Ty.uint w}"
    | some t => .error s!"`byteSwap` needs U16, U32 or U64, found {t}"
    | none => .error "cannot infer the operand type of `byteSwap`; add a suffix (e.g. `1u32`)"
  | "ctz" | "clz" =>
    if args.length != 1 then .error s!"`{name}` takes 1 argument, got {args.length}" else
    match firstTy args with
    | some (.uint w) =>
      if w != .w128 then
        .ok { prim := if name == "ctz" then ctz (wOf w) else clz (wOf w), argTys := [.uint w],
              constArgs := [false], ret := .uint w }
      else .error s!"`{name}` needs U8, U16, U32 or U64, found {Core.Ty.uint w}"
    | some t => .error s!"`{name}` needs U8, U16, U32 or U64, found {t}"
    | none => .error s!"cannot infer the operand type of `{name}`; add a suffix (e.g. `1u64`)"
  | "likely" | "unlikely" =>
    match args with
    | [a] =>
      match a.ty with
      | some .bool => .ok { prim := expect (name == "likely"), argTys := [.bool],
                            constArgs := [false], ret := .bool }
      | some t => .error s!"`{name}` takes a Bool condition, found {t}"
      | none => .error s!"`{name}` takes a Bool condition"
    | _ => .error s!"`{name}` takes 1 argument, got {args.length}"
  | _ =>
    if args.length != 3 then .error s!"`select` takes 3 arguments, got {args.length}" else
    match firstTy (args.drop 1) with
    | some t =>
      match vtyOf? t with
      | some vt => .ok { prim := select vt, argTys := [.bool, t, t],
                         constArgs := [false, false, false], ret := t }
      | none => .error s!"`select` needs scalar or Vec operands, found {t}"
    | none => .error "cannot infer the operand type of `select`; add a suffix to a literal"

def flowSig : ScalarPrim → Sig
  | .addCarry w | .subBorrow w => ⟨[.bv w, .bv w, .bv .w1], [.bv w, .bv .w1]⟩
  | .limb p => p.flowSig
  | .byteSwap w | .ctz w | .clz w => ⟨[.bv w], [.bv w]⟩
  | .select t => ⟨[.bv .w1, t, t], [t]⟩
  | .expect _ => ⟨[.bv .w1], [.bv .w1]⟩

/-- Reverse the `k` low bytes of `n`. -/
def swapBytes (k n : Nat) : Nat :=
  (List.range k).foldl (fun acc i => acc ||| (((n >>> (8 * i)) % 256) <<< (8 * (k - 1 - i)))) 0

/-- Trailing zero bits of `n` below bit `k` (`k` for 0). -/
def trailingZeros (k n : Nat) : Nat :=
  ((List.range k).find? (fun i => n.testBit i)).getD k

/-- Leading zero bits of `n < 2^k` as a `k`-bit word (`k` for 0). -/
def leadingZeros (k n : Nat) : Nat :=
  ((List.range k).find? (fun i => n.testBit (k - 1 - i))).getD k

/-- **Reference semantics.** Ill-typed argument lists give `[]` (the interpreter's checker
rules them out). -/
def eval : ScalarPrim → List PVal → List PVal
  | .addCarry w, [.bv _ a, .bv _ b, .bv _ c] =>
    let t := a + b + c
    [.bv w (t % w.modulus), .bv .w1 (if t ≥ w.modulus then 1 else 0)]
  | .subBorrow w, [.bv _ a, .bv _ b, .bv _ c] =>
    [.bv w ((a + 2 * w.modulus - b - c) % w.modulus), .bv .w1 (if a < b + c then 1 else 0)]
  | .limb p, args => p.eval args
  | .byteSwap w, [.bv _ a] => [.bv w (swapBytes w.bytes a)]
  | .select _, [.bv _ c, x, y] => [if c != 0 then x else y]
  | .ctz w, [.bv _ a] => [.bv w (trailingZeros w.bits a)]
  | .clz w, [.bv _ a] => [.bv w (leadingZeros w.bits a)]
  | .expect _, [c] => [c]
  | _, _ => []

/-- C statements computing `dsts` from `args` (both are C expressions of the Flow types; in
the `wasm32` dialect a `Bool` is a `uint32_t` holding 0 or 1, so nothing here depends on the
C type of a `Bool`). -/
def emitC (p : ScalarPrim) (_wasm : Bool) (dsts args : List String) : Except String (List String) :=
  match p, dsts, args with
  | .addCarry w, [s, co], [a, b, c] | .subBorrow w, [s, co], [a, b, c] =>
    let op := if p matches .addCarry _ then "add" else "sub"
    let (fn, ty) := if w == .w64 then (s!"__builtin_{op}cll", "unsigned long long")
      else (s!"__builtin_{op}c", "unsigned int")
    .ok [s!"\{ {ty} clv_co; {s} = {fn}({a}, {b}, {c}, &clv_co); {co} = clv_co != 0; }"]
  | .limb p, ds, args => p.emitC ds args
  | .byteSwap w, [d], [a] => .ok [s!"{d} = __builtin_bswap{w.bits}({a});"]
  | .select _, [d], [c, a, b] => .ok [s!"{d} = CLV_SELECT({c}, {a}, {b});"]
  -- AArch64: rbit + clz and clz, which give the width for 0 themselves (clang folds the test)
  | .ctz w, [d], [a] =>
    .ok [s!"\{ unsigned long long clv_x = {a}; {d} = clv_x == 0 ? {w.bits} : __builtin_ctzll(clv_x); }"]
  | .clz w, [d], [a] =>
    .ok [s!"\{ unsigned long long clv_x = {a}; {d} = clv_x == 0 ? {w.bits} : __builtin_clzll(clv_x) - {64 - w.bits}; }"]
  | .expect _, [d], [c] => .ok [s!"{d} = {c};"]
  | _, _, _ => .error s!"C backend: primitive {p.name}: wrong number of operands"

/-- C definitions the emitted statements need. `select` is a conditional move the programmer
asked for (the branching form is `if`): the condition is marked unpredictable so that clang
keeps it a `csel` instead of turning a group of selects on one condition into a branch (the
final subtraction of a Montgomery multiplication). This is a hint, not a constant-time
guarantee; secret conditions go through `ctSelect` (SPEC-v1 §9.5). -/
def cPrelude (_wasm : Bool) (used : List ScalarPrim) : List String :=
  (if used.any (· matches .select _) then
    ["#if defined(__clang__)",
     "#define CLV_SELECT(c, a, b) (__builtin_unpredictable(c) ? (a) : (b))",
     "#else",
     "#define CLV_SELECT(c, a, b) ((c) ? (a) : (b))",
     "#endif"]
  else []) ++
  (if used.any (fun p => p matches .addCarry _ | .subBorrow _) then
    ["#if !defined(__clang__)",
     "static inline unsigned long long __builtin_addcll(unsigned long long a, unsigned long long b, unsigned long long ci, unsigned long long *co) {",
     "  unsigned __int128 s = (unsigned __int128)a + b + ci; *co = (unsigned long long)(s >> 64); return (unsigned long long)s; }",
     "static inline unsigned long long __builtin_subcll(unsigned long long a, unsigned long long b, unsigned long long bi, unsigned long long *bo) {",
     "  unsigned __int128 d = (unsigned __int128)a - b - bi; *bo = (unsigned long long)((d >> 64) != 0); return (unsigned long long)d; }",
     "static inline unsigned int __builtin_addc(unsigned int a, unsigned int b, unsigned int ci, unsigned int *co) {",
     "  unsigned long long s = (unsigned long long)a + b + ci; *co = (unsigned int)(s >> 32); return (unsigned int)s; }",
     "static inline unsigned int __builtin_subc(unsigned int a, unsigned int b, unsigned int bi, unsigned int *bo) {",
     "  unsigned long long d = (unsigned long long)a - b - bi; *bo = (unsigned int)((d >> 32) != 0); return (unsigned int)d; }",
     "#endif"]
  else [])

private def leanU (w : W) : String := s!"UInt{w.bits}"

/-- Model term for an application; its Lean type is the model type of the result (a product
for two results). -/
def emitLean (p : ScalarPrim) (args : List String) : String :=
  match p, args with
  | .addCarry w, [a, b, c] => s!"(addCarry{w.bits} {a} {b} {c})"
  | .subBorrow w, [a, b, c] => s!"(subBorrow{w.bits} {a} {b} {c})"
  | .limb p, args => p.emitLean args
  | .byteSwap w, [a] => s!"(byteSwap{w.bits} {a})"
  | .select _, [c, a, b] => s!"(if {c} then {a} else {b})"
  | .ctz w, [a] => s!"(Prim.ctz{w.bits} {a})"
  | .clz w, [a] => s!"(Prim.clz{w.bits} {a})"
  | .expect _, [c] => c
  | _, _ => "sorry"

/-- Model prelude lines for the primitives a program uses. The definitions use only
fixed-width operations, so `bv_decide` applies after `simp`. -/
def leanPrelude (used : List ScalarPrim) : List String :=
  let carry (w : W) : List String :=
    let u := leanU w
    [s!"@[simp] def addCarry{w.bits} (a b : {u}) (c : Bool) : {u} × Bool :=",
     s!"  let s := a + b",
     s!"  let t := s + (if c then 1 else 0)",
     s!"  (t, decide (s < a) || decide (t < s))"]
  let borrow (w : W) : List String :=
    let u := leanU w
    [s!"@[simp] def subBorrow{w.bits} (a b : {u}) (c : Bool) : {u} × Bool :=",
     s!"  let d := a - b",
     s!"  let t := d - (if c then 1 else 0)",
     s!"  (t, decide (a < b) || decide (d < (if c then 1 else 0)))"]
  let swap (w : W) : List String :=
    let u := leanU w
    let k := w.bytes
    let terms := (List.range k).map fun i =>
      s!"(((x >>> {8 * i}) &&& 0xFF) <<< {8 * (k - 1 - i)})"
    [s!"@[simp] def byteSwap{w.bits} (x : {u}) : {u} :=",
     "  " ++ " ||| ".intercalate terms]
  -- binary search, as `expand?` does: a fixed sequence of shifts and selects
  let count (lead : Bool) (w : W) : List String :=
    let u := leanU w
    let steps := (List.range 6).map (1 <<< ·) |>.reverse |>.filter (· < w.bits)
    let nm := if lead then s!"Prim.clz{w.bits}" else s!"Prim.ctz{w.bits}"
    let body := steps.flatMap fun k =>
      let m := if lead then s!"x >>> {w.bits - k} == 0" else s!"x &&& {(1 <<< k) - 1} == 0"
      let x' := if lead then s!"x <<< {k}" else s!"x >>> {k}"
      [s!"  let n : {u} := if {m} then n + {k} else n",
       s!"  let x : {u} := if {m} then {x'} else x"]
    [s!"@[simp] def {nm} (x : {u}) : {u} :=", s!"  let n : {u} := 0"] ++ body ++
      [s!"  if x == 0 then n + 1 else n"]
  let ws := [W.w16, W.w32, W.w64]
  let ws8 := [W.w8, W.w16, W.w32, W.w64]
  (ws8.flatMap fun w => if used.contains (.ctz w) then count false w else []) ++
  (ws8.flatMap fun w => if used.contains (.clz w) then count true w else []) ++
  (ws.flatMap fun w => if used.contains (.addCarry w) then carry w else []) ++
  (ws.flatMap fun w => if used.contains (.subBorrow w) then borrow w else []) ++
  (ws.flatMap fun w => if used.contains (.byteSwap w) then swap w else []) ++
  LimbPrim.leanPrelude (used.filterMap fun | .limb p => some p | _ => none)

/-- Rewrite into plain scalar Flow (used for both wasm routes). -/
def expand? (p : ScalarPrim) (dsts : List LocalId) (args : List Operand) (fresh : LocalId) :
    Option Expansion :=
  let b : XB := { next := fresh }
  match p, dsts, args with
  | .addCarry w, [s, co], [x, y, c] =>
    let (b, t) := b.bin .add w x y
    let (b, c1) := b.bin .ult w t x
    let (b, cz) := b.temp (.bv w)
    let b := b.push (.zext cz .w1 w c)
    let b := b.push (.bin s .add w t (.local cz))
    let (b, c2) := b.bin .ult w (.local s) t
    some (b.push (.bin co .or .w1 c1 c2)).done
  | .subBorrow w, [s, bo], [x, y, c] =>
    let (b, d) := b.bin .sub w x y
    let (b, b1) := b.bin .ult w x y
    let (b, cz) := b.temp (.bv w)
    let b := b.push (.zext cz .w1 w c)
    let (b, b2) := b.bin .ult w d (.local cz)
    let b := b.push (.bin s .sub w d (.local cz))
    some (b.push (.bin bo .or .w1 b1 b2)).done
  | .limb p, ds, args => p.expand? ds args fresh
  | .byteSwap w, [d], [x] =>
    -- in log steps: swap the bytes of every 16-bit unit (`(v >> 8) & m | (v & m) << 8`), at
    -- 64 bits then the 16-bit units of every 32-bit one, then rotate by half the width
    -- (16 bits: one swap; 32: 6 operations; 64: 11, against 4 per byte one byte at a time)
    let swap (st : XB × Operand) (sh mask : Nat) : XB × Operand :=
      let (b, v) := st
      let (b, hi) := b.bin .lshr w v (.imm w sh)
      let (b, hi) := b.bin .and w hi (.imm w mask)
      let (b, lo) := b.bin .and w v (.imm w mask)
      let (b, lo) := b.bin .shl w lo (.imm w sh)
      b.bin .or w hi lo
    let (b, r) := match w with
      | .w16 =>
        let (b, hi) := b.bin .lshr w x (.imm w 8)
        let (b, lo) := b.bin .shl w x (.imm w 8)
        b.bin .or w hi lo
      | .w32 => let (b, v) := swap (b, x) 8 0x00FF00FF; b.bin .rotl w v (.imm w 16)
      | _ =>
        let (b, v) := swap (b, x) 8 0x00FF00FF00FF00FF
        let (b, v) := swap (b, v) 16 0x0000FFFF0000FFFF
        b.bin .rotl w v (.imm w 32)
    some (b.push (.mov d r)).done
  | .select t, [d], [c, x, y] => some (b.push (.select d t c x y)).done
  | .expect _, [d], [c] => some (b.push (.mov d c)).done
  | .ctz w, [d], [x] | .clz w, [d], [x] =>
    -- binary search: at each step k (32, 16, .., 1 below the width), if the low (ctz) or
    -- high (clz) k bits of x are zero, count k and shift them out; a 0 left at the end is
    -- one more zero (x = 0 gives the width)
    let lead := p matches .clz _
    let steps := (List.range 6).map (1 <<< ·) |>.reverse |>.filter (· < w.bits)
    let step (st : XB × Operand × Operand) (k : Nat) : XB × Operand × Operand :=
      let (b, x, n) := st
      let (b, part) := if lead then b.bin .lshr w x (.imm w (w.bits - k))
        else b.bin .and w x (.imm w ((1 <<< k) - 1))
      let (b, m) := b.bin .eq w part (.imm w 0)
      let (b, nk) := b.bin .add w n (.imm w k)
      let (b, n') := b.temp (.bv w)
      let b := b.push (.select n' (.bv w) m nk n)
      let (b, sh) := b.bin (if lead then .shl else .lshr) w x (.imm w k)
      let (b, x') := b.temp (.bv w)
      let b := b.push (.select x' (.bv w) m sh x)
      (b, .local x', .local n')
    let (b, x, n) := steps.foldl step (b, x, .imm w 0)
    let (b, z) := b.bin .eq w x (.imm w 0)
    let (b, n1) := b.bin .add w n (.imm w 1)
    some (b.push (.select d (.bv w) z n1 n)).done
  | _, _, _ => none

end ScalarPrim
end Clever
