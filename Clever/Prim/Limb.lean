import Clever.Prim.Base
import Clever.Prim.PseudoMersenne

/-!
# Four-limb arithmetic

All words are `U64`, least significant first. The C lowerings carry through NZCV on
AArch64 and CF/OF on x86-64. They use non-volatile register-only asm with a `cc` clobber, so the compiler can
remove an unused operation and schedule independent work around it. Wasm and JS expand
the operations into total scalar Flow.
-/

namespace Clever

open Clever.Flow (W VTy LocalId Operand BinOp)
open Clever.Prim

inductive LimbPrim where
  | add256c | sub256b | mulAdd4x1 | mul256 | sqr256
  | addModPM256 | subModPM256 | halfModPM256 | mulModPM256 | sqrModPM256 | sqrNModPM256
  deriving Repr, BEq, Inhabited, DecidableEq

namespace LimbPrim

private def all : List LimbPrim :=
  [.add256c, .sub256b, .mulAdd4x1, .mul256, .sqr256,
   .addModPM256, .subModPM256, .halfModPM256, .mulModPM256, .sqrModPM256, .sqrNModPM256]

def name : LimbPrim → String
  | .add256c => "add256c" | .sub256b => "sub256b" | .mulAdd4x1 => "mulAdd4x1"
  | .mul256 => "mul256" | .sqr256 => "sqr256"
  | .addModPM256 => "addModPM256" | .subModPM256 => "subModPM256"
  | .halfModPM256 => "halfModPM256" | .mulModPM256 => "mulModPM256"
  | .sqrModPM256 => "sqrModPM256" | .sqrNModPM256 => "sqrNModPM256"

def names : List String := all.map name

private def isPM : LimbPrim → Bool
  | .addModPM256 | .subModPM256 | .halfModPM256 | .mulModPM256 | .sqrModPM256 | .sqrNModPM256 => true
  | _ => false

def operands : LimbPrim → Nat
  | .add256c | .sub256b | .mul256 => 8
  | .mulAdd4x1 | .addModPM256 | .subModPM256 | .mulModPM256 => 9
  | .sqr256 => 4
  | .halfModPM256 | .sqrModPM256 => 5
  | .sqrNModPM256 => 6

def results : LimbPrim → Nat
  | .add256c | .sub256b | .mulAdd4x1 => 5
  | .mul256 | .sqr256 => 8
  | _ => 4

def typeOf (name : String) (args : List ArgInfo) : Option (Except String (Typing LimbPrim)) := do
  let p ← all.find? (·.name == name)
  if args.length != p.operands then
    return .error s!"`{name}` takes {p.operands} U64 arguments, got {args.length}"
  return .ok { prim := p, argTys := List.replicate p.operands .u64,
               constArgs := List.replicate p.operands false, ret := .tuple (List.replicate p.results .u64) }

def flowSig (p : LimbPrim) : Sig :=
  ⟨List.replicate p.operands (.bv .w64), List.replicate p.results (.bv .w64)⟩

def base : Nat := 2 ^ 64

/-- Interpret a list of little-endian limbs in radix `b`. -/
def join (b : Nat) (xs : List Nat) : Nat := xs.foldr (fun x n => x + b * n) 0

/-- Extract `n` low limbs of a natural, least significant first. -/
def split (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => x % b :: split b n (x / b)

/-- Reference semantics in unbounded integer arithmetic. -/
def eval (p : LimbPrim) (args : List PVal) : List PVal :=
  let xs := args.filterMap fun | .bv .w64 x => some x | _ => none
  if args.length != p.operands || xs.length != p.operands then [] else
  let a := join base (xs.take 4)
  let b := join base ((xs.drop 4).take 4)
  let n := base ^ 4
  let rs := match p with
    | .add256c => split base 5 (a + b)
    | .sub256b => split base 4 (a + base ^ 4 - b) ++ [if a < b then 1 else 0]
    | .mulAdd4x1 => split base 5 (a * xs[4]! + join base (xs.drop 5))
    | .mul256 => split base 8 (a * b)
    | .sqr256 => split base 8 (a * a)
    | .addModPM256 => split base 4 (PseudoMersenne.add base n a b xs[8]!)
    | .subModPM256 => split base 4 (PseudoMersenne.sub base n a b xs[8]!)
    | .halfModPM256 => split base 4 (PseudoMersenne.half n a xs[4]!)
    | .mulModPM256 => split base 4 (PseudoMersenne.reduce n xs[8]! (a * b))
    | .sqrModPM256 => split base 4 (PseudoMersenne.reduce n xs[4]! (a * a))
    | .sqrNModPM256 => split base 4 (PseudoMersenne.sqrN n a xs[4]! xs[5]!)
  rs.map (.bv .w64)

/-- `a_i * b_j` terms in one product column. Descending `i` consumes the last use of
`a_(column-3)` last, so its register can then hold an output. With `cross`, keep the
six strictly upper-triangular terms of a square. -/
def products (cross : Bool) (column : Nat) : List (Nat × Nat) :=
  (List.range 4).reverse.filterMap fun i =>
    let j := column - i
    if i ≤ column && j < 4 && (!cross || i < j) then some (i, j) else none

private def argsOf (p : LimbPrim) : List String :=
  let words (stem : String) := (List.range 4).map fun i => s!"{stem}{i}"
  words "a" ++ (match p with
    | .mulAdd4x1 => "k" :: words "c"
    | .sqr256 => []
    | .halfModPM256 | .sqrModPM256 => ["c"]
    | .sqrNModPM256 => ["c", "count"]
    | .addModPM256 | .subModPM256 | .mulModPM256 => words "b" ++ ["c"]
    | _ => words "b")

private def outNames (p : LimbPrim) : List String := (List.range p.results).map fun i => s!"r{i}"

private def instruction (mn d x y : String) : String := s!"{mn} {d}, {x}, {y}"
private def asmReg (r : String) : String := s!"%[{r}]"
private def a (i : Nat) : String := asmReg s!"a{i}"
private def b (i : Nat) : String := asmReg s!"b{i}"
private def r (i : Nat) : String := asmReg s!"r{i}"
private def s (i : Nat) : String := asmReg s!"s{i}"

private def asmChain (sub : Bool) (lhs rhs : Nat → String) : List String :=
  let mn := if sub then ["subs", "sbcs", "sbcs", "sbcs"] else ["adds", "adcs", "adcs", "adcs"]
  mn.zipIdx.map fun (op, i) => instruction op (r i) (lhs i) (rhs i)

private def c := asmReg "c"

private def asmAddSub (sub : Bool) : List String :=
  asmChain sub r b ++
  [s!"cset {r 4}, {if sub then "cc" else "cs"}"]

private def asmMulByWord (word : Nat → String) (k top : String) : List String :=
  let parts := (List.range 4).flatMap fun i =>
    [instruction "umulh" (s (i % 2)) (word i) k, instruction "mul" (word i) (word i) k] ++
    (if i == 0 then [] else
      [instruction (if i == 1 then "adds" else "adcs") (word i) (word i) (s ((i - 1) % 2))])
  parts ++ [instruction "adc" top (s 1) "xzr"]

private def asmMulAdd : List String :=
  asmMulByWord r (asmReg "k") (r 4) ++
  (List.range 4).map (fun i => instruction (if i == 0 then "adds" else "adcs")
    (r i) (r i) (asmReg s!"c{i}")) ++ [instruction "adc" (r 4) (r 4) "xzr"]

/-- Product scan with a rotating three-word column accumulator. The lowest word goes
straight to the output on the final add of each column. The middle and high words start
the next column. A missing high word is zero. -/
private def asmColumns (cross : Bool) (lhs rhs : Nat → String) : List String := Id.run do
  let first := if cross then 1 else 0
  let last := if cross then 5 else 6
  let (i, j) := (products cross first).headD (0, 0)
  let mut code := #[instruction "mul" (r first) (lhs i) (rhs j), instruction "umulh" (s 0) (lhs i) (rhs j)]
  -- The low and high result registers are empty throughout the cross-term scan.
  let accum := if cross then #[s 0, r 0, r 7] else #[s 0, s 1, s 2]
  let (pl, ph) := if cross then (s 1, s 2) else (s 3, s 4)
  let mut middleLive := false
  for k in List.range (last - first) do
    let col := k + first + 1
    let rotation := col - first - 1
    let lo := accum[rotation % 3]!
    let mid := accum[(rotation + 1) % 3]!
    let hi := accum[(rotation + 2) % 3]!
    let terms := products cross col
    let mut highLive := false
    for ((i, j), term) in terms.zipIdx do
      let lowDst := if term + 1 == terms.length then r col else lo
      let midDst := if col == last then r (col + 1) else mid
      let midSrc := if middleLive then mid else "xzr"
      let highNeeded := col != last && middleLive
      code := code ++ #[instruction "mul" pl (lhs i) (rhs j),
        instruction "umulh" ph (lhs i) (rhs j), instruction "adds" lowDst lo pl,
        instruction (if highNeeded then "adcs" else "adc") midDst midSrc ph]
      if highNeeded then
        code := code.push (instruction "adc" hi (if highLive then hi else "xzr") "xzr")
        highLive := true
      middleLive := true
    middleLive := highLive
  return code.toList

private def asmSquare (a : Nat → String) : List String :=
  asmColumns true a a ++
  ((List.range 6).map fun i => instruction (if i == 0 then "adds" else "adcs")
    (r (i + 1)) (r (i + 1)) (r (i + 1))) ++ [instruction "adc" (r 7) "xzr" "xzr",
    instruction "mul" (r 0) (a 0) (a 0), instruction "umulh" (s 1) (a 0) (a 0),
    instruction "adds" (r 1) (r 1) (s 1)] ++
  ((List.range 3).flatMap fun j =>
    let i := j + 1
    [instruction "mul" (s 1) (a i) (a i), instruction "umulh" (s 2) (a i) (a i),
     instruction "adcs" (r (2 * i)) (r (2 * i)) (s 1),
     instruction (if i == 3 then "adc" else "adcs") (r (2 * i + 1)) (r (2 * i + 1)) (s 2)])

private def asmPMAddSub (sub : Bool) : List String :=
  let cond := if sub then "lo" else "hs"
  let correction := s!"csel {s 0}, {c}, xzr, {cond}"
  asmChain sub a b ++ [correction] ++ asmChain sub r (fun i => if i == 0 then s 0 else "xzr") ++
  [correction, instruction (if sub then "sub" else "add") (r 0) (r 0) (s 0)]

private def asmPMHalf : List String :=
  [s!"tst {a 0}, #1", s!"csel {s 0}, {c}, xzr, ne"] ++
  asmChain true a (fun i => if i == 0 then s 0 else "xzr") ++
  [s!"cset {s 0}, hs", instruction "and" (s 0) (s 0) (a 0)] ++
  (List.range 4).map fun i => s!"extr {r i}, {if i == 3 then s 0 else r (i + 1)}, {r i}, #1"

/-- Fold the high half into the low half. The first carry is a full word; the second
carry is a bit. When the latter is set, the final correction fits in two words. -/
private def asmPMFold : List String :=
  asmMulByWord (fun i => r (i + 4)) c (s 2) ++
  asmChain false r (fun i => r (i + 4)) ++
  [instruction "adc" (s 2) (s 2) "xzr",
   instruction "mul" (s 0) (s 2) c, instruction "umulh" (s 1) (s 2) c] ++
  asmChain false r (fun i => if i < 2 then s i else "xzr") ++
  [s!"csel {s 0}, {c}, xzr, hs", instruction "adds" (r 0) (r 0) (s 0),
   instruction "adc" (r 1) (r 1) "xzr"]

private def localC (name : String) : String := "clv_" ++ name

private def armC (p : LimbPrim) : List String :=
  let ties : List (String × String) := match p with
    | .add256c | .sub256b | .mulAdd4x1 | .sqrNModPM256 =>
      (List.range 4).map (fun i => (s!"r{i}", s!"a{i}")) ++
      (if p == LimbPrim.sqrNModPM256 then [("remaining", "count")] else [])
    | .mul256 | .mulModPM256 =>
      ((List.range 4).map fun i => (s!"r{i + 3}", s!"a{i}")) ++ [("r7", "b3")]
    | _ => []
  let scratch := match p with
    | .add256c | .sub256b => 0
    | .addModPM256 | .subModPM256 | .halfModPM256 => 1
    | .mulAdd4x1 => 2
    | .sqr256 | .sqrModPM256 | .sqrNModPM256 => 3
    | _ => 5
  let high := match p with
    | .mulModPM256 | .sqrModPM256 | .sqrNModPM256 => ["r4", "r5", "r6", "r7"]
    | _ => []
  let ss := high ++ (List.range scratch).map (fun i => s!"s{i}") ++
    (if p == LimbPrim.sqrNModPM256 then ["v0", "v1", "v2", "v3", "remaining"] else [])
  let outs := (p.outNames ++ ss).map fun n =>
    let constraint := if (ties.lookup n).isSome then "+&r" else "=&r"
    s!"[{n}] \"{constraint}\" ({localC n})"
  let ins := (p.argsOf.filter fun n => !(ties.any (·.2 == n))).map fun n => s!"[{n}] \"r\" ({localC n})"
  let product := asmColumns false (fun i => r (i + 3)) (fun i => if i == 3 then r 7 else b i)
  let asm := match p with
    | .add256c => asmAddSub false
    | .sub256b => asmAddSub true
    | .mulAdd4x1 => asmMulAdd
    | .mul256 => product
    | .sqr256 => asmSquare a
    | .addModPM256 => asmPMAddSub false
    | .subModPM256 => asmPMAddSub true
    | .halfModPM256 => asmPMHalf
    | .mulModPM256 => product ++ asmPMFold
    | .sqrModPM256 => asmSquare a ++ asmPMFold
    | .sqrNModPM256 =>
      let n := asmReg "remaining"
      let v (i : Nat) := asmReg s!"v{i}"
      [s!"cbz {n}, 2f", ".p2align 6", "1:"] ++
      ((List.range 4).map fun i => s!"mov {v i}, {r i}") ++
      asmSquare v ++ asmPMFold ++ [s!"subs {n}, {n}, #1", "b.ne 1b", "2:"]
  (if ss.isEmpty then [] else [s!"  uint64_t {", ".intercalate (ss.map localC)};"]) ++
  (ties.map fun (dst, src) => s!"  {localC dst} = {localC src};") ++ ["  __asm__("] ++
  (asm.map fun line => s!"    \"{line}\\n\\t\"") ++
  ["    : " ++ ", ".intercalate outs, "    : " ++ ", ".intercalate ins, "    : \"cc\");"]

private def x86Bin (op src dst : String) : String := s!"{op} {src}, {dst}"

private def x86Mov := x86Bin "movq"

private def x86Zero (dst : String) : String := x86Bin "xorq" dst dst

private def x86Mul (src lo hi : String) : String := s!"mulxq {src}, {lo}, {hi}"

private def x86DX := asmReg "dx"
private def x86Low := s 0

private def x86Chain (sub : Bool) (rhs : Nat → String) : List String :=
  let ops := if sub then ["subq", "sbbq", "sbbq", "sbbq"] else ["addq", "adcq", "adcq", "adcq"]
  ops.zipIdx.map fun (op, i) => x86Bin op (rhs i) (r i)

/-- Add one four-word product row. CF carries the low halves, OF the shifted high halves.
The new top word doubles as the high-half scratch until the last MULX. -/
private def x86MulRow (dst src : Nat → String) (top zero : String) : List String :=
  [x86Zero x86Low] ++
  ((List.range 4).flatMap fun j =>
    [x86Mul (src j) x86Low top, x86Bin "adcxq" x86Low (dst j)] ++
    if j < 3 then [x86Bin "adoxq" top (dst (j + 1))] else []) ++
  [x86Mov "$0" zero, x86Bin "adoxq" zero top, x86Bin "adcxq" zero top]

/-- The first row initializes the accumulator directly. Each subsequent row consumes
an input word from the same register that will hold its new top word. -/
private def x86Product : List String :=
  [x86Mul (b 0) (r 0) (r 4), x86Mul (b 1) (r 1) x86Low,
   x86Bin "addq" (r 4) (r 1), x86Mul (b 2) (r 2) (r 4),
   x86Bin "adcxq" x86Low (r 2), x86Mul (b 3) (r 3) x86Low,
   x86Bin "adcxq" (r 4) (r 3), x86Mov x86Low (r 4), x86Bin "adcq" "$0" (r 4)] ++
  ((List.range 3).flatMap fun j =>
    let i := j + 1
    [x86Mov (r (i + 4)) x86DX] ++ x86MulRow (fun k => r (k + i)) b (r (i + 4)) x86DX)

/-- Six off-diagonal products form the triangle in words 1–6. Then CF doubles that
triangle while OF adds the four diagonal products. Retire a0 into the high-half
scratch after its diagonal and retire a3 into the final result word. -/
private def x86Square (word : Nat → String) : List String :=
  [x86Mov (word 0) x86DX, x86Mul (word 1) (r 1) (r 4), x86Mul (word 2) (r 2) x86Low,
   x86Bin "addq" (r 4) (r 2), x86Mul (r 7) (r 3) (r 4), x86Bin "adcxq" x86Low (r 3),
   x86Bin "adcq" "$0" (r 4),
   x86Mov (word 1) x86DX, x86Zero (r 0), x86Mul (word 2) x86Low (r 5),
   x86Bin "adcxq" x86Low (r 3), x86Bin "adoxq" (r 5) (r 4),
   x86Mul (r 7) x86Low (r 5), x86Bin "adcxq" x86Low (r 4),
   x86Bin "adoxq" (r 0) (r 5), x86Bin "adcxq" (r 0) (r 5),
   x86Mov (word 2) x86DX, x86Mul (r 7) x86Low (r 6),
   x86Bin "addq" x86Low (r 5), x86Bin "adcq" "$0" (r 6),
   x86Zero (r 0), x86Mov (word 0) x86DX, x86Mul (word 0) (r 0) x86Low,
   x86Bin "adcxq" (r 1) (r 1), x86Bin "adoxq" x86Low (r 1)] ++
  ((List.range 2).flatMap fun j =>
    let i := j + 1
    let lo := r (2 * i)
    let hi := r (2 * i + 1)
    [x86Mov (word i) x86DX, x86Mul (word i) x86Low (word 0),
     x86Bin "adcxq" lo lo, x86Bin "adoxq" x86Low lo,
     x86Bin "adcxq" hi hi, x86Bin "adoxq" (word 0) hi]) ++
  [x86Mov (r 7) x86DX, x86Mul (r 7) x86Low (r 7),
   x86Bin "adcxq" (r 6) (r 6), x86Bin "adoxq" x86Low (r 6),
   x86Mov "$0" x86DX, x86Bin "adcxq" x86DX (r 7), x86Bin "adoxq" x86DX (r 7)]

private def x86CarryMask (k tmp : String) : List String :=
  [x86Bin "sbbq" tmp tmp, x86Bin "andq" k tmp]

private def x86PMAddSub (sub : Bool) : List String :=
  x86Chain sub b ++ x86CarryMask c x86Low ++
  x86Chain sub (fun i => if i == 0 then x86Low else "$0") ++ x86CarryMask c x86Low ++
  [x86Bin (if sub then "subq" else "addq") x86Low (r 0)]

private def x86PMHalf : List String :=
  let top := s 1
  [x86Mov (r 0) top, x86Bin "andq" "$1" top, x86Mov top x86Low, s!"negq {x86Low}",
   x86Bin "andq" c x86Low] ++
  x86Chain true (fun i => if i == 0 then x86Low else "$0") ++ [x86Bin "sbbq" "$0" top] ++
  ((List.range 4).map fun i => s!"shrdq $1, {if i == 3 then top else r (i + 1)}, {r i}")

/-- The fifth MULX folds the carry word from the high-half multiply. The final
carry-bit correction needs only two words, as in the portable reduction. -/
private def x86PMFold : List String :=
  [x86Mov c x86DX] ++
  x86MulRow r (fun i => r (i + 4)) (r 4) (r 5) ++
  [x86Mul (r 4) x86Low (r 4)] ++
  x86Chain false (fun i => if i == 0 then x86Low else if i == 1 then r 4 else "$0") ++
  x86CarryMask x86DX x86Low ++ [x86Bin "addq" x86Low (r 0), x86Bin "adcq" "$0" (r 1)]

private def x86C (p : LimbPrim) : List String :=
  let words (stem : String) := (List.range 4).map fun i => s!"{stem}{i}"
  let product := p == .mul256 || p == .mulModPM256
  let square := p == .sqr256 || p == .sqrModPM256 || p == .sqrNModPM256
  let repeated := p == .sqrNModPM256
  let fold := p == .mulModPM256 || p == .sqrModPM256 || repeated
  let v (i : Nat) := asmReg s!"v{i}"
  let remaining := asmReg "remaining"
  let tied := if product then [("dx", "a0"), ("r5", "a1"), ("r6", "a2"), ("r7", "a3")]
    else if repeated then (words "r").zip (words "a") ++ [("remaining", "count")]
    else if square then [("v0", "a0"), ("r7", "a3")]
    else if p == .mulAdd4x1 then (words "r").zip (words "c") ++ [("dx", "k")]
    else (words "r").zip (words "a")
  let high := if fold then (List.range 4).map (fun i => s!"r{i + 4}") else []
  let scratch := high ++
    (if product || square || p == .mulAdd4x1 then ["dx", "s0"]
     else if p == .halfModPM256 then ["s0", "s1"]
     else if p.isPM then ["s0"] else []) ++
    (if repeated then ["v0", "v1", "v2", "remaining"] else if square then ["v0"] else [])
  let outs := (p.outNames ++ scratch).map fun n =>
    let rw := if (tied.lookup n).isSome then "+&" else "=&"
    s!"[{n}] \"{rw}{if n == "dx" then "d" else "r"}\" ({localC n})"
  -- Keep c in an XMM register during products to leave a GPR for the output pointer.
  let ins := (p.argsOf.filter fun n => !(tied.any (·.2 == n))).map fun n =>
    s!"[{n}] \"{if fold && n == "c" then "x" else "r"}\" ({localC n})"
  let code := match p with
    | .add256c | .sub256b => x86Chain (p == LimbPrim.sub256b) b ++ ["setc %b[r4]", "movzbq %b[r4], %[r4]"]
    | .mulAdd4x1 => x86MulRow r a (r 4) x86DX
    | .mul256 => x86Product
    | .sqr256 => x86Square (fun i => if i == 0 then v 0 else a i)
    | .addModPM256 | .subModPM256 => x86PMAddSub (p == LimbPrim.subModPM256)
    | .halfModPM256 => x86PMHalf
    | .mulModPM256 => x86Product ++ x86PMFold
    | .sqrModPM256 => x86Square (fun i => if i == 0 then v 0 else a i) ++ x86PMFold
    | .sqrNModPM256 =>
      [x86Bin "testq" remaining remaining, "jz 2f", ".p2align 6", "1:"] ++
      ((List.range 3).map fun i => x86Mov (r i) (v i)) ++ [x86Mov (r 3) (r 7)] ++
      x86Square v ++ x86PMFold ++ [s!"decq {remaining}", "jnz 1b", "2:"]
  (if scratch.isEmpty then [] else [s!"  uint64_t {", ".intercalate (scratch.map localC)};"]) ++
  (tied.map fun (dst, src) => s!"  {localC dst} = {localC src};") ++ ["  __asm__("] ++
  (code.map fun line => s!"    \"{line}\\n\\t\"") ++
  ["    : " ++ ", ".intercalate outs, "    : " ++ ", ".intercalate ins, "    : \"cc\");"]

private def cWord (stem : String) (i : Nat) : String := s!"clv_{stem}{i}"

private def portableAddSub (sub : Bool) : List String :=
  let op := if sub then "-" else "+"
  let carry := if sub then " & 1" else ""
  ["  __uint128_t clv_t = 0;"] ++ (List.range 4).flatMap (fun i =>
    [s!"  clv_t = (__uint128_t){cWord "a" i} {op} {cWord "b" i} {op} ((clv_t >> 64){carry});",
     s!"  {cWord "r" i} = (uint64_t)clv_t;"]) ++
  [s!"  clv_r4 = (uint64_t)((clv_t >> 64){carry});"]

private def portableMulAdd : List String :=
  ["  __uint128_t clv_t = 0;"] ++ (List.range 4).flatMap (fun i =>
    [s!"  clv_t = (__uint128_t){cWord "a" i} * clv_k + {cWord "c" i} + (clv_t >> 64);",
     s!"  {cWord "r" i} = (uint64_t)clv_t;"]) ++ ["  clv_r4 = (uint64_t)(clv_t >> 64);"]

private def portableColumns (cross : Bool) : List String :=
  let first := if cross then 1 else 0
  let last := if cross then 5 else 6
  let rhs := if cross then "a" else "b"
  ["  uint64_t clv_lo = 0, clv_mid = 0, clv_hi;", "  __uint128_t clv_product, clv_sum;"] ++
  ((List.range (last - first + 1)).flatMap fun k =>
    let col := k + first
    ["  clv_hi = 0;"] ++ ((products cross col).flatMap fun (i, j) =>
      [s!"  clv_product = (__uint128_t){cWord "a" i} * {cWord rhs j};",
       "  clv_sum = (__uint128_t)clv_lo + (uint64_t)clv_product;",
       "  clv_lo = (uint64_t)clv_sum;",
       "  clv_sum = (__uint128_t)clv_mid + (clv_product >> 64) + (clv_sum >> 64);",
       "  clv_mid = (uint64_t)clv_sum;", "  clv_hi += (uint64_t)(clv_sum >> 64);"]) ++
    [s!"  {cWord "r" col} = clv_lo;", "  clv_lo = clv_mid; clv_mid = clv_hi;"]) ++
  [s!"  {cWord "r" (last + 1)} = clv_lo;"]

private def portableSquare : List String :=
  portableColumns true ++ ["  clv_sum = 0;"] ++
  ((List.range 6).flatMap fun j =>
    let w := cWord "r" (j + 1)
    [s!"  clv_sum = ((__uint128_t){w} << 1) + (clv_sum >> 64);", s!"  {w} = (uint64_t)clv_sum;"]) ++
  ["  clv_r7 = (uint64_t)(clv_sum >> 64);", "  clv_r0 = 0; clv_sum = 0;"] ++
  ((List.range 4).flatMap fun i =>
    let a := cWord "a" i
    let lo := cWord "r" (2 * i)
    let hi := cWord "r" (2 * i + 1)
    [s!"  clv_product = (__uint128_t){a} * {a};",
     s!"  clv_sum = (__uint128_t){lo} + (uint64_t)clv_product + (clv_sum >> 64);",
     s!"  {lo} = (uint64_t)clv_sum;",
     s!"  clv_sum = (__uint128_t){hi} + (clv_product >> 64) + (clv_sum >> 64);",
     s!"  {hi} = (uint64_t)clv_sum;"])

private def portablePMAdjust (sub : Bool) (carry : String) : List String :=
  let op := if sub then "-" else "+"
  let bit := if sub then " & 1" else ""
  [s!"  clv_t = (__uint128_t)clv_r0 {op} (clv_c & (0ULL - {carry}));",
   "  clv_r0 = (uint64_t)clv_t;"] ++
  ((List.range 3).flatMap fun j =>
    let d := cWord "r" (j + 1)
    [s!"  clv_t = (__uint128_t){d} {op} ((clv_t >> 64){bit});", s!"  {d} = (uint64_t)clv_t;"])

private def portablePMAddSub (sub : Bool) : List String :=
  ["  uint64_t clv_r4;"] ++ portableAddSub sub ++ portablePMAdjust sub "clv_r4" ++
  [s!"  clv_r0 {if sub then "-" else "+"}= clv_c & (0ULL - (uint64_t)((clv_t >> 64) & 1));"]

private def portablePMHalf : List String :=
  ["  uint64_t clv_odd = clv_a0 & 1;", "  __uint128_t clv_t;"] ++
  ((List.range 4).map fun i => s!"  {cWord "r" i} = {cWord "a" i};") ++
  portablePMAdjust true "clv_odd" ++
  ["  uint64_t clv_top = clv_odd - (uint64_t)((clv_t >> 64) & 1);"] ++
  ((List.range 4).map fun i =>
    let d := cWord "r" i
    let hi := if i == 3 then "clv_top" else cWord "r" (i + 1)
    s!"  {d} = ({d} >> 1) | ({hi} << 63);")

private def portablePMFold : List String :=
  ["  __uint128_t clv_t = 0;"] ++
  ((List.range 4).flatMap fun i =>
    let d := cWord "r" i
    [s!"  clv_t = (__uint128_t){cWord "r" (i + 4)} * clv_c + {d} + (clv_t >> 64);",
     s!"  {d} = (uint64_t)clv_t;"]) ++
  ["  __uint128_t clv_k = (clv_t >> 64) * clv_c;", "  clv_t = 0;"] ++
  ((List.range 4).flatMap fun i =>
    let d := cWord "r" i
    let k := if i == 0 then " + (uint64_t)clv_k" else if i == 1 then " + (clv_k >> 64)" else ""
    [s!"  clv_t = (__uint128_t){d}{k} + (clv_t >> 64);", s!"  {d} = (uint64_t)clv_t;"]) ++
  ["  clv_t = (__uint128_t)clv_r0 + (clv_c & (0ULL - (uint64_t)(clv_t >> 64)));",
   "  clv_r0 = (uint64_t)clv_t;", "  clv_r1 += (uint64_t)(clv_t >> 64);"]

private def portablePMProduct (square : Bool) : List String :=
  ["  uint64_t clv_r4, clv_r5, clv_r6, clv_r7;"] ++
  (if square then portableSquare else portableColumns false) ++ portablePMFold

private def portablePMSqrN : List String :=
  ((List.range 4).map fun i => s!"  {cWord "r" i} = {cWord "a" i};") ++
  ["  for (uint64_t clv_n = clv_count; clv_n != 0; --clv_n) {"] ++
  ((List.range 4).map fun i => s!"    uint64_t {cWord "a" i} = {cWord "r" i};") ++
  ((portablePMProduct true).map ("  " ++ ·)) ++ ["  }"]

def emitC (p : LimbPrim) (dsts args : List String) : Except String (List String) := do
  unless dsts.length == p.results && args.length == p.operands do
    throw s!"C backend: primitive {p.name}: wrong number of operands"
  let ins := (p.argsOf.zip args).map fun (n, x) => s!"  const uint64_t {localC n} = (uint64_t)({x});"
  let outs := (dsts.zip p.outNames).map fun (d, n) => s!"  {d} = {localC n};"
  let portable := match p with
    | .add256c => portableAddSub false
    | .sub256b => portableAddSub true
    | .mulAdd4x1 => portableMulAdd
    | .mul256 => portableColumns false
    | .sqr256 => portableSquare
    | .addModPM256 => portablePMAddSub false
    | .subModPM256 => portablePMAddSub true
    | .halfModPM256 => portablePMHalf
    | .mulModPM256 => portablePMProduct false
    | .sqrModPM256 => portablePMProduct true
    | .sqrNModPM256 => portablePMSqrN
  return ["{"] ++ ins ++ [s!"  uint64_t {", ".intercalate (p.outNames.map localC)};",
    "#if defined(__aarch64__) && !defined(CLEVER_NO_HW)"] ++ armC p ++
    [s!"#elif defined(__x86_64__) && !defined(CLEVER_NO_HW){if p == .add256c || p == .sub256b ||
        p == .addModPM256 || p == .subModPM256 || p == .halfModPM256 then ""
        else " && defined(__BMI2__) && defined(__ADX__)"}"] ++ x86C p ++ ["#else"] ++ portable ++
    ["#endif"] ++ outs ++ ["}"]

def emitLean (p : LimbPrim) (args : List String) : String :=
  s!"(clvLimb_{p.name} {" ".intercalate args})"

private def leanPMPrelude (used : List LimbPrim) : List String :=
  (if used.any isPM then
    [s!"def clvPMBase : Nat := {base}", s!"def clvPMN : Nat := {base ^ 4}",
     "def clvPMFold (c x : Nat) : Nat := x % clvPMN + c * (x / clvPMN)"]
   else []) ++
  (if used.any (fun p => p == .mulModPM256 || p == .sqrModPM256 || p == LimbPrim.sqrNModPM256) then
    ["def clvPMReduce (c x : Nat) : Nat := clvPMFold c (clvPMFold c (clvPMFold c x))"]
   else []) ++
  (if used.contains .addModPM256 then
    ["def clvPMAdd (a b c : Nat) : Nat :=",
     "  let t := clvPMFold c (a + b)",
     "  let lo := t % clvPMN",
     "  lo - lo % clvPMBase + (lo % clvPMBase + c * (t / clvPMN)) % clvPMBase"] else []) ++
  (if used.contains .subModPM256 then
    ["def clvPMSub (a b c : Nat) : Nat :=",
     "  let r := (a + clvPMN - b) % clvPMN",
     "  let k := if a < b then c else 0",
     "  let lo := (r + clvPMN - k) % clvPMN",
     "  let k' := if r < k then c else 0",
     "  lo - lo % clvPMBase + (lo % clvPMBase + clvPMBase - k') % clvPMBase"] else [])

def leanPrelude (used : List LimbPrim) : List String :=
  if used.isEmpty then [] else
  ["@[simp] def clvLimbJoin (a0 a1 a2 a3 : UInt64) : Nat :=",
   s!"  let base : Nat := {base}",
   "  a0.toNat + base * (a1.toNat + base * (a2.toNat + base * a3.toNat))",
   "@[simp] def clvLimbWord (n i : Nat) : UInt64 := UInt64.ofNat (n >>> (64 * i))"] ++
  leanPMPrelude used ++
  used.eraseDups.flatMap fun p =>
    let bn := if p == .mulAdd4x1 then "c" else "b"
    let rhs := s!"clvLimbJoin {bn}0 {bn}1 {bn}2 {bn}3"
    let body := match p with
      | .add256c => "a + b"
      | .sub256b => s!"a + {base ^ 4} - b"
      | .mulAdd4x1 => "a * k.toNat + b"
      | .mul256 => "a * b"
      | .sqr256 => "a * a"
      | .addModPM256 => "clvPMAdd a b c.toNat"
      | .subModPM256 => "clvPMSub a b c.toNat"
      | .halfModPM256 => "(a + (a % 2) * (clvPMN - c.toNat)) / 2"
      | .mulModPM256 => "clvPMReduce c.toNat (a * b)"
      | .sqrModPM256 => "clvPMReduce c.toNat (a * a)"
      | .sqrNModPM256 => "Nat.repeat (fun x => clvPMReduce c.toNat (x * x)) count.toNat a"
    let fields := (List.range p.results).map fun i =>
      if p == .sub256b && i == 4 then "(if a < b then 1 else 0)" else s!"clvLimbWord t {i}"
    [s!"@[simp] def clvLimb_{p.name} ({" ".intercalate p.argsOf} : UInt64) : {" × ".intercalate (List.replicate p.results "UInt64")} :=",
     "  let a := clvLimbJoin a0 a1 a2 a3"] ++
    (if p.operands < 8 then [] else [s!"  let b := {rhs}"]) ++
    [s!"  let t : Nat := {body}", s!"  ({", ".intercalate fields})"]

private abbrev Build := StateM XB

private def wordBin (op : BinOp) (x y : Operand) : Build Operand := do
  let (next, word) := (← get).bin op .w64 x y
  set next
  return word

private def zero : Operand := .imm .w64 0

/-- One wrapping add or subtract with a carry/borrow encoded as a U64 0 or 1. -/
private def wordChain (sub : Bool) (x y carry : Operand) : Build (Operand × Operand) := do
  let op := if sub then BinOp.sub else .add
  let xy ← wordBin op x y
  let r ← wordBin op xy carry
  let c0 ← if sub then wordBin .ult x y else wordBin .ult xy x
  let c1 ← if sub then wordBin .ult xy carry else wordBin .ult r xy
  let (builder, c) := (← get).bin .or .w1 c0 c1
  let (builder, dst) := builder.temp (.bv .w64)
  set (builder.push (.zext dst .w1 .w64 c))
  return (r, .local dst)

private def flowChain (sub : Bool) (xs ys : List Operand) : Build (List Operand) := do
  let mut carry := zero
  let mut rs := #[]
  for (x, y) in xs.zip ys do
    let (word, next) ← wordChain sub x y carry
    carry := next
    rs := rs.push word
  return rs.toList ++ [carry]

private def flowProduct (x y : Operand) : Build (Operand × Operand) := do
  return (← wordBin .mul x y, ← wordBin .mulhiU x y)

private def flowColumns (cross : Bool) (xs ys : List Operand) : Build (List Operand) := do
  let mut lo := zero
  let mut mid := zero
  let mut rs := #[]
  for col in List.range (if cross then 6 else 7) do
    let mut hi := zero
    for (i, j) in products cross col do
      let (pl, ph) ← flowProduct (xs[i]?.getD zero) (ys[j]?.getD zero)
      let (low, carry) ← wordChain false lo pl zero
      let (middle, carry) ← wordChain false mid ph carry
      lo := low
      mid := middle
      hi ← wordBin .add hi carry
    rs := rs.push lo
    lo := mid
    mid := hi
  return rs.toList ++ [lo]

private def flowMulAdd (xs : List Operand) (k : Operand) (ys : List Operand) : Build (List Operand) := do
  let products ← xs.mapM (flowProduct · k)
  let low := products.map (·.1)
  let high := products.map (·.2)
  let product ← flowChain false (low ++ [zero]) (zero :: high)
  return (← flowChain false (product.take 5) (ys ++ [zero])).take 5

private def flowSquare (a : List Operand) : Build (List Operand) := do
  let cross ← flowColumns true a a
  let twice ← flowChain false cross cross
  let diag ← a.mapM fun x => do
    let (lo, hi) ← flowProduct x x
    return [lo, hi]
  return (← flowChain false twice diag.flatten).take 8

private def flowCorrection (c bit : Operand) : Build Operand := do
  wordBin .and c (← wordBin .sub zero bit)

private def flowPMFold (x : List Operand) (c : Operand) : Build (List Operand) := do
  let t ← flowMulAdd (x.drop 4) c (x.take 4)
  let (lo, hi) ← flowProduct (t[4]?.getD zero) c
  let u ← flowChain false (t.take 4) [lo, hi, zero, zero]
  let k ← flowCorrection c (u[4]?.getD zero)
  let r ← flowChain false (u.take 2) [k, zero]
  return r.take 2 ++ (u.drop 2).take 2

private def flowPMAddSub (sub : Bool) (a b : List Operand) (c : Operand) : Build (List Operand) := do
  let t ← flowChain sub a b
  let k ← flowCorrection c (t[4]?.getD zero)
  let u ← flowChain sub (t.take 4) [k, zero, zero, zero]
  let k' ← flowCorrection c (u[4]?.getD zero)
  let lo ← wordBin (if sub then .sub else .add) (u.headD zero) k'
  return lo :: (u.drop 1).take 3

private def flowPMHalf (a : List Operand) (c : Operand) : Build (List Operand) := do
  let odd ← wordBin .and (a.headD zero) (.imm .w64 1)
  let k ← flowCorrection c odd
  let t ← flowChain true a [k, zero, zero, zero]
  let top ← wordBin .sub odd (t[4]?.getD zero)
  (t.take 4).zip ((t.drop 1).take 3 ++ [top]) |>.mapM fun (lo, hi) => do
    wordBin .or (← wordBin .lshr lo (.imm .w64 1)) (← wordBin .shl hi (.imm .w64 63))

private def flowWords (p : LimbPrim) (args : List Operand) : Build (List Operand) := do
  let a := args.take 4
  let b := (args.drop 4).take 4
  let c := args[p.operands - 1]?.getD zero
  match p with
  | .add256c => flowChain false a b
  | .sub256b => flowChain true a b
  | .mul256 => flowColumns false a b
  | .mulAdd4x1 => flowMulAdd a (b.headD zero) (args.drop 5)
  | .sqr256 => flowSquare a
  | .addModPM256 => flowPMAddSub false a b c
  | .subModPM256 => flowPMAddSub true a b c
  | .halfModPM256 => flowPMHalf a c
  | .mulModPM256 => flowPMFold (← flowColumns false a b) c
  | .sqrModPM256 => flowPMFold (← flowSquare a) c
  | .sqrNModPM256 => pure []

/-- Straight-line scalar expansion for Wasm, JS and other targets without the C lowering. -/
def expand? (p : LimbPrim) (dsts : List LocalId) (args : List Operand) (fresh : LocalId) :
    Option Expansion :=
  if p == LimbPrim.sqrNModPM256 || dsts.length != p.results || args.length != p.operands then none else
  let (words, builder) := (flowWords p args).run { next := fresh }
  some ((dsts.zip words).foldl (fun b (d, x) => b.push (.mov d x)) builder).done

end LimbPrim
end Clever
