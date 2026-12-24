import Clever.Core.Core
import Clever.Core.Strings
import Clever.Kernel.Rec.Check
import Clever.Kernel.Rec.CoreTy

/-!
# Clever.Kernel.Rec.FromCore — elaborated Core to the data kernel's terms (SPEC-v3 §9.3 K1)

The word translation (`Clever/Kernel/FromCore.lean`) unfolds every call and knows scalars
only. This one keeps functions as functions of a signature (`Rec.Sig`), so recursive functions
translate, and gives enums, records and tuples values:

| Core | kernel |
|---|---|
| `Bool`, `U8`..`U128`, `I8`..`I128` | `bool`, `bv w` |
| `Unit` | `unit` |
| a tuple or a record of `n` components | nested pairs, the last component unpaired |
| an `enum` (also `T?` and `Result`) | a datatype; variant `k`'s payload is the tuple of its fields |
| a function of `n` parameters | a function of the tuple of its parameters |

A `&` parameter is its value (it cannot change during the call). `requires` clauses trap at
the start of the body. A call inside a measured recursive group traps unless the callee's
measure is smaller (`recMeasure`), as `Lower` emits it; structural recursion has no guard.

Like the word translation this is **tested** (§9.6): `clever kernel diff` runs the translated
functions against the interpreter. Every signature it builds is also checked by the kernel's own
type checker (`Sig.ok`) before any proof is accepted. On the data fragment (Booleans, words,
`Unit`, tuples, records and enums: operators, conversions, `if`, `when`, blocks, constructors
and fields, no calls or loops) it is also **proven** to preserve Core's meaning, traps included,
in the signature a law is checked in under its least fixed point
(`Clever/Kernel/Rec/FromCoreSound.lean`, against `Clever/Kernel/Rec/CoreSem.lean`); for that
the translation is a structural recursion on a budget (`recFuel`), as the word translation is.
What the proof of calls needs of the state is kept by construction: a call finds its callee
among the Core functions translated (`St.userFns`), never by a name a join point or a helper
could share; a call is taken for total only when its callee is a registered sequence helper
(`totalFn`); a join point passes the locals as they are looked up (`visible`); the functions
whose body was translated directly are certified (`St.cert`), and a body translated by the
continuation-passing translation is checked to have only extended the state (`extendsSt`).

Not translated yet (refused with `not in the kernel fragment: …`): `&mut` parameters, heap
values (`Buf`, `Bytes`, `Map`), arrays, slices, `while`, `for` over bounds that are not
literals, early `return`, externs, `suspend` functions. Signed arithmetic is written with
the unsigned operations (`Signed`), so the kernel itself has no signed operation.
-/

namespace Clever.Kernel.Rec.FromCore

open Clever.Core
open Clever.Kernel (BOp COp)

abbrev RTy := Clever.Kernel.Rec.Ty
abbrev CTy := Clever.Core.Ty

/-- A term with its type. -/
structure TT where
  tm : Tm
  ty : RTy
  deriving Inhabited

/-- A loop invariant's laws (SPEC-v3 §9.7, "Loop invariants"; built by `loopInvK`). The
variables of both laws are the loop's locals in the order of `names`: the ones a pass does not
change (`ro`, `hi` of a `for` among them), the counter (`for`) or `first` and `prev` (`while`),
then the ones a pass changes (`rw`).

* `step`: the invariant and the loop's test (`i < hi`, or `c`) imply the invariant after one
  pass (`pass(..)` is `Next(rw')`: at `i + 1`, and for a `while` with `c` again the measure
  below this pass's), at a `break` (`Brk(rw')`), and the function's `ensures` at a `return`
  (`Ret(v)`, when it has them);
* `exit`: the invariant (and `i ≤ hi`, or for a `while` "`c` evaluates, and the measure
  decreased unless `first`") implies the invariant of the loop function's answer, at `i = hi`
  (without a `break`) and with `!c` (a `while` without `break`).

Both are ordinary laws over the signature, checked by the kernel; nothing here is trusted
except, like the rest of this file, that the loop function is the loop. -/
structure InvGen where
  name : String
  fname : String
  isFor : Bool
  /-- The loop function, the pass function and the dispatch of a pass's answer. -/
  lf : Nat
  pass : Nat
  disp : Nat
  passData : Nat
  /-- `[Done(state), Ret(final)]` when the body can `return`. -/
  ctl : Option Nat
  names : List String
  tys : List Ty
  /-- The number of locals a pass does not change, and of those it changes. -/
  nro : Nat
  nrw : Nat
  /-- A `for`'s bound over the variables (a variable of its own, or the bound's term when it
  reads only locals no pass changes). -/
  hiT : Tm
  /-- The width of the counter (`for`) or of the measure (`while`). -/
  w : Nat
  hasBrk : Bool
  /-- The invariant, the condition and the measure (`hi -% i` for a `for`) over the variables. -/
  inv : Tm
  cond : Tm
  meas : Tm
  /-- The function's `ensures` at variable `names.length` (the result), at a `return`. -/
  retFact : Option Tm
  step : Law
  exit : Law
  /-- The invariant on entry as a law over the function's parameters (under its `requires`),
  when the loop is reached on every path of the function's own body; otherwise the start is
  proven where a law reaches the loop. -/
  start : Option Law := none
  startNames : List String := []
  start? : Option String
  step? : Option String
  deriving Inhabited

structure St where
  /-- Datatypes by their Core type; the payload types of the constructors. -/
  datas : Array (CTy × List RTy) := #[]
  /-- Functions by name (the body is a placeholder while the function is being translated). -/
  fns : Array (String × Fn) := #[]
  /-- Current values of the locals in scope. -/
  env : List (String × TT) := []
  /-- Effects recorded so far, oldest first. -/
  eff : Array Tm := #[]
  /-- A `when` scrutinee that is a call, bound to a hidden local while its arms are
  translated (the arms read its payload through the same expression). -/
  memo : List (Expr × String) := []
  /-- The laws of the loop invariants translated so far (SPEC-v3 §9.7). -/
  invs : Array InvGen := #[]
  /-- The loops (by the id `loopInvK` gives them) whose body has a `break`. -/
  broke : List Nat := []
  /-- The dispatch function `loopInvK` made last. -/
  dispN : Nat := 0
  /-- The `decreases` components of each function that has a measure, over one
  variable per parameter: the induction its totality lemma is proven by. -/
  measures : Array (Nat × List Tm) := #[]
  /-- The Core functions translated (or being translated) so far, by name: their index in
  `fns`. A call finds its callee here, never among the functions the translation made itself
  (join points `f$k`, continuations `f.k<n>`, sequence helpers `$len<d>`), whose names are not
  Core's to choose. -/
  userFns : List (String × Nat) := []
  /-- The sequence helpers made so far (`helperFn`), by name. -/
  helpers : List (String × Nat) := []
  /-- The Core functions whose body was translated by the direct translation (`fnBody`), whose
  meaning `Clever/Kernel/Rec/FromCoreSound.lean` proves preserved. A body translated by the
  continuation-passing translation (`exprK`: a `return` before the end, a loop, `&mut`, or a
  term too large otherwise) is not among them, and neither is a function first translated
  inside one (its certificates are dropped when that body is done). -/
  cert : List Nat := []

abbrev M := StateT St (Except String)

def refuse {α} (what : String) : M α := throw s!"not in the kernel fragment: {what}"

/-! ## Tuples -/

def tupleTy : List RTy → RTy
  | [] => .unit
  | [t] => t
  | t :: ts => .pair t (tupleTy ts)

def tupleTm : List Tm → Tm
  | [] => .lit .unit
  | [t] => t
  | t :: ts => .op2 .pair t (tupleTm ts)

/-- Component `i` of a tuple of `n` components. -/
def proj : Nat → Nat → Tm → Tm
  | 0, _, t | 1, _, t => t
  | _ + 2, 0, t => .op1 .fst t
  | n + 2, i + 1, t => proj (n + 1) i (.op1 .snd t)

/-! ## Sizes and effects -/

/-- The size of a term, counting at most `budget + 1` nodes. -/
def sizeUpTo (budget : Nat) : Tm → Nat
  | .var _ | .lit _ | .trap _ => 1
  | .op1 _ a | .call _ a => sizeUpTo budget a + 1
  | .op2 _ a b =>
    let x := sizeUpTo budget a
    if x > budget then x else x + sizeUpTo (budget - x) b + 1
  | .ite c a b =>
    let x := sizeUpTo budget c
    if x > budget then x else
    let y := sizeUpTo (budget - x) a
    if x + y > budget then x + y else x + y + sizeUpTo (budget - x - y) b + 1

def maxSize : Nat := 100000

/-- Translate a function without loops, `return` or `&mut` with join points too when a local
is bound to a call (so the call is evaluated once). -/
def sharePlain : Bool := false

def checkSize (t : Tm) : M Unit :=
  if sizeUpTo maxSize t > maxSize then refuse s!"a term of more than {maxSize} nodes" else pure ()

/-- Can evaluation trap or run out of fuel? (a call, a trap, a payload of the wrong variant) -/
def mayFail : Tm → Bool
  | .trap _ | .call .. => true
  | .var _ | .lit _ => false
  | .op1 o a => (match o with | .untag _ => true | _ => false) || mayFail a
  | .op2 _ a b => mayFail a || mayFail b
  | .ite c a b => mayFail c || mayFail a || mayFail b

def seqs (effs : List Tm) (t : Tm) : Tm := effs.foldr Tm.seq t

/-- A `val` bound to a term with a call, or larger than this, is shared (`tailStmts`). -/
def shareSize : Nat := 32

/-- Does the term call a function? -/
def hasCall : Tm → Bool
  | .call .. => true
  | .var _ | .lit _ | .trap _ => false
  | .op1 _ a => hasCall a
  | .op2 _ a b => hasCall a || hasCall b
  | .ite c a b => hasCall c || hasCall a || hasCall b

/-- The effects as one Boolean term (`true` when none fails). -/
def effTerm (effs : Array Tm) : Tm := seqs effs.toList .tt

def pushEff (t : Tm) : M Unit := modify fun s => { s with eff := s.eff.push t }

/-- `mayFail`, where the calls of the functions `total` names evaluate at every argument of
their type (the sequence operations `len`, `app`, `take`, `drop`, `rep`, structural). -/
def mayFailT (total : Nat → Bool) : Tm → Bool
  | .trap _ => true
  | .call f a => !total f || mayFailT total a
  | .var _ | .lit _ => false
  | .op1 o a => (match o with | .untag _ => true | _ => false) || mayFailT total a
  | .op2 _ a b => mayFailT total a || mayFailT total b
  | .ite c a b => mayFailT total c || mayFailT total a || mayFailT total b

def totalHelper (name : String) : Bool :=
  ["$len", "$app", "$take", "$drop", "$rep"].any fun (p : String) => name.startsWith p

/-- The functions `mayFailT` may take for total: the sequence helpers `helperFn` made that
evaluate at every argument of their type (`totalHelper`), and only those — a Core function
or a join point whose name looks like a helper's is not one. -/
def totalFn (st : St) (f : Nat) : Bool :=
  match st.fns[f]? with
  | some (n, _) => totalHelper n && st.helpers.contains (n, f)
  | none => false

def record (t : Tm) : M Unit := do
  checkSize t
  if mayFailT (totalFn (← get)) t then pushEff t else pure ()

def lookupVar (n : String) : M TT := do
  match (← get).env.lookup n with
  | some v => pure v
  | none => throw s!"kernel translation: unbound variable {n}"

/-- The locals as their values are looked up: the first binding of each name (the locals have
no other in practice; `bindVar` never makes another). -/
def visible : List (String × TT) → List (String × TT)
  | [] => []
  | (x, t) :: rest => (x, t) :: (visible rest).filter (·.1 != x)

def bindVar (n : String) (v : TT) : M Unit := do
  checkSize v.tm
  modify fun s => { s with env := (n, v) :: s.env.filter (·.1 != n) }

def mkIte (c : Tm) (a b : TT) : M TT := do
  if a.ty != b.ty then throw "kernel translation: branches of different types"
  if a.tm == b.tm then return a
  return ⟨.ite c a.tm b.tm, a.ty⟩

/-- The locals of `saved` after a branch on `c`: each is its value in `ea` where `c` holds and
in `eb` where it does not (its value in `saved` where a branch does not have it). -/
def mergeEnv (c : Tm) (ea eb : List (String × TT)) :
    List (String × TT) → M (List (String × TT))
  | [] => pure []
  | (n, v0) :: rest => do
    let x ← mkIte c ((ea.lookup n).getD v0) ((eb.lookup n).getD v0)
    let r ← mergeEnv c ea eb rest
    pure ((n, x) :: r)

def bvLit (w n : Nat) : TT := ⟨.bvLit w n, .bv w⟩
def boolT (t : Tm) : TT := ⟨t, .bool⟩

def asBV (v : TT) : M Nat :=
  match v.ty with
  | .bv w => pure w
  | _ => throw "kernel translation: expected a word"

def asBool (v : TT) : M Tm :=
  if v.ty == .bool then pure v.tm else throw "kernel translation: expected a Bool"

/-! ## Fuel

The translation is a structural recursion on a budget that bounds its nesting depth, as in the
word translation (`Clever/Kernel/FromCore.lean`): a `partial def` is opaque to Lean, so nothing
could be proven about what it builds (`Clever/Kernel/Rec/FromCoreSound.lean`). The budget is
far beyond any program; running out is a refusal. -/

def recFuel : Nat := 100000

def tooDeep {α} : M α := throw "kernel translation: nested too deeply"

/-! ## Types -/

/-- The kernel type of a Core type; an enum is registered as a datatype the first time. -/
def tyOfN (fuel : Nat) (p : Program) (t0 : CTy) : M RTy := do
  let fu + 1 := fuel | tooDeep
  -- `String`, `Map` and `Set` are `Bytes` (a record's field types are not erased)
  let t := eraseTyT t0
  match t with
  | .bool => pure .bool
  | .uint w | .sint w => pure (.bv w.bits)
  | .unit => pure .unit
  | .tuple ts => tupleTy <$> ts.mapM (tyOfN fu p)
  | .record n =>
    match p.findData? n with
    | some d => tupleTy <$> d.fields.mapM (fun f => tyOfN fu p f.ty)
    | none => throw s!"kernel translation: unknown record {n}"
  | .adt .. =>
    match (← get).datas.findIdx? (tyEq ·.1 t) with
    | some i => pure (.data i)
    | none =>
      let some dd := RecordEnv.enumDef? p.datas t | refuse s!"the type {t}"
      let i := (← get).datas.size
      modify fun s => { s with datas := s.datas.push (t, []) }
      let payloads ← dd.variants.mapM fun v => tupleTy <$> v.fields.mapM (fun f => tyOfN fu p f.ty)
      modify fun s => { s with datas := s.datas.set! i (t, payloads) }
      pure (.data i)
  -- an array, a slice, a `Buf<T>` (`Bytes`, and `Map`/`String` after erasure): a list of its
  -- elements (`Rec/FromCore` § Sequences), one datatype per element type
  | .buf e | .array e _ | .slice e =>
    let key : CTy := .buf e
    match (← get).datas.findIdx? (tyEq ·.1 key) with
    | some i => pure (.data i)
    | none =>
      let i := (← get).datas.size
      modify fun s => { s with datas := s.datas.push (key, []) }
      let E ← tyOfN fu p e
      modify fun s => { s with datas := s.datas.set! i (key, [.unit, .pair E (.data i)]) }
      pure (.data i)
  | t => refuse s!"values of type {t} (floats, vectors and raw pointers are not translated; a law over them is tested by `clever test`, not proven)"

def tyOf (p : Program) (t : CTy) : M RTy := tyOfN recFuel p t

/-- The number of fields of variant `k` of an enum type. -/
def variantArity (p : Program) (t : CTy) (k : Nat) : M Nat :=
  match RecordEnv.enumDef? p.datas t with
  | some dd =>
    match dd.variants[k]? with
    | some v => pure v.fields.length
    | none => throw s!"kernel translation: {t} has no variant {k}"
  | none => throw s!"kernel translation: {t} is not an enum"

def recordArity (p : Program) (n : String) : M Nat :=
  match p.findData? n with
  | some d => pure d.fields.length
  | none => throw s!"kernel translation: unknown record {n}"

/-! ## Operators -/

def constValue (v : Value) : M TT :=
  match v with
  | .bool b => pure (boolT (.lit (.bool b)))
  | .uint w n | .sint w n => pure (bvLit w.bits n)
  | _ => refuse "constants that are not scalars"

def op2 (o : Op2) (a b : Tm) : Tm := .op2 o a b
def bin (o : BOp) (a b : Tm) : Tm := .op2 (.bin o) a b
def cmp (o : COp) (a b : Tm) : Tm := .op2 (.cmp o) a b

/-! ## Signed arithmetic

`I8`..`I128` are words; their operations are written with the unsigned ones (two's
complement), so the kernel and its soundness proof are unchanged. `x` is negative iff
`x ≥ 2^(w-1)` unsigned; sign extension is `cast (x ^ 2^(w-1)) - 2^(w-1)` at the wider width;
the traps are the ones `Lower` emits (SPEC-v2 §2.3): overflow of `+ - *` outside
`[-2^(w-1), 2^(w-1))`, division by zero and `MIN / -1`, a shift amount of at least `w`. -/

namespace Signed

def msb (w : Nat) : Tm := .bvLit w (2 ^ (w - 1))
/-- `x < 0`. -/
def neg (w : Nat) (x : Tm) : Tm := .op2 (.cmp .ule) (msb w) x
/-- `x < y`, signed. -/
def slt (w : Nat) (x y : Tm) : Tm :=
  .op2 (.cmp .ult) (.op2 (.bin .xor) x (msb w)) (.op2 (.bin .xor) y (msb w))
/-- Sign extension (or the identity) from `fw` to `tw ≥ fw` bits. -/
def sext (fw tw : Nat) (x : Tm) : Tm :=
  if fw == tw then x else
  .op2 (.bin .sub) (.op1 (.cast tw) (.op2 (.bin .xor) x (msb fw))) (.bvLit tw (2 ^ (fw - 1)))
/-- `|x|` as an unsigned word (`|MIN| = 2^(w-1)`). -/
def uabs (w : Nat) (x : Tm) : Tm := .ite (neg w x) (.op2 (.bin .sub) (.bvLit w 0) x) x
/-- `x * y` at `2w` bits, exact. -/
def wideMul (w : Nat) (x y : Tm) : Tm := .op2 (.bin .mul) (sext w (2 * w) x) (sext w (2 * w) y)

/-- A signed operator of Core on two `w`-bit words, `none` if it is not one. -/
def binop (w : Nat) (op : BinOp) (x y : Tm) : Option Tm :=
  let T : Ty := .bv w
  let bin (o : BOp) (a b : Tm) : Tm := .op2 (.bin o) a b
  let lit (n : Nat) : Tm := .bvLit w n
  -- the sign bit of `a` is set: `a ≥ 2^(w-1)`
  let ovf (a : Tm) : Tm := neg w a
  match op with
  | .saddChecked =>
    let s := bin .add x y
    some (.assert T (.bnot (ovf (bin .and (bin .xor x s) (bin .xor y s)))) s)
  | .ssubChecked =>
    let s := bin .sub x y
    some (.assert T (.bnot (ovf (bin .and (bin .xor x y) (bin .xor x s)))) s)
  | .smulChecked =>
    -- the exact product, shifted by 2^(w-1), is below 2^w
    let p := bin .add (wideMul w x y) (.bvLit (2 * w) (2 ^ (w - 1)))
    some (.assert T (.op2 (.cmp .ult) p (.bvLit (2 * w) (2 ^ w))) (bin .mul x y))
  | .sdivChecked | .sremChecked =>
    let ax := uabs w x
    let ay := uabs w y
    let r := if op == .sdivChecked then
        .ite (.bnot (.op2 .eq (neg w x) (neg w y))) (bin .sub (lit 0) (bin .udiv ax ay)) (bin .udiv ax ay)
      else .ite (neg w x) (bin .sub (lit 0) (bin .urem ax ay)) (bin .urem ax ay)
    let minDivMinusOne := Tm.band (.op2 (.cmp .eq) x (lit (2 ^ (w - 1)))) (.op2 (.cmp .eq) y (lit (2 ^ w - 1)))
    some (.assert T (.bnot (.op2 (.cmp .eq) y (lit 0))) (.assert T (.bnot minDivMinusOne) r))
  | .ashrChecked | .ashrInRange =>
    -- `(x ^ msb) >> k` minus `msb >> k`: the floor of the signed value over 2^k
    let r := bin .sub (bin .lshr (bin .xor x (msb w)) y) (bin .lshr (msb w) y)
    some (if op == .ashrChecked then .assert T (.op2 (.cmp .ult) y (lit w)) r else r)
  | _ => none

/-- `x.checkedT()` from `fw` bits (`fs`: signed) to `tw` bits (`ts`): the number must fit. -/
def checkedCast (fs : Bool) (fw : Nat) (ts : Bool) (tw : Nat) (x : Tm) : Tm :=
  let ule (n : Nat) : Tm := .op2 (.cmp .ule) x (.bvLit fw n)
  let fits : List Tm :=
    if fs then
      if ts then
        if tw < fw then
          [.bnot (slt fw x (.bvLit fw (2 ^ fw - 2 ^ (tw - 1)))),
           .bnot (slt fw (.bvLit fw (2 ^ (tw - 1) - 1)) x)]
        else []
      else
        -- not negative, and below 2^tw
        [.bnot (neg fw x)] ++ (if tw < fw then [ule (2 ^ tw - 1)] else [])
    else
      let mx := if ts then 2 ^ (tw - 1) - 1 else 2 ^ tw - 1
      if mx < 2 ^ fw - 1 then [ule mx] else []
  let conv : Tm :=
    if tw ≤ fw then (if tw == fw then x else .op1 (.cast tw) x)
    else if fs then sext fw tw x else .op1 (.cast tw) x
  fits.foldr (fun c t => .assert (.bv tw) c t) conv

end Signed

def binop (op : BinOp) (a b : TT) : M TT := do
  match a.ty with
  | .bool =>
    let x := a.tm; let y ← asBool b
    match op with
    | .and => pure (boolT (.band x y))
    | .or => pure (boolT (.bor x y))
    | .eq => pure (boolT (.eq x y))
    | .ne => pure (boolT (.bnot (.eq x y)))
    -- non-short-circuit `&`, `|`, `^`: both operands are evaluated
    | .band => pure (boolT (.seq y (.band x y)))
    | .bor => pure (boolT (.seq y (.bor x y)))
    | .bxor => pure (boolT (.bnot (.eq x y)))
    | _ => refuse s!"Boolean operator {op.toString}"
  | .bv w =>
    let x := a.tm; let y := b.tm
    if b.ty != .bv w then throw "kernel translation: operands of different widths"
    let T : RTy := .bv w
    let word (t : Tm) : M TT := pure ⟨t, T⟩
    let lit (n : Nat) : Tm := .bvLit w n
    let wide (t : Tm) : Tm := .op1 (.cast (2 * w)) t
    let msb := lit (2 ^ (w - 1))
    match op with
    | .addChecked => let s := bin .add x y; word (.assert T (.bnot (cmp .ult s x)) s)
    | .subChecked => word (.assert T (.bnot (cmp .ult x y)) (bin .sub x y))
    | .mulChecked =>
      let hi : Tm := .op1 (.extract w w) (bin .mul (wide x) (wide y))
      word (.assert T (cmp .eq hi (lit 0)) (bin .mul x y))
    | .addWrap => word (bin .add x y)
    | .subWrap => word (bin .sub x y)
    | .mulWrap => word (bin .mul x y)
    | .udivChecked => word (.assert T (.bnot (cmp .eq y (lit 0))) (bin .udiv x y))
    | .uremChecked => word (.assert T (.bnot (cmp .eq y (lit 0))) (bin .urem x y))
    | .udivNZ => word (bin .udiv x y)
    | .uremNZ => word (bin .urem x y)
    | .band => word (bin .and x y)
    | .bor => word (bin .or x y)
    | .bxor => word (bin .xor x y)
    | .shlChecked => word (.assert T (cmp .ult y (lit w)) (bin .shl x y))
    | .lshrChecked => word (.assert T (cmp .ult y (lit w)) (bin .lshr x y))
    | .shlInRange => word (bin .shl x y)
    | .lshrInRange => word (bin .lshr x y)
    | .eq => pure (boolT (.eq x y))
    | .ne => pure (boolT (.bnot (.eq x y)))
    | .ult => pure (boolT (cmp .ult x y))
    | .ule => pure (boolT (cmp .ule x y))
    | .ugt => pure (boolT (cmp .ult y x))
    | .uge => pure (boolT (cmp .ule y x))
    -- signed comparisons: unsigned ones with the sign bit flipped
    | .slt => pure (boolT (cmp .ult (bin .xor x msb) (bin .xor y msb)))
    | .sle => pure (boolT (cmp .ule (bin .xor x msb) (bin .xor y msb)))
    | .sgt => pure (boolT (cmp .ult (bin .xor y msb) (bin .xor x msb)))
    | .sge => pure (boolT (cmp .ule (bin .xor y msb) (bin .xor x msb)))
    | _ =>
      match Signed.binop w op x y with
      | some t => word t
      | none => refuse s!"operator {op.toString} on words"
  | _ =>
    -- equality of values of one type (enums, tuples)
    if a.ty != b.ty then throw "kernel translation: operands of different types"
    match op with
    | .eq => pure (boolT (.eq a.tm b.tm))
    | .ne => pure (boolT (.bnot (.eq a.tm b.tm)))
    | _ => refuse s!"operator {op.toString} on values that are not words"

/-- Rotation by `k mod w`: `(x >> m) | (x << (w - m))`, `m = k % w` (a shift by `w` is 0). -/
def rot (w : Nat) (left : Bool) (x k : Tm) : Tm :=
  let m := bin .urem k (.bvLit w w)
  let r := bin .sub (.bvLit w w) m
  if left then bin .or (bin .shl x m) (bin .lshr x r) else bin .or (bin .lshr x m) (bin .shl x r)

/-- `ms₁` is lexicographically smaller than `ms₂` (components paired). -/
def lexLt : List (Tm × Tm) → Tm
  | [] => .ff
  | [(a, b)] => cmp .ult a b
  | (a, b) :: rest => .bor (cmp .ult a b) (.band (cmp .eq a b) (lexLt rest))

/-! ## Sequences: arrays, slices and `Buf<T>` as lists

An `Array<T, n>`, a `Slice<T>` and a `Buf<T>` (so `Bytes`, and `Map` and `String`, which
`Core/Strings.lean` erases to `Bytes`) are values: a list of their elements, the datatype
`[Nil, Cons(T, list)]` (constructor 0 and 1), one per element type. A `Buf` is copy-on-write
(SPEC-v3 §2.2), so a write to one reference never shows through another: value semantics.
The operations are functions of the signature, made once per element type (`len`, `get`,
`set`, `app`, `take`, `drop`, `rep`) and once per width for the integer loads and stores of
`Bytes`; an access out of bounds traps, as in the interpreter: `get` and `set` trap on
`Nil`, and the slice and integer operations check their bounds first, exactly as `SliceOp`
states them. -/

def v0 : Tm := .var 0
def u64 (n : Nat) : Tm := .bvLit 64 n
def nilTm (d : Nat) : Tm := .op1 (.tag d 0) (.lit .unit)
def consTm (d : Nat) (h t : Tm) : Tm := .op1 (.tag d 1) (.op2 .pair h t)
def isNilTm (xs : Tm) : Tm := .op1 (.isTag 0) xs
def headTm (xs : Tm) : Tm := .op1 .fst (.op1 (.untag 1) xs)
def tailTm (xs : Tm) : Tm := .op1 .snd (.op1 (.untag 1) xs)
def pairTm (a b : Tm) : Tm := .op2 .pair a b

/-- The element type of the list datatype `T`. -/
def listElem (T : RTy) : M (Nat × RTy) := do
  let .data d := T | throw "kernel translation: expected an array, a slice or a buffer"
  match (← get).datas[d]? with
  | some (.buf _, [.unit, .pair E (.data d')]) =>
    if d' == d then pure (d, E) else throw "kernel translation: not a list datatype"
  | _ => throw "kernel translation: expected an array, a slice or a buffer"

/-- A function of the signature made by the translation (named `name`, made once). -/
def helperFn (name : String) (arg ret : RTy) (body : Nat → Tm) : M Nat := do
  match (← get).helpers.lookup name with
  | some i => pure i
  | none =>
    let i := (← get).fns.size
    modify fun s => { s with fns := s.fns.push (name, { arg, ret, body := body i }),
                             helpers := (name, i) :: s.helpers }
    pure i

/-- `len(xs)`: the number of elements (a `U64`; a list longer than `2^64 - 1` cannot exist in
a program, its length wraps here). -/
def lenFn (d : Nat) : M Nat :=
  helperFn s!"$len{d}" (.data d) (.bv 64) fun me =>
    .ite (isNilTm v0) (u64 0) (.op2 (.bin .add) (.call me (tailTm v0)) (u64 1))

/-- `get(xs, i)`: element `i`; traps when `i ≥ len(xs)`. -/
def getFn (d : Nat) (E : RTy) : M Nat :=
  helperFn s!"$get{d}" (.pair (.data d) (.bv 64)) E fun me =>
    let xs := .op1 .fst v0; let i := .op1 .snd v0
    .ite (isNilTm xs) (.trap E)
      (.ite (.eq i (u64 0)) (headTm xs) (.call me (pairTm (tailTm xs) (.op2 (.bin .sub) i (u64 1)))))

/-- `set(xs, i, v)`: element `i` replaced by `v`; traps when `i ≥ len(xs)`. -/
def setFn (d : Nat) (E : RTy) : M Nat :=
  helperFn s!"$set{d}" (.pair (.data d) (.pair (.bv 64) E)) (.data d) fun me =>
    let xs := .op1 .fst v0; let i := .op1 .fst (.op1 .snd v0); let v := .op1 .snd (.op1 .snd v0)
    .ite (isNilTm xs) (.trap (.data d))
      (.ite (.eq i (u64 0)) (consTm d v (tailTm xs))
        (consTm d (headTm xs) (.call me (pairTm (tailTm xs) (pairTm (.op2 (.bin .sub) i (u64 1)) v)))))

/-- `app(xs, ys)`: `xs` followed by `ys`. -/
def appFn (d : Nat) : M Nat :=
  helperFn s!"$app{d}" (.pair (.data d) (.data d)) (.data d) fun me =>
    let xs := .op1 .fst v0; let ys := .op1 .snd v0
    .ite (isNilTm xs) ys (consTm d (headTm xs) (.call me (pairTm (tailTm xs) ys)))

/-- `take(xs, n)`: the first `min(n, len(xs))` elements. -/
def takeFn (d : Nat) : M Nat :=
  helperFn s!"$take{d}" (.pair (.data d) (.bv 64)) (.data d) fun me =>
    let xs := .op1 .fst v0; let n := .op1 .snd v0
    .ite (isNilTm xs) (nilTm d)
      (.ite (.eq n (u64 0)) (nilTm d)
        (consTm d (headTm xs) (.call me (pairTm (tailTm xs) (.op2 (.bin .sub) n (u64 1))))))

/-- `drop(xs, n)`: all but the first `n` elements (`Nil` when `n ≥ len(xs)`). -/
def dropFn (d : Nat) : M Nat :=
  helperFn s!"$drop{d}" (.pair (.data d) (.bv 64)) (.data d) fun me =>
    let xs := .op1 .fst v0; let n := .op1 .snd v0
    .ite (.eq n (u64 0)) xs
      (.ite (isNilTm xs) (nilTm d) (.call me (pairTm (tailTm xs) (.op2 (.bin .sub) n (u64 1)))))

/-- `rep(n, v)`: `n` copies of `v`. -/
def repFn (d : Nat) (E : RTy) : M Nat :=
  helperFn s!"$rep{d}" (.pair (.bv 64) E) (.data d) fun me =>
    let n := .op1 .fst v0; let v := .op1 .snd v0
    .ite (.eq n (u64 0)) (nilTm d) (consTm d v (.call me (pairTm (.op2 (.bin .sub) n (u64 1)) v)))

def lenTm (d : Nat) (xs : Tm) : M Tm := do pure (.call (← lenFn d) xs)
def appTm (d : Nat) (xs ys : Tm) : M Tm := do pure (.call (← appFn d) (pairTm xs ys))

/-- `off ≤ len ∧ n ≤ len - off` (`len` is evaluated once per use; it cannot trap). -/
def inBounds (len off n : Tm) : Tm :=
  .band (.op2 (.cmp .ule) off len) (.op2 (.cmp .ule) n (.op2 (.bin .sub) len off))

/-- `xs.sub(off, n)`: traps iff `off > len || n > len - off`. -/
def subTm (d : Nat) (xs off n : Tm) : M Tm := do
  let l ← lenTm d xs
  let dr := Tm.call (← dropFn d) (pairTm xs off)
  pure (.assert (.data d) (inBounds l off n) (.call (← takeFn d) (pairTm dr n)))

/-- `xs` with elements `off .. off + len(ys) - 1` replaced by `ys` (the write-back of a
borrowed sub-slice, whose bounds were checked when it was borrowed). -/
def spliceTm (d : Nat) (xs off ys : Tm) : M Tm := do
  let pre := Tm.call (← takeFn d) (pairTm xs off)
  let post := Tm.call (← dropFn d) (pairTm xs (.op2 (.bin .add) off (← lenTm d ys)))
  appTm d pre (← appTm d ys post)

/-- A word index as a `U64` (a wider index traps when it does not fit: out of bounds). -/
def idx64 (i : TT) : M Tm := do
  match i.ty with
  | .bv 64 => pure i.tm
  | .bv w =>
    if w < 64 then pure (.op1 (.cast 64) i.tm)
    else pure (.assert (.bv 64) (.op2 (.cmp .ult) i.tm (.bvLit w (2 ^ 64))) (.op1 (.cast 64) i.tm))
  | _ => throw "kernel translation: an index that is not a word"

/-- Byte `j` (of `k`) of an integer in memory order. -/
def bytePos (k j : Nat) (bigEndian : Bool) : Nat := if bigEndian then k - 1 - j else j

/-- `b.loadLe<w>(off)` / `loadBe`: traps iff `off > len || w/8 > len - off`. -/
def loadFn (d w : Nat) (be : Bool) : M Nat := do
  let g ← getFn d (.bv 8)
  let l ← lenFn d
  let k := w / 8
  helperFn s!"$load{w}{if be then "be" else "le"}{d}" (.pair (.data d) (.bv 64)) (.bv w) fun _ =>
    let xs := .op1 .fst v0; let off := .op1 .snd v0
    let byte (j : Nat) : Tm :=
      .op2 (.bin .shl) (.op1 (.cast w) (.call g (pairTm xs (.op2 (.bin .add) off (u64 j)))))
        (.bvLit w (8 * bytePos k j be))
    let v := (List.range k).foldl (fun acc j => if j == 0 then byte 0 else .op2 (.bin .or) acc (byte j)) (.bvLit w 0)
    .assert (.bv w) (inBounds (.call l xs) off (u64 k)) v

/-- `b.storeLe<w>(off, v)` / `storeBe`: the same bounds. -/
def storeFn (d w : Nat) (be : Bool) : M Nat := do
  let st ← setFn d (.bv 8)
  let l ← lenFn d
  let k := w / 8
  helperFn s!"$store{w}{if be then "be" else "le"}{d}" (.pair (.data d) (.pair (.bv 64) (.bv w))) (.data d) fun _ =>
    let xs := .op1 .fst v0; let off := .op1 .fst (.op1 .snd v0); let v := .op1 .snd (.op1 .snd v0)
    let r := (List.range k).foldl (fun acc j =>
      .call st (pairTm acc (pairTm (.op2 (.bin .add) off (u64 j)) (.op1 (.extract (8 * bytePos k j be) 8) v)))) xs
    .assert (.data d) (inBounds (.call l xs) off (u64 k)) r

/-- The bytes of a `w`-bit integer in memory order, as a list. -/
def intBytes (d w : Nat) (be : Bool) (v : Tm) : Tm :=
  let k := w / 8
  (List.range k).foldr (fun j acc => consTm d (.op1 (.extract (8 * bytePos k j be) 8) v) acc) (nilTm d)

/-- A list literal. -/
def listLit (d : Nat) (vs : List Val) : Val :=
  vs.foldr (fun v acc => .tag d 1 (.pair v acc)) (.tag d 0 .unit)

/-! ## Control flow: what needs the continuation-passing translation -/

mutual
/-- Does the statement contain a `return`, a `break`, or a loop the unrolling does not take? -/
def stmtCtl : Stmt → Bool
  | .ret .. | .brk _ | .while .. | .forChunks .. => true
  | .forRange _ _ _ lo hi body =>
    (match lo, hi with
     | .lit _ a, .lit _ b => b > a + 64
     | _, _ => true) || stmtsCtl body
  | .let _ _ _ _ e | .assign _ _ e | .expr _ e | .letTuple _ _ e => exprCtl e
/-- `ss.any stmtCtl`. -/
def stmtsCtl : List Stmt → Bool
  | [] => false
  | s :: ss => stmtCtl s || stmtsCtl ss
def exprCtl : Expr → Bool
  | .block _ ss r => stmtsCtl ss || exprCtl r
  | .ite _ c a b => exprCtl c || exprCtl a || exprCtl b
  | .cases _ s arms d => exprCtl s || armsCtl arms || optCtl d
  | .binary _ _ _ a b => exprCtl a || exprCtl b
  | .unary _ _ a | .cast _ _ a | .field _ a _ _ _ | .variantField _ a _ _ => exprCtl a
  | .tuple _ es | .record _ _ es | .construct _ _ es | .arrayLit _ es | .intrinsic _ _ es
  | .prim _ _ es => exprsCtl es
  | .call _ _ _ args => argsCtl args
  | _ => false
/-- `es.any exprCtl`. -/
def exprsCtl : List Expr → Bool
  | [] => false
  | e :: es => exprCtl e || exprsCtl es
/-- `arms.any (fun | .mk _ b => exprCtl b)`. -/
def armsCtl : List CaseArm → Bool
  | [] => false
  | .mk _ b :: arms => exprCtl b || armsCtl arms
def optCtl : Option Expr → Bool
  | some e => exprCtl e
  | none => false
/-- `args.any fun | .val e | .refTemp e => exprCtl e | _ => false`. -/
def argsCtl : List CallArg → Bool
  | [] => false
  | a :: as => argCtl a || argsCtl as
def argCtl : CallArg → Bool
  | .val e | .refTemp e => exprCtl e
  | _ => false
end

/-- A call with `&mut` arguments at the top of a statement: the translation binds its answer
with a join point, so that the call is evaluated once however often its results are used
(otherwise a chain of calls on one buffer would be evaluated again at every use). -/
def callNeedsJoin (_p : Program) (_callee : String) (args : List CallArg) : Bool :=
  args.any fun | .refMut _ => true | _ => false

mutual
/-- Does the expression need the continuation-passing translation: a `return`, a `break` or a
loop inside, or a call whose `&mut` results must be shared at the top of a statement? -/
def exprK? (p : Program) : Expr → Bool
  | .block _ ss r => stmtsK? p ss || exprK? p r
  | .ite _ c a b => exprCtl c || exprK? p a || exprK? p b
  | .cases _ s arms d => exprCtl s || armsK? p arms || optK? p d
  | .call _ _ c args => callNeedsJoin p c args || argsCtl args
  | .binary _ _ _ a b => exprK? p a || exprK? p b
  | e => exprCtl e
/-- `ss.any (stmtK? p)`. -/
def stmtsK? (p : Program) : List Stmt → Bool
  | [] => false
  | s :: ss => stmtK? p s || stmtsK? p ss
/-- `arms.any (fun | .mk _ b => exprK? p b)`. -/
def armsK? (p : Program) : List CaseArm → Bool
  | [] => false
  | .mk _ b :: arms => exprK? p b || armsK? p arms
def optK? (p : Program) : Option Expr → Bool
  | some e => exprK? p e
  | none => false
def stmtK? (p : Program) : Stmt → Bool
  | .let _ _ _ _ e | .assign _ _ e | .expr _ e | .letTuple _ _ e => exprK? p e
  | .forRange _ _ _ lo hi body =>
    (match lo, hi with
     | .lit _ a, .lit _ b => b > a + 64
     | _, _ => true) || stmtsK? p body
  | s => stmtCtl s
end

mutual
/-- Control never reaches the end of the statement (a `return` or a `break` on every path). -/
partial def stmtExits : Stmt → Bool
  | .ret .. | .brk _ => true
  | .expr _ e => exprExits e
  | _ => false
partial def exprExits : Expr → Bool
  | .block _ ss r => ss.any stmtExits || exprExits r
  | .ite _ _ a b => exprExits a && exprExits b
  | _ => false
end

mutual
/-- Does the statement contain a `return` (anywhere)? -/
partial def stmtRet : Stmt → Bool
  | .ret .. => true
  | .forRange _ _ _ _ _ b | .while _ _ _ b => b.any stmtRet
  | .let _ _ _ _ e | .assign _ _ e | .expr _ e | .letTuple _ _ e => exprRet e
  | _ => false
partial def exprRet : Expr → Bool
  | .block _ ss r => ss.any stmtRet || exprRet r
  | .ite _ c a b => exprRet c || exprRet a || exprRet b
  | .cases _ s arms d => exprRet s || arms.any (fun | .mk _ b => exprRet b) || (match d with | some e => exprRet e | none => false)
  | _ => false
end

/-- The scalar and constant-time primitives (`Clever/Prim/Scalar.lean`, `Ct.lean`), by their
reference semantics (`eval`). Both operands of `select` are evaluated. -/
def primE (p : Program) (t : CTy) (pr : Clever.Prim) (vs : List TT) : M TT := do
  let bin' (o : BOp) (a b : Tm) : Tm := .op2 (.bin o) a b
  let ult (a b : Tm) : Tm := .op2 (.cmp .ult) a b
  let ofBool (w : Nat) (c : Tm) : Tm := .ite c (.bvLit w 1) (.bvLit w 0)
  let sum (w : Nat) (ts : List Tm) : Tm := ts.foldl (bin' .add) (.bvLit w 0)
  match pr, vs with
  | .scalar (.addCarry _), [a, b, c] =>
    let .bv w := a.ty | refuse "addCarry"
    let wide (x : Tm) : Tm := .op1 (.cast (2 * w)) x
    let s := bin' .add (bin' .add (wide a.tm) (wide b.tm)) (ofBool (2 * w) c.tm)
    pure ⟨pairTm (.op1 (.cast w) s) (.eq (.op1 (.extract w 1) s) (.bvLit 1 1)), ← tyOf p t⟩
  | .scalar (.subBorrow _), [a, b, c] =>
    let .bv w := a.ty | refuse "subBorrow"
    let wide (x : Tm) : Tm := .op1 (.cast (2 * w)) x
    let d := bin' .sub (bin' .sub a.tm b.tm) (ofBool w c.tm)
    pure ⟨pairTm d (ult (wide a.tm) (bin' .add (wide b.tm) (ofBool (2 * w) c.tm))), ← tyOf p t⟩
  | .scalar (.byteSwap _), [a] =>
    let .bv w := a.ty | refuse "byteSwap"
    let k := w / 8
    let byte (j : Nat) : Tm :=
      bin' .shl (.op1 (.cast w) (.op1 (.extract (8 * j) 8) a.tm)) (.bvLit w (8 * (k - 1 - j)))
    pure ⟨(List.range k).foldl (fun acc j => if j == 0 then byte 0 else bin' .or acc (byte j)) (.bvLit w 0), a.ty⟩
  | .scalar (.select _), [c, x, y] =>
    pure ⟨.seq x.tm (.seq y.tm (.ite c.tm x.tm y.tm)), x.ty⟩
  | .scalar (.clz _), [a] =>
    -- the number of `k < w` with `a < 2^k`
    let .bv w := a.ty | refuse "clz"
    pure ⟨sum w ((List.range w).map fun k => ofBool w (ult a.tm (.bvLit w (2 ^ k)))), a.ty⟩
  | .scalar (.ctz _), [a] =>
    -- the number of `1 ≤ k ≤ w` with `a mod 2^k = 0`
    let .bv w := a.ty | refuse "ctz"
    pure ⟨sum w ((List.range w).map fun k =>
      ofBool w (.eq (bin' .and a.tm (.bvLit w (2 ^ (k + 1) - 1))) (.bvLit w 0))), a.ty⟩
  | .ct (.declassify _), [x] => pure x
  | .ct .ctBool, [c] => pure ⟨ofBool 64 c.tm, .bv 64⟩
  | .ct (.ctSelect _), [m, a, b] =>
    match a.ty with
    | .bv w =>
      let mask := bin' .sub (.bvLit w 0) (.op1 (.cast w) m.tm)
      pure ⟨bin' .xor b.tm (bin' .and (bin' .xor a.tm b.tm) mask), a.ty⟩
    | .bool =>
      let bit := .eq (.op1 (.extract 0 1) m.tm) (.bvLit 1 1)
      pure ⟨.ite bit a.tm b.tm, .bool⟩
    | _ => refuse "ctSelect of vectors"
  | pr, _ => refuse s!"the primitive {pr.name} (vector and float primitives are not translated; a law over them is tested by `clever test`, not proven)"

mutual
/-- Does the expression contain a call (of a user function, or of a sequence operation:
an element, a length, a load), which costs more than a step? -/
partial def exprCalls : Expr → Bool
  | .call .. | .ofPlace .. => true
  | .sliceOp _ _ op _ _ _ => !(op matches .bufNew | .bufLit _ | .bufShare)
  | .block _ ss r => ss.any stmtCalls || exprCalls r
  | .ite _ c a b => exprCalls c || exprCalls a || exprCalls b
  | .cases _ s arms d => exprCalls s || arms.any (fun | .mk _ b => exprCalls b) || (match d with | some e => exprCalls e | none => false)
  | .binary _ _ _ a b => exprCalls a || exprCalls b
  | .unary _ _ a | .cast _ _ a | .field _ a _ _ _ | .variantField _ a _ _ => exprCalls a
  | .tuple _ es | .record _ _ es | .construct _ _ es | .arrayLit _ es | .intrinsic _ _ es
  | .prim _ _ es => es.any exprCalls
  | .index .. => true
  | _ => false
partial def stmtCalls : Stmt → Bool
  | .let _ _ _ _ e | .assign _ _ e | .expr _ e | .letTuple _ _ e | .ret _ e => exprCalls e
  | .forRange _ _ _ lo hi b => exprCalls lo || exprCalls hi || b.any stmtCalls
  | .while _ c _ b => exprCalls c || b.any stmtCalls
  | _ => false
end

mutual
/-- Is a local bound to a call (which the plain translation would evaluate at every use)? -/
partial def exprLetsCall : Expr → Bool
  | .block _ ss r => ss.any stmtLetsCall || exprLetsCall r
  | .ite _ _ a b => exprLetsCall a || exprLetsCall b
  | .cases _ s arms d =>
    exprCalls s || arms.any (fun | .mk _ b => exprLetsCall b) || (match d with | some e => exprLetsCall e | none => false)
  | _ => false
partial def stmtLetsCall : Stmt → Bool
  | .let _ _ _ _ e | .assign _ (.var ..) e => exprCalls e || exprLetsCall e
  | .expr _ e => exprLetsCall e
  | .forRange _ _ _ _ _ b | .while _ _ _ b => b.any stmtLetsCall
  | _ => false
end

/-- Does a function body need the continuation-passing translation? (a `return` as its last
statement does not) -/
def bodyNeedsK (p : Program) : Expr → Bool
  | .block _ ss r =>
    match ss.getLast? with
    | some (.ret _ v) => ss.dropLast.any (stmtK? p) || exprK? p v
    | _ => ss.any (stmtK? p) || exprK? p r
  | e => exprK? p e

/-- A constant's value (scalars and arrays of them). -/
def constVal (p : Program) (t : CTy) (v : Value) : M Val := do
  match v, t with
  | .bool b, _ => pure (.bool b)
  | .uint w n, _ | .sint w n, _ => pure (.bv w.bits (BitVec.ofNat w.bits n))
  | .array _ xs, .array e _ =>
    let .data d ← tyOf p t | throw "kernel translation: an array constant"
    pure (listLit d (← xs.mapM (constVal p e)))
  | _, _ => refuse "constants that are not scalars or arrays"

def constValueT (p : Program) (t : CTy) (v : Value) : M TT := do
  match v with
  | .bool _ | .uint .. => constValue v
  | _ => pure ⟨.lit (← constVal p t v), ← tyOf p t⟩

/-- The program, and the function being translated (for the measure guard). -/
structure Ctx where
  prog : Program
  self : Option Func := none
  /-- The parameters of `self` as terms. -/
  selfEnv : List (String × TT) := []
  /-- The `&mut` parameters of `self`, in order: their final values are results too. -/
  muts : List String := []
  /-- The type of `self`'s result in the kernel (with the `&mut` values). -/
  finalTy : RTy := .unit
  /-- Share: every block is split at its statements and every loop is a loop function (the
  translation of a body whose terms grow too large without it). -/
  share : Bool := false

/-- Where `break` and `return` go in the continuation-passing translation, and the type of
the term it builds there (a function's result, a loop's, or a law's `Bool`). -/
structure K where
  resTy : RTy
  brk : Option (M Tm) := none
  ret : Option (Tm → M Tm) := none

/-- The pending effects, then `t`. -/
def emit (t : Tm) : M Tm := do
  let e := (← get).eff
  modify fun s => { s with eff := #[] }
  let r := seqs e.toList t
  checkSize r
  pure r

/-- The locals after a block: only those of `names` (in scope before it). -/
def restoreScope (names : List String) : M Unit :=
  modify fun s => { s with env := s.env.filter fun (n, _) => names.contains n }

/-- The current values of the locals `names`, as one tuple with `extra` after them. -/
def localsTuple (names : List String) (extra : List Tm) : M Tm := do
  let vs ← names.mapM fun n => do pure (← lookupVar n).tm
  pure (tupleTm (vs ++ extra))

/-- Verify that each local in `expected` currently has the expected kernel type (guards join-point
and loop-header calls against ill-typed branch/loop-body rebindings). -/
def checkLocalTys : List (String × RTy) → M Unit
  | [] => pure ()
  | (n, T) :: rest => do
    let v ← lookupVar n
    if v.ty != T then throw "kernel translation: local type mismatch"
    checkLocalTys rest

/-- A join point: a new function of the signature whose argument is the tuple of the current
locals (when `withLocals`) and of values of the types `extraTys`. Its body is `body` built
with the locals bound to the argument's components and given the function's own index and the
extra components; the result is the index and the locals' names (the order of the tuple). -/
def mkJoin (name : String) (resTy : RTy) (withLocals : Bool) (extraTys : List RTy)
    (body : Nat → List TT → M Tm) : M (Nat × List String) := do
  let st ← get
  let locals := if withLocals then visible st.env else []
  let tys := locals.map (·.2.ty) ++ extraTys
  let arg := tupleTy tys
  let n := tys.length
  let i := st.fns.size
  let nm := s!"{name}${i}"
  modify fun s => { s with fns := s.fns.push (nm, { arg, ret := resTy, body := .trap resTy }) }
  let env' := locals.zipIdx.map fun ((x, v), j) => (x, (⟨proj n j (.var 0), v.ty⟩ : TT))
  let extras := extraTys.zipIdx.map fun (T, j) => (⟨proj n (locals.length + j) (.var 0), T⟩ : TT)
  let saved ← get
  set { saved with env := env', eff := #[] }
  let b ← body i extras
  checkSize b
  let inner ← get
  set { inner with env := saved.env, eff := saved.eff, memo := saved.memo,
                   fns := inner.fns.set! i (nm, { arg, ret := resTy, body := b }) }
  pure (i, locals.map (·.1))

/-- Two entries of the signature are the same; an entry left alone is the same object, so the
comparison is a pointer test (`withPtrEq`) before the structural one. -/
def sameEntry : Option (String × Fn) → Option (String × Fn) → Bool
  | some a, some b => withPtrEq a b (fun _ => decide (a = b)) (fun h => by simp [h])
  | none, none => true
  | _, _ => false

theorem sameEntry_eq {a b : Option (String × Fn)} (h : sameEntry a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [sameEntry, withPtrEq]

/-- `s'` only extends `s`: datatypes are only added (their keys kept), the functions made so
far are as they were, the Core functions registered stay registered and the new ones have new
entries of their names, helpers are only registered at new entries, and only new entries are
certified. Checked after a body translated by the continuation-passing translation, whose effect
on the state `Clever/Kernel/Rec/FromCoreSound.lean` takes from this check rather than proving it
(it always holds; a failure would be a bug in the translation, refused). -/
def extendsSt (s s' : St) : Bool :=
  decide (s.datas.size ≤ s'.datas.size) &&
  (List.range s.datas.size).all (fun k => match s.datas[k]?, s'.datas[k]? with
    | some (a, pa), some (b, pb) => tyEq a b && pa == pb
    | _, _ => false) &&
  decide (s.fns.size ≤ s'.fns.size) &&
  (List.range s.fns.size).all (fun k => sameEntry (s'.fns[k]?) (s.fns[k]?)) &&
  s.userFns.all (fun (g, _) => s'.userFns.lookup g == s.userFns.lookup g) &&
  s'.userFns.all (fun (g, _) => match s'.userFns.lookup g with
    | some i => s.userFns.lookup g == some i ||
        (decide (s.fns.size ≤ i) && (s'.fns[i]?).map (·.1) == some g)
    | none => true) &&
  (let k := s'.helpers.length - s.helpers.length
   s'.helpers.drop k == s.helpers && (s'.helpers.take k).all (fun e => decide (s.fns.size ≤ e.2) && decide (e.2 < s'.fns.size))) &&
  s'.cert.all (fun j => s.cert.contains j || (decide (s.fns.size ≤ j) && decide (j < s'.fns.size))) &&
  s'.memo.isEmpty == s.memo.isEmpty

/-- A new datatype `[Done(state), Ret(final)]`: what a loop with a `return` inside answers. -/
def ctlData (state final : RTy) : M Nat := do
  let i := (← get).datas.size
  modify fun s => { s with datas := s.datas.push (.adt s!"$ctl{i}" [], [state, final]) }
  pure i


/-- A new datatype `[Next(rw), Brk(rw), Ret(final)]`: what one pass of an invariant loop's body
answers (SPEC-v3 §9.7). -/
def passData (rw final : RTy) : M Nat := do
  let i := (← get).datas.size
  modify fun s => { s with datas := s.datas.push (.adt s!"$pass{i}" [], [rw, rw, final]) }
  pure i

/-- The locals a statement can write (an over-approximation): the roots of its assignments,
of the `&mut` arguments of its calls, of the places of its sequence operations and of its
chunk loops, also inside nested blocks and loops. The translation changes a local only where
it stores to a place rooted at it (`assignPlace`), and every such store comes from one of
these. -/
partial def stmtAssigns : Stmt → List String
  | .assign _ pl _ => [pl.root]
  | .forRange _ _ _ _ _ b | .while _ _ _ b => b.flatMap stmtAssigns
  | .forChunks _ _ _ srcs b => srcs.map (·.src.root) ++ b.flatMap stmtAssigns
  | _ => []

/-- The locals an expression reads (variables and the roots of the places it reads). -/
def readLocals (e : Expr) : List String :=
  (foldExpr (fun acc x => match x with
    | .var _ n _ => n :: acc
    | .ofPlace _ pl => pl.root :: acc
    | .call _ _ _ args => args.filterMap (fun | .ref pl | .refMut pl => some pl.root | _ => none) ++ acc
    | .sliceOp _ _ _ ps _ _ => ps.map (·.root) ++ acc
    | _ => acc) [] e).eraseDups

/-- The locals `body` stores to: by assignments, `&mut` arguments and the slice operations
`keeps` does not say leave their places as they are (every one, for `writeRoots`). -/
def writeRootsExcept (keeps : SliceOp → Bool) (body : List Stmt) : List String :=
  let hit (acc : List String) : Expr → List String
    | .block _ ss _ => acc ++ ss.flatMap stmtAssigns
    | .call _ _ _ args => acc ++ args.filterMap fun | .refMut pl => some pl.root | _ => none
    | .sliceOp _ _ op ps _ _ => if keeps op then acc else acc ++ ps.map (·.root)
    | _ => acc
  (body.flatMap stmtAssigns ++ body.foldl (foldStmt hit) []).eraseDups

def writeRoots (body : List Stmt) : List String := writeRootsExcept (fun _ => false) body

/-- The locals an expression stores to: by an assignment in a block, a `&mut` argument or a
slice operation that writes (`len`, the loads, `share`, `toBuf` and the overlap check do
not). -/
def exprWrites (e : Expr) : List String :=
  writeRootsExcept (fun
    | .len | .load .. | .vload .. | .disjoint | .rangeEq | .rangesDisjoint | .bufShare | .bufOfSlice => true
    | _ => false) [.expr {} e]

/-- The condition of a `when` arm matching the variants `vs` of the scrutinee `sc`. -/
def armCond (vs : List Nat) (sc : Tm) : Tm :=
  match vs.map (fun k => Tm.op1 (.isTag k) sc) with
  | [] => Tm.ff
  | c :: cs => cs.foldl Tm.bor c

/-- The arms of a `when`, each translated (`exprF`) from the locals `saved` and no effects, in
order: its condition, value, and locals and effects after it. -/
def armsE (exprF : Expr → M TT) (sc : Tm) (saved : List (String × TT)) :
    List CaseArm → M (List (Tm × TT × List (String × TT) × Array Tm))
  | [] => pure []
  | .mk variants body :: rest => do
    modify fun st => { st with env := saved, eff := #[] }
    let v ← exprF body
    let st ← get
    let r ← armsE exprF sc saved rest
    pure ((armCond variants sc, v, st.env, st.eff) :: r)

/-- The arms joined from the last one: the value, the locals and the effects of the first arm
whose condition holds (`last`'s when none does), and whether any arm has effects. -/
def foldArms (saved : List (String × TT)) :
    List (Tm × TT × List (String × TT) × Array Tm) → TT × List (String × TT) × Tm × Bool →
    M (TT × List (String × TT) × Tm × Bool)
  | [], last => pure last
  | (cond, v, envA, effA) :: rest, last => do
    let (res, envR, effR, anyEff) ← foldArms saved rest last
    let res' ← mkIte cond v res
    let envR' ← mergeEnv cond envA envR saved
    pure (res', envR', .ite cond (effTerm effA) effR, anyEff || !effA.isEmpty)

/-- The invariant of the loop at `pos` of the function being translated, with its number. -/
def invAt (cx : Ctx) (pos : Pos) : Option (LoopInv × Nat) :=
  cx.self.bind fun f => (f.loopInvs.zipIdx.find? (·.1.pos == pos))

/-! ## Expressions, statements, functions -/

/-- A result that does not read a local (the shared value would not be used). -/
def isTrivialResult : Expr → Bool
  | .lit .. | .boolLit .. | .unit _ => true
  | _ => false

/-- A writable place whose index/offset expressions have been lifted to slots in a list of
pre-evaluated `U64` terms (so `&mut` write-back never re-evaluates them after earlier `&mut`
write-backs changed locals they read). -/
inductive PlacePath where
  | var (n : String)
  | index (base : PlacePath) (idxSlot : Nat)
  | sub (base : PlacePath) (offSlot lenSlot : Nat)
  | field (base : PlacePath) (rname : String) (index : Nat) (ty : RTy)
  deriving Inhabited

def readPlacePath (cx : Ctx) (idxs : List Tm) : PlacePath → M TT
  | .var n => lookupVar n
  | .index base slot => do
    let b ← readPlacePath cx idxs base
    let (d, E) ← listElem b.ty
    pure ⟨.call (← getFn d E) (pairTm b.tm (idxs.getD slot (u64 0))), E⟩
  | .sub base offSlot lenSlot => do
    let b ← readPlacePath cx idxs base
    let (d, _) ← listElem b.ty
    pure ⟨← subTm d b.tm (idxs.getD offSlot (u64 0)) (idxs.getD lenSlot (u64 0)), b.ty⟩
  | .field base rname index T => do
    let v ← readPlacePath cx idxs base
    pure ⟨proj (← recordArity cx.prog rname) index v.tm, T⟩

def assignPlacePath (cx : Ctx) (idxs : List Tm) (pp : PlacePath) (v : TT) : M Unit := do
  match pp with
  | .var n =>
    record v.tm
    bindVar n v
  | .index base slot =>
    let b ← readPlacePath cx idxs base
    let (d, E) ← listElem b.ty
    assignPlacePath cx idxs base ⟨.call (← setFn d E) (pairTm b.tm (pairTm (idxs.getD slot (u64 0)) v.tm)), b.ty⟩
  | .sub base offSlot _ =>
    let b ← readPlacePath cx idxs base
    let (d, _) ← listElem b.ty
    assignPlacePath cx idxs base ⟨← spliceTm d b.tm (idxs.getD offSlot (u64 0)) v.tm, b.ty⟩
  | .field base rname index _ =>
    let b ← readPlacePath cx idxs base
    let n ← recordArity cx.prog rname
    let cs := (List.range n).map fun j => if j == index then v.tm else proj n j b.tm
    assignPlacePath cx idxs base ⟨tupleTm cs, b.ty⟩

mutual

def expr (fuel : Nat) (cx : Ctx) (e : Expr) : M TT := do
  let fu + 1 := fuel | tooDeep
  let p := cx.prog
  if e matches .call .. then
    if let some x := (← get).memo.lookup e then return ← lookupVar x
  match e with
  | .lit t n =>
    match ← tyOf p t with
    | .bv w => pure (bvLit w n)
    | _ => refuse "literal"
  | .boolLit _ b => pure (boolT (.lit (.bool b)))
  | .unit _ => pure ⟨.lit .unit, .unit⟩
  | .var _ n _ => lookupVar n
  | .const _ n =>
    match p.findConst? n with
    | some c => constValueT p c.ty c.value
    | none => throw s!"kernel translation: unknown constant {n}"
  | .unary _ op a =>
    let v ← expr fu cx a
    match op, v.ty with
    | .bnot, .bv w => pure ⟨.op1 .not v.tm, .bv w⟩
    | .not, .bool => pure (boolT (.bnot v.tm))
    | _, _ => refuse "unary operator"
  | .binary _ _ op l r =>
    let a ← expr fu cx l
    -- `&&` / `||` evaluate the right operand lazily: its effects are guarded
    if op == .and || op == .or then
      let x ← asBool a
      let saved ← get
      set { saved with eff := #[] }
      let b ← expr fu cx r
      let y ← asBool b
      let st ← get
      -- the right operand runs only where the left one is true (`&&`) or false (`||`): the
      -- outer locals it assigns take their new values there (until 2026-11-22 they were
      -- dropped, and a false law about such a function was proven)
      let env ← if op == .and then mergeEnv x st.env saved.env saved.env
        else mergeEnv x saved.env st.env saved.env
      set { st with env := env, eff := saved.eff }
      let y := seqs st.eff.toList y
      return boolT (if op == .and then .band x y else .bor x y)
    let b ← expr fu cx r
    binop op a b
  | .cast t k a =>
    let v ← expr fu cx a
    let .bv tw ← tyOf p t | refuse "cast to a type that is not a word"
    match k, v.ty with
    | .boolToUInt, .bool => pure ⟨.ite v.tm (.bvLit tw 1) (.bvLit tw 0), .bv tw⟩
    | .zext, .bv _ | .trunc, .bv _ => pure ⟨.op1 (.cast tw) v.tm, .bv tw⟩
    | .sext, .bv fw =>
      if tw < fw then refuse "this cast"
      pure ⟨Signed.sext fw tw v.tm, .bv tw⟩
    | .checked, .bv fw =>
      -- a checked conversion from or to a signed type has its own range
      if a.ty.isSInt || t.isSInt then
        return ⟨Signed.checkedCast a.ty.isSInt fw t.isSInt tw v.tm, .bv tw⟩
      if tw < fw then
        pure ⟨.assert (.bv tw) (cmp .ule v.tm (.bvLit fw (2 ^ tw - 1))) (.op1 (.cast tw) v.tm), .bv tw⟩
      else pure ⟨.op1 (.cast tw) v.tm, .bv tw⟩
    | _, _ => refuse "this cast"
  | .intrinsic t op args =>
    let vs ← args.mapM (expr fu cx)
    let .bv tw ← tyOf p t | refuse "intrinsic result"
    match op, vs with
    | .mulHi, [a, b] =>
      pure ⟨.op1 (.extract tw tw) (bin .mul (.op1 (.cast (2 * tw)) a.tm) (.op1 (.cast (2 * tw)) b.tm)), .bv tw⟩
    | .mulWide, [a, b] =>
      pure ⟨bin .mul (.op1 (.cast tw) a.tm) (.op1 (.cast tw) b.tm), .bv tw⟩
    | .rotl, [a, b] => pure ⟨rot tw true a.tm b.tm, .bv tw⟩
    | .rotr, [a, b] => pure ⟨rot tw false a.tm b.tm, .bv tw⟩
    | .smulHi, [a, b] =>
      pure ⟨.op1 (.extract tw tw) (Signed.wideMul tw a.tm b.tm), .bv tw⟩
    | .smulWide, [a, b] =>
      let .bv aw := a.ty | refuse "intrinsic mulWide"
      pure ⟨bin .mul (Signed.sext aw tw a.tm) (Signed.sext aw tw b.tm), .bv tw⟩
    | .uabs, [a] => pure ⟨Signed.uabs tw a.tm, .bv tw⟩
    | _, _ => refuse s!"intrinsic {op.name}"
  | .call _ _ callee args => call fu cx callee args
  | .ite _ c a b =>
    let cv ← expr fu cx c
    let ct ← asBool cv
    -- the condition's trap is an effect: when the branches merge (`mkIte` of equal terms)
    -- the condition is gone from the value
    record ct
    let saved ← get
    set { saved with eff := #[] }
    let va ← expr fu cx a
    let sa ← get
    set { sa with env := saved.env, eff := #[] }
    let vb ← expr fu cx b
    let sb ← get
    -- merge: the outer locals take the value of the branch taken
    let env ← mergeEnv ct sa.env sb.env saved.env
    let effs := if sa.eff.isEmpty && sb.eff.isEmpty then saved.eff
      else saved.eff.push (.ite ct (effTerm sa.eff) (effTerm sb.eff))
    set { sb with env := env, eff := effs }
    mkIte ct va vb
  | .block _ stmts result =>
    let saved := (← get).env
    for s in stmts do stmt fu cx s
    let v ← expr fu cx result
    -- locals of the block go out of scope; outer locals keep their new values
    modify fun s => { s with env := saved.map fun (n, v0) => (n, (s.env.lookup n).getD v0) }
    pure v
  | .unreachable t => do let T ← tyOf p t; pure ⟨.trap T, T⟩
  | .unwrapFail t _ => do let T ← tyOf p t; pure ⟨.trap T, T⟩
  | .tuple t es =>
    let vs ← es.mapM (expr fu cx)
    pure ⟨tupleTm (vs.map (·.tm)), ← tyOf p t⟩
  | .record t _ fs =>
    let vs ← fs.mapM (expr fu cx)
    pure ⟨tupleTm (vs.map (·.tm)), ← tyOf p t⟩
  | .field t recv rname _ index =>
    let v ← expr fu cx recv
    pure ⟨proj (← recordArity p rname) index v.tm, ← tyOf p t⟩
  -- `x.share()`: another reference to the same value
  | .sliceOp _ _ .bufShare [pl] [] _ => place fu cx pl
  | .sliceOp t _ op pls args checked => sliceOpE fu cx t op pls args checked
  | .index t _ arr i _ =>
    let a ← expr fu cx arr
    let iv ← expr fu cx i
    let (d, E) ← listElem a.ty
    let _ ← tyOf p t
    pure ⟨.call (← getFn d E) (pairTm a.tm (← idx64 iv)), E⟩
  | .ofPlace _ pl => place fu cx pl
  | .arrayLit t es =>
    let T ← tyOf p t
    let (d, _) ← listElem T
    let vs ← es.mapM (expr fu cx)
    pure ⟨vs.foldr (fun v acc => consTm d v.tm acc) (nilTm d), T⟩
  | .arrayRepeat t e n =>
    let T ← tyOf p t
    let (d, E) ← listElem T
    let v ← expr fu cx e
    pure ⟨.call (← repFn d E) (pairTm (u64 n) v.tm), T⟩
  | .construct t variant args =>
    let .data d ← tyOf p t | throw "kernel translation: a constructor of a type that is not an enum"
    let vs ← args.mapM (expr fu cx)
    pure ⟨.op1 (.tag d variant) (tupleTm (vs.map (·.tm))), .data d⟩
  | .variantField t e variant field =>
    let v ← expr fu cx e
    let n ← variantArity p e.ty variant
    pure ⟨proj n field (.op1 (.untag variant) v.tm), ← tyOf p t⟩
  | .cases t scrut arms dflt =>
    let s ← expr fu cx scrut
    record s.tm
    let T ← tyOf p t
    let saved ← get
    -- every arm is translated from the state before the `when`; locals assigned in arms are
    -- merged like the branches of an `if`
    let out ← armsE (expr fu cx) s.tm saved.env arms
    let last ← match dflt with
      | some d =>
        modify fun st => { st with env := saved.env, eff := #[] }
        let v ← expr fu cx d
        let st ← get
        pure (v, st.env, st.eff)
      | none =>
        -- exhaustive: no variant is left
        pure ((⟨.trap T, T⟩ : TT), saved.env, (#[] : Array Tm))
    -- fold from the last arm
    let (res, envR, effR, anyEff) ← foldArms saved.env out
      (last.1, last.2.1, effTerm last.2.2, !last.2.2.isEmpty)
    modify fun st => { st with env := envR, eff := if anyEff then saved.eff.push effR else saved.eff }
    pure res
  | .prim t pr args =>
    let vs ← args.mapM (expr fu cx)
    primE p t pr vs

/-- The value at a place that is read (`&` arguments). -/
def place (fuel : Nat) (cx : Ctx) (pl : Place) : M TT := do
  let fu + 1 := fuel | tooDeep
  let p := cx.prog
  match pl with
  | .var _ n _ => lookupVar n
  | .const _ n =>
    match p.findConst? n with
    | some c => constValueT p c.ty c.value
    | none => throw s!"kernel translation: unknown constant {n}"
  | .index _ _ base i _ =>
    let b ← place fu cx base
    let iv ← expr fu cx i
    let (d, E) ← listElem b.ty
    pure ⟨.call (← getFn d E) (pairTm b.tm (← idx64 iv)), E⟩
  | .sub t _ base off n _ =>
    let b ← place fu cx base
    let o ← expr fu cx off
    let k ← expr fu cx n
    let (d, _) ← listElem b.ty
    let _ ← tyOf p t
    pure ⟨← subTm d b.tm (← idx64 o) (← idx64 k), b.ty⟩
  | .field t base rname _ index =>
    let v ← place fu cx base
    pure ⟨proj (← recordArity p rname) index v.tm, ← tyOf p t⟩
  | .variantField t base variant field =>
    let v ← place fu cx base
    let n ← variantArity p base.ty variant
    pure ⟨proj n field (.op1 (.untag variant) v.tm), ← tyOf p t⟩
  | _ => refuse "this place (records of a slice)"

/-- The index of a function in the signature; translated the first time it is called. -/
def fnIndex (fuel : Nat) (cx : Ctx) (name : String) : M Nat := do
  let fu + 1 := fuel | tooDeep
  let p := cx.prog
  match (← get).userFns.lookup name with
  | some i => pure i
  | none =>
    let some f := p.findFunc? name | throw s!"kernel translation: unknown function {name}"
    if f.isExtern then refuse s!"extern function {name}"
    if f.isSuspend then refuse s!"suspend function {name}"
    if f.hw.isSome && f.body.isNone then refuse s!"hardware intrinsic {name}"
    let some body := f.body | refuse s!"function {name} without a body"
    let ptys ← f.params.mapM fun q => tyOf p q.ty
    let ret0 ← tyOf p f.ret
    -- state passing (docs/VISION.md): a function with `&mut` parameters answers its result
    -- together with their final values, in parameter order
    let muts := f.params.filter (·.mode == .refMut)
    let mutTys ← muts.mapM fun q => tyOf p q.ty
    let ret := if muts.isEmpty then ret0 else tupleTy (ret0 :: mutTys)
    let arg := tupleTy ptys
    let i := (← get).fns.size
    modify fun s => { s with fns := s.fns.push (name, { arg, ret, body := .trap ret }),
                             userFns := (name, i) :: s.userFns }
    let outer ← get
    let n := f.params.length
    let penv : List (String × TT) :=
      ((f.params.zip ptys).zipIdx).map fun ((q, T), j) => (q.name, ⟨proj n j (.var 0), T⟩)
    set { outer with env := penv, eff := #[], memo := [] }
    let cx' : Ctx := { cx with self := some f, selfEnv := penv, muts := muts.map (·.name),
                               finalTy := ret }
    let cps (cx' : Ctx) : M (Tm × Bool) := do
      -- the continuation-passing translation (`exprK`): `return`, loops, `&mut` calls
      let pre ← get
      let cert0 := pre.cert
      if !f.decreases.isEmpty then
        for (q, v) in penv do bindVar ("$entry." ++ q) v
      for r in f.requires do
        let c ← expr fu cx' r.clause
        pushEff (.assert .bool (← asBool c) .tt)
      let k : K := { resTy := ret, ret := some emit }
      let t ← exprK fu cx' k body fun v => do emit (← finalOf fu cx' v)
      modify fun s => { s with cert := cert0, memo := pre.memo }
      unless extendsSt pre (← get) do throw "kernel translation: internal: a body changed the state it extends"
      pure (t, false)
    -- (a body with a local bound to a call is translated with sharing: SPEC-v3 §9.7)
    let (bodyTm, direct) ← if !muts.isEmpty || bodyNeedsK p body || !f.loopInvs.isEmpty then cps { cx' with share := exprLetsCall body }
      else if exprLetsCall body && (body matches .block ..) && sharePlain then cps { cx' with share := true }
      else
        tryCatch (do
          for r in f.requires do
            let c ← expr fu cx' r.clause
            pushEff (.assert .bool (← asBool c) .tt)
          let v ← fnBody fu cx' body
          let t := seqs (← get).eff.toList v.tm
          checkSize t
          pure (t, true))
          fun e =>
            -- too large: again with sharing
            if (e.splitOn "more than").length > 1 then cps { cx' with share := true } else throw e
    let inner ← get
    checkSize bodyTm
    set { inner with env := outer.env, eff := outer.eff, memo := outer.memo,
                     fns := inner.fns.set! i (name, { arg, ret, body := bodyTm }),
                     cert := if direct then i :: inner.cert else inner.cert }
    -- the start of each loop invariant of this function reached on every path of its body:
    -- the invariant at the loop's arguments, over the parameters, under the `requires`
    let st2 ← get
    let pn := f.params.length
    let pvars := tupleTm ((List.range pn).map Tm.var)
    let rec strict (t : Tm) : List Tm :=
      match t with
      | .call _ a => strict a ++ [t]
      | .op1 _ a => strict a
      | .op2 _ a b => strict a ++ strict b
      | .ite c _ _ => strict c
      | _ => []
    let calls := strict bodyTm
    let mut invs := st2.invs
    for (ig, k) in st2.invs.toList.zipIdx do
      if ig.fname != name || ig.start.isSome then continue
      let some a := calls.findSome? fun | .call g a => if g == ig.lf then some a else none | _ => none
        | continue
      -- the requires over the parameters
      let s0 ← get
      set { s0 with env := f.params.zipIdx.map (fun ((q : Param), j) => (q.name, (⟨.var j, (ptys[j]?).getD .unit⟩ : TT))), eff := #[] }
      let hs ← tryCatch (some <$> f.requires.mapM fun r => do
          let c ← expr fu cx' r.clause
          let t := seqs (← get).eff.toList c.tm
          modify fun st => { st with eff := #[] }
          pure t) (fun _ => pure none)
      let s1 ← get
      set { s1 with env := s0.env, eff := s0.eff, memo := s0.memo }
      let some hs := hs | continue
      let args := (a.subst [pvars]).norm
      let comps := (List.range ig.names.length).map fun j => (proj ig.names.length j args).norm
      invs := invs.set! k { ig with start := some { tys := ptys, hyps := hs, claim := ig.inv.subst comps },
                                    startNames := f.params.map (·.name) }
    modify fun st => { st with invs := invs }
    -- the measure over the parameters, for the totality lemma (`Tactic.Rec.autoTotals`)
    unless f.decreases.isEmpty do
      let s0 ← get
      let menv : List (String × TT) := f.params.zipIdx.map fun ((q : Param), j) => (q.name, ⟨.var j, (ptys[j]?).getD .unit⟩)
      set { s0 with env := menv, eff := #[] }
      let mt ← tryCatch (some <$> f.decreases.mapM (expr fu cx)) (fun _ => pure none)
      let st1 ← get
      set { st1 with env := s0.env, eff := s0.eff, memo := s0.memo }
      if let some vs := mt then
        if st1.eff.isEmpty then
          modify fun st => { st with measures := st.measures.push (i, vs.map (·.tm)) }
    pure i

/-- Evaluate a `&mut` argument place once, recording any index/offset terms into `idxs` so
write-back after the call targets the original slot even if an earlier `&mut` write-back
mutates a local used in the index. -/
def evalMutPlace (fuel : Nat) (cx : Ctx) (pl : Place) (idxs : List Tm) : M (TT × PlacePath × List Tm) := do
  let fu + 1 := fuel | tooDeep
  match pl with
  | .var _ n _ => pure (← lookupVar n, .var n, idxs)
  | .index _ _ base i _ =>
    let (b, bp, idxs) ← evalMutPlace fu cx base idxs
    let iv ← expr fu cx i
    let (d, E) ← listElem b.ty
    let ii ← idx64 iv
    let slot := idxs.length
    pure (⟨.call (← getFn d E) (pairTm b.tm ii), E⟩, .index bp slot, idxs ++ [ii])
  | .sub t _ base off n _ =>
    let (b, bp, idxs) ← evalMutPlace fu cx base idxs
    let o ← expr fu cx off
    let k ← expr fu cx n
    let (d, _) ← listElem b.ty
    let _ ← tyOf cx.prog t
    let oo ← idx64 o
    let kk ← idx64 k
    let offSlot := idxs.length
    let lenSlot := idxs.length + 1
    pure (⟨← subTm d b.tm oo kk, b.ty⟩, .sub bp offSlot lenSlot, idxs ++ [oo, kk])
  | .field t base rname _ index =>
    let (v, bp, idxs) ← evalMutPlace fu cx base idxs
    let T ← tyOf cx.prog t
    pure (⟨proj (← recordArity cx.prog rname) index v.tm, T⟩, .field bp rname index T, idxs)
  | _ => refuse "this `&mut` place"

/-- A call: the arguments in order, then the function. Inside a measured recursive group the
call traps unless the callee's measure at the arguments is below the caller's. -/
def call (fuel : Nat) (cx : Ctx) (callee : String) (args : List CallArg) : M TT := do
  let fu + 1 := fuel | tooDeep
  let p := cx.prog
  let some f := p.findFunc? callee | throw s!"kernel translation: unknown function {callee}"
  let (r, muts, idxs) ← callRaw fu cx callee args
  if muts.isEmpty then return r
  -- state passing: the result, then the new values of the `&mut` arguments (the call is
  -- evaluated where each is used; a call whose results are used more than once at the top
  -- of a statement is bound by a join point instead, `callK`)
  record r.tm
  let n := muts.length + 1
  for ((pp, plTy), j) in muts.zipIdx do
    assignPlacePath cx idxs pp ⟨proj n (j + 1) r.tm, ← tyOf p plTy⟩
  pure ⟨proj n 0 r.tm, ← tyOf p f.ret⟩

/-- The call term (its kernel result: with the `&mut` values when there are any), the
resolved paths of its `&mut` arguments, and their pre-evaluated index/offset terms. -/
def callRaw (fuel : Nat) (cx : Ctx) (callee : String) (args : List CallArg) :
    M (TT × List (PlacePath × CTy) × List Tm) := do
  let fu + 1 := fuel | tooDeep
  let p := cx.prog
  let some f := p.findFunc? callee | throw s!"kernel translation: unknown function {callee}"
  let mut vals : List TT := []
  let mut muts : List (PlacePath × CTy) := []
  let mut idxs : List Tm := []
  for a in args do
    match a with
    | .val e | .refTemp e => vals := vals ++ [← expr fu cx e]
    | .ref pl => vals := vals ++ [← place fu cx pl]
    | .refMut pl =>
      let (v, pp, idxs') ← evalMutPlace fu cx pl idxs
      vals := vals ++ [v]
      muts := muts ++ [(pp, pl.ty)]
      idxs := idxs'
  let i ← fnIndex fu cx callee
  let ret ← match (← get).fns[i]? with
    | some (_, fn) => pure fn.ret
    | none => throw s!"kernel translation: internal: missing function {callee}"
  let callTm : Tm := .call i (tupleTm (vals.map (·.tm)))
  match cx.self with
  | some self =>
    if self.recGroup.contains callee && !f.decreases.isEmpty then
      -- the callee's measure at the arguments, the caller's at its own parameters (inside a
      -- join point or a loop, the parameters at entry are the hidden locals `$entry.x`)
      let saved ← get
      let selfEnv := match self.params.mapM (fun q =>
          (saved.env.lookup ("$entry." ++ q.name)).map (q.name, ·)) with
        | some l => l
        | none => cx.selfEnv
      set { saved with env := (f.params.zip vals).map fun ((q : Param), v) => (q.name, v) }
      let ms ← f.decreases.mapM (expr fu cx)
      set { (← get) with env := selfEnv }
      let ns ← self.decreases.mapM (expr fu cx)
      let st ← get
      set { st with env := saved.env, eff := saved.eff }
      if ms.length != ns.length then throw "kernel translation: measures of different lengths"
      pure (⟨.assert ret (lexLt ((ms.zip ns).map fun (a, b) => (a.tm, b.tm))) callTm, ret⟩, muts, idxs)
    else pure (⟨callTm, ret⟩, muts, idxs)
  | none => pure (⟨callTm, ret⟩, muts, idxs)

/-- A function body: a `return` is accepted only as its last statement. -/
def fnBody (fuel : Nat) (cx : Ctx) (body : Expr) : M TT := do
  let fu + 1 := fuel | tooDeep
  match body with
  | .block _ stmts result => tailStmts fu cx stmts result
  | e => expr fu cx e

/-- The statements at the top level of a function body, then its result. A `val` bound to a
term with a call (or a large one) is **shared**: the rest of the body becomes a function of the signature (a
continuation) whose argument is the locals in scope and the value, so the call is evaluated
once and the rest refers to it by a variable (instead of a copy of the call at every use). -/
def tailStmts (fuel : Nat) (cx : Ctx) (stmts : List Stmt) (result : Expr) : M TT := do
  let fu + 1 := fuel | tooDeep
  match stmts with
  | [] => expr fu cx result
  | [.ret _ v] => expr fu cx v
  | s :: rest =>
    -- a `for` over literal bounds at the top level: its iterations, in place
    if let .forRange pos x w (.lit t a) (.lit _ b) body := s then
      if b ≤ a + 64 then
        let iters := (List.range (b - a)).flatMap fun i =>
          Stmt.let pos x (.uint w) false (.lit t (a + i)) :: body
        return ← tailStmts fu cx (iters ++ rest) result
    let bound : Option (Expr × (TT → M Unit)) := match s with
      | .let _ n _ _ init => some (init, fun v => bindVar n v)
      | .assign _ (.var _ n _) value => some (value, fun v => bindVar n v)
      | .letTuple _ names init => some (init, fun v => do
          let k := names.length
          let rec tys : RTy → Nat → List RTy
            | t, 0 => [t]
            | .pair a b, j + 1 => a :: tys b j
            | t, _ => [t]
          let ts := tys v.ty (k - 1)
          for ((nm, _), j) in names.zipIdx do
            if let some x := nm then bindVar x ⟨proj k j v.tm, ts.getD j .unit⟩)
      | _ => none
    -- after a statement, locals that became large (assigned in the branches of an `if`) are
    -- shared too: the rest of the body is a function of their values
    let next : M TT := do
      let large := (← get).env.any fun (_, t) => sizeUpTo shareSize t.tm > shareSize
      if large && !(rest.isEmpty && isTrivialResult result) then
        share fu cx ⟨.lit .unit, .unit⟩ (fun _ => pure ()) rest result
      else tailStmts fu cx rest result
    match bound with
    | none => stmt fu cx s; next
    | some (init, bind) =>
      let v ← expr fu cx init
      if !(hasCall v.tm || sizeUpTo shareSize v.tm > shareSize) || (rest.isEmpty && isTrivialResult result) then
        record v.tm; bind v; next
      else share fu cx v bind rest result

/-- The continuation of a shared `val`: a new function of the locals in scope (and, in a
measured recursive group, the parameters the measure guard reads) and the value. -/
def share (fuel : Nat) (cx : Ctx) (v : TT) (bind : TT → M Unit) (rest : List Stmt) (result : Expr) :
    M TT := do
  let fu + 1 := fuel | tooDeep
  let p := cx.prog
  let st ← get
  let env := visible st.env
  let guard := match cx.self with
    | some f => !f.decreases.isEmpty
    | none => false
  let selfEnv := if guard then cx.selfEnv else []
  let parts : List TT := env.map (·.2) ++ selfEnv.map (·.2) ++ [v]
  let n := parts.length
  let arg := tupleTy (parts.map (·.ty))
  let selfName := match cx.self with
    | some f => f.name
    | none => "law"
  let name := s!"{selfName}.k{st.fns.size}"
  let some f := cx.self | throw "kernel translation: a shared value outside a function"
  let ret ← tyOf p f.ret
  let i := st.fns.size
  modify fun s => { s with fns := s.fns.push (name, { arg, ret, body := .trap ret }) }
  let outer ← get
  let comp (j : Nat) : Tm := proj n j (.var 0)
  let env' := env.zipIdx.map fun ((nm, t), j) => (nm, ⟨comp j, t.ty⟩)
  let selfEnv' := selfEnv.zipIdx.map fun ((nm, t), j) => (nm, (⟨comp (env.length + j), t.ty⟩ : TT))
  set { outer with env := env', eff := #[] }
  bind ⟨comp (n - 1), v.ty⟩
  let cx' := if guard then { cx with selfEnv := selfEnv' } else cx
  let r ← tailStmts fu cx' rest result
  let inner ← get
  let bodyTm := seqs inner.eff.toList r.tm
  checkSize bodyTm
  set { inner with env := outer.env, eff := outer.eff,
                   fns := inner.fns.set! i (name, { arg, ret, body := bodyTm }) }
  pure ⟨.call i (tupleTm (parts.map (·.tm))), ret⟩

def stmt (fuel : Nat) (cx : Ctx) (s : Stmt) : M Unit := do
  let fu + 1 := fuel | tooDeep
  match s with
  | .let _ n _ _ init =>
    let v ← expr fu cx init
    record v.tm
    bindVar n v
  | .assign _ pl value =>
    -- Core evaluates a non-local place (its index expressions and bounds checks) before `value`,
    -- and writes back using the pre-`value` indices (Clever/Core/Core.lean § Evaluation order).
    match pl with
    | .var _ _ _ =>
      let v ← expr fu cx value
      assignPlace fu cx pl v
    | _ =>
      let (cur, pp, idxs) ← evalMutPlace fu cx pl []
      record cur.tm
      let v ← expr fu cx value
      assignPlacePath cx idxs pp v
  | .expr _ e =>
    let v ← expr fu cx e
    record v.tm
  | .letTuple _ names init =>
    let v ← expr fu cx init
    record v.tm
    let n := names.length
    let rec tys : RTy → Nat → List RTy
      | t, 0 => [t]
      | .pair a b, k + 1 => a :: tys b k
      | t, _ => [t]
    let ts := tys v.ty (n - 1)
    for ((nm, _), j) in names.zipIdx do
      if let some x := nm then
        bindVar x ⟨proj n j v.tm, ts.getD j .unit⟩
  | .forRange _ x w lo hi body =>
    let (.lit _ a, .lit _ b) := (lo, hi) | refuse "`for` with bounds that are not literals"
    if b > a + 64 then refuse "`for` with more than 64 iterations"
    let saved := (← get).env
    for i in List.range (b - a) do
      bindVar x (bvLit w.bits (a + i))
      for s in body do stmt fu cx s
    modify fun st => { st with env := saved.map fun (n, v0) => (n, (st.env.lookup n).getD v0) }
  | .ret .. => refuse "`return` before the end of a function"
  | .while .. => refuse "`while`"
  | .brk .. => refuse "`break`"
  | _ => refuse "this statement"

/- Places that are written, and the operations on sequences -/

/-- Store `v` at a place: a local gets the new value; an element or a sub-slice is written
into its base, which is stored in turn. The new value is recorded as an effect (its traps
happen here, whether or not it is read later). -/
def assignPlace (fuel : Nat) (cx : Ctx) (pl : Place) (v : TT) : M Unit := do
  let fu + 1 := fuel | tooDeep
  match pl with
  | .var _ n _ =>
    record v.tm
    bindVar n v
  | .index _ _ base i _ =>
    let b ← place fu cx base
    let iv ← expr fu cx i
    let (d, E) ← listElem b.ty
    assignPlace fu cx base ⟨.call (← setFn d E) (pairTm b.tm (pairTm (← idx64 iv) v.tm)), b.ty⟩
  | .sub _ _ base off _ _ =>
    let b ← place fu cx base
    let o ← expr fu cx off
    let (d, _) ← listElem b.ty
    assignPlace fu cx base ⟨← spliceTm d b.tm (← idx64 o) v.tm, b.ty⟩
  | .field _ base rname _ index =>
    -- a field of a record reached through a `&mut` parameter or a local (`t.ar[i] = v`):
    -- the record with that component replaced
    let b ← place fu cx base
    let n ← recordArity cx.prog rname
    let cs := (List.range n).map fun j => if j == index then v.tm else proj n j b.tm
    assignPlace fu cx base ⟨tupleTm cs, b.ty⟩
  | _ => refuse "assignment to a payload or a record of a slice"

/-- The operations of `SliceOp` on lists (places first, then the arguments). -/
def sliceOpE (fuel : Nat) (cx : Ctx) (t : CTy) (op : SliceOp) (pls : List Place) (args : List Expr)
    (checked : Bool) : M TT := do
  let fu + 1 := fuel | tooDeep
  let p := cx.prog
  let unitT : TT := ⟨.lit .unit, .unit⟩
  let listT : M (RTy × Nat × RTy) := do
    let T ← tyOf p t
    let (d, E) ← listElem T
    pure (T, d, E)
  -- The translation reads the places before it runs the arguments. Compiled code runs a
  -- `Buf` operation's arguments before it reads the handle (`b.truncate(f(b))` truncates
  -- the buffer `f` returned), and stores into an inline array through its address, so an
  -- argument that writes a local the places read would be translated with the old value:
  -- refused (it once let `clever prove` accept a false law; tests/kernel/false_laws.clv).
  let placeReads := pls.flatMap fun pl => readLocals (.ofPlace t pl)
  if let some r := (args.flatMap exprWrites).find? placeReads.contains then
    refuse s!"an argument of a slice operation changes `{r}`, which its place reads (`b.truncate(f(b))`); compute the argument first"
  match op, pls, args with
  | .len, [pl], [] =>
    let b ← place fu cx pl
    let (d, _) ← listElem b.ty
    pure ⟨← lenTm d b.tm, .bv 64⟩
  | .load w be, [pl], [off] =>
    let b ← place fu cx pl
    let o ← expr fu cx off
    let (d, _) ← listElem b.ty
    pure ⟨.call (← loadFn d w.bits be) (pairTm b.tm (← idx64 o)), .bv w.bits⟩
  | .store w be, [pl], [off, v] =>
    let b ← place fu cx pl
    let o ← expr fu cx off
    let x ← expr fu cx v
    let (d, _) ← listElem b.ty
    assignPlace fu cx pl ⟨.call (← storeFn d w.bits be) (pairTm b.tm (pairTm (← idx64 o) x.tm)), b.ty⟩
    pure unitT
  | .copyFrom, [dst, src], [] =>
    let a ← place fu cx dst
    let b ← place fu cx src
    let (d, _) ← listElem a.ty
    assignPlace fu cx dst ⟨.assert a.ty (.eq (← lenTm d a.tm) (← lenTm d b.tm)) b.tm, a.ty⟩
    pure unitT
  | .fill, [dst], [v] =>
    let a ← place fu cx dst
    let x ← expr fu cx v
    let (d, E) ← listElem a.ty
    assignPlace fu cx dst ⟨.call (← repFn d E) (pairTm (← lenTm d a.tm) x.tm), a.ty⟩
    pure unitT
  | .rangeEq, [], [a, b, off, len] =>
    let a ← expr fu cx a
    let b ← expr fu cx b
    let o ← expr fu cx off
    let n ← expr fu cx len
    let (d, E) ← listElem a.ty
    unless a.ty == b.ty do refuse "`rangeEq` with different list datatypes"
    let _ ← getFn d E
    let _ ← setFn d E
    let _ ← lenFn d
    let f ← helperFn s!"$rangeEq{d}" (.pair a.ty (.pair b.ty (.pair (.bv 64) (.bv 64))))
      .bool Frame.body
    pure ⟨Frame.eq f a.tm b.tm (← idx64 o) (← idx64 n), .bool⟩
  | .rangesDisjoint, [], [a, n, b, m] =>
    let word (e : Expr) : M Tm := do
      let v ← expr fu cx e
      let t ← idx64 v
      record t
      pure t
    pure ⟨Frame.disjoint (← word a) (← word n) (← word b) (← word m), .bool⟩
  | .disjoint, _, [a1, n1, a2, n2] =>
    let vs ← [a1, n1, a2, n2].mapM (expr fu cx)
    match vs.map (·.tm) with
    | [x1, m1, x2, m2] =>
      let le (a b : Tm) : Tm := .op2 (.cmp .ule) a b
      let add (a b : Tm) : Tm := .op2 (.bin .add) a b
      let ok := Tm.bor (.eq m1 (u64 0)) (.bor (.eq m2 (u64 0)) (.bor (le (add x1 m1) x2) (le (add x2 m2) x1)))
      if checked then pure ⟨.assert .unit ok (.lit .unit), .unit⟩
      else do
        for v in vs do record v.tm
        pure unitT
    | _ => throw "kernel translation: disjoint"
  | .bufNew, [], [] =>
    let (T, d, _) ← listT
    pure ⟨nilTm d, T⟩
  | .bufWithCap, [], [n] =>
    let x ← expr fu cx n
    record x.tm
    let (T, d, _) ← listT
    pure ⟨nilTm d, T⟩
  | .bufZeros, [], [n] =>
    let x ← expr fu cx n
    let (T, d, E) ← listT
    let z ← match E with
      | .bv w => pure (Tm.bvLit w 0)
      | .bool => pure Tm.ff
      | _ => refuse "`zeros` of elements that are not words"
    pure ⟨.call (← repFn d E) (pairTm (← idx64 x) z), T⟩
  | .bufLit bytes, [], [] =>
    let (T, d, _) ← listT
    pure ⟨.lit (listLit d (bytes.map fun b => .bv 8 (BitVec.ofNat 8 b))), T⟩
  | .bufShare, [pl], [] => place fu cx pl
  | .bufOfSlice, [pl], [] =>
    let b ← place fu cx pl
    let (T, _, _) ← listT
    pure ⟨b.tm, T⟩
  | .bufPush, [pl], [v] =>
    let b ← place fu cx pl
    let x ← expr fu cx v
    let (d, _) ← listElem b.ty
    assignPlace fu cx pl ⟨← appTm d b.tm (consTm d x.tm (nilTm d)), b.ty⟩
    pure unitT
  | .bufPushInt w be, [pl], [v] =>
    let b ← place fu cx pl
    let x ← expr fu cx v
    let (d, _) ← listElem b.ty
    assignPlace fu cx pl ⟨← appTm d b.tm (intBytes d w.bits be x.tm), b.ty⟩
    pure unitT
  | .bufAppend, [pb, ps], [] =>
    let b ← place fu cx pb
    let c ← place fu cx ps
    let (d, _) ← listElem b.ty
    assignPlace fu cx pb ⟨← appTm d b.tm c.tm, b.ty⟩
    pure unitT
  | .bufResize, [pl], [n, fill] | .bufResizeUninit, [pl], [n, fill] =>
    let b ← place fu cx pl
    let x ← expr fu cx n
    let f ← expr fu cx fill
    -- `fill` is always evaluated even when shrinking (`nn ≤ l` takes the `take` branch)
    record f.tm
    let (d, E) ← listElem b.ty
    let nn ← idx64 x
    let l ← lenTm d b.tm
    let grow ← appTm d b.tm (.call (← repFn d E) (pairTm (.op2 (.bin .sub) nn l) f.tm))
    assignPlace fu cx pl ⟨.ite (.op2 (.cmp .ule) nn l) (.call (← takeFn d) (pairTm b.tm nn)) grow, b.ty⟩
    pure unitT
  | .bufTruncate, [pl], [n] =>
    let b ← place fu cx pl
    let x ← expr fu cx n
    let (d, _) ← listElem b.ty
    assignPlace fu cx pl ⟨.call (← takeFn d) (pairTm b.tm (← idx64 x)), b.ty⟩
    pure unitT
  | .bufSwap, [pl], [] =>
    let b ← place fu cx pl
    record b.tm
    pure unitT
  | .bufSwap, [pl], [i, j] =>
    let b ← place fu cx pl
    let iv ← expr fu cx i
    let jv ← expr fu cx j
    let (d, E) ← listElem b.ty
    let ii ← idx64 iv
    let jj ← idx64 jv
    -- `get` traps past the end: `i` first, then `j`, as the operation checks them
    let x := Tm.call (← getFn d E) (pairTm b.tm ii)
    let y := Tm.call (← getFn d E) (pairTm b.tm jj)
    let set1 := Tm.call (← setFn d E) (pairTm b.tm (pairTm ii y))
    assignPlace fu cx pl ⟨.call (← setFn d E) (pairTm set1 (pairTm jj x)), b.ty⟩
    pure unitT
  | .bufSwap, [pl, ql], [i, j] =>
    -- `pl.swapWith(i, ql, j)` (two different roots)
    let b ← place fu cx pl
    let c ← place fu cx ql
    let iv ← expr fu cx i
    let jv ← expr fu cx j
    let (d, E) ← listElem b.ty
    let ii ← idx64 iv
    let jj ← idx64 jv
    let x := Tm.call (← getFn d E) (pairTm b.tm ii)
    let y := Tm.call (← getFn d E) (pairTm c.tm jj)
    assignPlace fu cx pl ⟨.call (← setFn d E) (pairTm b.tm (pairTm ii y)), b.ty⟩
    assignPlace fu cx ql ⟨.call (← setFn d E) (pairTm c.tm (pairTm jj x)), c.ty⟩
    pure unitT
  | _, _, _ => refuse s!"the slice operation {repr op} (vectors, raw pointers and atomics are not translated)"

/- The continuation-passing translation: `return`, `break`, loops, shared results

A function body that contains a `return` before its end, a `break`, a loop the unrolling does
not take, or a call whose `&mut` results are used more than once is translated with a
continuation: `exprK fu cx k e kv` translates `e` and hands its value to `kv`, which builds the
rest of the function (reading the locals from the state); `k` says where `return` and
`break` go. Where two paths continue into the same code, the rest becomes a **join point**,
a new function of the locals (`mkJoin`), so nothing is translated twice and every value is
computed once; a loop becomes a recursive function of the locals (`loopFor`, `loopWhile`).
The continuations only read the locals from the state, never terms captured elsewhere, so
they are valid inside the join points and loop functions they end up in (a loop's counter,
bound and measure, and the parameters at entry for the measure guard, are hidden locals). -/

/-- The function's final answer for result `v`: `v`, with the `&mut` parameters' values. -/
def finalOf (fuel : Nat) (cx : Ctx) (v : TT) : M Tm := do
  let fu + 1 := fuel | tooDeep
  if cx.muts.isEmpty then return v.tm
  let ms ← cx.muts.mapM lookupVar
  pure (tupleTm (v.tm :: ms.map (·.tm)))

def exprK (fuel : Nat) (cx : Ctx) (k : K) (e : Expr) (kv : TT → M Tm) : M Tm := do
  let fu + 1 := fuel | tooDeep
  let p := cx.prog
  if !exprK? p e && !(cx.share && (e matches .block .. | .ite .. | .cases ..) && exprLetsCall e) then
    return ← kv (← expr fu cx e)
  match e with
  | .block _ ss result =>
    let names := (← get).env.map (·.1)
    stmtsK fu cx k ss (exprK fu cx k result fun v => do restoreScope names; kv v)
  | .ite t c a b =>
    let T ← tyOf p t
    -- (the condition's value is used right away, in this context)
    exprK fu cx k c fun cv => do branchesK fu cx k T [(← asBool cv, a)] (some b) kv
  | .cases t scrut arms dflt =>
    if exprK? p scrut then refuse "a loop or `return` in a `when` scrutinee"
    let s ← expr fu cx scrut
    record s.tm
    let T ← tyOf p t
    let arms' (s : Tm) := arms.map fun a => match a with
      | .mk vs body =>
        let cond := match vs.map (fun k => Tm.op1 (.isTag k) s) with
          | [] => Tm.ff
          | c :: cs => cs.foldl Tm.bor c
        (cond, body)
    let scrutReads := readLocals scrut
    let armsWriteScrut := (arms.map (·.body) ++ dflt.toList).any fun b =>
      (exprWrites b).any scrutReads.contains
    if exprCalls scrut && (scrut matches .call ..) && !armsWriteScrut then
      -- a call (`f(x)?` reads the payload through the same call): a join point takes its
      -- value, a hidden local stands for it in the arms
      let tmp := s!"$scrut{(← get).fns.size}"
      let (j, ls) ← mkJoin (cx.self.map (·.name) |>.getD "law") k.resTy true [s.ty] fun _ xs => do
        let v := xs.headD s
        bindVar tmp v
        modify fun st => { st with memo := (scrut, tmp) :: st.memo }
        branchesK fu cx k T (arms' v.tm) dflt fun r => do
          modify fun st => { st with memo := st.memo.filter (·.2 != tmp),
                                     env := st.env.filter (·.1 != tmp) }
          kv r
      emit (.call j (← localsTuple ls [s.tm]))
    else branchesK fu cx k T (arms' s.tm) dflt kv
  | .call _ _ callee args =>
    if args.any (fun | .val e | .refTemp e => exprK? p e | _ => false) then
      refuse "a loop or `return` in an argument"
    callK fu cx k callee args kv
  | .binary t _ op l r =>
    if op == .and || op == .or then
      -- `a && b` is `if (a) b else false`, `a || b` is `if (a) true else b`
      let T ← tyOf p t
      if exprK? p l then refuse "a loop or `return` in the left operand of `&&` / `||`"
      let ct ← asBool (← expr fu cx l)
      let lit (b : Bool) : Expr := .boolLit .bool b
      if op == .and then branchesK fu cx k T [(ct, r)] (some (lit false)) kv
      else branchesK fu cx k T [(ct, lit true)] (some r) kv
    else
      -- the left value waits in a hidden local while the right operand is translated;
      -- record its traps first so an early `return`/`break` in `r` cannot drop them
      let tmp := s!"$tmp{(← get).fns.size}.{(← get).env.length}"
      exprK fu cx k l fun a => do
        record a.tm
        bindVar tmp a
        exprK fu cx k r fun b => do
          let a' ← lookupVar tmp
          modify fun s => { s with env := s.env.filter (·.1 != tmp) }
          kv (← binop op a' b)
  | e => refuse s!"a loop, `break`, `return` or `&mut` call inside this expression ({(toString (repr e)).take 60})"

/-- `if`/`when` whose branches need the continuation: conditions in order, then the last
branch (`none`: no branch is left, a trap). When more than one branch continues, the rest is
a join point of the locals and the value. -/
def branchesK (fuel : Nat) (cx : Ctx) (k : K) (T : RTy) (arms : List (Tm × Expr)) (dflt : Option Expr)
    (kv : TT → M Tm) : M Tm := do
  let fu + 1 := fuel | tooDeep
  let saved ← get
  let names := saved.env.map (·.1)
  let bodies := arms.map (·.2) ++ dflt.toList
  let conts := (bodies.filter fun b => !exprExits b).length
  let kv' : TT → M Tm ← if conts ≥ 2 then do
      let (j, ls) ← mkJoin (cx.self.map (·.name) |>.getD "law") k.resTy true [T] fun _ xs => do
        kv (xs.headD ⟨.lit .unit, .unit⟩)
      pure fun v => do
        if v.ty != T then throw "kernel translation: branch type mismatch"
        restoreScope names
        checkLocalTys (saved.env.map fun (x, t) => (x, t.ty))
        emit (.call j (← localsTuple ls [v.tm]))
    else pure fun v => do restoreScope names; kv v
  let pre := (← get).eff
  let one (b : Expr) : M Tm := do
    modify fun s => { s with env := saved.env, eff := #[] }
    exprK fu cx k b kv'
  let mut out ← match dflt with
    | some d => one d
    | none => pure (.trap k.resTy)
  for (c, b) in arms.reverse do
    out := .ite c (← one b) out
  modify fun s => { s with eff := #[] }
  pure (seqs pre.toList out)

/-- A call at the top of a statement whose `&mut` results are used more than once: a join
point takes the call's answer, writes the `&mut` values back, and continues with the result. -/
def callK (fuel : Nat) (cx : Ctx) (k : K) (callee : String) (args : List CallArg) (kv : TT → M Tm) : M Tm := do
  let fu + 1 := fuel | tooDeep
  let p := cx.prog
  let some f := p.findFunc? callee | throw s!"kernel translation: unknown function {callee}"
  let (r, muts, idxs) ← callRaw fu cx callee args
  let ret ← tyOf p f.ret
  let (j, ls) ← mkJoin (cx.self.map (·.name) |>.getD "law") k.resTy true
      (r.ty :: idxs.map fun _ => .bv 64) fun _ xs => do
    let res := (xs.headD r).tm
    let idxTms := (xs.drop 1).map (·.tm)
    let n := muts.length + 1
    for ((pp, plTy), i) in muts.zipIdx do
      assignPlacePath cx idxTms pp ⟨proj n (i + 1) res, ← tyOf p plTy⟩
    kv ⟨proj n 0 res, ret⟩
  emit (.call j (← localsTuple ls (r.tm :: idxs)))

def stmtsK (fuel : Nat) (cx : Ctx) (k : K) (ss : List Stmt) (next : M Tm) : M Tm := do
  let fu + 1 := fuel | tooDeep
  let p := cx.prog
  match ss with
  | [] => next
  | s :: rest =>
    -- (in this translation every `for` is a loop function: unrolled, a loop whose body
    -- updates a local from itself grows exponentially)
    if !stmtK? p s && !(s matches .forRange ..) then
      stmt fu cx s
      -- a checkpoint: when the locals' terms grow large, the rest becomes a join point of
      -- them, so that each is computed once
      -- (also when a local was just bound to a call: it is computed once, not at every use)
      let boundCall ← match s with
        | .let _ n _ _ _ | .assign _ (.var _ n _) _ => do
          let st ← get
          let v ← lookupVar n
          pure (mayFailT (totalFn st) v.tm && !(v.tm matches .var _))
        | _ => pure false
      if (boundCall ||
          (← get).env.foldl (fun n (_, v) => n + sizeUpTo 2000 v.tm) 0 > 2000) then
        let (j, ls) ← mkJoin (cx.self.map (·.name) |>.getD "law") k.resTy true [] fun _ _ =>
          stmtsK fu cx k rest next
        return ← emit (.call j (← localsTuple ls []))
      return ← stmtsK fu cx k rest next
    match s with
    | .ret _ e =>
      exprK fu cx k e fun v => do
        match k.ret with
        | some r => r (← finalOf fu cx v)
        | none => refuse "`return` outside a function"
    | .brk _ =>
      match k.brk with
      | some b => b
      | none => refuse "`break` outside a loop"
    | .expr _ e => exprK fu cx k e fun v => do record v.tm; stmtsK fu cx k rest next
    | .let _ n _ _ e => exprK fu cx k e fun v => do record v.tm; bindVar n v; stmtsK fu cx k rest next
    | .assign _ pl e =>
      match pl with
      | .var _ _ _ => exprK fu cx k e fun v => do assignPlace fu cx pl v; stmtsK fu cx k rest next
      | _ =>
        -- Evaluate the place and record its bounds-check traps before `e`, binding its indices
        -- to hidden locals so join points created by `e` carry the pre-`e` index values.
        let (cur, pp, idxs) ← evalMutPlace fu cx pl []
        record cur.tm
        let baseId := (← get).fns.size
        let envLen := (← get).env.length
        let mut tmpNames : List String := []
        for (idxTm, j) in idxs.zipIdx do
          let tmp := s!"$idx{baseId}.{envLen}.{j}"
          bindVar tmp ⟨idxTm, .bv 64⟩
          tmpNames := tmpNames ++ [tmp]
        exprK fu cx k e fun v => do
          let idxTms ← tmpNames.mapM fun tmp => do pure (← lookupVar tmp).tm
          modify fun s => { s with env := s.env.filter fun (x, _) => !tmpNames.contains x }
          assignPlacePath cx idxTms pp v
          stmtsK fu cx k rest next
    | .forRange pos x w lo hi body =>
      let a ← expr fu cx lo
      let b ← expr fu cx hi
      match invAt cx pos with
      | some (li, ix) => loopInvK fu cx k li ix (some (x, w.bits, a, b)) none none body (stmtsK fu cx k rest next) (some hi) (some lo)
      | none => loopK fu cx k (some (x, w.bits, a, b)) none none body (stmtsK fu cx k rest next)
    | .while pos c m body =>
      match invAt cx pos with
      | some (li, ix) => loopInvK fu cx k li ix none (some c) m body (stmtsK fu cx k rest next) none none
      | none => loopK fu cx k none (some c) m body (stmtsK fu cx k rest next)
    | _ => refuse "this statement (chunk loops, tuple bindings of a loop's result)"

/-- A loop: a recursive function of the locals. `for (x in lo until hi)` keeps the counter and
the bound as hidden locals; `while (c) decreases (m)` keeps `first` and the previous measure,
and traps as SPEC-v2 §5.2 says unless the measure decreased. The loop function answers the
locals at the exit (and, when the body can `return`, `[Done(locals), Ret(final)]`); a join
point takes that answer and continues with `after`. Nothing is assumed about termination:
the kernel's fuel semantics is the least fixed point (a loop that does not end has no value,
so no law about it is provable). -/
def loopK (fuel : Nat) (cx : Ctx) (k : K) (forB : Option (String × Nat × TT × TT)) (cond : Option Expr)
    (measure : Option Expr) (body : List Stmt) (after : M Tm) : M Tm := do
  let fu + 1 := fuel | tooDeep
  let p := cx.prog
  let id := (← get).fns.size
  let hI := s!"$loop{id}.i"; let hHi := s!"$loop{id}.hi"
  let hFirst := s!"$loop{id}.first"; let hPrev := s!"$loop{id}.prev"
  let hidden := [hI, hHi, hFirst, hPrev]
  -- the hidden locals at entry
  match forB with
  | some (_, _, a, b) => bindVar hI a; bindVar hHi b
  | none => pure ()
  let mw ← match measure with
    | some m => do
      let .bv w ← tyOf p m.ty | refuse "a measure that is not a word"
      bindVar hFirst (boolT .tt)
      bindVar hPrev (bvLit w 0)
      pure (some w)
    | none => pure none
  let st0 ← get
  let stateTys := st0.env.map (·.2.ty)
  let stateTy := tupleTy stateTys
  let hasRet := body.any stmtRet
  let ctl ← if hasRet then some <$> ctlData stateTy cx.finalTy else pure none
  let resTy : RTy := match ctl with | some d => .data d | none => stateTy
  let fname := cx.self.map (·.name) |>.getD "law"
  -- the loop's answer when it ends here (the locals of the loop function)
  let done (ls : List String) : M Tm := do
    checkLocalTys (ls.zip stateTys)
    let t ← localsTuple ls []
    emit (match ctl with | some d => .op1 (.tag d 0) t | none => t)
  let (lf, ls) ← mkJoin s!"{fname}$loop" resTy true [] fun me _ => do
    let names := (← get).env.map (·.1)
    let again : M Tm := do
      restoreScope names
      checkLocalTys (names.zip stateTys)
      emit (.call me (← localsTuple names []))
    let k' : K := {
      resTy
      brk := some (do restoreScope names; done names)
      ret := match ctl with
        | some d => some fun fin => emit (.op1 (.tag d 1) fin)
        | none => none }
    match forB with
    | some (x, w, _, _) =>
      let i ← lookupVar hI
      let hi ← lookupVar hHi
      let pre := (← get).eff
      modify fun s => { s with eff := #[] }
      let saved := (← get).env
      bindVar x i
      -- the counter of the next pass (it cannot wrap: `i < hi`)
      let next : M Tm := do
        let i' ← lookupVar hI
        bindVar hI ⟨.op2 (.bin .add) i'.tm (.bvLit w 1), .bv w⟩
        again
      let bodyTm ← stmtsK fu cx k' body next
      modify fun s => { s with env := saved, eff := #[] }
      let exit ← done names
      pure (seqs pre.toList (.ite (.op2 (.cmp .ult) i.tm hi.tm) bodyTm exit))
    | none =>
      let some c := cond | throw "kernel translation: a loop without a condition"
      let cv ← asBool (← expr fu cx c)
      let pre := (← get).eff
      modify fun s => { s with eff := #[] }
      let saved := (← get).env
      let bodyTm ← match measure, mw with
        | some m, some w => do
          let mv ← expr fu cx m
          if mv.ty != .bv w then throw "kernel translation: measure type mismatch"
          -- the measure is evaluated on every pass, also the first (its traps are traps)
          record mv.tm
          let first ← lookupVar hFirst
          let prev ← lookupVar hPrev
          bindVar hPrev mv
          bindVar hFirst (boolT .ff)
          let pre2 := (← get).eff
          modify fun s => { s with eff := #[] }
          let b ← stmtsK fu cx k' body again
          pure (seqs pre2.toList
            (.assert resTy (.bor first.tm (.op2 (.cmp .ult) mv.tm prev.tm)) b))
        | _, _ => stmtsK fu cx k' body again
      modify fun s => { s with env := saved, eff := #[] }
      let exit ← done names
      pure (seqs pre.toList (.ite cv bodyTm exit))
  -- the call, and the rest of the function in a join point that takes the loop's answer
  let callTm ← localsTuple ls []
  let (j, _) ← mkJoin s!"{fname}$after" k.resTy false [resTy] fun _ xs => do
    let r := (xs.headD ⟨.lit .unit, .unit⟩).tm
    let n := ls.length
    let bindState (st : Tm) : M Unit := do
      let tys := stateTys
      modify fun s => { s with env := (ls.zip tys).zipIdx.map fun ((x, T), j) => (x, ⟨proj n j st, T⟩) }
      restoreScope ((← get).env.map (·.1) |>.filter fun x => !hidden.contains x)
    match ctl with
    | some _ =>
      let retTm ← match k.ret with
        | some f => f (.op1 (.untag 1) r)
        | none => refuse "`return` outside a function"
      bindState (.op1 (.untag 0) r)
      let cont ← after
      pure (.ite (.op1 (.isTag 1) r) retTm cont)
    | none =>
      bindState r
      after
  emit (.call j (.call lf callTm))

/-- A loop with an `invariant` (SPEC-v3 §9.7). The same loop as `loopK`, factored so that its
laws (`InvGen`) can be stated and proven by induction: the locals are split into those no
pass changes (`ro`: the same at every pass, found by translating the body once and comparing
each local's term at every way out of it with its term at entry) and the others (`rw`); the
body is a function `pass(state)` answering `Next(rw')`, `Brk(rw')` or `Ret(v)`; the loop
function is

    loop(ro, i, rw) = if (i < hi) next(ro, i, pass(ro, i, rw)) else (i, rw)
    loop(ro, first, prev, rw) = if (c) { m; if (first || m < prev) next(ro, m, pass(..)) else trap } else rw

with `next` continuing at `Next` (`i + 1`, or `first = false, prev = m`), answering at `Brk`
and returning at `Ret`; the rest of the function is a join point of `ro` (their values at
entry) and the loop's answer. -/
def loopInvK (fuel : Nat) (cx : Ctx) (k : K) (li : LoopInv) (ix : Nat) (forB : Option (String × Nat × TT × TT))
    (cond : Option Expr) (measure : Option Expr) (body : List Stmt) (after : M Tm)
    (hiE : Option Expr) (loE : Option Expr) : M Tm := do
  let fu + 1 := fuel | tooDeep
  let p := cx.prog
  let some self := cx.self | refuse "a loop invariant outside a function"
  let id := (← get).fns.size
  let hI := s!"$loop{id}.i"; let hHi := s!"$loop{id}.hi"
  let hFirst := s!"$loop{id}.first"; let hPrev := s!"$loop{id}.prev"
  let hidden := [hI, hHi, hFirst, hPrev]
  let isFor := forB.isSome
  -- the laws translate the condition, the measure and the claim as terms of the locals at the
  -- start of a pass and drop whatever they store (`term` restores the environment), and a pass
  -- starts from the locals before the condition: a condition (measure, claim) that assigns a
  -- local, such as `while ({ j = j + 1; j < n })` or `while (bump(&mut j))`, would be a loop
  -- whose `j` never changes, so such a loop is not translated with its invariant
  for (what, e?) in [("condition", cond), ("measure", measure), ("invariant", some li.claim)] do
    if let some e := e? then
      if !(exprWrites e).isEmpty then
        refuse s!"a loop invariant on a loop whose {what} assigns a local ({", ".intercalate (exprWrites e)})"
  -- which locals a pass can change: those it stores to (`writeRoots`)
  let changed := writeRoots body
  -- a `for`'s bound that reads only locals no pass changes is the same at every pass: the loop
  -- function computes it from them (evaluating it again is evaluating the same term at the
  -- same values: it neither traps nor changes), and the laws state `i < bound` with it
  -- (and that stores nothing: it is evaluated once, before the loop, and the laws evaluate it
  -- again at the start of each pass)
  let stableHi := match hiE with
    | some e => (readLocals e).all (!changed.contains ·) && (exprWrites e).isEmpty
    | none => false
  -- likewise its start: then `lo <= i` holds at every pass, and the laws say so
  let stableLo := match loE with
    | some e => (readLocals e).all (!changed.contains ·) && (exprWrites e).isEmpty
    | none => false
  let w ← match forB, measure with
    | some (_, w, a, b), _ => do
      bindVar hI a
      if !stableHi then bindVar hHi b
      pure w
    | none, some m => do
      let .bv w ← tyOf p m.ty | refuse "a measure that is not a word"
      bindVar hFirst (boolT .tt)
      bindVar hPrev (bvLit w 0)
      pure w
    | none, none => refuse "a loop invariant on a `while` without a measure"
  let ctrNames := if isFor then [hI] else [hFirst, hPrev]
  let entry := (← get).env
  let ro := entry.filter fun (x, _) => !changed.contains x && !ctrNames.contains x
  let rw := entry.filter fun (x, _) => changed.contains x && !ctrNames.contains x
  let ctr := ctrNames.filterMap fun x => (entry.lookup x).map (x, ·)
  let lay := ro ++ ctr ++ rw
  let n := lay.length
  let nro := ro.length
  let nc := ctr.length
  let nrw := rw.length
  let roTys := ro.map (·.2.ty)
  let rwTy := tupleTy (rw.map (·.2.ty))
  let fname := self.name
  let hasRet := body.any stmtRet
  let pd ← passData rwTy cx.finalTy
  let nres := (if isFor then 1 else 0) + nrw
  let resCore : RTy := tupleTy ((if isFor then [Ty.bv w] else []) ++ rw.map (·.2.ty))
  let ctl ← if hasRet then some <$> ctlData resCore cx.finalTy else pure none
  let resTy : RTy := match ctl with | some d => .data d | none => resCore
  let rwOf (r : Tm) : List Tm := (List.range nrw).map fun j => proj nrw j r
  let doneOf (res : Tm) : Tm := match ctl with | some d => .op1 (.tag d 0) res | none => res
  -- the laws' terms: over one variable per local, in the order of `lay`
  let lawEnv : List (String × TT) := lay.zipIdx.map fun ((x, v), j) => (x, ⟨.var j, v.ty⟩)
  let term (e : Expr) (extra : List (String × TT)) : M Tm := do
    let s0 ← get
    set { s0 with env := lawEnv, eff := #[] }
    for (x, v) in extra do bindVar x v
    let v ← expr fu cx e
    let t := seqs (← get).eff.toList v.tm
    modify fun s => { s with env := s0.env, eff := s0.eff, memo := s0.memo }
    pure t
  let loopVar : List (String × TT) := match forB with
    | some (x, w, _, _) => [(x, ⟨.var nro, .bv w⟩)]
    | none => []
  let nf (t : Tm) : Tm := Id.run do
    let mut t := t
    for _ in [0:4] do
      let t' := t.norm
      if t' == t then break
      t := t'
    return t
  let invTm := nf (← term li.claim loopVar)
  let cTm ← match cond with
    | some c => nf <$> term c []
    | none => pure .tt
  let mTm ← match measure with
    | some m => nf <$> term m []
    | none => pure .tt
  let hiTm ← match hiE, stableHi with
    | some e, true => nf <$> term e []
    | _, _ => pure .tt
  let loHyp : List Tm ← match loE, stableLo with
    | some e, true => do pure [Tm.op2 (.cmp .ule) (nf (← term e [])) (.var nro)]
    | _, _ => pure []
  -- the function's `ensures` at a `return` (the result is variable `n`)
  let retFact ← if hasRet && cx.muts.isEmpty && !self.ensures.isEmpty &&
      self.params.all (fun q => ro.any (·.1 == q.name)) &&
      self.ensures.all (fun e => (exprWrites e.claim).isEmpty) then
      tryCatch (do
        let cs ← self.ensures.mapM fun e => term e.claim [("result", ⟨.var n, cx.finalTy⟩)]
        pure (some (cs.foldr (fun c acc => if acc == .tt then c else Tm.band c acc) .tt)))
        fun _ => pure none
    else pure none
  -- the pass
  modify fun s => { s with env := lay }
  let (pf, _) ← mkJoin s!"{fname}$pass" (.data pd) true [] fun _ _ => do
    let names := (← get).env.map (·.1)
    if let some (x, _, _, _) := forB then bindVar x (← lookupVar hI)
    let packRw : M Tm := localsTuple (rw.map (·.1)) []
    let k' : K := {
      resTy := .data pd
      brk := some (do
        modify fun s => { s with broke := id :: s.broke }
        restoreScope names
        emit (.op1 (.tag pd 1) (← packRw)))
      ret := some fun fin => emit (.op1 (.tag pd 2) fin) }
    stmtsK fu cx k' body (do restoreScope names; emit (.op1 (.tag pd 0) (← packRw)))
  let hasBrk := (← get).broke.contains id
  -- the loop and the dispatch of a pass's answer
  modify fun s => { s with env := lay }
  let (lf, _) ← mkJoin s!"{fname}$loop" resTy true [] fun me _ => do
    let allT := (← get).env.map (·.2.tm)
    let roT := allT.take nro
    let passCall : Tm := .call pf (tupleTm allT)
    let (dp, _) ← mkJoin s!"{fname}$next" resTy false (roTys ++ [.bv w, .data pd]) fun _ xs => do
      let xt := xs.map (·.tm)
      let ro' := xt.take nro
      let c := xt[nro]!
      let r := xt[nro + 1]!
      let nextSt := if isFor then ro' ++ [.op2 (.bin .add) c (.bvLit w 1)] ++ rwOf (.op1 (.untag 0) r)
        else ro' ++ [Tm.ff, c] ++ rwOf (.op1 (.untag 0) r)
      let brkRes := tupleTm ((if isFor then [c] else []) ++ rwOf (.op1 (.untag 1) r))
      let retT := match ctl with
        | some d => .op1 (.tag d 1) (.op1 (.untag 2) r)
        | none => .trap resTy
      pure (.ite (.op1 (.isTag 0) r) (.call me (tupleTm nextSt))
        (.ite (.op1 (.isTag 1) r) (doneOf brkRes) retT))
    modify fun s => { s with dispN := dp }
    if isFor then
      let i := allT[nro]!
      let envNow := (← get).env
      let hi := if stableHi then hiTm.subst allT
        else (envNow.lookup hHi).map (·.tm) |>.getD (.trap (.bv w))
      pure (.ite (.op2 (.cmp .ult) i hi) (.call dp (tupleTm (roT ++ [i, passCall])))
        (doneOf (tupleTm (allT.drop nro))))
    else
      let first := allT[nro]!
      let prev := allT[nro + 1]!
      let c := cTm.subst allT
      let m := mTm.subst allT
      pure (.ite c (Tm.seq m (.ite (Tm.bor first (.op2 (.cmp .ult) m prev))
          (.call dp (tupleTm (roT ++ [m, passCall]))) (.trap resTy)))
        (doneOf (tupleTm (allT.drop (nro + 2)))))
  let dp := (← get).dispN
  -- the rest of the function: a join point of `ro` (at entry) and the loop's answer
  modify fun s => { s with env := entry }
  let (j, _) ← mkJoin s!"{fname}$after" k.resTy false (roTys ++ [resTy]) fun _ xs => do
    let r := (xs[nro]?.map (·.tm)).getD (.lit .unit)
    let off := if isFor then 1 else 0
    let bindState (stt : Tm) : M Unit := do
      let env' : List (String × TT) := (ro.zip (xs.take nro)).map (fun ((x, _), v) => (x, v)) ++
        rw.zipIdx.map (fun ((x, v), jj) => (x, (⟨proj nres (off + jj) stt, v.ty⟩ : TT)))
      modify fun s => { s with env := env' }
      restoreScope ((← get).env.map (·.1) |>.filter fun x => !hidden.contains x)
    match ctl with
    | some _ =>
      let retTm ← match k.ret with
        | some f => f (.op1 (.untag 1) r)
        | none => refuse "`return` outside a function"
      bindState (.op1 (.untag 0) r)
      let cont ← after
      pure (.ite (.op1 (.isTag 1) r) retTm cont)
    | none =>
      bindState r
      after
  -- the laws
  let vs : List Tm := (List.range n).map Tm.var
  let iV : Tm := .var nro
  let hiIdx := (lay.map (·.1)).idxOf hHi
  let hiV : Tm := if stableHi then hiTm else .var hiIdx
  let retF (v : Tm) : Tm := match retFact with
    | some t => t.subst (vs ++ [v])
    | none => .tt
  let passR : Tm := .call pf (tupleTm vs)
  -- a pass of a body without `break` (`return`) never answers `Brk` (`Ret`): the step law
  -- claims so, which the exit law's proof needs
  let brkF (t : Tm) : Tm := if hasBrk then t else .ff
  let retF' (v : Tm) : Tm := if hasRet then retF v else .ff
  let step : Clever.Kernel.Rec.Law :=
    if isFor then
      let σN := vs.take nro ++ [.op2 (.bin .add) iV (.bvLit w 1)] ++ rwOf (.op1 (.untag 0) passR)
      let σB := vs.take (nro + 1) ++ rwOf (.op1 (.untag 1) passR)
      { tys := lay.map (·.2.ty), hyps := [invTm, .op2 (.cmp .ult) iV hiV] ++ loHyp,
        claim := .ite (.op1 (.isTag 0) passR) (invTm.subst σN)
          (.ite (.op1 (.isTag 1) passR) (brkF (invTm.subst σB)) (retF' (.op1 (.untag 2) passR))) }
    else
      let σN := vs.take nro ++ [Tm.ff, mTm] ++ rwOf (.op1 (.untag 0) passR)
      let σB := vs.take (nro + 2) ++ rwOf (.op1 (.untag 1) passR)
      let nextOk := Tm.band (invTm.subst σN)
        (.ite (cTm.subst σN) (.op2 (.cmp .ult) (mTm.subst σN) mTm) .tt)
      { tys := lay.map (·.2.ty), hyps := [invTm, cTm],
        claim := .ite (.op1 (.isTag 0) passR) nextOk
          (.ite (.op1 (.isTag 1) passR) (brkF (invTm.subst σB)) (retF' (.op1 (.untag 2) passR))) }
  let loopR : Tm := .call lf (tupleTm vs)
  let rc : Tm := match ctl with
    | some _ => .op1 (.untag 0) loopR
    | none => loopR
  let exitQ : Tm :=
    if isFor then
      let ctrE := if hasBrk then proj nres 0 rc else hiV
      invTm.subst (vs.take nro ++ [ctrE] ++ (List.range nrw).map fun jj => proj nres (1 + jj) rc)
    else
      let σE := vs.take (nro + 2) ++ (List.range nrw).map fun jj => proj nres jj rc
      if hasBrk then invTm.subst σE else Tm.band (invTm.subst σE) (Tm.bnot (cTm.subst σE))
  let exitClaim := match ctl with
    | some _ => .ite (.op1 (.isTag 1) loopR) (retF (.op1 (.untag 1) loopR)) exitQ
    | none => exitQ
  let firstV : Tm := .var nro
  let prevV : Tm := .var (nro + 1)
  let guardW : Tm := .ite cTm (.ite firstV (Tm.defined mTm) (.op2 (.cmp .ult) mTm prevV)) .tt
  let exit : Clever.Kernel.Rec.Law :=
    { tys := lay.map (·.2.ty),
      hyps := if isFor then [invTm, .op2 (.cmp .ule) iV hiV] ++ loHyp else [invTm, guardW],
      claim := exitClaim }
  let meas : Tm := if isFor then .op2 (.bin .sub) hiV iV
    else .ite firstV (.bvLit (w + 1) (2 ^ w)) (.op1 (.cast (w + 1)) prevV)
  modify fun s => { s with invs := s.invs.push {
    name := s!"{fname}.invariant.{ix}", fname, isFor, lf, pass := pf, disp := dp, passData := pd,
    ctl, names := lay.map (fun (x, _) => if x == hI then (forB.map (·.1)).getD x else if x == hHi then "$hi" else x),
    tys := lay.map (·.2.ty), nro, nrw, hiT := hiV, w, hasBrk,
    inv := invTm, cond := if isFor then .op2 (.cmp .ult) iV hiV else cTm, meas, retFact,
    step, exit, start? := li.start, step? := li.step } }
  emit (.call j (tupleTm (ro.map (·.2.tm) ++ [.call lf (tupleTm (lay.map (·.2.tm)))])))

end

/-! ## Laws -/

/-- A translated law. Parameter `i` is variable `i`. -/
structure RLaw where
  name : String
  params : List (String × RTy)
  law : Clever.Kernel.Rec.Law
  /-- An `ensures` clause's call `f(x̄)` (`ensuresM`): `law` is total, it claims that the call
  evaluates too wherever the clause reads `result`. -/
  call? : Option Tm := none
  deriving Inhabited

/-- What a proof of the partial contract, "if the call does not trap, the clause holds" (the word
kernel's `ensuresLaw`), says in this kernel: `law` under the hypothesis that the call evaluates.
Whoever uses it as a lemma shows that first. -/
def RLaw.partialLaw (r : RLaw) : Clever.Kernel.Rec.Law :=
  { r.law with hyps := r.law.hyps ++ (r.call?.map Tm.defined).toList }

def sigOf (st : St) : Sig :=
  { datas := st.datas.toList.map (·.2), fns := st.fns.toList.map (·.2) }

/-- Bind a law's parameters, parameter `i` to variable `i`: their kernel types, and for an array
parameter the hypothesis that its list has the array's length (a list type alone does not say
it). A `&mut` parameter is refused with `what`. -/
def bindLawParams (p : Program) (what : String) : List (Param × Nat) → M (List (String × RTy) × List Tm)
  | [] => pure ([], [])
  | (q, i) :: rest => do
    if q.mode == .refMut then refuse what
    let T ← tyOf p q.ty
    bindVar q.name ⟨.var i, T⟩
    let h ← match q.ty with
      | .array _ n => do
        let (d, _) ← listElem T
        pure [Tm.eq (← lenTm d (.var i)) (u64 n)]
      | _ => pure []
    let (ps, hyps) ← bindLawParams p what rest
    pure ((q.name, T) :: ps, h ++ hyps)

/-- Translate one law's claim in the current signature. -/
def lawM (p : Program) (l : Core.Law) : M RLaw := do
  let saved ← get
  set { saved with env := [], eff := #[] }
  let (ps, hyps) ← bindLawParams p "`&mut` parameters" l.params.zipIdx
  -- a loop, a `return` or a shared `&mut` result: the continuation-passing translation
  let claim ← exprK recFuel { prog := p } { resTy := .bool } l.claim fun v => do emit (← asBool v)
  checkSize claim
  modify fun s => { s with env := saved.env, eff := saved.eff }
  pure { name := l.name, params := ps, law := { tys := ps.map (·.2), hyps, claim } }

/-- The `k`-th `ensures` clause of `f` as a law over `f`'s parameters (SPEC-v3 §9.7): under its
`requires` clauses (hypotheses), the clause holds with `result` the call `f(x̄)`. Where the
claim reads `result` the call must evaluate; where it is never read nothing is claimed about
the call, as `f(x̄) = .ok r → claim` of the Lean model. -/
def ensuresM (p : Program) (fname : String) (k : Nat) : M RLaw := do
  let some f := p.findFunc? fname | throw s!"unknown function {fname}"
  let some e := f.ensures[k]? | throw s!"{fname} has no ensures clause {k}"
  let saved ← get
  set { saved with env := [], eff := #[] }
  let (ps, hyps0) ← bindLawParams p "`ensures` of a function with `&mut` parameters" f.params.zipIdx
  let mut hyps : List Tm := hyps0
  for r in f.requires do
    let c ← expr recFuel { prog := p } r.clause
    hyps := hyps ++ [seqs (← get).eff.toList (← asBool c)]
    modify fun s => { s with eff := #[] }
  let args := f.params.map fun q => CallArg.val (.var q.ty q.name .own)
  let r ← call recFuel { prog := p } fname args
  let effs := (← get).eff
  modify fun s => { s with eff := #[] }
  let callT := seqs effs.toList r.tm
  bindVar "result" ⟨callT, r.ty⟩
  let v ← expr recFuel { prog := p } e.claim
  let claim := seqs (← get).eff.toList (← asBool v)
  checkSize claim
  modify fun s => { s with env := saved.env, eff := saved.eff }
  pure { name := ensuresName fname k, params := ps, law := { tys := ps.map (·.2), hyps, claim }
         call? := some callT }

/-- Translate laws into one signature. A law outside the fragment gets its refusal; the
others are unaffected. -/
def laws (p : Program) (ls : List Core.Law) : Sig × List (String × Except String RLaw) × List String :=
  let (st, out) := ls.foldl (init := (({} : St), ([] : List (String × Except String RLaw))))
    fun (st, out) l =>
      match (lawM p l).run st with
      | .ok (r, st') => (st', out ++ [(l.name, .ok r)])
      | .error e => (st, out ++ [(l.name, .error e)])
  (sigOf st, out, st.fns.toList.map (·.1))

/-- The expression of a proof script's argument: the program was elaborated with a helper law
`law clever_kernel_expr_i(<the law's parameters>): { val clever_e = (e); true }`, whose
`val`'s initializer is the expression; it is translated over the parameters, its effects
first. -/
def exprM (p : Program) (l : Core.Law) : M Tm := do
  let saved ← get
  set { saved with env := [], eff := #[] }
  for (q, i) in l.params.zipIdx do
    if q.mode == .refMut then refuse "`&mut` parameters"
    bindVar q.name ⟨.var i, ← tyOf p q.ty⟩
  let init ← match l.claim with
    | .block _ [.let _ _ _ _ init] _ => pure init
    | _ => throw "kernel translation: not a script expression"
  let v ← expr recFuel { prog := p } init
  let t := seqs (← get).eff.toList v.tm
  checkSize t
  modify fun s => { s with env := saved.env, eff := saved.eff }
  pure t

/-- `lawsAndExprs`, with the `ensures` clauses `ens` as laws (`ensuresM`), and the laws of the
loop invariants (`InvGen`) of every function with one (each translated, whether or not a law
reaches it), with the refusals of those that do not translate. -/
def lawsAndExprsInv (p : Program) (ls : List Core.Law) (es : List Core.Law)
    (ens : List (String × Nat) := []) :
    Sig × List (String × Except String RLaw) × List String × List (String × Except String Tm) ×
      List InvGen × List (String × String) × List (Nat × List Tm) :=
  let (st, out) := ls.foldl (init := (({} : St), ([] : List (String × Except String RLaw))))
    fun (st, out) l =>
      match (lawM p l).run st with
      | .ok (r, st') => (st', out ++ [(l.name, .ok r)])
      | .error e => (st, out ++ [(l.name, .error e)])
  let (st, out) := ens.foldl (init := (st, out)) fun (st, out) (f, k) =>
    match (ensuresM p f k).run st with
    | .ok (r, st') => (st', out ++ [(ensuresName f k, .ok r)])
    | .error e => (st, out ++ [(ensuresName f k, .error e)])
  -- the functions with loop invariants
  let (st, refused) := (p.funcs.filter (!·.loopInvs.isEmpty)).foldl (init := (st, ([] : List (String × String))))
    fun (st, rf) f =>
      match (fnIndex recFuel { prog := p } f.name).run st with
      | .ok (_, st') => (st', rf)
      | .error e => (st, rf ++ (List.range f.loopInvs.length).map fun i => (s!"{f.name}.invariant.{i}", e))
  let (st, outE) := es.foldl (init := (st, ([] : List (String × Except String Tm))))
    fun (st, out) l =>
      match (exprM p l).run st with
      | .ok (t, st') => (st', out ++ [(l.name, .ok t)])
      | .error e => (st, out ++ [(l.name, .error e)])
  (sigOf st, out, st.fns.toList.map (·.1), outE, st.invs.toList, refused, st.measures.toList)

/-- `laws`, and then the expressions of proof scripts (helper laws, see `exprM`) in the same
signature, so that a script's terms call the functions its law calls. -/
def lawsAndExprs (p : Program) (ls : List Core.Law) (es : List Core.Law)
    (ens : List (String × Nat) := []) :
    Sig × List (String × Except String RLaw) × List String × List (String × Except String Tm) :=
  let (s, out, names, outE, _, _, _) := lawsAndExprsInv p ls es ens
  (s, out, names, outE)

/-- Translate functions into one signature (for testing the translation against the
interpreter): each function's index, or its refusal. -/
def funcs (p : Program) (names : List String) : Sig × List (String × Except String Nat) × List String :=
  let (st, out) := names.foldl (init := (({} : St), ([] : List (String × Except String Nat))))
    fun (st, out) n =>
      match (fnIndex recFuel { prog := p } n).run st with
      | .ok (i, st') => (st', out ++ [(n, .ok i)])
      | .error e => (st, out ++ [(n, .error e)])
  (sigOf st, out, st.fns.toList.map (·.1))

/-- The Core types of the datatypes of a signature built from `p`, by index. -/
def dataTypes (p : Program) (names : List String) : List CTy :=
  let st := names.foldl (init := ({} : St)) fun st n =>
    match (fnIndex recFuel { prog := p } n).run st with
    | .ok (_, st') => st'
    | .error _ => st
  st.datas.toList.map (·.1)

end Clever.Kernel.Rec.FromCore
