import Clever.Core.Core
import Clever.Kernel.Term
import Clever.Kernel.Rules
import Clever.Kernel.CoreSem

/-!
# Clever.Kernel.FromCore — elaborated Core to kernel terms (SPEC-v3 §9.2, §9.6)

`fromCore` gives the kernel the code that ships: the claim of a `law` is translated from the
elaborated Core of the program (`Driver.frontend`), calls are unfolded into the bodies of the
functions they call, and every trap of Core becomes an `assert` (`Term.lean`).

This translation is **trusted and tested**, not proven (§9.6): a wrong translation would
prove a law about different code. `clever kernel eval` evaluates a translated function with
`den` and `tests/kernel/run.sh` compares it with the interpreter (`clever run`) on every
function of `lib/` and `examples/` that the fragment covers.

## The fragment

Scalars, `Bool` and `U8`..`U128` (signed types are not translated yet), and **aggregates** of
them: records (`data`, value classes), tuples and arrays of at most `maxUnroll` elements, nested
or not. The kernel has no terms for aggregates: a value of one is a tree of scalar terms (`KVal`),
and a parameter of one is a variable per scalar (`Shape`, `KLaw.params`). Expressions:
literals, constants, variables, every unsigned and Boolean operator of Core with its trap
(checked `+ - *`, `/ %` by zero, shifts by at least the width), casts (`toUN`, `truncUN`,
`checkedUN`, `Bool.toUN`), `mulHi`, `mulWide`, `rotl`, `rotr`, `clz`, `ctz`, `if`, blocks, calls of
non-recursive functions with by-value scalar parameters (their `requires` clauses trap as at
run time). Statements: `val`/`var`, assignment to a local, expression statements, `for` over
literal bounds (unrolled, at most `maxUnroll` iterations), and `return` as the last
statement of a function body. Of aggregates: construction, fields, `a[i]` for any index (a chain
of `if`s over the elements, its bounds check an `assert`), assignment to an element of a local,
destructuring, constants, `if`, calls by value and by `&`; `copy`, `==` and the checked
constructor of a value class are Core code made of these. A `for` body may end in
`if (c) { ..; break }`. Everything else (slices, enums, heap values, `while`, early `return`,
recursion, externs, `suspend` functions) is refused with
`not in the kernel fragment: <construct>`.

With `Ctx.aggs := false` aggregates are refused as well: the scalar fragment alone, which decides
the laws that go to the word kernel whatever their script (`Clever/Kernel/WordLaw.lean`).

A law over a value class with `requires` is about the values its constructor accepts: its claim is
translated under the class's invariant (`CoreSem.guarded`).

## How effects are kept

Local values are substituted, or named when that makes the term too large (*Sharing* below).
An expression that may trap and whose value is discarded or bound (a `val` initializer, an expression statement, a call argument) is also recorded as an
**effect**, and the result is `seq e₁ (seq e₂ … value)`, so a trap that the value does not
mention still makes the term trap. A branch's effects are guarded by the branch's condition.
The scalars put into an aggregate are recorded there and kept without their traps (`clean`), so
reading one component loses no trap of the others and repeats none.
-/

namespace Clever.Kernel.FromCore

open Clever.Core

/-- A kernel term of some type. -/
abbrev KT := Σ t : Ty, Tm t

/-- Limits: how deep calls are unfolded and how many iterations a loop may unroll. -/
def maxDepth : Nat := 64
def maxUnroll : Nat := 64

/-- A named value: variable `i` stands for `rhs`, a term that cannot trap (`Tm.letE`). -/
structure Def where
  i : Nat
  {w : Nat}
  rhs : Tm (.bv w)

/-- The values named so far, newest first, and the next free variable. -/
structure Defs where
  next : Nat
  list : List Def := []

/-- A value: a scalar term, or the components of a record, a tuple or an array. -/
inductive KVal where
  | s (k : KT)
  | agg (ks : List KVal)

instance : Inhabited KVal := ⟨.agg []⟩

mutual
/-- The scalars of a value, in order. -/
def KVal.leaves : KVal → List KT
  | .s k => [k]
  | .agg ks => KVal.leavesL ks

def KVal.leavesL : List KVal → List KT
  | [] => []
  | k :: ks => k.leaves ++ KVal.leavesL ks
end

structure St where
  /-- Current values of the locals in scope. -/
  env : List (String × KVal) := []
  /-- Effects recorded so far, oldest first. -/
  eff : Array KT := #[]
  /-- `none`: locals are substituted. `some`: every value that is not atomic is named. -/
  defs : Option Defs := none

abbrev M := StateT St (Except String)

def refuse {α} (what : String) : M α := throw s!"not in the kernel fragment: {what}"

/-- How deep the types of parameters nest, and the most scalars one holds. -/
def maxNest : Nat := CoreSem.maxNest
def maxLeaves : Nat := CoreSem.maxLeaves

/-- Is `t` the type of an aggregate? -/
def _root_.Clever.Core.Ty.isAgg : Core.Ty → Bool
  | .array .. | .record _ | .tuple _ => true
  | _ => false

def tyOf : Core.Ty → M (Option Kernel.Ty)
  | .bool => pure (some .bool)
  | .uint w => pure (some (.bv w.bits))
  | .unit => pure none
  | .sint _ => refuse "signed integers"
  | t => refuse s!"values of type {repr t}"

def asBV (w : Nat) (k : KT) : M (Tm (.bv w)) :=
  if h : k.1 = .bv w then pure (h ▸ k.2) else throw s!"kernel translation: expected a {w}-bit word"

def asBool (k : KT) : M (Tm .bool) :=
  if h : k.1 = .bool then pure (h ▸ k.2) else throw "kernel translation: expected a Bool"

def widthOf (k : KT) : M Nat :=
  match k.1 with
  | .bv w => pure w
  | .bool => throw "kernel translation: expected a word"

/-- `seq e₁ (seq e₂ … t)`. -/
def seqs (effs : List KT) (t : Tm ty) : Tm ty :=
  effs.foldr (fun e acc => .seq e.2 acc) t

/-- The effects as one Boolean term (true when none traps). -/
def effTerm (effs : Array KT) : Tm .bool := seqs effs.toList (.blit true)

def pushEff (k : KT) : M Unit := modify fun s => { s with eff := s.eff.push k }

/-- Does the term contain a trap site? Pure terms need not be recorded as effects. -/
def _root_.Clever.Kernel.Tm.mayTrap : Tm t → Bool
  | .var .. | .lit .. | .blit _ => false
  | .bin _ a b | .cmp _ a b | .band a b | .bor a b | .beq a b | .seq a b => a.mayTrap || b.mayTrap
  | .not a | .cast _ a | .extract _ _ a | .bnot a => a.mayTrap
  | .ite c a b => c.mayTrap || a.mayTrap || b.mayTrap
  | .assert .. => true
  | .letE _ a b => a.mayTrap || b.mayTrap

/-- The value of a term with its traps removed (a term that never traps). -/
def strip : Tm t → Tm t
  | .var i w => .var i w
  | .lit w n => .lit w n
  | .blit b => .blit b
  | .bin op a b => .bin op (strip a) (strip b)
  | .not a => .not (strip a)
  | .cast v a => .cast v (strip a)
  | .extract lo len a => .extract lo len (strip a)
  | .cmp op a b => .cmp op (strip a) (strip b)
  | .bnot a => .bnot (strip a)
  | .band a b => .band (strip a) (strip b)
  | .bor a b => .bor (strip a) (strip b)
  | .beq a b => .beq (strip a) (strip b)
  | .ite c a b => .ite (strip c) (strip a) (strip b)
  | .assert _ a => strip a
  | .seq _ b => strip b
  | .letE i a b => .letE i (strip a) (strip b)

/-- The size of a term, counting at most `budget + 1` nodes (terms are trees that share
subterms in memory, so an unbounded count can take exponential time). -/
def _root_.Clever.Kernel.Tm.sizeUpTo (budget : Nat) : Tm t → Nat
  | .var .. | .lit .. | .blit _ => 1
  | .bin _ a b | .cmp _ a b | .band a b | .bor a b | .beq a b | .seq a b | .letE _ a b =>
    let x := a.sizeUpTo budget
    if x > budget then x else x + b.sizeUpTo (budget - x) + 1
  | .not a | .cast _ a | .extract _ _ a | .bnot a => a.sizeUpTo budget + 1
  | .ite c a b =>
    let x := c.sizeUpTo budget
    if x > budget then x else
    let y := a.sizeUpTo (budget - x)
    if x + y > budget then x + y else x + y + b.sizeUpTo (budget - x - y) + 1
  | .assert c a =>
    let x := c.sizeUpTo budget
    if x > budget then x else x + a.sizeUpTo (budget - x) + 1

/-- Terms larger than this are refused (the bit-blaster would not finish either). -/
def maxSize : Nat := 100000

def tooLarge : String := s!"a term of more than {maxSize} nodes"

def checkSize (k : KT) : M Unit :=
  if k.2.sizeUpTo maxSize > maxSize then refuse tooLarge else pure ()

def record (k : KT) : M Unit := do
  checkSize k
  if k.2.mayTrap then pushEff k else pure ()

/-! ## Sharing

A local that is used twice is substituted twice, so a chain `val s1 = f(s0); val s2 = f(s1); ..`
whose `f` reads its argument `k` times has `k ^ n` nodes. When the plain translation passes
`maxSize`, the program is translated again with **sharing** (`St.defs`): the value of every
expression that is not atomic gets a variable of its own (`shareK`), and so does every scalar of
an aggregate (`shareV`), so each use costs one node per scalar and the term is linear in the code
it unfolds.

A named value is kept without its traps (`strip`; they are effects, like those of any bound
value), so the names need no guard and all of them go around the whole claim, one `Tm.letE`
each (`bindDefs`), after `wellScoped` has checked that each is fresh and reads only earlier ones.

The plain form is preferred because the rules that compare terms (`rw`, a law used as a lemma)
and the arithmetic rules see through it, and because the certificates in proof manifests are for it.
-/

/-- The variable `i` as a value of a type: a word, or for a `Bool` a 1-bit word `== 1`. -/
def paramTerm (i : Nat) : Kernel.Ty → KT
  | .bv w => ⟨.bv w, .var i w⟩
  | .bool => ⟨.bool, .cmp .eq (.var i 1) (.lit 1 1)⟩

/-- A variable or a constant: naming it would save nothing. -/
def _root_.Clever.Kernel.Tm.atomic : Tm t → Bool
  | .var .. | .lit .. | .blit _ | .cmp .eq (.var ..) (.lit ..) => true
  | _ => false

/-- With sharing, a variable that stands for the value of `k` (its traps are left out). -/
def nameValue (k : KT) : M KT := fun s =>
  match s with
  | ⟨_, _, none⟩ => .ok (k, s)
  | ⟨env, eff, some ⟨i, ds⟩⟩ =>
    if k.2.atomic then .ok (k, ⟨env, eff, some ⟨i, ds⟩⟩)
    else if i > maxSize then refuse tooLarge ⟨env, eff, some ⟨i, ds⟩⟩
    else match k with
      | ⟨.bv w, t⟩ => .ok (paramTerm i (.bv w), ⟨env, eff, some ⟨i + 1, ⟨i, strip t⟩ :: ds⟩⟩)
      | ⟨.bool, t⟩ =>
        .ok (paramTerm i .bool, ⟨env, eff, some ⟨i + 1, ⟨i, .ite (strip t) (.lit 1 1) (.lit 1 0)⟩ :: ds⟩⟩)

/-- With sharing: `k`'s trap is an effect, and its value gets a name. Without: `k`. -/
def shareK (k : KT) : M KT := do
  if ← (fun s => .ok (s.defs.isSome, s) : M Bool) then
    record k
    nameValue k
  else pure k

/-- Name the value of a term that cannot trap. -/
def shareTotal (k : KT) : M KT := if k.2.mayTrap then pure k else nameValue k

mutual
/-- `shareK` of every scalar of a value. -/
def shareV : KVal → M KVal
  | .s k => .s <$> shareK k
  | .agg ks => .agg <$> shareL ks

def shareL : List KVal → M (List KVal)
  | [] => pure []
  | k :: ks => do
    let k' ← shareV k
    let ks' ← shareL ks
    pure (k' :: ks')
end

mutual
/-- `shareTotal` of every scalar of a value. -/
def shareTotalV : KVal → M KVal
  | .s k => .s <$> shareTotal k
  | .agg ks => .agg <$> shareTotalL ks

def shareTotalL : List KVal → M (List KVal)
  | [] => pure []
  | k :: ks => do
    let k' ← shareTotalV k
    let ks' ← shareTotalL ks
    pure (k' :: ks')
end

/-- The named values are fresh (`base ≤ i`, increasing), cannot trap and read only what is named
before them. The translation makes no others; checking it here spares proving that. -/
def wellScoped (base : Nat) : Nat → List Def → Bool
  | _, [] => true
  | n, d :: ds => decide (d.i < n) && decide (base ≤ d.i) && d.rhs.total &&
      decide (d.rhs.varBound ≤ d.i) && wellScoped base d.i ds

/-- `let x_i = rhs in ..` for every named value, around `t`. -/
def bindDefs (ds : List Def) (t : Tm ty) : Tm ty :=
  ds.foldl (fun t d => .letE d.i d.rhs t) t

/-- The named values, when they are well scoped above the `base` variables of the parameters. -/
def scopedDefs (base : Nat) : M (List Def) := do
  let s ← get
  match s.defs with
  | none => pure []
  | some d =>
    if !wellScoped base d.next d.list then throw "kernel translation: a named value is out of scope"
    pure d.list

/-- The finished term, `base` variables being the parameters. -/
def finish (base : Nat) (t : Tm ty) : M (Tm ty) := do
  let ds ← scopedDefs base
  let t := bindDefs ds t
  checkSize ⟨ty, t⟩
  pure t

/-- From here on values are named (`share`), the first one variable `base`. -/
def startSharing (share : Bool) (base : Nat) : M Unit :=
  modify fun s => { s with defs := if share then some { next := base } else none }

/-- The size of a value's scalars together, as `sizeUpTo`. -/
def sizeL (budget : Nat) : List KT → Nat
  | [] => 0
  | k :: ks =>
    let x := k.2.sizeUpTo budget
    if x > budget then x else x + sizeL (budget - x) ks

def tooLargeV : String := s!"a value of more than {maxSize} nodes"

def checkSizeV : KVal → M Unit
  | .s k => checkSize k
  | v => if sizeL maxSize v.leaves > maxSize then refuse tooLargeV else pure ()

/-- The plain translation, or the one with sharing when that is too large. -/
def orShared {α} (f : Bool → Except String α) : Except String α :=
  match f false with
  | .ok a => .ok a
  | .error m =>
    if m = s!"not in the kernel fragment: {tooLarge}" ∨ m = s!"not in the kernel fragment: {tooLargeV}"
    then f true else .error m

mutual
/-- Record every scalar of a value. -/
def recordV : KVal → M Unit
  | .s k => record k
  | .agg ks => recordL ks

def recordL : List KVal → M Unit
  | [] => pure ()
  | k :: ks => do recordV k; recordL ks
end

/-- A term without its traps, for one whose traps are recorded. -/
def clean (t : Tm ty) : Tm ty := if t.mayTrap then strip t else t

mutual
def cleanV : KVal → KVal
  | .s k => .s ⟨k.1, clean k.2⟩
  | .agg ks => .agg (cleanL ks)

def cleanL : List KVal → List KVal
  | [] => []
  | k :: ks => cleanV k :: cleanL ks
end

/-- The scalar a value is. -/
def scalarOf : KVal → M KT
  | .s k => pure k
  | .agg _ => throw "kernel translation: expected a scalar"

/-- The components of an aggregate. -/
def kidsOf : KVal → M (List KVal)
  | .agg ks => pure ks
  | .s _ => throw "kernel translation: expected a record, a tuple or an array"

def mkIte (c : Tm .bool) (a b : KT) : M KT := do
  if h : a.1 = b.1 then
    let b2 := h ▸ b.2
    if a.2.sizeUpTo 2000 ≤ 2000 && b2.sizeUpTo 2000 ≤ 2000 && decide (a.2 = b2) then
      return a
    return ⟨a.1, .ite c a.2 (h ▸ b.2)⟩
  else throw "kernel translation: branches of different types"

mutual
/-- `if (c) a else b`, scalar by scalar. The traps of `c` are recorded where it is evaluated. -/
def mkIteV (c : Tm .bool) : KVal → KVal → M KVal
  | .s a, .s b => .s <$> mkIte c a b
  | .agg as, .agg bs => .agg <$> mkIteL (clean c) as bs
  | _, _ => throw "kernel translation: branches of different types"

def mkIteL (c : Tm .bool) : List KVal → List KVal → M (List KVal)
  | [], [] => pure []
  | a :: as, b :: bs => do
    let k ← mkIteV c a b
    let ks ← mkIteL c as bs
    pure (k :: ks)
  | _, _ => throw "kernel translation: branches of different types"
end

def lit (w n : Nat) : KT := ⟨.bv w, .lit w n⟩

/-- The program, for constants and callees. -/
structure Ctx where
  prog : Program
  depth : Nat := 0
  /-- Are aggregates translated? (module doc) -/
  aggs : Bool := true

def needAggs (cx : Ctx) : M Unit :=
  if cx.aggs then pure () else refuse "values that are not scalars"

def constValue (v : Value) : M KT :=
  match v with
  | .bool b => pure ⟨.bool, .blit b⟩
  | .uint w n => pure (lit w.bits n)
  | _ => refuse "constants that are not scalars"

mutual
/-- A constant: a scalar, or an aggregate of them with arrays of at most `maxUnroll` elements. -/
def constV (cx : Ctx) : Value → M KVal
  | .array _ vs => do
    needAggs cx
    if vs.length > maxUnroll then refuse s!"arrays of more than {maxUnroll} elements"
    .agg <$> constL cx vs
  | .record _ vs | .tuple vs => do
    needAggs cx
    .agg <$> constL cx vs
  | .bool b => .s <$> constValue (.bool b)
  | .uint w n => .s <$> constValue (.uint w n)
  | _ => refuse "constants that are not scalars or aggregates of them"

def constL (cx : Ctx) : List Value → M (List KVal)
  | [] => pure []
  | v :: vs => do
    let k ← constV cx v
    let ks ← constL cx vs
    pure (k :: ks)
end

/-! ### Components -/

/-- The value of an index that is a literal. -/
def litIdx? : Tm (.bv w) → Option Nat
  | .lit _ n => some (n % 2 ^ w)
  | _ => none

/-- Element `t` of `ks`, whose first has index `j`: the last one when `t` is none of the others
(the bounds check is made where the index is evaluated). -/
def pick (t : Tm (.bv w)) : Nat → List KVal → M KVal
  | _, [] => refuse "an index into an empty array"
  | _, [k] => pure k
  | j, k :: ks => do
    let r ← pick t (j + 1) ks
    mkIteV (.cmp .eq t (.lit w j)) k r

/-- One step of a path into an aggregate: a component known now, or the element at a term. -/
inductive Step where
  | at (i : Nat)
  | idx (w : Nat) (t : Tm (.bv w))

/-- The component one step in. -/
def getStep (v : KVal) : Step → M KVal
  | .at i => do
    let ks ← kidsOf v
    match ks[i]? with
    | some k => pure k
    | none => throw "kernel translation: no such component"
  | .idx _ t => do
    let ks ← kidsOf v
    pick t 0 ks

def getAt (v : KVal) : List Step → M KVal
  | [] => pure v
  | st :: sts => do
    let k ← getStep v st
    getAt k sts

/-- `ks` with `f` of element `t` in its place, the first of `ks` having index `j`. -/
def updAll (t : Tm (.bv w)) (f : KVal → M KVal) : Nat → List KVal → M (List KVal)
  | _, [] => pure []
  | j, k :: ks => do
    let u ← f k
    let k' ← mkIteV (.cmp .eq t (.lit w j)) u k
    let ks' ← updAll t f (j + 1) ks
    pure (k' :: ks')

/-- `v` with `u` at the end of a path. -/
def putAt : List Step → KVal → KVal → M KVal
  | [], u, _ => pure u
  | .at i :: sts, u, v => do
    let ks ← kidsOf v
    match ks[i]? with
    | some k => do
      let k' ← putAt sts u k
      pure (.agg (ks.set i k'))
    | none => throw "kernel translation: no such component"
  | .idx w t :: sts, u, v => do
    let ks ← kidsOf v
    if 2 ^ w < ks.length then refuse "an index narrower than the array"
    .agg <$> updAll t (putAt sts u) 0 ks

/-- The index `k` into an array of `n` elements as a step: its traps are recorded, and so is its
bounds check (`checked`). A literal in bounds is a component. -/
def idxStep (k : KT) (n : Nat) (checked : Bool) : M Step := do
  record k
  match k with
  | ⟨.bv w, t⟩ =>
    if n > maxUnroll || 2 ^ w ≤ n then refuse s!"arrays of more than {maxUnroll} elements"
    let inside := match litIdx? t with
      | some i => if i < n then some i else none
      | none => none
    match inside with
    | some i => pure (.at i)
    | none => do
      if checked then
        pushEff ⟨.bool, .assert (.cmp .ult (clean t) (.lit w n)) (.blit true)⟩
      pure (.idx w (clean t))
  | _ => throw "kernel translation: expected a word"

/-- The components of a new aggregate: their traps are effects. -/
def packVals : List (Option KVal) → M (List KVal)
  | [] => pure []
  | none :: _ => refuse "unit components"
  | some v :: vs => do
    recordV v
    let ks ← packVals vs
    pure (cleanV v :: ks)

/-! ### The types of parameters -/

/-- What an aggregate is: how its components are named and shown. -/
inductive Con where
  | array (elem : Core.Ty)
  | record (name : String) (fields : List String)
  | tuple
  deriving Inhabited

/-- The type of a value of the fragment. -/
inductive Shape where
  | bool
  | word (w : Width)
  | agg (c : Con) (ss : List Shape)
  deriving Inhabited

mutual
/-- The type `t`, or why its values are not in the fragment. -/
def shapeOf (cx : Ctx) : Nat → Core.Ty → M Shape
  | _, .bool => pure .bool
  | _, .uint w => pure (.word w)
  | _, .sint _ => refuse "signed integers"
  | n + 1, .array e k => do
    needAggs cx
    if k > maxUnroll then refuse s!"arrays of more than {maxUnroll} elements"
    let s ← shapeOf cx n e
    pure (.agg (.array e) (List.replicate k s))
  | n + 1, .record r => do
    needAggs cx
    match cx.prog.findData? r with
    | some d =>
      if d.isEnum then refuse s!"values of type {repr (Core.Ty.record r)}"
      let ss ← shapesOf cx n (d.fields.map (·.ty))
      pure (.agg (.record r (d.fields.map (·.name))) ss)
    | none => refuse s!"values of type {repr (Core.Ty.record r)}"
  | n + 1, .tuple ts => do
    needAggs cx
    let ss ← shapesOf cx n ts
    pure (.agg .tuple ss)
  | _, t => refuse s!"values of type {repr t}"

def shapesOf (cx : Ctx) : Nat → List Core.Ty → M (List Shape)
  | 0, _ => refuse "types nested too deeply"
  | _, [] => pure []
  | n + 1, t :: ts => do
    let s ← shapeOf cx n t
    let ss ← shapesOf cx n ts
    pure (s :: ss)
end

/-- The name of component `i` of `x`. -/
def Con.sub (x : String) (i : Nat) : Con → String
  | .array _ => s!"{x}[{i}]"
  | .record _ fs => s!"{x}.{fs.getD i (toString i)}"
  | .tuple => s!"{x}.{i}"

mutual
/-- The scalars of a parameter `x`, in the order of their variables: the name of each
(`x.route`, `x.xs[2]`) and its kernel type. -/
def Shape.params (x : String) : Shape → List (String × Kernel.Ty)
  | .bool => [(x, .bool)]
  | .word w => [(x, .bv w.bits)]
  | .agg c ss => Shape.paramsL x c 0 ss

def Shape.paramsL (x : String) (c : Con) (j : Nat) : List Shape → List (String × Kernel.Ty)
  | [] => []
  | s :: ss => s.params (c.sub x j) ++ Shape.paramsL x c (j + 1) ss
end

mutual
/-- The number of scalars. -/
def Shape.size : Shape → Nat
  | .bool | .word _ => 1
  | .agg _ ss => Shape.sizeL ss

def Shape.sizeL : List Shape → Nat
  | [] => 0
  | s :: ss => s.size + Shape.sizeL ss
end

mutual
/-- The value of a parameter whose scalars are the variables from `i` on. -/
def Shape.val : Shape → Nat → KVal
  | .bool, i => .s (paramTerm i .bool)
  | .word w, i => .s (paramTerm i (.bv w.bits))
  | .agg _ ss, i => .agg (Shape.valL ss i)

def Shape.valL : List Shape → Nat → List KVal
  | [], _ => []
  | s :: ss, i => s.val i :: Shape.valL ss (i + s.size)
end

mutual
/-- A value of the shape, for code that is never reached. -/
def Shape.zero : Shape → KVal
  | .bool => .s ⟨.bool, .blit false⟩
  | .word w => .s ⟨.bv w.bits, .lit w.bits 0⟩
  | .agg _ ss => .agg (Shape.zeroL ss)

def Shape.zeroL : List Shape → List KVal
  | [] => []
  | s :: ss => s.zero :: Shape.zeroL ss
end

mutual
/-- The Core value of a shape whose scalars are the given numbers, and the numbers left. -/
def Shape.value : Shape → List Nat → Core.Value × List Nat
  | .bool, ns => (.bool (ns.headD 0 % 2 == 1), ns.tail)
  | .word w, ns => (.uint w (ns.headD 0), ns.tail)
  | .agg c ss, ns =>
    let (vs, rest) := Shape.valueL ss ns
    (match c with
      | .array e => .array e vs
      | .record r _ => .record r vs
      | .tuple => .tuple vs, rest)

def Shape.valueL : List Shape → List Nat → List Core.Value × List Nat
  | [], ns => ([], ns)
  | s :: ss, ns =>
    let (v, ns) := s.value ns
    let (vs, ns) := Shape.valueL ss ns
    (v :: vs, ns)
end

mutual
/-- `Shape.value`, as Clever source would build it: `AppState(route = 2, saving = true)`, `[1, 2]`. -/
def Shape.render : Shape → List Nat → String × List Nat
  | .bool, ns => (if ns.headD 0 % 2 == 1 then "true" else "false", ns.tail)
  | .word _, ns => (toString (ns.headD 0), ns.tail)
  | .agg c ss, ns =>
    let (xs, rest) := Shape.renderL ss ns
    (match c with
      | .array _ => "[" ++ ", ".intercalate xs ++ "]"
      | .tuple => "(" ++ ", ".intercalate xs ++ ")"
      | .record r fs =>
        -- a tuple holding aggregates is the record `Tuple$n`
        if (Core.Value.srcName r).startsWith "Tuple$" then "(" ++ ", ".intercalate xs ++ ")"
        else Core.Value.srcName r ++ "(" ++ ", ".intercalate ((fs.zip xs).map fun (f, x) => s!"{f} = {x}") ++ ")", rest)

def Shape.renderL : List Shape → List Nat → List String × List Nat
  | [], ns => ([], ns)
  | s :: ss, ns =>
    let (x, ns) := s.render ns
    let (xs, ns) := Shape.renderL ss ns
    (x :: xs, ns)
end

def binop (op : BinOp) (a b : KT) : M KT := do
  match a.1 with
  | .bool =>
    let x ← asBool a; let y ← asBool b
    match op with
    | .and => pure ⟨.bool, .band x y⟩
    | .or => pure ⟨.bool, .bor x y⟩
    | .eq => pure ⟨.bool, .beq x y⟩
    | .ne => pure ⟨.bool, .bnot (.beq x y)⟩
    -- non-short-circuit Boolean `&`, `|`, `^`: both operands are evaluated
    | .band => pure ⟨.bool, .seq y (.band x y)⟩
    | .bor => pure ⟨.bool, .seq y (.bor x y)⟩
    | .bxor => pure ⟨.bool, .bnot (.beq x y)⟩
    | _ => refuse s!"Boolean operator {op.toString}"
  | .bv w =>
    let x ← asBV w a; let y ← asBV w b
    let bv (t : Tm (.bv w)) : M KT := pure ⟨.bv w, t⟩
    let bool (t : Tm .bool) : M KT := pure ⟨.bool, t⟩
    let wide (t : Tm (.bv w)) : Tm (.bv (2 * w)) := .cast (2 * w) t
    match op with
    | .addChecked => let s := Tm.bin .add x y; bv (.assert (.bnot (.cmp .ult s x)) s)
    | .subChecked => bv (.assert (.bnot (.cmp .ult x y)) (.bin .sub x y))
    | .mulChecked =>
      let hi : Tm (.bv w) := .extract w w (.bin .mul (wide x) (wide y))
      bv (.assert (.cmp .eq hi (.lit w 0)) (.bin .mul x y))
    | .addWrap => bv (.bin .add x y)
    | .subWrap => bv (.bin .sub x y)
    | .mulWrap => bv (.bin .mul x y)
    | .udivChecked => bv (.assert (.bnot (.cmp .eq y (.lit w 0))) (.bin .udiv x y))
    | .uremChecked => bv (.assert (.bnot (.cmp .eq y (.lit w 0))) (.bin .urem x y))
    | .udivNZ => bv (.bin .udiv x y)
    | .uremNZ => bv (.bin .urem x y)
    | .band => bv (.bin .and x y)
    | .bor => bv (.bin .or x y)
    | .bxor => bv (.bin .xor x y)
    | .shlChecked => bv (.assert (.cmp .ult y (.lit w w)) (.bin .shl x y))
    | .lshrChecked => bv (.assert (.cmp .ult y (.lit w w)) (.bin .lshr x y))
    | .shlInRange => bv (.bin .shl x y)
    | .lshrInRange => bv (.bin .lshr x y)
    | .eq => bool (.cmp .eq x y)
    | .ne => bool (.bnot (.cmp .eq x y))
    | .ult => bool (.cmp .ult x y)
    | .ule => bool (.cmp .ule x y)
    | .ugt => bool (.cmp .ult y x)
    | .uge => bool (.cmp .ule y x)
    | _ => refuse s!"operator {op.toString} on words"

/-- Rotation by `k mod w`: `(x >> m) | (x << (w - m))`, `m = k % w` (a shift by `w` is 0). -/
def rot (left : Bool) (x k : Tm (.bv w)) : Tm (.bv w) :=
  let m := Tm.bin .urem k (.lit w w)
  let r := Tm.bin .sub (.lit w w) m
  if left then .bin .or (.bin .shl x m) (.bin .lshr x r)
  else .bin .or (.bin .lshr x m) (.bin .shl x r)

/-- The first `i` of `is` whose bit `pos i` of `x` is set, or `w` when there is none: `clz`
with `pos i = w - 1 - i`, `ctz` with `pos i = i`. -/
def firstBit (pos : Nat → Nat) (x : Tm (.bv w)) (is : List Nat) : Tm (.bv w) :=
  is.foldr (fun i rest => .ite (.cmp .eq (.extract (pos i) 1 x) (.lit 1 1)) (.lit w i) rest) (.lit w w)

/-- The value of local `n`. -/
def lookupVar (n : String) : M KVal := do
  match (← get).env.lookup n with
  | some v => pure v
  | none => throw s!"kernel translation: unbound variable {n}"

def bindVar (n : String) (v : KVal) : M Unit := do
  checkSizeV v
  modify fun s => { s with env := (n, v) :: s.env.filter (·.1 != n) }

/-- Bind the named components of a tuple, in order (`none` discards one). -/
def bindVars : List (Option String × Core.Ty) → List KVal → M Unit
  | (some x, _) :: ns, k :: ks => do bindVar x k; bindVars ns ks
  | (none, _) :: ns, _ :: ks => bindVars ns ks
  | [], [] => pure ()
  | _, _ => throw "kernel translation: a tuple of another size"

/-- Leaving a scope: the locals of `saved` take their values in `env`; the others go out of
scope. -/
def restore (saved env : List (String × KVal)) : List (String × KVal) :=
  saved.map fun (n, v0) => (n, (env.lookup n).getD v0)

/-- Joining two branches under condition `c`: each local of `saved` takes the value it has in
the branch taken. -/
def mergeEnv (c : Tm .bool) (ea eb : List (String × KVal)) :
    List (String × KVal) → M (List (String × KVal))
  | [] => pure []
  | (n, v0) :: rest => do
    let m ← mkIteV c ((ea.lookup n).getD v0) ((eb.lookup n).getD v0)
    let m ← shareTotalV m
    let r ← mergeEnv c ea eb rest
    pure ((n, m) :: r)

/-- The bounds of a `for` when both are literals. -/
def litBounds? : Expr → Expr → Option (Nat × Nat)
  | .lit _ a, .lit _ b => some (a, b)
  | _, _ => none

/-- The translation is a structural recursion on a budget that bounds its nesting depth (not
its work); no program of the corpus comes near it. -/
def fuel : Nat := 100000

/-- `if (c) a else b` of statements: the locals and the effects after either, under `c`, whose own
trap is recorded before. -/
def branch (c : Tm .bool) (a b : M Unit) : M Unit := do
  let saved ← get
  set { saved with eff := #[] }
  a
  let sa ← get
  modify fun s => { s with env := saved.env, eff := #[] }
  b
  let sb ← get
  let env ← mergeEnv c sa.env sb.env saved.env
  let effs := if sa.eff.isEmpty && sb.eff.isEmpty then saved.eff
    else saved.eff.push ⟨.bool, .ite c (effTerm sa.eff) (effTerm sb.eff)⟩
  modify fun s => { s with env, eff := effs }

def tooDeep {α} : M α := throw "kernel translation: nested too deeply"

mutual

/-- Translate an expression, its value named when sharing; `none` for a `Unit` value. -/
def expr : Nat → Ctx → Expr → M (Option KVal)
  | 0, _, _ => tooDeep
  | n + 1, cx, e => do
    match ← exprC n cx e with
    | some k => some <$> shareV k
    | none => pure none

/-- The translation of an expression, by its form. -/
def exprC : Nat → Ctx → Expr → M (Option KVal)
  | 0, _, _ => tooDeep
  | n + 1, cx, e => do
  match e with
  | .lit t k =>
    match ← tyOf t with
    | some (.bv w) => pure (some (.s (lit w k)))
    | _ => refuse "literal"
  | .boolLit _ b => pure (some (.s ⟨.bool, .blit b⟩))
  | .unit _ => pure none
  | .var _ x mode =>
    if mode == .refMut then refuse "`&mut` parameters"
    some <$> lookupVar x
  | .const _ x =>
    match cx.prog.findConst? x with
    | some c => some <$> constV cx c.value
    | none => throw s!"kernel translation: unknown constant {x}"
  | .unary _ op a =>
    let some v ← expr n cx a | refuse "unit operand"
    let v ← scalarOf v
    match op, v.1 with
    | .bnot, .bv w => pure (some (.s ⟨.bv w, .not (← asBV w v)⟩))
    | .not, .bool => pure (some (.s ⟨.bool, .bnot (← asBool v)⟩))
    | _, _ => refuse "unary operator"
  | .binary _ _ op l r =>
    let some a ← expr n cx l | refuse "unit operand"
    let a ← scalarOf a
    -- `&&` / `||` evaluate the right operand only when the left one does not decide: its
    -- effects are guarded, and the locals it assigns take their new values only then
    if op == .and || op == .or then
      let x ← asBool a
      let saved ← get
      set { saved with eff := #[] }
      let some b ← expr n cx r | refuse "unit operand"
      let b ← scalarOf b
      let y ← asBool b
      let sr ← get
      let env ← if op == .and then mergeEnv x sr.env saved.env saved.env
        else mergeEnv x saved.env sr.env saved.env
      modify fun s => { s with env, eff := saved.eff }
      let y := seqs sr.eff.toList y
      return some (.s ⟨.bool, if op == .and then .band x y else .bor x y⟩)
    let some b ← expr n cx r | refuse "unit operand"
    let b ← scalarOf b
    (some ∘ .s) <$> binop op a b
  | .cast t k a =>
    let some v ← expr n cx a | refuse "unit operand"
    let v ← scalarOf v
    let some (.bv tw) ← tyOf t | refuse "cast to a non-word type"
    match k, v.1 with
    | .boolToUInt, .bool =>
      pure (some (.s ⟨.bv tw, .ite (← asBool v) (.lit tw 1) (.lit tw 0)⟩))
    | .zext, .bv fw | .trunc, .bv fw => pure (some (.s ⟨.bv tw, .cast tw (← asBV fw v)⟩))
    | .checked, .bv fw =>
      let x ← asBV fw v
      if a.ty.isSInt then refuse "signed casts"
      if tw < fw then
        pure (some (.s ⟨.bv tw, .assert (.cmp .ule x (.lit fw (2 ^ tw - 1))) (.cast tw x)⟩))
      else pure (some (.s ⟨.bv tw, .cast tw x⟩))
    | _, _ => refuse "this cast"
  | .intrinsic t op args =>
    let vs ← exprs n cx args
    let some (.bv tw) ← tyOf t | refuse "intrinsic result"
    match op, vs with
    | .mulHi, [some (.s a), some (.s b)] =>
      let x ← asBV tw a; let y ← asBV tw b
      pure (some (.s ⟨.bv tw, .extract tw tw (.bin .mul (.cast (2 * tw) x) (.cast (2 * tw) y))⟩))
    | .mulWide, [some (.s a), some (.s b)] =>
      let w ← widthOf a
      let x ← asBV w a; let y ← asBV w b
      pure (some (.s ⟨.bv tw, .bin .mul (.cast tw x) (.cast tw y)⟩))
    | .rotl, [some (.s a), some (.s b)] => pure (some (.s ⟨.bv tw, rot true (← asBV tw a) (← asBV tw b)⟩))
    | .rotr, [some (.s a), some (.s b)] => pure (some (.s ⟨.bv tw, rot false (← asBV tw a) (← asBV tw b)⟩))
    | _, _ => refuse s!"intrinsic {op.name}"
  | .prim t (.scalar op) [a] =>
    let some v ← expr n cx a | refuse "unit operand"
    let v ← scalarOf v
    let some (.bv tw) ← tyOf t | refuse "primitive result"
    let x ← asBV tw v
    match op with
    | .clz _ => pure (some (.s ⟨.bv tw, firstBit (fun i => tw - 1 - i) x (List.range tw)⟩))
    | .ctz _ => pure (some (.s ⟨.bv tw, firstBit id x (List.range tw)⟩))
    | _ => refuse s!"primitive {op.name}"
  | .call _ _ callee args => call n cx callee args
  | .ite _ c a b =>
    let some cv ← expr n cx c | refuse "unit condition"
    let cv ← scalarOf cv
    let ct ← asBool cv
    -- the condition is evaluated before either branch: its trap is an effect even when the
    -- branches agree and the `if` is merged away (`mkIte`)
    record cv
    let saved ← get
    set { saved with eff := #[] }
    let va ← expr n cx a
    let sa ← get
    modify fun s => { s with env := saved.env, eff := #[] }
    let vb ← expr n cx b
    let sb ← get
    -- merge: the outer locals take the value of the branch taken
    let env ← mergeEnv ct sa.env sb.env saved.env
    let effs := if sa.eff.isEmpty && sb.eff.isEmpty then saved.eff
      else saved.eff.push ⟨.bool, .ite ct (effTerm sa.eff) (effTerm sb.eff)⟩
    modify fun s => { s with env, eff := effs }
    match va, vb with
    | some x, some y => some <$> mkIteV ct x y
    | none, none => pure none
    | _, _ => throw "kernel translation: branches of different types"
  | .block _ ss result =>
    let saved := (← get).env
    stmts n cx ss
    let v ← expr n cx result
    -- locals of the block go out of scope; outer locals keep their new values
    modify fun s => { s with env := restore saved s.env }
    pure v
  | .unreachable t =>
    if t.isAgg then
      let s ← shapeOf cx maxNest t
      pushEff ⟨.bool, .assert (.blit false) (.blit true)⟩
      return some s.zero
    let ty? ← tyOf t
    pushEff ⟨.bool, .assert (.blit false) (.blit true)⟩
    match ty? with
    | some (.bv w) => pure (some (.s ⟨.bv w, .assert (.blit false) (.lit w 0)⟩))
    | some .bool => pure (some (.s ⟨.bool, .assert (.blit false) (.blit false)⟩))
    | none => pure none
  | .field _ a _ _ i =>
    let some v ← expr n cx a | refuse "unit operand"
    recordV v
    some <$> getStep v (.at i)
  | .index _ _ a i checked =>
    let some v ← expr n cx a | refuse "unit operand"
    let some k ← expr n cx i | refuse "unit operand"
    let k ← scalarOf k
    recordV v
    let ks ← kidsOf v
    let st ← idxStep k ks.length checked
    some <$> getStep v st
  | .record _ _ es | .tuple _ es | .arrayLit _ es =>
    needAggs cx
    let vs ← exprs n cx es
    if vs.length > maxUnroll then refuse s!"aggregates of more than {maxUnroll} components"
    (some ∘ .agg) <$> packVals vs
  | .arrayRepeat _ a k =>
    needAggs cx
    if k > maxUnroll then refuse s!"arrays of more than {maxUnroll} elements"
    let some v ← expr n cx a | refuse "unit operand"
    recordV v
    pure (some (.agg (List.replicate k (cleanV v))))
  | _ => refuse "this expression (slices, enums, heap values and Vec operations are not translated; a law over them is tested by `clever test`, not proven)"

/-- The operands of an intrinsic, left to right. -/
def exprs : Nat → Ctx → List Expr → M (List (Option KVal))
  | 0, _, _ => tooDeep
  | _ + 1, _, [] => pure []
  | n + 1, cx, e :: es => do
    let v ← expr n cx e
    let vs ← exprs n cx es
    pure (v :: vs)

/-- The arguments of a call of `callee`, left to right; each trap is an effect. -/
def argVals : Nat → Ctx → String → List CallArg → M (List KVal)
  | 0, _, _, _ => tooDeep
  | _ + 1, _, _, [] => pure []
  | n + 1, cx, callee, a :: as => do
    let v ← argVal n cx callee a
    let vs ← argVals n cx callee as
    pure (v :: vs)

/-- One argument: by value (its trap is an effect), or a shared borrow of a scalar local or
constant, which is its value (it cannot change during the call). -/
def argVal : Nat → Ctx → String → CallArg → M KVal
  | 0, _, _, _ => tooDeep
  | n + 1, cx, callee, a =>
    match a with
    | .val e | .refTemp e => do
      let some v ← expr n cx e | refuse "unit argument"
      recordV v
      pure v
    | .ref (.var ty x mode) => do
      if mode == .refMut then refuse s!"`&mut` arguments (call of {callee})"
      if !ty.isAgg then let _ ← tyOf ty
      lookupVar x
    | .ref (.const _ x) => do
      match cx.prog.findConst? x with
      | some c => constV cx c.value
      | none => throw s!"kernel translation: unknown constant {x}"
    | .ref pl => do
      let (x, sts) ← place n cx pl
      let v ← lookupVar x
      let r ← getAt v sts
      shareTotalV r
    | _ => refuse s!"`&mut` arguments (call of {callee})"

/-- A place in a local: its root and the steps to it, outermost aggregate first; the indices'
traps and bounds checks are effects. -/
def place : Nat → Ctx → Place → M (String × List Step)
  | 0, _, _ => tooDeep
  | n + 1, cx, pl => do
    match pl with
    | .var _ x mode =>
      if mode == .refMut then refuse "`&mut` parameters"
      pure (x, [])
    | .field _ b _ _ i =>
      let (x, sts) ← place n cx b
      pure (x, sts ++ [.at i])
    | .index _ _ b i checked =>
      let (x, sts) ← place n cx b
      let some k ← expr n cx i | refuse "unit operand"
      let k ← scalarOf k
      let v ← lookupVar x
      let w ← getAt v sts
      let ks ← kidsOf w
      let st ← idxStep k ks.length checked
      pure (x, sts ++ [st])
    | _ => refuse "places other than elements and fields of locals"

/-- Unfold a call: arguments are evaluated in order (their traps are effects), then the
callee's `requires` (each traps when false), then its body. -/
def call : Nat → Ctx → String → List CallArg → M (Option KVal)
  | 0, _, _, _ => tooDeep
  | n + 1, cx, callee, args => do
  let some f := cx.prog.findFunc? callee | throw s!"kernel translation: unknown function {callee}"
  if cx.depth ≥ maxDepth then refuse "calls nested deeper than 64"
  if !f.recGroup.isEmpty then refuse s!"recursive function {callee}"
  if f.isExtern then refuse s!"extern function {callee}"
  -- the program fragment (SPEC-v3 §4.2, §10.5): the Lean model leaves it out as well
  if f.isSuspend then refuse s!"suspend function {callee}"
  if f.hw.isSome && f.body.isNone then refuse s!"hardware intrinsic {callee}"
  let some body := f.body | refuse s!"function {callee} without a body"
  let vals ← argVals n cx callee args
  if f.params.any (·.mode == .refMut) then refuse s!"`&mut` parameters ({callee})"
  let outer ← get
  modify fun s => { s with env := f.params.zip vals |>.map (fun (p, v) => (p.name, v)), eff := #[] }
  let cx' : Ctx := { cx with depth := cx.depth + 1 }
  reqs n cx' f.requires
  let v ← fnBody n cx' body
  modify fun s => { s with env := outer.env, eff := outer.eff ++ s.eff }
  pure v

/-- The `requires` clauses of a callee, in order: each traps when false. -/
def reqs : Nat → Ctx → List Requires → M Unit
  | 0, _, _ => tooDeep
  | _ + 1, _, [] => pure ()
  | n + 1, cx, r :: rs => do
    let some c ← expr n cx r.clause | refuse "unit requires"
    let c ← scalarOf c
    pushEff ⟨.bool, .assert (← asBool c) (.blit true)⟩
    reqs n cx rs

/-- A function body: a `return` is accepted only as its last statement. -/
def fnBody : Nat → Ctx → Expr → M (Option KVal)
  | 0, _, _ => tooDeep
  | n + 1, cx, body =>
  match body with
  | .block _ ss result =>
    match CoreSem.lastRet? ss with
    | some v => do
      stmts n cx ss.dropLast
      expr n cx v
    | none => do
      stmts n cx ss
      expr n cx result
  | e => expr n cx e

/-- Statements, in order. -/
def stmts : Nat → Ctx → List Stmt → M Unit
  | 0, _, _ => tooDeep
  | _ + 1, _, [] => pure ()
  | n + 1, cx, s :: ss => do
    stmt n cx s
    stmts n cx ss

def stmt : Nat → Ctx → Stmt → M Unit
  | 0, _, _ => tooDeep
  | n + 1, cx, s => do
  match s with
  | .let _ x _ _ init =>
    let some v ← expr n cx init | bindVar x (.s ⟨.bool, .blit true⟩)
    recordV v
    bindVar x v
  | .assign _ (.var _ x _) value =>
    let some v ← expr n cx value | refuse "unit assignment"
    recordV v
    bindVar x v
  | .assign _ pl value =>
    let (x, sts) ← place n cx pl
    let some v ← expr n cx value | refuse "unit assignment"
    recordV v
    let old ← lookupVar x
    let new ← putAt sts (cleanV v) old
    let new ← shareTotalV new
    bindVar x new
  | .letTuple _ names init =>
    let some v ← expr n cx init | refuse "unit operand"
    recordV v
    let ks ← kidsOf v
    bindVars names ks
  | .expr _ e =>
    if let some v ← expr n cx e then recordV v
  | .forRange _ x w lo hi body =>
    let some (a, b) := litBounds? lo hi | refuse "`for` with bounds that are not literals"
    if b > a + maxUnroll then refuse s!"`for` with more than {maxUnroll} iterations"
    let saved := (← get).env
    match CoreSem.brkTail? body with
    | none => unroll n cx x w body (List.range' a (b - a))
    | some (pre, c, ss) => unrollBrk n cx x w pre c ss (List.range' a (b - a))
    modify fun st => { st with env := restore saved st.env }
  | .ret .. => refuse "`return` before the end of a function"
  | .while .. => refuse "`while`"
  | .brk .. => refuse "`break`"
  | _ => refuse "this statement"

/-- A `for` over literal bounds, unrolled: the body once per value of the loop variable. -/
def unroll : Nat → Ctx → String → Width → List Stmt → List Nat → M Unit
  | 0, _, _, _, _, _ => tooDeep
  | _ + 1, _, _, _, _, [] => pure ()
  | n + 1, cx, x, w, body, k :: ks => do
    bindVar x (.s (lit w.bits k))
    stmts n cx body
    unroll n cx x w body ks

/-- A `for` whose body is `pre; if (c) { ss; break }`: `pre; if (c) { ss } else { the rest }`. -/
def unrollBrk : Nat → Ctx → String → Width → List Stmt → Expr → List Stmt → List Nat → M Unit
  | 0, _, _, _, _, _, _, _ => tooDeep
  | _ + 1, _, _, _, _, _, _, [] => pure ()
  | n + 1, cx, x, w, pre, c, ss, k :: ks => do
    bindVar x (.s (lit w.bits k))
    stmts n cx pre
    let some cv ← expr n cx c | refuse "unit condition"
    let cv ← scalarOf cv
    let ct ← asBool cv
    record cv
    branch ct (stmts n cx ss) (unrollBrk n cx x w pre c ss ks)

end

/-- A translated law: its parameters' scalars (name, kernel type) and its claim. Scalar `i` is
variable `i`: a word of its width, or for a `Bool` a 1-bit word read as `== 1`. The scalars of a
parameter that is an aggregate follow each other in the order of its components. -/
structure KLaw where
  name   : String
  params : List (String × Kernel.Ty)
  claim  : Tm .bool
  /-- The parameters as declared, for showing values of them. -/
  shapes : List (String × Shape) := []

/-- The parameters' scalars, as `KLaw.params`. -/
def scalarsOf (ss : List (String × Shape)) : List (String × Kernel.Ty) :=
  ss.flatMap fun (x, s) => s.params x

/-- The number of the parameters' scalars: the first variable that is not one of them. -/
def scalarCount (ss : List (String × Shape)) : Nat := Shape.sizeL (ss.map (·.2))

/-- Bind parameters whose scalars are the variables `i, i+1, ..`. -/
def bindParamsFrom (cx : Ctx) (i : Nat) : List Param → M (List (String × Shape))
  | [] => pure []
  | p :: ps => do
    if p.mode == .refMut then refuse "`&mut` parameters"
    if p.ty == .unit then refuse "Unit parameters"
    let s ← shapeOf cx maxNest p.ty
    if s.size > maxLeaves then refuse s!"parameters of more than {maxLeaves} scalars"
    bindVar p.name (s.val i)
    let rest ← bindParamsFrom cx (i + s.size) ps
    pure ((p.name, s) :: rest)

def bindParams (cx : Ctx) (ps : List Param) : M (List (String × Shape)) := bindParamsFrom cx 0 ps

/-- Translate a law's claim, for the values its parameters can have (`CoreSem.guarded`). With
`aggs := false` only scalars are translated. -/
def lawWith (p : Program) (l : Law) (aggs share : Bool) : Except String KLaw := do
  let act : M KLaw := do
    let ps ← bindParams { prog := p, aggs } l.params
    startSharing share (scalarCount ps)
    let some v ← expr fuel { prog := p, aggs } (CoreSem.guarded p l.params l.claim) | refuse "a Unit claim"
    let v ← scalarOf v
    let c ← asBool v
    let claim ← finish (scalarCount ps) (seqs (← get).eff.toList c)
    pure { name := l.name, params := scalarsOf ps, claim, shapes := ps }
  (·.1) <$> act.run {}

/-- `lawWith`, with sharing if the claim is too large without. -/
def law (p : Program) (l : Law) (aggs : Bool := true) : Except String KLaw :=
  orShared (lawWith p l aggs)


mutual
/-- `f` of every scalar of a value. -/
def KVal.mapS (f : {t : Kernel.Ty} → Tm t → Tm t) : KVal → KVal
  | .s k => .s ⟨k.1, f k.2⟩
  | .agg ks => .agg (KVal.mapL f ks)

def KVal.mapL (f : {t : Kernel.Ty} → Tm t → Tm t) : List KVal → List KVal
  | [] => []
  | k :: ks => k.mapS f :: KVal.mapL f ks
end

/-- Translate a function to a value over its parameters' scalars (variables `0 ..`), for testing
the translation against the interpreter. Every scalar comes after all the effects. -/
def funcWith (p : Program) (name : String) (aggs share : Bool) :
    Except String (List (String × Shape) × Option KVal) := do
  let some f := p.findFunc? name | throw s!"unknown function {name}"
  let act : M (List (String × Shape) × Option KVal) := do
    let ps ← bindParams { prog := p, aggs } f.params
    startSharing share (scalarCount ps)
    let args := f.params.map fun q => CallArg.val (.var q.ty q.name .own)
    let v ← call fuel { prog := p, aggs } name args
    let effs := (← get).eff.toList
    match v with
    | none => pure (ps, none)
    | some k =>
      if k.leaves.isEmpty then refuse "a result without a scalar"
      let ds ← scopedDefs (scalarCount ps)
      let k := k.mapS fun t => bindDefs ds (seqs effs t)
      -- with sharing every scalar repeats the names (in memory they are shared)
      if share then k.leaves.forM checkSize else checkSizeV k
      pure (ps, some k)
  (·.1) <$> act.run {}

/-- `funcWith`, with sharing if the value is too large without. -/
def func (p : Program) (name : String) (aggs : Bool := true) :
    Except String (List (String × Shape) × Option KVal) :=
  orShared (funcWith p name aggs)

/-- A term that never traps and is `true` exactly when `t` does not trap (`Term.ok`). -/
def okTm : Tm t → Tm .bool
  | .var .. | .lit .. | .blit _ => .blit true
  | .bin _ a b | .cmp _ a b | .beq a b | .seq a b => .band (okTm a) (okTm b)
  | .not a | .cast _ a | .extract _ _ a | .bnot a => okTm a
  | .band a b => .band (okTm a) (.bor (.bnot (strip a)) (okTm b))
  | .bor a b => .band (okTm a) (.bor (strip a) (okTm b))
  | .ite c a b => .band (okTm c) (.ite (strip c) (okTm a) (okTm b))
  | .assert c a => .band (.band (okTm c) (strip c)) (okTm a)
  | .letE i a b => .band (okTm a) (.letE i (strip a) (okTm b))

/-- When a call with effects `effs` and result `r` does not trap. -/
def retOk (effs : List KT) : KVal → Tm .bool
  | .s r => okTm (seqs effs r.2)
  | .agg ks => okTm (seqs effs (seqs (KVal.leavesL ks) (.blit true)))

/-- The result of a call that does not trap. -/
def retVal (effs : List KT) : KVal → KVal
  | .s r => .s ⟨r.1, strip (seqs effs r.2)⟩
  | .agg ks => .agg (cleanL ks)

/-- The locals of an `ensures` clause: `result`, and `result.k` for a tuple. -/
def bindResult (ty : Core.Ty) (v : KVal) : M Unit := do
  bindVar "result" v
  match ty, v with
  | .tuple _, .agg ks => bindVars (CoreSem.resultNames ks.length) ks
  | _, _ => pure ()

/-- The `k`-th `ensures` clause of `f` as a law over `f`'s parameters (SPEC-v3 §9.3): for
every argument its parameters can have, **if the call does not trap**, the clause holds of the
arguments and the result, `!ok(f(x̄)) || claim[result := f(x̄)]`, as the Lean model states it
(`f x̄ = .ok r → claim`). Only by-value and `&` parameters translate. -/
def ensuresLawWith (p : Program) (fname : String) (k : Nat) (aggs share : Bool) :
    Except String KLaw := do
  let some f := p.findFunc? fname | throw s!"unknown function {fname}"
  let some e := f.ensures[k]? | throw s!"{fname} has no ensures clause {k}"
  let act : M KLaw := do
    let cx : Ctx := { prog := p, aggs }
    let ps ← bindParams cx f.params
    startSharing share (scalarCount ps)
    let start ← get
    let args := f.params.map fun q => CallArg.val (.var q.ty q.name .own)
    let some r ← call fuel cx fname args | refuse "a function returning Unit"
    let effs := (← get).eff.toList
    let okc := retOk effs r
    -- the clause, over the parameters and `result`, the value the call returns
    modify fun s => { s with env := start.env, eff := #[] }
    bindResult f.ret (retVal effs r)
    let some v ← expr fuel cx (CoreSem.guarded p f.params e.claim) | refuse "a Unit claim"
    let v ← scalarOf v
    let c ← asBool v
    let claim ← finish (scalarCount ps) (.bor (.bnot okc) (seqs (← get).eff.toList c))
    pure { name := ensuresName fname k, params := scalarsOf ps, claim, shapes := ps }
  (·.1) <$> act.run {}

/-- `ensuresLawWith`, with sharing if the claim is too large without. -/
def ensuresLaw (p : Program) (fname : String) (k : Nat) (aggs : Bool := true) : Except String KLaw :=
  orShared (ensuresLawWith p fname k aggs)

end Clever.Kernel.FromCore
