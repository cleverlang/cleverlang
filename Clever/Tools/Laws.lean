import Clever.Tools.Test
import Clever.Kernel.FromCore
import Clever.Kernel.Rec.FromCore
import Clever.Proof.Tactic.BV
import Clever.Proof.Tactic.Rec

/-!
# Clever.Tools.Laws — law-quality tools: `clever laws` (SPEC-v3 §7.7)

    clever laws F --explain              each law in plain language
    clever laws F --vacuity [-n N] [--seed S]
                                         is each law's guard ever false? ever true?
    clever laws F --cex [-n N] [--seed S] [--bv-timeout N]
                                         counterexample search, printed as Clever values

**--explain** renders a law from its surface AST with fixed templates, no language model:
the parameters ("for all a, b of type U64"), a disjunction `G1 || .. || Gk || C` as "if
not G1 and .. and not Gk, then C" with each negated comparison turned around, `&&` as
"and", comparisons as "equals", "is less than", .., `x.toU128()` as "x as a 128-bit
number", `%` as "mod". The output is a regression golden (tests/laws), not an oracle.

**--vacuity**: a law of the form `G1 || .. || Gk || C` (and so `!H || C`) checks `C` only
on inputs where every `Gi` is false: the guard `G1 || .. || Gk` is the negated
precondition. The guard is evaluated in the reference interpreter on the edge grid and on
`n` random inputs (the generators of `clever test`, SPEC-v1 §11.1). A law whose guard is
true on every input is reported **vacuous on the tested inputs** (its conclusion was never
reached), one whose guard is never true has a guard that excludes nothing. Laws without
a guard are listed as such. This is testing, not proof: "never false" means on the inputs
tried.

**--cex**: `clever test`'s search (edge grid, random inputs, shrinking) over every law and
`ensures` clause, printing a counterexample as Clever values.

**The bit-blasting halves** (`bv` lines, SPEC-v3 §7.7): for every law (and `ensures` clause)
in the kernel fragment (scalars in `Clever/Kernel/FromCore.lean`, and flat data — records,
tuples, signed integers, and non-recursive enums — in `Clever/Kernel/Rec/Word.lean`), the
claim (for `--cex`) or the guard (for `--vacuity`) is bit-blasted as `clever prove`'s `bv`
does and handed to CaDiCaL. A satisfying assignment is read back as Clever values and **checked
by evaluating the kernel term** at it; an unsatisfiable answer comes with the LRAT refutation,
which the Clever kernel checks. So `--cex` either prints a counterexample that is one or says no
counterexample exists (a proof), and `--vacuity` can prove a guard always true (vacuous)
or never true. The spec names `bv_decide` on the Lean model; this uses the same bit-blaster
(Lean's verified `BVLogicalExpr` one) on the kernel's translation of the same Core, without
running Lean. `--bv-timeout N` bounds each solver call (default 10 s).

Owner: `script`.
-/

namespace Clever.Tools.Laws

open Clever.Syntax
open Clever.Core (Value Program Func)

/-! ## --explain -/

def lenText : ArrayLen → String
  | .lit n => toString n
  | .name _ n => n

partial def tyText : TypeExpr → String
  | .named _ n => n
  | .array _ e len => s!"Array<{tyText e}, {lenText len}>"
  | .app _ n args => s!"{n}<{", ".intercalate (args.map tyText)}>"
  | .intArg _ v => toString v
  | .tuple _ es => "(" ++ ", ".intercalate (es.map tyText) ++ ")"
  | .optional _ i => tyText i ++ "?"
  | .fn _ ps r once hr =>
    let fmt (m : BorrowKind) (t : TypeExpr) :=
      (match m with | .own => "" | .ref => "&" | .refMut => "&mut ") ++ tyText t
    let pre := if once then "once " else ""
    match hr, ps with
    | true, (rm, rt) :: rest =>
      s!"{pre}({fmt rm rt}).({", ".intercalate (rest.map fun (m, t) => fmt m t)}) -> {tyText r}"
    | _, _ =>
      s!"{pre}({", ".intercalate (ps.map fun (m, t) => fmt m t)}) -> {tyText r}"

def unText : UnOp → String
  | .neg => "-" | .not => "!" | .bnot => "~"

/-- Bit width named by a conversion method (`toU128` → 128). -/
def convBits? (m : String) : Option Nat :=
  if m.startsWith "toU" || m.startsWith "toI" then (String.ofList (m.toList.drop 3)).toNat?
  else none

mutual
/-- An expression as a formula: Clever's operators, except `%` (`mod`) and conversions. -/
partial def term (e : Expr) (ctx : Nat := 0) : String :=
  match e with
  | .intLit _ v suf =>
    let big := v ≥ 65536
    (if big then s!"0x{String.ofList (Nat.toDigits 16 v)}" else toString v) ++
      (match suf with | some _ => "" | none => "")
  | .boolLit _ b => toString b
  | .unitLit _ => "()"
  | .ident _ n => n
  | .unary _ op a => unText op ++ term a 100
  | .binary _ op l r =>
    let p := op.prec
    let opT := if op == .rem then "mod" else op.toString
    let s := s!"{term l p} {opT} {term r (p + 1)}"
    if p < ctx then s!"({s})" else s
  | .call _ f args => s!"{f}({", ".intercalate (args.map argText)})"
  | .tyCall _ f _ args => s!"{f}({", ".intercalate (args.map argText)})"
  | .methodCall _ recv m args =>
    match convBits? m, args with
    | some b, [] => s!"{term recv 100} as a {b}-bit number"
    | _, _ => s!"{term recv 100}.{m}({", ".intercalate (args.map argText)})"
  | .field _ recv n => s!"{term recv 100}.{n}"
  | .index _ a i => s!"{term a 100}[{term i}]"
  | .tuple _ es => "(" ++ ", ".intercalate (es.map (term ·)) ++ ")"
  | .tupleField _ r k => s!"{term r 100}.{k}"
  | .arrayLit _ es => "[" ++ ", ".intercalate (es.map (term ·)) ++ "]"
  | .null _ => "null"
  | _ => "(an expression)"

partial def argText (a : Arg) : String :=
  match a with
  | .mk _ (some n) v _ => s!"{n} = {term v}"
  | .mk _ none v _ => term v
end

/-- `e` without its widening conversions (`x.toU128()` → `x`), and the widest width
removed: a comparison of such terms reads "(as 128-bit numbers)" once. -/
partial def stripConv (e : Expr) : Expr × Nat :=
  match e with
  | .methodCall p recv m [] =>
    match convBits? m with
    | some b => let (r, b') := stripConv recv; (r, max b b')
    | none => let (r, b) := stripConv recv; (.methodCall p r m [], b)
  | .methodCall p recv m args => let (r, b) := stripConv recv; (.methodCall p r m args, b)
  | .binary p op l r =>
    let (l', a) := stripConv l
    let (r', b) := stripConv r
    (.binary p op l' r', max a b)
  | .unary p op a => let (a', b) := stripConv a; (.unary p op a', b)
  | e => (e, 0)

/-- A comparison in words, or its negation. -/
def cmpWords (op : BinOp) (neg : Bool) : Option String :=
  match op, neg with
  | .eq, false | .ne, true => some "equals"
  | .ne, false | .eq, true => some "differs from"
  | .lt, false | .ge, true => some "is less than"
  | .le, false | .gt, true => some "is at most"
  | .gt, false | .le, true => some "is greater than"
  | .ge, false | .lt, true => some "is at least"
  | _, _ => none

/-- The operands of a chain of one associative operator. -/
partial def chain (op : BinOp) : Expr → List Expr
  | .binary _ o l r => if o == op then chain op l ++ chain op r else [.binary {} o l r]
  | e => [e]

mutual
/-- `e` as a statement; with `neg`, its negation. -/
partial def claim (e : Expr) (neg : Bool := false) : String :=
  match e with
  | .binary _ op l r =>
    match cmpWords op neg with
    | some w =>
      let (l', a) := stripConv l
      let (r', b) := stripConv r
      if max a b > 0 then s!"{term l' 4} {w} {term r' 4} (as {max a b}-bit numbers)"
      else s!"{term l 4} {w} {term r 4}"
    | none =>
      if op == .and then
        if neg then s!"not ({conj e})" else conj e
      else if op == .or then
        if neg then " and ".intercalate ((chain .or e).map (claim · true))
        else implication e
      else (if neg then "not " else "") ++ term e
  | .unary _ .not a => claim a (!neg)
  | .boolLit _ b => toString (b != neg)
  | _ => if neg then s!"{term e} is false" else s!"{term e} is true"

partial def conj (e : Expr) : String :=
  " and ".intercalate ((chain .and e).map (claim ·))

/-- `G1 || .. || Gk || C`: "if not G1 and .., then C". -/
partial def implication (e : Expr) : String :=
  let ds := chain .or e
  match ds.getLast?, ds.dropLast with
  | some c, gs@(_ :: _) =>
    s!"if {" and ".intercalate (gs.map (claim · true))}, then {claim c}"
  | _, _ => " or ".intercalate (ds.map (claim ·))
end

/-- The parameters: "for all a, b of type U64 and x of type Bool". -/
def binders (ps : List Param) : String :=
  let groups := ps.foldl (fun (acc : List (String × List String)) q =>
    let t := (match q.mode with | .own => "" | .ref => "&" | .refMut => "&mut ") ++ tyText q.ty
    match acc.getLast? with
    | some (t', ns) => if t' == t then acc.dropLast ++ [(t, ns ++ [q.name])] else acc ++ [(t, [q.name])]
    | none => [(t, [q.name])]) []
  " and ".intercalate (groups.map fun (t, ns) => s!"{", ".intercalate ns} of type {t}")

def explainLaw (l : LawDecl) : String :=
  let body := claim l.claim
  if l.params.isEmpty then s!"law {l.name}: {body}"
  else s!"law {l.name}: for all {binders l.params}: {body}"

/-- `--explain`: one line per law of the file (not the imported ones' order: source order). -/
def explain (ast : Syntax.Program) (mainLines : Nat) : List String :=
  ast.decls.filterMap fun d => match d with
    | .law l => if l.pos.line ≤ mainLines then some (explainLaw l) else none
    | _ => none

/-! ## --vacuity -/

open Clever.Core in
/-- The disjuncts of a Core `||` chain. -/
partial def orChain : Core.Expr → List Core.Expr
  | .binary _ _ .or l r => orChain l ++ orChain r
  | e => [e]

def guardName (l : String) : String := "law$" ++ l ++ "$guard"

structure Vac where
  name : String
  guard : Bool
  inputs : Nat := 0
  gTrue : Nat := 0
  gFalse : Nat := 0
  traps : Nat := 0
  untested : Option String := none

/-- Evaluate each law's guard on the inputs of `clever test`. -/
def vacuity (p : Core.Program) (n seed : Nat) : Except String (List Vac) := do
  let guards : List (Core.Law × Core.Expr) := p.laws.filterMap fun l =>
    match orChain l.claim with
    | ds@(_ :: _ :: _) =>
      let gs := ds.dropLast
      some (l, gs.tail.foldl (fun acc g => .binary .bool {} .or acc g) gs.head!)
    | _ => none
  let funcs : List Func := guards.map fun (l, g) =>
    { pos := l.pos, name := guardName l.name, params := l.params, ret := .bool, body := some g }
  let core := { p with funcs := p.funcs ++ funcs }
  let module ← Driver.toFlow core .interp
  let gen := GenEnv.ofProgram p
  return p.laws.map fun l =>
    if !(guards.any (·.1.name == l.name)) then { name := l.name, guard := false } else
    if let some q := l.params.find? (fun q => !gen.canGen q.ty) then
      { name := l.name, guard := true, untested := some s!"no generator for `{q.name}: {q.ty}`" }
    else Id.run do
      let inputs := if l.params.isEmpty then [[]] else gen.inputs (l.params.map (·.ty)) n seed
      let mut v : Vac := { name := l.name, guard := true }
      for args in inputs do
        v := { v with inputs := v.inputs + 1 }
        match Flow.Interp.runFunctionWith { fuel := 50000000 } core module (guardName l.name) args with
        | .ok { outcome := .ok (.bool true), .. } => v := { v with gTrue := v.gTrue + 1 }
        | .ok { outcome := .ok _, .. } => v := { v with gFalse := v.gFalse + 1 }
        | _ => v := { v with traps := v.traps + 1 }
      return v

def Vac.line (v : Vac) : String :=
  if !v.guard then s!"law {v.name}: no guard (not of the form `G || C`)"
  else match v.untested with
  | some why => s!"law {v.name}: untested: {why}"
  | none =>
    let stats := s!"guard true on {v.gTrue}, false on {v.gFalse}" ++
      (if v.traps > 0 then s!", trapped on {v.traps}" else "") ++ s!" of {v.inputs} inputs"
    if v.gFalse == 0 then s!"VACUOUS law {v.name}: the guard is never false ({stats}); the conclusion was never checked"
    else if v.gTrue == 0 then s!"law {v.name}: the guard is never true ({stats}); it excludes nothing"
    else s!"ok law {v.name}: {stats}"

end Clever.Tools.Laws

namespace Clever.Tools.Laws

/-- Value of `--flag N` in `args`. -/
def natOpt (args : List String) (flag : String) (dflt : Nat) : Nat :=
  match args.dropWhile (· != flag) with
  | _ :: v :: _ => v.toNat?.getD dflt
  | _ => dflt

/-! ## The bit-blasting half (SPEC-v3 §7.7) -/


open Clever.Kernel

def bvTimeout (args : List String) : Nat := natOpt args "--bv-timeout" 10

/-- `a = 3, b = true`. -/
def inputsText (params : List (String × Kernel.Ty)) (vals : List ((w : Nat) × BitVec w)) : String :=
  ", ".intercalate ((params.zip vals).map fun ((n, t), ⟨_, x⟩) =>
    match t with
    | .bool => s!"{n} = {if x.toNat == 1 then "true" else "false"}"
    | .bv _ => s!"{n} = {x.toNat}")

def widthsOf (params : List (String × Kernel.Ty)) : List Nat :=
  params.map fun (_, t) => match t with | .bool => 1 | .bv w => w

/-! ### Flat data (records, tuples, signed integers, bounded non-recursive enums) -/

/-- Convert a flat `Rec.Val` at Core type `t` back to a `Core.Value` for rendering. -/
partial def ofRecVal (core : Core.Program) (t : Core.Ty) (v : Kernel.Rec.Val) : Option Core.Value :=
  match t, v with
  | .bool, .bool b => some (.bool b)
  | .uint w, .bv _ x => some (.uint w x.toNat)
  | .sint w, .bv _ x => some (.sint w x.toNat)
  | .unit, .unit => some .unit
  | .tuple ts, v => (fields ts v).map .tuple
  | .record n, v => do
    let d ← core.findData? n
    (fields (d.fields.map (·.ty)) v).map (.record n)
  | .adt .., .tag _ k payload => do
    let dd ← Core.RecordEnv.enumDef? core.datas t
    let vd ← dd.variants[k]?
    (fields (vd.fields.map (·.ty)) payload).map (.variant t vd.name)
  | _, _ => none
where
  fields : List Core.Ty → Kernel.Rec.Val → Option (List Core.Value)
    | [], _ => some []
    | [t], v => (ofRecVal core t v).map ([·])
    | t :: ts, .pair a b => do some ((← ofRecVal core t a) :: (← fields ts b))
    | _, _ => none

/-- Render a list of flat `Rec.Val` inputs as `a = AppState(0, false, 1), b = Route.Admin`. -/
def recInputsText (core : Core.Program) (params : List Core.Param) (vals : List Kernel.Rec.Val) :
    Option String := do
  let parts ← (params.zip vals).mapM fun (q, v) => do
    let cv ← ofRecVal core q.ty v
    pure s!"{q.name} = {cv.render}"
  pure (", ".intercalate parts)

def envOfRec (vals : List Kernel.Rec.Val) : Kernel.Rec.Env :=
  fun i => (vals[i]?).getD .unit

/-- Decode every parameter of `Γ` from a flat solver witness `vals`, defaulting any unused
parameter to a valid value of its type if its unconstrained tag fell out of range. -/
def decodeRecCtx (S : Kernel.Rec.Sig) (Γ : List Kernel.Rec.Ty) (t : Kernel.Rec.Tm)
    (vals : List ((w : Nat) × BitVec w)) : Option (List Kernel.Rec.Val) :=
  match Kernel.Rec.unpackCtx S Γ vals with
  | some vs => some vs
  | none =>
    let fuel := Kernel.Rec.flatFuel S
    let rec go (i : Nat) (tys : List Kernel.Rec.Ty) (xs : List ((w : Nat) × BitVec w)) :
        Option (List Kernel.Rec.Val) :=
      match tys with
      | [] => if xs.isEmpty then some [] else none
      | T :: rest => do
        let ws ← Kernel.Rec.widthsOfTy S fuel T
        if xs.length < ws.length then none
        let chunk := xs.take ws.length
        let rem := xs.drop ws.length
        let v ← match Kernel.Rec.unpackVal S fuel T chunk with
          | some (v, []) => some v
          | _ =>
            if t.usesVar i then none
            else
              let zeros : List ((w : Nat) × BitVec w) := ws.map fun w => ⟨w, BitVec.ofNat w 0⟩
              match Kernel.Rec.unpackVal S fuel T zeros with
              | some (v, []) => some v
              | _ => none
        let vs ← go (i + 1) rest rem
        pure (v :: vs)
    go 0 Γ vals

/-- Conjunction of all enum-tag domain constraints for `Γ`. -/
def allDomOf (S : Kernel.Rec.Sig) (Γ : List Kernel.Rec.Ty) : Kernel.Tm .bool :=
  (Kernel.Rec.allocCtx S Γ).1.foldl (fun acc slot =>
    match slot with
    | some (_, d) => Kernel.Rec.mkBand acc d
    | none => acc) (.blit true)

/-- Value classes with a checked constructor (`requires`) in `p`. -/
def checkedClassesOf (p : Core.Program) : List String :=
  (p.recordEnv.filter (!·.isEnum) |>.map (·.name)).filter fun r => (p.findFunc? (r ++ "$new")).isSome

def hasCheckedClass (p : Core.Program) (params : List Core.Param) : Bool :=
  let cs := checkedClassesOf p
  !cs.isEmpty && params.any fun q => holdsClass p.recordEnv cs [] q.ty

/-- Verify that every parameter type in `params` is flat (finite bit-vector / product / bounded
non-recursive enum) and `S` is well-formed. -/
def checkFlatParams (S : Kernel.Rec.Sig) (params : List (String × Kernel.Rec.Ty)) :
    Except String Unit := do
  unless S.ok do throw "internal: malformed data-kernel signature"
  for (name, T) in params do
    unless T.flat S do
      throw s!"not in the kernel fragment: parameter `{name}` contains a heap, sequence, or recursive type"

/-- Unfold all non-recursive calls in a `Rec.Tm`, preserving exact trap semantics (via `Tm.seq`
for non-simple arguments) and bounding term size. Refuses recursive calls cleanly. -/
partial def unfoldRec (S : Kernel.Rec.Sig) (fnNames : List String) (recFns : List Nat)
    (fuel : Nat) (t : Kernel.Rec.Tm) : Except String Kernel.Rec.Tm := do
  if fuel == 0 then
    throw "not in the kernel fragment: exceeded unfolding budget"
  if Kernel.Rec.FromCore.sizeUpTo Kernel.Rec.FromCore.maxSize t > Kernel.Rec.FromCore.maxSize then
    throw s!"not in the kernel fragment: a term of more than {Kernel.Rec.FromCore.maxSize} nodes"
  let tn := t.norm
  let t := if tn != t && tn.norm == tn then tn else t
  let calls := Proof.Tactic.Rec.allCalls t
  match calls.find? (fun | .call _ a => (Proof.Tactic.Rec.allCalls a).isEmpty | _ => false) with
  | none => pure t
  | some u =>
    let .call f a := u | pure t
    if recFns.contains f then
      throw s!"not in the kernel fragment: calls recursive function `{(fnNames[f]?).getD s!"f{f}"}`"
    let some fn := S.fns[f]? | throw "internal: unknown function in data kernel"
    let body := fn.body.subst [a]
    let rep := if a.simple then body else Kernel.Rec.Tm.seq a body
    let t' := Proof.Tactic.Rec.replaceT u rep t
    unfoldRec S fnNames recFns (fuel - 1) t'

/-- Verify a solver refutation `cert` for `rl` through `Rec.checkLaw`, reusing `cert` whenever
`bvSolve` produces `wclaim`. -/
def verifyRecProof (S : Kernel.Rec.Sig) (cx : Proof.Tactic.Rec.Cx) (rl : Kernel.Rec.FromCore.RLaw)
    (wclaim : Kernel.Tm .bool) (cert : String) (timeout : Nat) : IO Bool := do
  if rl.law.hyps.isEmpty && (Proof.Tactic.Rec.allCalls rl.law.claim).isEmpty then
    if ← Proof.Tactic.quietly (pure (Kernel.Rec.checkLaw S [] rl.law (.bv cert))) then
      return true
    let cn := rl.law.claim.norm
    if cn != rl.law.claim && cn.norm == cn then
      if ← Proof.Tactic.quietly (pure (Kernel.Rec.checkLaw S [] rl.law (.norm cn (.bv cert)))) then
        return true
  let bvW (t : Kernel.Tm .bool) (to : Nat) : IO (Except String String) := do
    if t == wclaim then return .ok cert
    let (res, _, _, c?) ← Proof.Tactic.proveBV t to (check := false)
    match res, c? with
    | .ok (), some c => return .ok c
    | .error m, _ => return .error m
    | _, none => return .error "no certificate"
  let g : Proof.Tactic.Rec.G := {
    lemmas := [], tys := rl.law.tys, names := rl.params.map (·.1),
    hyps := rl.law.hyps, claim := rl.law.claim }
  match ← (Proof.Tactic.Rec.bvSolve { cx with bvWith := bvW } timeout g).run with
  | .ok p => Proof.Tactic.quietly (pure (Kernel.Rec.checkLaw S [] rl.law p))
  | .error _ => return false

/-- `--vacuity` fallback over flat data (records, tuples, signed integers, bounded enums). -/
def vacuityBVRec (p : Core.Program) (l : Core.Law) (g : Core.Expr) (timeout : Nat) :
    IO (String × Bool) := do
  if hasCheckedClass p l.params then
    return (s!"bv law {l.name}: not decided (not in the kernel fragment: value class invariants)", false)
  let (S, outs, fnNames) := Kernel.Rec.FromCore.laws p [{ l with claim := g }]
  let rl ← match outs with
    | [(_, .ok rl)] => pure rl
    | [(_, .error m)] => return (s!"bv law {l.name}: not decided ({m})", false)
    | _ => return (s!"bv law {l.name}: not decided (internal translation error)", false)
  if let .error m := checkFlatParams S rl.params then
    return (s!"bv law {l.name}: not decided ({m})", false)
  unless rl.law.hyps.isEmpty do
    return (s!"bv law {l.name}: not decided (not in the kernel fragment: law has extra hypotheses)", false)
  let cx := Proof.Tactic.Rec.mkCx S fnNames
  let gU ← match unfoldRec S fnNames cx.recFns 256 rl.law.claim with
    | .ok t => pure t
    | .error m => return (s!"bv law {l.name}: not decided ({m})", false)
  let wg ← match Kernel.Rec.toWord S rl.law.tys gU with
    | some ⟨.bool, w⟩ => pure w
    | _ => return (s!"bv law {l.name}: not decided (not in the kernel fragment: guard contains non-flat values)", false)
  let ws := Kernel.Rec.flatWidths S rl.law.tys
  match ← Proof.Tactic.searchCex wg ws timeout with
  | .none cert =>
    let checked ← verifyRecProof S cx rl wg cert timeout
    return (s!"bv VACUOUS law {l.name}: the guard is true on every input (the solver's refutation {if checked then "checked by the Clever kernel" else "NOT accepted by the kernel"})", true)
  | .found vals =>
    let some fVals := decodeRecCtx S rl.law.tys gU vals
      | return (s!"bv law {l.name}: not decided (could not decode witness)", false)
    if Kernel.Rec.den S 10000 (envOfRec fVals) rl.law.claim == .ok (.bool true) then
      return (s!"bv law {l.name}: not decided (witness failed verification)", false)
    let some fTxt := recInputsText p l.params fVals
      | return (s!"bv law {l.name}: not decided (could not render witness)", false)
    let fTxt := if l.params.isEmpty then "no inputs" else fTxt
    let ctx := (Kernel.Rec.allocCtx S rl.law.tys).1
    let some rG := Kernel.Rec.toWRes S ctx gU
      | return (s!"bv ok law {l.name}: the guard is false at {fTxt}", false)
    let .bool vg := rG.val
      | return (s!"bv ok law {l.name}: the guard is false at {fTxt}", false)
    let wNotTrue := Kernel.Rec.mkImp (allDomOf S rl.law.tys) (.bnot (Kernel.Rec.mkBand rG.guard vg))
    match ← Proof.Tactic.searchCex wNotTrue ws timeout with
    | .none _ => return (s!"bv law {l.name}: the guard is never true (it excludes nothing); false at {fTxt}", false)
    | .found tv =>
      let some tVals := decodeRecCtx S rl.law.tys gU tv
        | return (s!"bv ok law {l.name}: the guard is false at {fTxt}", false)
      if Kernel.Rec.den S 10000 (envOfRec tVals) rl.law.claim != .ok (.bool true) then
        return (s!"bv ok law {l.name}: the guard is false at {fTxt}", false)
      let some tTxt := recInputsText p l.params tVals
        | return (s!"bv ok law {l.name}: the guard is false at {fTxt}", false)
      let tTxt := if l.params.isEmpty then "no inputs" else tTxt
      return (s!"bv ok law {l.name}: the guard is false at {fTxt}, true at {tTxt}", false)
    | .timeout => return (s!"bv ok law {l.name}: the guard is false at {fTxt}", false)
    | .error m => return (s!"bv ok law {l.name}: the guard is false at {fTxt} ({m})", false)
  | .timeout => return (s!"bv law {l.name}: no answer in {timeout} s", false)
  | .error m => return (s!"bv law {l.name}: not decided ({m})", false)

/-- `--cex` fallback for a `law` over flat data (records, tuples, signed integers, bounded enums). -/
def cexBVRecLaw (p : Core.Program) (l : Core.Law) (timeout : Nat) : IO (String × Bool) := do
  if hasCheckedClass p l.params then
    return (s!"bv law {l.name}: not decided (not in the kernel fragment: value class invariants)", false)
  let (S, outs, fnNames) := Kernel.Rec.FromCore.laws p [l]
  let rl ← match outs with
    | [(_, .ok rl)] => pure rl
    | [(_, .error m)] => return (s!"bv law {l.name}: not decided ({m})", false)
    | _ => return (s!"bv law {l.name}: not decided (internal translation error)", false)
  if let .error m := checkFlatParams S rl.params then
    return (s!"bv law {l.name}: not decided ({m})", false)
  unless rl.law.hyps.isEmpty do
    return (s!"bv law {l.name}: not decided (not in the kernel fragment: law has extra hypotheses)", false)
  let cx := Proof.Tactic.Rec.mkCx S fnNames
  let claimU ← match unfoldRec S fnNames cx.recFns 256 rl.law.claim with
    | .ok t => pure t
    | .error m => return (s!"bv law {l.name}: not decided ({m})", false)
  let wclaim ← match Kernel.Rec.toWord S rl.law.tys claimU with
    | some ⟨.bool, w⟩ => pure w
    | _ => return (s!"bv law {l.name}: not decided (not in the kernel fragment: claim contains non-flat values)", false)
  let ws := Kernel.Rec.flatWidths S rl.law.tys
  match ← Proof.Tactic.searchCex wclaim ws timeout with
  | .found vals =>
    let some rVals := decodeRecCtx S rl.law.tys claimU vals
      | return (s!"bv law {l.name}: not decided (could not decode counterexample)", false)
    let env := envOfRec rVals
    let res := Kernel.Rec.den S 10000 env rl.law.claim
    let traps ← match res with
      | .ok (.bool false) => pure false
      | .trap => pure true
      | _ => return (s!"bv law {l.name}: not decided (counterexample failed verification)", false)
    let some txt := recInputsText p l.params rVals
      | return (s!"bv law {l.name}: not decided (could not render counterexample)", false)
    return (s!"bv FAIL law {l.name}: the claim {if traps then "traps" else "is false"} at " ++
      (if l.params.isEmpty then "no inputs" else txt), true)
  | .none cert =>
    let checked ← verifyRecProof S cx rl wclaim cert timeout
    return (s!"bv ok law {l.name}: no counterexample (the solver's refutation {if checked then "checked by the Clever kernel" else "NOT accepted by the kernel"})", false)
  | .timeout => return (s!"bv law {l.name}: no answer in {timeout} s", false)
  | .error m => return (s!"bv law {l.name}: not decided ({m})", false)

/-- `--cex` fallback for an `ensures` clause over flat data: if `f(x)` does not trap, the clause
must hold (`!ok(f(x)) || claim[result := f(x)]`, matching `FromCore.ensuresLaw` and `clever test`). -/
def cexBVRecEnsures (p : Core.Program) (f : Core.Func) (k : Nat) (timeout : Nat) :
    IO (String × Bool) := do
  let n := Core.ensuresName f.name k
  if hasCheckedClass p f.params then
    return (s!"bv law {n}: not decided (not in the kernel fragment: value class invariants)", false)
  let (S, outs, fnNames, _, _, _, _) := Kernel.Rec.FromCore.lawsAndExprsInv p [] [] [(f.name, k)]
  let rl ← match outs with
    | [(_, .ok rl)] => pure rl
    | [(_, .error m)] => return (s!"bv law {n}: not decided ({m})", false)
    | _ => return (s!"bv law {n}: not decided (internal translation error)", false)
  if let .error m := checkFlatParams S rl.params then
    return (s!"bv law {n}: not decided ({m})", false)
  let cx := Proof.Tactic.Rec.mkCx S fnNames
  let hypsU ← match rl.law.hyps.mapM (unfoldRec S fnNames cx.recFns 256) with
    | .ok hs => pure hs
    | .error m => return (s!"bv law {n}: not decided ({m})", false)
  let claimU ← match unfoldRec S fnNames cx.recFns 256 rl.law.claim with
    | .ok t => pure t
    | .error m => return (s!"bv law {n}: not decided ({m})", false)
  let F := hypsU.foldr Kernel.Rec.Tm.imp claimU
  let wclaim ← match Kernel.Rec.toWord S rl.law.tys F with
    | some ⟨.bool, w⟩ => pure w
    | _ => return (s!"bv law {n}: not decided (not in the kernel fragment: claim contains non-flat values)", false)
  let ws := Kernel.Rec.flatWidths S rl.law.tys
  let callTm? : Option Kernel.Rec.Tm :=
    (fnNames.idxOf? f.name).map fun fi =>
      .call fi (Kernel.Rec.FromCore.tupleTm ((List.range f.params.length).map Kernel.Rec.Tm.var))
  let checkWitness (vals : List ((w : Nat) × BitVec w)) (src : Kernel.Rec.Tm) :
      Option (Except Unit (String × Bool)) := do
    -- `some (.ok (line, true))`: verified genuine counterexample where `f(x)` returns `.ok`
    -- `some (.error ())`: `f(x)` itself trapped (partial function; need guarded search)
    -- `none`: decode/verify failed
    let rVals ← decodeRecCtx S rl.law.tys src vals
    let env := envOfRec rVals
    if let some ct := callTm? then
      match Kernel.Rec.den S 10000 env ct with
      | .trap => return .error ()
      | .ok _ => pure ()
      | .more => none
    unless rl.law.hyps.all (fun h => Kernel.Rec.den S 10000 env h == .ok (.bool true)) do
      return .error ()
    let traps ← match Kernel.Rec.den S 10000 env rl.law.claim with
      | .ok (.bool false) => some false
      | .trap => some true
      | _ => none
    let txt ← recInputsText p f.params rVals
    pure (.ok (s!"bv FAIL law {n}: the claim {if traps then "traps" else "is false"} at " ++
      (if f.params.isEmpty then "no inputs" else txt), true))
  match ← Proof.Tactic.searchCex wclaim ws timeout with
  | .none cert =>
    let checked ← verifyRecProof S cx rl wclaim cert timeout
    return (s!"bv ok law {n}: no counterexample (the solver's refutation {if checked then "checked by the Clever kernel" else "NOT accepted by the kernel"})", false)
  | .found vals =>
    match checkWitness vals F with
    | some (.ok res) => return res
    | none => return (s!"bv law {n}: not decided (counterexample failed verification)", false)
    | some (.error ()) =>
      -- `f(x)` can trap under its `requires`: guard the ensures clause by `ok(f(x))`
      let some ct := callTm?
        | return (s!"bv law {n}: not decided (could not locate function call)", false)
      let callU ← match unfoldRec S fnNames cx.recFns 256 ct with
        | .ok t => pure t
        | .error m => return (s!"bv law {n}: not decided ({m})", false)
      let ctx := (Kernel.Rec.allocCtx S rl.law.tys).1
      let some rCall := Kernel.Rec.toWRes S ctx callU
        | return (s!"bv law {n}: not decided (not in the kernel fragment: function body contains non-flat values)", false)
      let some rClaim := Kernel.Rec.toWRes S ctx claimU
        | return (s!"bv law {n}: not decided (not in the kernel fragment: claim contains non-flat values)", false)
      let .bool vClaim := rClaim.val
        | return (s!"bv law {n}: not decided (not in the kernel fragment: claim is not Bool)", false)
      let wGuarded := Kernel.Rec.mkImp (allDomOf S rl.law.tys)
        (Kernel.Rec.mkImp rCall.guard (Kernel.Rec.mkBand rClaim.guard vClaim))
      match ← Proof.Tactic.searchCex wGuarded ws timeout with
      | .none cert2 =>
        let checked ← Proof.Tactic.quietly (pure (checkLaw [] wGuarded (.bv wGuarded cert2)).isOk)
        return (s!"bv ok law {n}: no counterexample (the solver's refutation {if checked then "checked by the Clever kernel" else "NOT accepted by the kernel"})", false)
      | .found vals2 =>
        match checkWitness vals2 claimU with
        | some (.ok res) => return res
        | _ => return (s!"bv law {n}: not decided (counterexample failed verification)", false)
      | .timeout => return (s!"bv law {n}: no answer in {timeout} s", false)
      | .error m => return (s!"bv law {n}: not decided ({m})", false)
  | .timeout => return (s!"bv law {n}: no answer in {timeout} s", false)
  | .error m => return (s!"bv law {n}: not decided ({m})", false)

/-- `--vacuity`, decided by the solver for the laws in the kernel fragment: is the guard
false for some input (the conclusion is reachable), and true for some input? A guard that
cannot be false is reported vacuous with a refutation the Clever kernel checked. -/
def vacuityBV (p : Core.Program) (timeout : Nat) : IO (List String × Bool) := do
  let mut out := []
  let mut vacuous := false
  for l in p.laws do
    match orChain l.claim with
    | ds@(_ :: _ :: _) =>
      let gs := ds.dropLast
      let g := gs.tail.foldl (fun acc g => Core.Expr.binary .bool {} .or acc g) gs.head!
      match FromCore.law p { l with claim := g } with
      | .error _ =>
        let (line, vac) ← vacuityBVRec p l g timeout
        if vac then vacuous := true
        out := out ++ [line]
      | .ok kl =>
        let ws := widthsOf kl.params
        match ← Proof.Tactic.searchCex kl.claim ws timeout with
        | .none cert =>
          let checked := (checkLaw [] kl.claim (.bv kl.claim cert)).isOk
          vacuous := true
          out := out ++ [s!"bv VACUOUS law {l.name}: the guard is true on every input (the solver's refutation {if checked then "checked by the Clever kernel" else "NOT accepted by the kernel"})"]
        | .found vals =>
          let fTxt := inputsText kl.params vals
          match ← Proof.Tactic.searchCex (.bnot kl.claim) ws timeout with
          | .none _ => out := out ++ [s!"bv law {l.name}: the guard is never true (it excludes nothing); false at {fTxt}"]
          | .found tv => out := out ++ [s!"bv ok law {l.name}: the guard is false at {fTxt}, true at {inputsText kl.params tv}"]
          | .timeout => out := out ++ [s!"bv ok law {l.name}: the guard is false at {fTxt}"]
          | .error m => out := out ++ [s!"bv ok law {l.name}: the guard is false at {fTxt} ({m})"]
        | .timeout => out := out ++ [s!"bv law {l.name}: no answer in {timeout} s"]
        | .error m => out := out ++ [s!"bv law {l.name}: not decided ({m})"]
    | _ => pure ()
  return (out, vacuous)

/-- `--cex`, decided by the solver for the laws in the kernel fragment: inputs for which the
claim is false or traps (checked by evaluating the claim there), or a refutation the Clever
kernel checked (no counterexample exists). -/
def cexBV (p : Core.Program) (timeout : Nat) : IO (List String × Bool) := do
  let mut out := []
  let mut found := false
  for l in p.laws do
    match FromCore.law p l with
    | .error _ =>
      let (line, f) ← cexBVRecLaw p l timeout
      if f then found := true
      out := out ++ [line]
    | .ok kl =>
      match ← Proof.Tactic.searchCex kl.claim (widthsOf kl.params) timeout with
      | .found vals =>
        found := true
        let traps := den (Proof.Tactic.envOf vals) kl.claim == none
        out := out ++ [s!"bv FAIL law {l.name}: the claim {if traps then "traps" else "is false"} at " ++
          (if kl.params.isEmpty then "no inputs" else inputsText kl.params vals)]
      | .none cert =>
        let checked := (checkLaw [] kl.claim (.bv kl.claim cert)).isOk
        out := out ++ [s!"bv ok law {l.name}: no counterexample (the solver's refutation {if checked then "checked by the Clever kernel" else "NOT accepted by the kernel"})"]
      | .timeout => out := out ++ [s!"bv law {l.name}: no answer in {timeout} s"]
      | .error m => out := out ++ [s!"bv law {l.name}: not decided ({m})"]
  for f in p.funcs.filter (!·.isExtern) do
    for k in List.range f.ensures.length do
      let n := Core.ensuresName f.name k
      match FromCore.ensuresLaw p f.name k with
      | .error _ =>
        let (line, fnd) ← cexBVRecEnsures p f k timeout
        if fnd then found := true
        out := out ++ [line]
      | .ok kl =>
        match ← Proof.Tactic.searchCex kl.claim (widthsOf kl.params) timeout with
        | .found vals =>
          found := true
          let traps := den (Proof.Tactic.envOf vals) kl.claim == none
          out := out ++ [s!"bv FAIL law {n}: the claim {if traps then "traps" else "is false"} at " ++
            (if kl.params.isEmpty then "no inputs" else inputsText kl.params vals)]
        | .none cert =>
          let checked := (checkLaw [] kl.claim (.bv kl.claim cert)).isOk
          out := out ++ [s!"bv ok law {n}: no counterexample (the solver's refutation {if checked then "checked by the Clever kernel" else "NOT accepted by the kernel"})"]
        | .timeout => out := out ++ [s!"bv law {n}: no answer in {timeout} s"]
        | .error m => out := out ++ [s!"bv law {n}: not decided ({m})"]
  return (out, found)

/-- `clever laws F (--explain | --vacuity | --cex) [-n N] [--seed S]`. Exit 0, or 4 when
`--vacuity` finds a vacuous law or `--cex` a counterexample. -/
def cmdLaws (file : String) (args : List String) : IO UInt32 := do
  let n := natOpt args "-n" 1000
  let seed := natOpt args "--seed" 1
  let src ← try Driver.loadSource file catch e =>
    IO.eprintln s!"clever: cannot read {file}: {e}"; return 2
  let mainLines := ((← IO.FS.readFile file).splitOn "\n").length
  if args.contains "--explain" then
    match Driver.parse src with
    | .error e => IO.eprintln (Driver.formatError file e); return 1
    | .ok ast =>
      for l in explain ast mainLines do IO.println l
      return 0
  let core ← match Driver.frontend src with
    | .ok c => pure (Core.Hints.erase c)
    | .error e => IO.eprintln (Driver.formatError file e); return 1
  if args.contains "--vacuity" then
    match vacuity core n seed with
    | .error e => IO.eprintln s!"{file}: {e}"; return 2
    | .ok vs =>
      for v in vs do IO.println v.line
      let (bl, bvVacuous) ← vacuityBV core (bvTimeout args)
      for l in bl do IO.println l
      return (if bvVacuous || vs.any (fun v => v.guard && v.untested.isNone && v.gFalse == 0) then 4 else 0)
  if args.contains "--cex" then
    let h ← match Harness.build core with
      | .ok h => pure h
      | .error e => IO.eprintln s!"{file}: {e}"; return 2
    let results := h.testAll n seed
    for r in results do
      for l in r.lines file n seed do IO.println l
    let (bl, bvFound) ← cexBV core (bvTimeout args)
    for l in bl do IO.println l
    return (if bvFound || results.any (·.status == "fail") then 4 else 0)
  IO.eprintln "usage: clever laws F (--explain | --vacuity | --cex) [-n N] [--seed S]"
  return 2

end Clever.Tools.Laws
