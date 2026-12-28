import Clever.Tools.Test
import Clever.Kernel.FromCore
import Clever.Proof.Tactic.BV
import Clever.Proof.Tactic.Shrink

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
in the kernel fragment (scalars, `Clever/Kernel/FromCore.lean`), the claim (for `--cex`) or
the guard (for `--vacuity`) is bit-blasted as `clever prove`'s `bv` does and handed to
CaDiCaL. A satisfying assignment is read back as Clever values and **checked by evaluating
the kernel term** at it; an unsatisfiable answer comes with the LRAT refutation, which the
Clever kernel checks. So `--cex` either prints a counterexample that is one or says no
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
    if v.traps > 0 then s!"law {v.name}: the guard trapped ({stats})" else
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

/-- `a = 3, b = true, s = State(route = 1, saving = false)`: the parameters whose scalars, in
order, are `vals`. -/
def inputsText (params : List (String × FromCore.Shape)) (vals : List ((w : Nat) × BitVec w)) : String :=
  let (out, _) := params.foldl (fun ((out, ns) : List String × List Nat) (x, sh) =>
    let (v, ns) := sh.render ns
    (out ++ [s!"{x} = {v}"], ns)) ([], vals.map fun ⟨_, x⟩ => x.toNat)
  ", ".intercalate out

def widthsOf (params : List (String × Kernel.Ty)) : List Nat :=
  params.map fun (_, t) => match t with | .bool => 1 | .bv w => w

/-- `--vacuity`, decided by the solver for the laws in the kernel fragment: is the guard
false for some input (the conclusion is reachable), and true for some input? A guard that
cannot be false is reported vacuous with a refutation the Clever kernel checked. -/
def vacuityBV (p : Core.Program) (timeout : Nat) :
    IO (List String × Bool × Std.HashSet String) := do
  let mut out := []
  let mut failed := false
  let mut reachable := {}
  for l in p.laws do
    match orChain l.claim with
    | ds@(_ :: _ :: _) =>
      let gs := ds.dropLast
      let g := gs.tail.foldl (fun acc g => Core.Expr.binary .bool {} .or acc g) gs.head!
      match FromCore.law p { l with claim := g } with
      | .error m => out := out ++ [s!"bv law {l.name}: not decided ({m})"]
      | .ok kl =>
        let ws := widthsOf kl.params
        match ← Proof.Tactic.searchCex kl.claim ws timeout with
        | .none cert =>
          if (checkLaw [] kl.claim (.bv kl.claim cert)).isOk then
            failed := true
            out := out ++ [s!"bv VACUOUS law {l.name}: the guard is true on every input (the solver's refutation checked by the Clever kernel)"]
          else
            out := out ++ [s!"bv law {l.name}: not decided (refutation NOT accepted by the kernel)"]
        | .found vals =>
          -- `searchCex` refutes *successful* evaluation to true. A trap
          -- refutes both G and !G, but witnesses neither boolean value.
          let showInputs := fun vs => if kl.params.isEmpty then "no inputs" else inputsText kl.shapes vs
          let fTxt := showInputs vals
          if den (Proof.Tactic.envOf vals) kl.claim == none then
            failed := true
            out := out ++ [s!"bv law {l.name}: the guard traps at {fTxt}"]
            continue
          reachable := reachable.insert l.name
          -- is the guard true somewhere? With a value class, somewhere its invariant holds: the
          -- claim to refute is `!inv || !G`, where `!(!inv || G)` would accept no other value
          let some neg := (if (CoreSem.paramInvariants p l.params).isEmpty then some (Tm.bnot kl.claim)
              else (FromCore.law p { l with claim := .unary .bool .not g }).toOption.map (·.claim))
            | out := out ++ [s!"bv ok law {l.name}: the guard is false at {fTxt}"]
              continue
          match ← Proof.Tactic.searchCex neg ws timeout with
          | .none cert =>
            if (checkLaw [] neg (.bv neg cert)).isOk then
              out := out ++ [s!"bv law {l.name}: the guard is never true (it excludes nothing); false at {fTxt}"]
            else
              out := out ++ [s!"bv law {l.name}: the guard is false at {fTxt} (refutation NOT accepted by the kernel)"]
          | .found tv =>
            if den (Proof.Tactic.envOf tv) neg == none then
              failed := true
              out := out ++ [s!"bv law {l.name}: the guard is false at {fTxt}, traps at {showInputs tv}"]
            else
              out := out ++ [s!"bv ok law {l.name}: the guard is false at {fTxt}, true at {showInputs tv}"]
          | .timeout => out := out ++ [s!"bv ok law {l.name}: the guard is false at {fTxt}"]
          | .error m => out := out ++ [s!"bv ok law {l.name}: the guard is false at {fTxt} ({m})"]
        | .timeout => out := out ++ [s!"bv law {l.name}: no answer in {timeout} s"]
        | .error m => out := out ++ [s!"bv law {l.name}: not decided ({m})"]
    | _ => pure ()
  return (out, failed, reachable)

/-- `--cex`, decided by the solver for the laws in the kernel fragment: inputs for which the
claim is false or traps (checked by evaluating the claim there), or a refutation the Clever
kernel checked (no counterexample exists). A counterexample is shrunk
(`Clever/Proof/Tactic/Shrink.lean`) within `shrinkMs` (0: not at all); the shrunk inputs are
checked by evaluation too, and the solver's are shown beside them when they differ. -/
def cexBV (p : Core.Program) (timeout : Nat) (shrinkMs : Nat := 2000) : IO (List String × Bool) := do
  let mut out := []
  let mut found := false
  let items : List (String × Except String FromCore.KLaw) :=
    p.laws.map (fun l => (l.name, FromCore.law p l)) ++
    (p.funcs.filter (!·.isExtern)).flatMap fun f =>
      (List.range f.ensures.length).map fun k =>
        (Core.ensuresName f.name k, FromCore.ensuresLaw p f.name k)
  for (n, r) in items do
    match r with
    | .error m => out := out ++ [s!"bv law {n}: not decided ({m})"]
    | .ok kl =>
      match ← Proof.Tactic.searchCex kl.claim (widthsOf kl.params) timeout with
      | .found vals0 =>
        found := true
        let vals ← if shrinkMs == 0 then pure vals0 else
          (·.vals) <$> Proof.Tactic.shrink kl.claim vals0 shrinkMs
        let traps := den (Proof.Tactic.envOf vals) kl.claim == none
        let orig := inputsText kl.shapes vals0
        let now := inputsText kl.shapes vals
        out := out ++ [s!"bv FAIL law {n}: the claim {if traps then "traps" else "is false"} at " ++
          (if kl.params.isEmpty then "no inputs" else now) ++
          (if now != orig then s!" (shrunk from {orig})" else "")]
      | .none cert =>
        let checked := (checkLaw [] kl.claim (.bv kl.claim cert)).isOk
        out := out ++ [s!"bv ok law {n}: no counterexample (the solver's refutation {if checked then "checked by the Clever kernel" else "NOT accepted by the kernel"})"]
      | .timeout => out := out ++ [s!"bv law {n}: no answer in {timeout} s"]
      | .error m => out := out ++ [s!"bv law {n}: not decided ({m})"]
  return (out, found)

/-- `clever laws F (--explain | --vacuity | --cex) [-n N] [--seed S]`. Exit 0, or 4 when
`--vacuity` finds a vacuous law or a trapping guard, or `--cex` a counterexample. -/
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
      let (bl, bvFailed, reachable) ← vacuityBV core (bvTimeout args)
      let mut failed := bvFailed
      for v in vs do
        if v.guard && v.untested.isNone && v.gFalse == 0 && reachable.contains v.name && v.traps == 0 then
          IO.println s!"law {v.name}: guard never false in {v.inputs} samples; solver found a false input"
        else
          IO.println v.line
          if v.guard && v.untested.isNone && (v.gFalse == 0 || v.traps > 0) then failed := true
      for l in bl do IO.println l
      return if failed then 4 else 0
  if args.contains "--cex" then
    let h ← match Harness.build core with
      | .ok h => pure h
      | .error e => IO.eprintln s!"{file}: {e}"; return 2
    let results := h.testAll n seed
    for r in results do
      for l in r.lines file n seed do IO.println l
    let shrinkMs := if args.contains "--no-shrink" then 0 else natOpt args "--shrink-ms" 2000
    let (bl, bvFound) ← cexBV core (bvTimeout args) shrinkMs
    for l in bl do IO.println l
    return (if bvFound || results.any (·.status == "fail") then 4 else 0)
  IO.eprintln "usage: clever laws F (--explain | --vacuity | --cex) [-n N] [--seed S]"
  return 2

end Clever.Tools.Laws
