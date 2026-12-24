import Clever.Tools.Test

/-!
# Clever.Tools.Mutate — `clever spec-mutate` (SPEC-v1 §11.2)

Asks whether the specification would notice a wrong implementation.

**Mutants.** One small change to one function body, made on the parsed program and then
elaborated again, so every mutant is a well-typed Core program whose checks Elab decided
afresh (a mutant that no longer compiles is *stillborn*). Laws, contracts and constants are
never changed. The changes, enumerated in source order:

* swap an operator within its class: `+`↔`-`, `+%`↔`-%`, `*`→`+`, `*%`→`+%`, `/`↔`%`,
  `&`↔`|`↔`^`, `<<`↔`>>`, `<`↔`<=`, `>`↔`>=`, `==`↔`!=`, `&&`↔`||` (also in `x op= e`),
  `rotl(..)`↔`rotr(..)`;
* an integer literal ± 1 (this covers rotate and shift amounts), a `Bool` literal flipped;
* a mask literal (an operand of `&`, `|`, `^`) with its highest or lowest set bit cleared, or
  shifted by one place either way; a computed shift amount `n` becomes `n ^ 1`;
* drop one side of a `&&` or `||` (one conjunct of a guard);
* drop a `!` or a `~`;
* swap two neighbouring positional arguments of a call;
* replace the condition of an `if` or a `when` arm by `true` / `false`;
* swap the branches of an `if` / `else`;
* delete an assignment, or a call statement.

**Classification** of a mutant of function `f`, with the inputs of `clever test`:

* *killed*: a law that can reach `f` fails (or cannot be evaluated) on some input;
* *killed by a vector only*: no law fails, but a call recorded in the `.expect` file next
  to the source gives another result. The laws do not pin this behaviour; a test does;
* *survived*: nothing fails, and the mutant differs from `f` on at least one input. The
  specification is weak there: the fix is a law, not a change to this tool;
* *likely equivalent*: nothing fails and no generated input tells the mutant from `f`.

A law that already fails on the unmutated program is not used (it would kill everything).

Owner: tooling.
-/

namespace Clever.Tools

open Clever.Syntax (Expr Stmt Arg WhenArm LValue ChunkSrc BinOp FunDecl FunBody Decl)
open Clever.Core (Value)

/-- One change: where, and what it says in the report. -/
structure Change where
  pos  : Clever.Pos
  text : String
  deriving Inhabited, Repr

/-- The operators a binary operator is swapped with. -/
def opSwaps : BinOp → List BinOp
  | .add => [.sub] | .sub => [.add]
  | .addWrap => [.subWrap] | .subWrap => [.addWrap]
  | .mul => [.add] | .mulWrap => [.addWrap]
  | .div => [.rem] | .rem => [.div]
  | .band => [.bor, .bxor] | .bor => [.band, .bxor] | .bxor => [.band, .bor]
  | .shl => [.shr] | .shr => [.shl]
  | .lt => [.le] | .le => [.lt] | .gt => [.ge] | .ge => [.gt]
  | .eq => [.ne] | .ne => [.eq]
  | .and => [.or] | .or => [.and]

/-- The masks a mask literal is replaced by: the highest or lowest set bit cleared, shifted
right or left by one. `v`, `v + 1` and `v - 1` are left out: every literal has the last two. -/
def maskVariants (v : Nat) : List Nat :=
  if v == 0 then [] else
    let high := 2 ^ v.log2
    let low := v - (v &&& (v - 1))
    ([v - high, v - low, v / 2, v * 2].filter fun w => w != v && w != v + 1 && w + 1 != v).eraseDups

private def txt (e : Expr) : String := Core.Elab.exprText e

private def change (old new : Expr) : Change :=
  { pos := old.pos, text := s!"`{txt old}` -> `{txt new}`" }

/-- Every list that differs from `xs` in one element, given the variants of an element. -/
private def oneOf {α β : Type} (xs : List α) (f : α → List (β × α)) : List (β × List α) :=
  xs.zipIdx.flatMap fun (x, i) => (f x).map fun (c, x') => (c, xs.set i x')

mutual
/-- Every single-change mutant of an expression. -/
partial def mutExpr (e : Expr) : List (Change × Expr) :=
  match e with
  | .intLit p v suf =>
    ([Expr.intLit p (v + 1) suf] ++ (if v > 0 then [Expr.intLit p (v - 1) suf] else [])).map
      fun e' => (change e e', e')
  | .boolLit p b => [(change e (.boolLit p !b), .boolLit p !b)]
  | .unitLit _ | .ident .. | .floatLit .. => []
  | .unary p op a =>
    (match op with
      | .not | .bnot => [(({ pos := p, text := s!"`{txt e}` -> `{txt a}`" } : Change), a)]
      | .neg => []) ++
    (mutExpr a).map fun (c, a') => (c, .unary p op a')
  | .binary p op l r =>
    (opSwaps op).map (fun op' => (change e (.binary p op' l r), Expr.binary p op' l r)) ++
    ((match op with
      | .and | .or => [l, r]
      | .band | .bor | .bxor =>
        (match l with
          | .intLit q v suf => (maskVariants v).map fun w => Expr.binary p op (.intLit q w suf) r
          | _ => []) ++
        (match r with
          | .intLit q v suf => (maskVariants v).map fun w => Expr.binary p op l (.intLit q w suf)
          | _ => [])
      | .shl | .shr => match r with
        | .intLit .. => []
        | _ => [Expr.binary p op l (.binary r.pos .bxor r (.intLit r.pos 1 none))]
      | _ => []).map fun e' => (change e e', e')) ++
    (mutExpr l).map (fun (c, l') => (c, Expr.binary p op l' r)) ++
    (mutExpr r).map (fun (c, r') => (c, Expr.binary p op l r'))
  | .call p f args =>
    (swapArgs args).map (fun as => (change e (.call p f as), Expr.call p f as)) ++
    ((match f with
      | "rotl" => [Expr.call p "rotr" args]
      | "rotr" => [Expr.call p "rotl" args]
      | _ => []).map fun e' => (change e e', e')) ++
    (mutArgs args).map fun (c, as) => (c, .call p f as)
  | .tyCall p f ts args => (mutArgs args).map fun (c, as) => (c, .tyCall p f ts as)
  | .methodCall p recv m args =>
    (mutExpr recv).map (fun (c, r') => (c, Expr.methodCall p r' m args)) ++
    (mutArgs args).map fun (c, as) => (c, .methodCall p recv m as)
  | .field p recv n => (mutExpr recv).map fun (c, r') => (c, .field p r' n)
  | .index p a i =>
    (mutExpr a).map (fun (c, a') => (c, Expr.index p a' i)) ++
    (mutExpr i).map fun (c, i') => (c, .index p a i')
  | .ifE p c t el =>
    let at_ (s : String) : Change := { pos := p, text := s }
    (match c with
      | .boolLit .. => []
      | _ => [(at_ s!"condition `{txt c}` -> `true`", Expr.ifE p (.boolLit c.pos true) t el),
              (at_ s!"condition `{txt c}` -> `false`", Expr.ifE p (.boolLit c.pos false) t el)]) ++
    (match el with
      | some e2 => [(at_ s!"swap the branches of `if ({txt c})`", Expr.ifE p c e2 (some t))]
      | none => []) ++
    (mutExpr c).map (fun (ch, c') => (ch, Expr.ifE p c' t el)) ++
    (mutExpr t).map (fun (ch, t') => (ch, Expr.ifE p c t' el)) ++
    (match el with
      | some e2 => (mutExpr e2).map fun (ch, e') => (ch, Expr.ifE p c t (some e'))
      | none => [])
  | .whenE p arms el =>
    (oneOf arms fun (arm : WhenArm) =>
      let c := arm.cond
      (match c with
        | .boolLit .. => []
        | _ => [true, false].map fun b =>
            (({ pos := arm.pos, text := s!"condition `{txt c}` -> `{b}`" } : Change),
             WhenArm.mk arm.pos (.boolLit c.pos b) arm.body)) ++
      (mutExpr c).map (fun (ch, c') => (ch, WhenArm.mk arm.pos c' arm.body)) ++
      (mutExpr arm.body).map fun (ch, b') => (ch, WhenArm.mk arm.pos c b')).map
      (fun (ch, arms') => (ch, Expr.whenE p arms' el)) ++
    (match el with
      | some e2 => (mutExpr e2).map fun (ch, e') => (ch, Expr.whenE p arms (some e'))
      | none => [])
  | .block p ss => (mutStmts ss).map fun (c, ss') => (c, .block p ss')
  | .arrayLit p es => (oneOf es mutExpr).map fun (c, es') => (c, .arrayLit p es')
  | .arrayRepeat p el n => (mutExpr el).map fun (c, e') => (c, .arrayRepeat p e' n)
  | .tuple p es => (oneOf es mutExpr).map fun (c, es') => (c, .tuple p es')
  | .tupleField .. => []
  | .vecCons p lane lanes m args => (mutArgs args).map fun (c, as) => (c, .vecCons p lane lanes m as)
  -- sum types (SPEC-v3 §1): mutated inside their operands only
  | .null _ | .isE .. => []
  | .safeMember p r n as => (mutExpr r).map fun (c, r') => (c, .safeMember p r' n as)
  | .elvis p a b =>
    (mutExpr a).map (fun (c, a') => (c, .elvis p a' b)) ++
      (mutExpr b).map fun (c, b') => (c, .elvis p a b')
  | .tryE p e => (mutExpr e).map fun (c, e') => (c, .tryE p e')
  | .unwrap p e => (mutExpr e).map fun (c, e') => (c, .unwrap p e')
  | .whenS p s arms el =>
    (oneOf arms fun (.mk q ps b) => (mutExpr b).map fun (c, b') => (c, Syntax.WhenSArm.mk q ps b')).map
      (fun (c, arms') => (c, .whenS p s arms' el)) ++
    (match el with
      | some e => (mutExpr e).map fun (c, e') => (c, .whenS p s arms (some e'))
      | none => [])
  | .bytesLit .. | .strLit .. => []
  | .parReduce p g gr idx srcs b => (mutExpr b).map fun (c, b') => (c, .parReduce p g gr idx srcs b')
  | .bufCons p t m args => (mutArgs args).map fun (c, as) => (c, .bufCons p t m as)
  | .lambda p ps ss => (mutStmts ss).map fun (c, ss') => (c, .lambda p ps ss')
  | .arena p b => (mutExpr b).map fun (c, b') => (c, .arena p b')

/-- The argument lists with two neighbouring positional arguments swapped. -/
partial def swapArgs (args : List Arg) : List (List Arg) :=
  (List.range (args.length - 1)).filterMap fun i =>
    let a := args[i]!
    let b := args[i + 1]!
    if a.name.isNone && b.name.isNone && txt a.value != txt b.value then
      some ((args.set i (.mk a.pos none b.value)).set (i + 1) (.mk b.pos none a.value))
    else none

partial def mutArgs (args : List Arg) : List (Change × List Arg) :=
  oneOf args fun (a : Arg) => (mutExpr a.value).map fun (c, v) => (c, Arg.mk a.pos a.name v a.trailing)

partial def mutLValue : LValue → List (Change × LValue)
  | .var .. => []
  | .index p b i =>
    (mutLValue b).map (fun (c, b') => (c, LValue.index p b' i)) ++
    (mutExpr i).map fun (c, i') => (c, .index p b i')
  | .field p b n => (mutLValue b).map fun (c, b') => (c, .field p b' n)

/-- Mutants of one statement (not its deletion). -/
partial def mutStmt : Stmt → List (Change × Stmt)
  | .valDecl p n t e => (mutExpr e).map fun (c, e') => (c, .valDecl p n t e')
  | .varDecl p n t e => (mutExpr e).map fun (c, e') => (c, .varDecl p n t e')
  | .assign p tgt op v =>
    (match op with
      | some o => (opSwaps o).map fun o' =>
          (({ pos := p, text := s!"`{tgt.root} {o.toString}= ..` -> `{tgt.root} {o'.toString}= ..`" } : Change),
           Stmt.assign p tgt (some o') v)
      | none => []) ++
    (mutLValue tgt).map (fun (c, t') => (c, Stmt.assign p t' op v)) ++
    (mutExpr v).map fun (c, v') => (c, .assign p tgt op v')
  | .forRange p x t lo hi body =>
    (mutExpr lo).map (fun (c, lo') => (c, Stmt.forRange p x t lo' hi body)) ++
    (mutExpr hi).map (fun (c, hi') => (c, Stmt.forRange p x t lo hi' body)) ++
    (mutStmts body).map fun (c, b') => (c, .forRange p x t lo hi b')
  | .ret p v => match v with
    | some e => (mutExpr e).map fun (c, e') => (c, .ret p (some e'))
    | none => []
  | .expr p e => (mutExpr e).map fun (c, e') => (c, .expr p e')
  | .valTuple p pats e => (mutExpr e).map fun (c, e') => (c, .valTuple p pats e')
  | .forChunks p par idx srcs body =>
    (mutStmts body).map fun (c, b') => (c, .forChunks p par idx srcs b')
  | .whileLoop p c m body =>
    (mutExpr c).map (fun (x, c') => (x, Stmt.whileLoop p c' m body)) ++
    ((m.map mutExpr).getD []).map (fun (x, m') => (x, Stmt.whileLoop p c (some m') body)) ++
    (mutStmts body).map fun (x, b') => (x, .whileLoop p c m b')
  | .brk _ | .cont _ => []
  | .lanesFor p fp x t lo hi body =>
    (mutStmts body).map fun (c, b') => (c, .lanesFor p fp x t lo hi b')
  | .forIn p vs src body =>
    (mutStmts body).map fun (c, b') => (c, .forIn p vs src b')

/-- Mutants of a statement list: each statement changed, and each assignment or call
statement deleted (a block's last expression is its value and stays). -/
partial def mutStmts (ss : List Stmt) : List (Change × List Stmt) :=
  (List.range ss.length).flatMap fun i =>
    let s := ss[i]!
    let deletion : List (Change × List Stmt) :=
      match s with
      | .assign p tgt op _ =>
        [({ pos := p, text := s!"delete `{tgt.root}{if tgt matches .var .. then "" else "[..]"} {(op.map (·.toString)).getD ""}= ..`" },
          ss.eraseIdx i)]
      | .expr p e =>
        if i + 1 < ss.length && (e matches .call .. || e matches .methodCall ..) then
          [({ pos := p, text := s!"delete `{txt e}`" }, ss.eraseIdx i)]
        else []
      | _ => []
    (mutStmt s).map (fun (c, s') => (c, ss.set i s')) ++ deletion
end

/-- Every mutant of a function body. -/
def mutFun (d : FunDecl) : List (Change × FunDecl) :=
  match d.body with
  | .expr e => (mutExpr e).map fun (c, e') => (c, { d with body := .expr e' })
  | .block p ss => (mutStmts ss).map fun (c, ss') => (c, { d with body := .block p ss' })
  | .none => []

/-- Parsed program to checked Core (`Driver.frontend` without the parser). -/
def elabChecked (ast : Syntax.Program) : Except String Core.Program := do
  let core ← Core.Elab.elabProgram ast
  let core ← Core.Secrecy.check core
  let core ← Core.ParOutline.run core
  Core.Ownership.checkProgram core
  pure core

/-! ## Test vectors (`F.expect`) -/

/-- A recorded call: function, arguments as written, and the expected `clever run` output. -/
structure Vector where
  fn   : String
  args : List String
  want : String
  deriving Inhabited

/-- Parse the `.expect` format (tests/README.md): `>>> fn args...`, then the output. -/
def parseVectors (text : String) : List Vector :=
  let blocks := (("\n" ++ text).splitOn "\n>>> ").drop 1
  blocks.filterMap fun b =>
    match b.splitOn "\n" with
    | [] => none
    | head :: out =>
      let words := (head.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "")
      match words with
      | [] => none
      | fn :: args =>
        let out := (out.reverse.dropWhile (· == "")).reverse
        some { fn, args, want := "\n".intercalate out }

/-- Run a vector on a program; `some output` when the call can be run. -/
def Harness.runVector (h : Harness) (v : Vector) : Option String :=
  match Driver.parseCall h.source v.fn v.args >>= h.call v.fn with
  | .ok r => some r.render
  | .error e => some s!"error: {e}"

/-! ## Classification -/

inductive Fate where
  | stillborn (why : String)
  | killed (by_ : String)
  | killedByVector (call : String)
  /-- No law fails, but an in-source `test` does (SPEC-v3 §8.11): a test pins it, no law. -/
  | killedByTest (name : String)
  | survived (input original mutant : String)
  | equivalent
  deriving Inhabited

def Fate.tag : Fate → String
  | .stillborn _ => "stillborn" | .killed _ => "killed" | .killedByVector _ => "vector" | .killedByTest _ => "test"
  | .survived .. => "survived" | .equivalent => "equivalent"

structure MutantResult where
  fn     : String
  change : Change
  fate   : Fate
  deriving Inhabited

/-- What is fixed across all mutants of a run. -/
structure Campaign where
  ast     : Syntax.Program
  base    : Harness
  /-- Laws that pass on the unmutated program, each with its inputs. -/
  laws    : List (LawCase × List (List Value))
  /-- Vectors the unmutated program satisfies. -/
  vectors : List Vector
  /-- In-source tests that pass on the unmutated program. -/
  tests   : List Syntax.Tests.TestCase := []
  n       : Nat
  seed    : Nat

/-- The functions a law's evaluation can reach. -/
def lawReach (p : Core.Program) (c : LawCase) : List String :=
  match c.func with
  | some f => p.reach [f.name] ++ ((f.ensures[c.index]?.map fun e => p.reachFrom e.claim).getD [])
  | none => ((p.findLaw? c.name).map fun l => p.reachFrom l.claim).getD []

def renderInput (ps : List Core.Param) (args : List Value) : String :=
  ", ".intercalate ((ps.zip args).map fun (p, a) => s!"{p.name} = {a.render}")

private def outcomeText (r : Except String Flow.Interp.RunResult) : String :=
  match r with
  | .ok r => r.render.replace "\n" "; "
  | .error e => s!"error: {e}"

/-- Classify the mutant `d'` of function `fn`. -/
def Campaign.classify (c : Campaign) (fn : String) (d' : FunDecl) : Fate := Id.run do
  let ast' : Syntax.Program := { c.ast with decls := c.ast.decls.map fun
    | .func d => if d.name == fn then .func d' else .func d
    | d => d }
  let core' ← match elabChecked ast' with
    | .ok p => pure p
    | .error e => return .stillborn e
  let h ← match Harness.build core' (fuel := c.base.fuel) with
    | .ok h => pure h
    | .error e => return .stillborn e
  let src := c.base.source
  -- 1. the laws that can reach the function
  for (lc, inputs) in c.laws do
    unless (lawReach src lc).contains fn do continue
    for args in inputs do
      match h.runCase lc args with
      | .ok (.fail ..) => return .killed lc.name
      | .error _ => return .killed lc.name
      | _ => pure ()
  -- 2. in-source tests
  for t in c.tests do
    unless (src.reach [t.fn]).contains fn do continue
    let r := h.runTest "" t c.n c.seed
    if r.status != "ok" then return .killedByTest t.name
  -- 3. recorded calls
  for v in c.vectors do
    unless (src.reach [v.fn]).contains fn do continue
    if h.runVector v != some v.want then
      return .killedByVector (" ".intercalate (v.fn :: v.args))
  -- 4. does it behave differently at all?
  let some f := src.findFunc? fn | return .equivalent
  if f.params.any fun p => !c.base.gen.canGen p.ty then
    return .survived "(not compared: a parameter type has no generator)" "" ""
  let differs (args : List Value) : Bool :=
    outcomeText (c.base.call fn args) != outcomeText (h.call fn args)
  let inputs := if f.params.isEmpty then [[]]
    else c.base.gen.inputs (f.params.map (·.ty)) c.n c.seed
  for args in inputs do
    if differs args then
      -- a mutant that cannot be run (out of budget) is not shrunk: every probe would run
      -- to the end of the budget again
      let small := if (h.call fn args).isOk then shrink differs args else args
      return .survived (renderInput f.params small) (outcomeText (c.base.call fn small))
        (outcomeText (h.call fn small))
  return .equivalent

/-- Keep `k` of `xs`, chosen by the seed, in their original order. -/
def sample {α : Type} [Inhabited α] (xs : Array α) (k seed : Nat) : Array α :=
  if xs.size ≤ k then xs
  else
    let picked := ((do
      let mut idx := Array.range xs.size
      for i in [0:k] do
        let j := i + (← randBelow (xs.size - i))
        let a := idx[i]!
        idx := idx.set! i idx[j]!
        idx := idx.set! j a
      pure (idx.extract 0 k) : GenM _).run' (Rng.ofSeed seed)).qsort (· < ·)
    picked.map (xs[·]!)

/-- Per-function counts. -/
structure FnScore where
  name       : String
  line       : Nat
  mutants    : Nat := 0
  killed     : Nat := 0
  byVector   : Nat := 0
  byTest     : Nat := 0
  equivalent : Nat := 0
  survived   : Nat := 0
  stillborn  : Nat := 0
  deriving Inhabited

def FnScore.add (s : FnScore) (f : Fate) : FnScore :=
  let s := { s with mutants := s.mutants + 1 }
  match f with
  | .stillborn _ => { s with stillborn := s.stillborn + 1 }
  | .killed _ => { s with killed := s.killed + 1 }
  | .killedByVector _ => { s with byVector := s.byVector + 1 }
  | .killedByTest _ => { s with byTest := s.byTest + 1 }
  | .survived .. => { s with survived := s.survived + 1 }
  | .equivalent => { s with equivalent := s.equivalent + 1 }

def FnScore.json (s : FnScore) : String :=
  s!"\{ \"name\": {jsonStr s.name}, \"line\": {s.line}, \"mutants\": {s.mutants}, " ++
  s!"\"killed\": {s.killed}, \"killedByVectorOnly\": {s.byVector}, " ++
  (if s.byTest > 0 then s!"\"killedByTestOnly\": {s.byTest}, " else "") ++
  s!"\"likelyEquivalent\": {s.equivalent}, \"survived\": {s.survived}, \"stillborn\": {s.stillborn} }"

/-- `killed / (killed + not killed by a law)` in percent, one decimal; `-` with no mutant
that changes behaviour. -/
def percent (num den : Nat) : String :=
  if den == 0 then "-" else
    let t := (num * 1000 + den / 2) / den
    s!"{t / 10}.{t % 10}%"

/-- `clever spec-mutate F.clv [--fn NAME] [--max 200] [--n 300] [--seed S] [--fuel N]
[--vectors E | --no-vectors] [--all] [-o R.json]`. Survivors are always listed; `--all`
also lists the mutants only a vector caught, the likely equivalent ones and the stillborn
ones. Exit 5 if a mutant survived the laws and the vectors. -/
def cmdMutate (file : String) (only : Option String) (max n seed fuel : Nat)
    (vectorFile : Option String) (noVectors all_ : Bool) (out : Option String) : IO UInt32 := do
  let src ← try Driver.loadSource file catch e => IO.eprintln s!"clever: cannot read {file}: {e}"; return 2
  -- with its in-source tests lowered (they kill mutants; they are never mutated)
  let (ast, tests) ← match (do Syntax.Tests.lower (← Driver.parseResolved src (keepTests := true)).1) with
    | .ok a => pure a
    | .error e => IO.eprintln (Driver.formatError file e); return 1
  -- every call runs on a small instruction budget (`--fuel`): a mutant that loops far
  -- longer than the original counts as behaving differently
  let base ← match elabChecked ast >>= (Harness.build · (fuel := fuel)) with
    | .ok h => pure h
    | .error e => IO.eprintln (Driver.formatError file e); return 1
  if let some f := only then
    unless (base.source.findFunc? f).isSome do
      IO.eprintln s!"clever spec-mutate: {file} has no function named `{f}`"
      return 2
  -- laws that hold on the program as written
  let mut laws := #[]
  for lc in base.cases do
    let r := base.testLaw lc n seed
    if r.status == "ok" then
      let inputs := if lc.params.isEmpty then [[]] else base.gen.inputs (lc.params.map (·.ty)) n seed
      laws := laws.push (lc, inputs)
    else
      IO.eprintln s!"note: law {lc.name} is not used ({r.status} on the unmutated program: {r.why})"
  -- vectors the program satisfies
  let vpath := vectorFile.getD (Driver.stripSourceExt file ++ ".expect")
  let mut vectors : List Vector := []
  if !noVectors && (vectorFile.isSome || (← System.FilePath.pathExists vpath)) then
    let text ← try IO.FS.readFile vpath
      catch e => IO.eprintln s!"clever: cannot read {vpath}: {e}"; return 2
    let all := parseVectors text
    vectors := all.filter fun v => base.runVector v == some v.want
    unless vectors.length == all.length do
      IO.eprintln s!"note: {all.length - vectors.length} of {all.length} vectors in {vpath} do not hold on the unmutated program and are not used"
  -- tests that pass on the program as written
  let mut okTests := #[]
  for t in tests do
    let r := base.runTest src t n seed
    if r.status == "ok" then okTests := okTests.push t
    else IO.eprintln s!"note: test \"{t.name}\" is not used ({r.status} on the unmutated program)"
  let c : Campaign := { ast, base, laws := laws.toList, vectors, tests := okTests.toList, n, seed }
  let funs := ast.decls.filterMap fun
    | .func d => if only.all (· == d.name) && !Syntax.Tests.isTestFn d.name then some d else none
    | _ => none
  let all := (funs.flatMap fun d => (mutFun d).map fun (ch, d') => (d, ch, d')).toArray
  let chosen := sample all max seed
  let mut results : Array MutantResult := #[]
  for (d, ch, d') in chosen do
    results := results.push { fn := d.name, change := ch, fate := c.classify d.name d' }
  -- report
  let mut scores : List FnScore := []
  for d in funs do
    let rs := results.filter (·.fn == d.name)
    if rs.isEmpty then continue
    let s := rs.foldl (fun s r => s.add r.fate) ({ name := d.name, line := d.pos.line } : FnScore)
    scores := scores ++ [s]
    IO.println s!"function {d.name}  ({file}:{d.pos.line})"
    IO.println (s!"  mutants {s.mutants}: killed {s.killed}, killed by a vector only {s.byVector}, " ++
      (if tests.isEmpty then "" else s!"killed by a test only {s.byTest}, ") ++
      s!"likely equivalent {s.equivalent}, survived {s.survived}, stillborn {s.stillborn}")
    for r in rs do
      match r.fate with
      | .survived input o m =>
        IO.println s!"  SURVIVED {r.change.pos}  {r.change.text}"
        IO.println (if o.isEmpty then s!"    {input}"
          else s!"    differs on: {input}\n    original: {o}\n    mutant:   {m}")
      | .killedByTest name =>
        if all_ then IO.println s!"  test     {r.change.pos}  {r.change.text}   (no law fails; caught by test \"{name}\")"
      | .killedByVector call =>
        if all_ then
          let call := if call.length > 60 then (call.take 57).toString ++ "..." else call
          IO.println s!"  vector   {r.change.pos}  {r.change.text}   (no law fails; caught by `{call}`)"
      | .equivalent =>
        if all_ then IO.println s!"  equiv?   {r.change.pos}  {r.change.text}"
      | .stillborn why =>
        if all_ then IO.println s!"  stillborn {r.change.pos}  {r.change.text}   ({why})"
      | _ => pure ()
  let tot := scores.foldl (fun (t : FnScore) s =>
    { t with mutants := t.mutants + s.mutants, killed := t.killed + s.killed,
             byVector := t.byVector + s.byVector, byTest := t.byTest + s.byTest, equivalent := t.equivalent + s.equivalent,
             survived := t.survived + s.survived, stillborn := t.stillborn + s.stillborn })
    ({ name := "total", line := 0 } : FnScore)
  let changing := tot.killed + tot.byVector + tot.byTest + tot.survived
  IO.println (s!"total: {tot.mutants} mutants" ++
    (if all.size > chosen.size then s!" (sampled from {all.size})" else "") ++
    s!": killed {tot.killed}, killed by a vector only {tot.byVector}, " ++
    (if tests.isEmpty then "" else s!"killed by a test only {tot.byTest}, ") ++
    s!"likely equivalent {tot.equivalent}, survived {tot.survived}, stillborn {tot.stillborn}")
  IO.println (s!"score: laws kill {tot.killed} of {changing} behaviour-changing mutants " ++
    s!"({percent tot.killed changing}); laws and {if tests.isEmpty then "" else "tests and "}vectors {tot.killed + tot.byVector + tot.byTest} of {changing} " ++
    s!"({percent (tot.killed + tot.byVector + tot.byTest) changing})")
  IO.println s!"       {laws.size} laws, {if tests.isEmpty then "" else s!"{c.tests.length} tests, "}{vectors.length} vectors, {n} random inputs per law, seed {seed} (tested, not proven)"
  if let some path := out then
    let survivors := results.toList.filterMap fun r => match r.fate with
      | .survived input o m => some (r, "survived", input, o, m)
      | .killedByVector call => some (r, "vector", call, "", "")
      | _ => none
    let sj := survivors.map fun (r, kind, input, o, m) =>
      s!"\{ \"function\": {jsonStr r.fn}, \"fate\": {jsonStr kind}, \"line\": {r.change.pos.line}, " ++
      s!"\"col\": {r.change.pos.col}, \"change\": {jsonStr r.change.text}, \"input\": {jsonStr input}, " ++
      s!"\"original\": {jsonStr o}, \"mutant\": {jsonStr m} }"
    IO.FS.writeFile path
      (s!"\{ \"source\": {jsonStr file}, \"seed\": {seed}, \"n\": {n}, \"max\": {max}, " ++
       s!"\"enumerated\": {all.size}, \"laws\": {laws.size}, \"vectors\": {vectors.length},\n" ++
       "  \"functions\": [\n    " ++ ",\n    ".intercalate (scores.map (·.json)) ++ " ],\n" ++
       "  \"unpinned\": [\n    " ++ ",\n    ".intercalate sj ++ " ] }\n")
    IO.println s!"wrote {path}"
  return (if tot.survived > 0 then 5 else 0)

end Clever.Tools
