import Clever.Syntax.AST

/-!
# Clever.Syntax.Tests — in-source tests (SPEC-v3 §8.11)

`test "name" [(params)] { body }` sits next to the code it checks and sees what that file
sees (`private` and `internal` names included). The parser carries it as a `law` with `test`
set, so package resolution renames its body like any other declaration of the file; after
resolution it is either dropped (`strip`: every build, `clever check`, the lock, the gate,
`clever prove`) or lowered (`lower`: `clever test`, `clever spec-mutate`).

**Checks.** Inside a test body, as statements:

* `check(c)` — `c` must be `true`;
* `checkEq(got, want)` / `checkNe(a, b)` — `==` / `!=` must hold;
* `checkTrap(e)` / `checkTrap("reason", e)` — evaluating `e` must trap (with a trap reason
  containing `reason`). Only a statement of the test's own block (it ends the run there).

**Lowering.** A test becomes `clvtest__k(params): U32`, its body with each check `j` turned
into `if (!(c)) { return j + 1 }`, returning `0` at the end (a pass); a trap of the body is a
failure. For a failed check `j` at the top of the body, the probe `clvtest__k__j(params)` runs
the statements before it (checks left out) and returns the two sides `(got, want)` (or the
operands of a comparison in `check`), so the report shows both values as the interpreter
renders them, with no `Show` and no `String`. A `checkTrap` is run as its own probe, which
must trap. The functions exist only in the program `clever test` builds; their bodies are
checked like a law's claim for secrets (`Core.Secrecy`, lenient), so a test compares
`Secret` values without `declassify`.

Owner: tooling.
-/

namespace Clever.Syntax.Tests

/-- The prefix of the functions a test lowers to. -/
def fnPrefix : String := "clvtest__"

def isTestFn (n : String) : Bool := n.startsWith fnPrefix

def isTest : Decl → Bool
  | .law l => l.test
  | _ => false

/-- The program without its tests (every build). -/
def strip (p : Program) : Program := { p with decls := p.decls.filter (!isTest ·) }

/-- One check of a test. -/
structure Check where
  /-- What the lowered function returns when it fails (`index + 1`). -/
  code   : Nat
  kind   : String
  pos    : Pos
  /-- The probe: `(got, want)` for `checkEq`/`checkNe`/a comparison in `check`; for
  `checkTrap`, the function that must trap. -/
  probe  : Option String := none
  reason : Option String := none
  deriving Inhabited, Repr

/-- One test, lowered. -/
structure TestCase where
  name   : String
  fn     : String
  pos    : Pos
  params : List Param
  checks : List Check
  deriving Inhabited

def checkNames : List String := ["check", "checkEq", "checkNe", "checkTrap"]

/-- `check..(args)` as a statement: its name, position and positional arguments. `own`: the
check names the program declares itself (calls of those are calls). -/
def asCheckOf (own : List String) : Stmt → Option (String × Pos × List Expr)
  | .expr _ (.call p fn args) =>
    if checkNames.contains fn && !own.contains fn then some (fn, p, args.map fun (.mk _ _ v _) => v) else none
  | _ => none

private def bytesText (bs : List Nat) : String :=
  (String.fromUTF8? (ByteArray.mk (bs.map (·.toUInt8)).toArray)).getD ""

/-- The two sides a failed check shows. -/
def sides (fn : String) (args : List Expr) : Option (Expr × Expr) :=
  match fn, args with
  | "checkEq", [a, b] | "checkNe", [a, b] => some (a, b)
  | "check", [.binary _ op a b] =>
    if [BinOp.eq, .ne, .lt, .le, .gt, .ge].contains op then some (a, b) else none
  | _, _ => none

/-- The condition under which check `fn(args)` fails. -/
def failsWhen (p : Pos) (fn : String) (args : List Expr) : Except String Expr :=
  match fn, args with
  | "check", [c] => pure (.unary p .not c)
  | "checkEq", [a, b] => pure (.binary p .ne a b)
  | "checkNe", [a, b] => pure (.binary p .eq a b)
  | "check", _ => throw (p.errorAt "`check` takes one `Bool`: `check(cond)`")
  | _, _ => throw (p.errorAt s!"`{fn}` takes two values: `{fn}(got, want)`")

mutual
/-- The statements with every check left out (a probe's prefix). -/
partial def dropChecks (own : List String) (ss : List Stmt) : List Stmt :=
  ss.filterMap fun s => if (asCheckOf own s).isSome then none else some (dropIn own s)

partial def dropIn (own : List String) : Stmt → Stmt
  | .forRange p v t lo hi b => .forRange p v t lo hi (dropChecks own b)
  | .lanesFor p fp v t lo hi b => .lanesFor p fp v t lo hi (dropChecks own b)
  | .whileLoop p c m b => .whileLoop p c m (dropChecks own b)
  | .forIn p vs e b => .forIn p vs e (dropChecks own b)
  | .forChunks p m i srcs b => .forChunks p m i srcs (dropChecks own b)
  | .expr p e => .expr p (dropE own e)
  | s => s

partial def dropE (own : List String) : Expr → Expr
  | .block p ss => .block p (dropChecks own ss)
  | .ifE p c t e => .ifE p c (dropE own t) (e.map (dropE own))
  | e => e
end

/-- State of a lowering: the next code, the checks so far. -/
structure St where
  /-- The check names the program declares as its own functions: calls, not checks. -/
  own    : List String := []
  next   : Nat := 0
  checks : Array Check := #[]

abbrev M := StateT St (Except String)

mutual
/-- The statements with each check turned into an early `return code`; `top`: the test's
own block, where a probe can stop. -/
partial def lowerStmts (fnName : String) (params : List Param) (top : Bool) (ss : List Stmt)
    (done : List Stmt := []) : M (List Stmt × List FunDecl) := do
  match ss with
  | [] => return ([], [])
  | s :: rest =>
    let own := (← get).own
    let (mine, probes) ← match asCheckOf own s with
      | some (fn, p, args) =>
        let st ← get
        let code := st.next + 1
        let probeName := s!"{fnName}__{code}"
        if fn == "checkTrap" then
          unless top do throw (p.errorAt "`checkTrap` is a statement of the test's own block (it ends the run)")
          let (reason, e) ← match args with
            | [e] => pure (none, e)
            | [.strLit _ [bs] [], e] => pure (some (bytesText bs), e)
            | _ => throw (p.errorAt "`checkTrap(expr)` or `checkTrap(\"reason\", expr)`")
          let probe : FunDecl := { pos := p, name := probeName, params, ret := none,
                                   body := .expr (.block p (dropChecks own done ++ [.expr p e])) }
          let c : Check := { code := code, kind := fn, pos := p, probe := some probeName, reason := reason }
          set { st with next := code, checks := st.checks.push c }
          pure ([], [probe])
        else
          let cond ← failsWhen p fn args
          let probes : List FunDecl := match top, sides fn args with
            | true, some (a, b) =>
              [{ pos := p, name := probeName, params, ret := none,
                 body := .expr (.block p (dropChecks own done ++ [.expr p (.tuple p [a, b])])) }]
            | _, _ => []
          let c : Check := { code := code, kind := fn, pos := p, probe := probes.head?.map (·.name) }
          set { st with next := code, checks := st.checks.push c }
          let ret : Stmt := .ret p (some (.intLit p code (some .u32)))
          pure ([.expr p (.ifE p cond (.block p [ret]) none)], probes)
      | none =>
        let s' ← lowerIn fnName params s
        pure ([s'], [])
    let (rest', more) ← lowerStmts fnName params top rest (done ++ [s])
    return (mine ++ rest', probes ++ more)

partial def lowerIn (fnName : String) (params : List Param) : Stmt → M Stmt
  | .forRange p v t lo hi b => do return .forRange p v t lo hi (← lowerStmts fnName params false b).1
  | .lanesFor p fp v t lo hi b => do return .lanesFor p fp v t lo hi (← lowerStmts fnName params false b).1
  | .whileLoop p c m b => do return .whileLoop p c m (← lowerStmts fnName params false b).1
  | .forIn p vs e b => do return .forIn p vs e (← lowerStmts fnName params false b).1
  | .forChunks p m i srcs b => do return .forChunks p m i srcs (← lowerStmts fnName params false b).1
  | .expr p e => do return .expr p (← lowerE fnName params e)
  | s => pure s

partial def lowerE (fnName : String) (params : List Param) : Expr → M Expr
  | .block p ss => do return .block p (← lowerStmts fnName params false ss).1
  | .ifE p c t e => do
    let t' ← lowerE fnName params t
    let e' ← match e with
      | some x => some <$> lowerE fnName params x
      | none => pure none
    return .ifE p c t' e'
  | e => pure e
end

/-- The program with its tests lowered to functions, and the tests (in source order). Two
tests of one name are an error. -/
def lower (p : Program) : Except String (Program × List TestCase) := do
  let mut out : Array Decl := #[]
  let mut cases : Array TestCase := #[]
  let mut k := 0
  let own := checkNames.filter fun n => p.decls.any fun
    | .func f => f.name == n
    | _ => false
  for d in p.decls do
    match d with
    | .law l =>
      if !l.test then out := out.push d; continue
      if let some c := cases.find? (·.name == l.name) then
        throw (l.pos.errorAt s!"two tests are named \"{l.name}\" (the other at line {c.pos.line})")
      let fnName := fnPrefix ++ toString k
      k := k + 1
      let ss := match l.claim with
        | .block _ ss => ss
        | e => [.expr e.pos e]
      let ((body, probes), st) ← (lowerStmts fnName l.params true ss).run { own }
      let u32 : TypeExpr := .named l.pos "U32"
      let main : FunDecl := { pos := l.pos, name := fnName, params := l.params, ret := some u32,
                              body := .block l.pos (body ++ [.expr l.pos (.intLit l.pos 0 (some .u32))]) }
      out := out.push (.func main)
      for pr in probes do out := out.push (.func pr)
      cases := cases.push { name := l.name, fn := fnName, pos := l.pos, params := l.params,
                            checks := st.checks.toList }
    | d => out := out.push d
  return ({ p with decls := out.toList }, cases.toList)

end Clever.Syntax.Tests
