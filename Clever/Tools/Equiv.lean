import Clever.Tools.Test
import Clever.Tools.Proc
import Clever.Proof.Prove

/-!
# Clever.Tools.Equiv — `clever equiv F.clv f g` (SPEC-v1 §11.3)

Do two functions with the same signature behave the same? Three answers:

1. **counterexample** (exit 4). Both run in the reference interpreter on the inputs of
   `clever test`; results, `&mut` outputs and trap / no trap must agree.
2. **proven** (exit 0). The Lean model is emitted with
   `theorem clever_equiv : ∀ args, f args = g args` (a function that can trap is an
   `Except` value, so the theorem covers traps and their reasons) and a portfolio of
   tactics is tried, each in its own Lean process with a time limit, at most four at a
   time. The kernel-only tactics come first; a proof that needs `bv_decide` is reported as
   native (the Lean compiler is then trusted, §11.4). If `bv_decide` answers with an
   assignment, it is run in the interpreter and reported as a counterexample when the
   functions really differ on it.
3. **unknown** (exit 6): the inputs agree and no tactic closed the goal.

The proof is about the model; that the model means what the interpreter does is tested,
not proven (§1.2). Functions with slice parameters are only tested (§11.3).

Owner: tooling.
-/

namespace Clever.Tools

open Clever.Core (Value Func Param)
open Clever.Backend

/-- One tactic of the portfolio. -/
structure Attempt where
  label  : String
  /-- Lines of the tactic block. -/
  tactic : List String
  deriving Inhabited

/-- The portfolio for `f` and `g` (Lean names), given the model names of every function
they reach (`funs`, callers first), of the scalar constants those read (`consts`) and the
binders to introduce. -/
def portfolio (f g : String) (funs consts binders : List String) : List Attempt :=
  let intro := if binders.isEmpty then [] else ["intro " ++ " ".intercalate binders]
  let fg := if f == g then f else s!"{f} {g}"
  let widths := [8, 16, 32, 64, 128]
  let ops := widths.flatMap fun w =>
    ["addC", "subC", "mulC", "divC", "remC", "shlC", "shrC"].map fun o => s!"U{w}.{o}"
  -- unfold the functions (callees appear as their callers are unfolded), then the checked
  -- operators, then split every `if` and push the results through the `Except` binds
  let unfoldAll := (funs ++ funs ++ funs).map (s!"try unfold {·}") ++
    [s!"try simp only [{", ".intercalate ops}]", "try dsimp only",
     "repeat' (first | split | rw [except_ok_bind] | rw [except_error_bind] | rw [except_pure_ok])",
     "all_goals (try simp only [Except.ok.injEq, Except.error.injEq, reduceCtorEq, " ++
       "decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true, ge_iff_le, gt_iff_lt, " ++
       "not_true_eq_false, not_false_eq_true" ++ String.join (consts.map (", " ++ ·)) ++ "] at *)"]
  let nat := "simp only [" ++ ", ".intercalate ([8, 16, 32, 64].map fun w =>
      s!"← UInt{w}.toNat_inj, UInt{w}.lt_iff_toNat_lt, UInt{w}.le_iff_toNat_le, " ++
      s!"UInt{w}.toNat_sub, UInt{w}.toNat_add, UInt{w}.toNat_ofNat, UInt{w}.toNat_toBitVec") ++
    ", BitVec.uaddOverflow, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.not_le, Nat.not_lt, " ++
    "Nat.reducePow, Nat.reduceMod, decide_eq_true_eq, decide_eq_false_iff_not] at *"
  let split (finish : String) := intro ++ unfoldAll ++
    [s!"all_goals (first | with_reducible rfl | {finish})"]
  [ { label := "decide", tactic := ["decide"] },
    { label := s!"simp [{f}, {g}]", tactic := intro ++ [s!"simp [{f}, {g}]"] },
    { label := "unfold; split; omega", tactic := split s!"omega | ({nat}; omega)" },
    { label := "unfold; split; grind", tactic := split "grind" },
    { label := s!"unfold {fg}; simp; omega", tactic := intro ++ [s!"unfold {fg}", "simp", "omega"] },
    { label := s!"unfold {fg}; grind", tactic := intro ++ [s!"unfold {fg}", "grind"] },
    { label := "unfold; split; bv_decide", tactic := split "bv_decide" },
    { label := s!"unfold {fg}; bv_decide", tactic := intro ++ [s!"unfold {fg}", "bv_decide"] } ]

/-- The axioms `#print axioms` reported for `thm` in Lean's output; `none` if it did not. -/
def axiomsIn (out thm : String) : Option (List String) :=
  if (out.splitOn s!"'{thm}' does not depend on any axioms").length > 1 then some []
  else match out.splitOn s!"'{thm}' depends on axioms: [" with
    | _ :: rest :: _ =>
      some ((((rest.splitOn "]").headD "").split fun c => c == ',' || c.isWhitespace).toList.map
        (·.toString) |>.filter (· != ""))
    | _ => none

/-- Is this one of the axioms a native `bv_decide` / `native_decide` proof rests on? -/
def isNativeAxiom (a : String) : Bool :=
  Proof.nativeAxioms.contains a || (a.splitOn "._native.").length > 1

/-- The assignment `bv_decide` prints with "The prover found a counterexample". -/
def bvAssignment (out : String) : List (String × String) :=
  match out.splitOn "consider the following assignment:" with
  | _ :: rest :: _ =>
    ((rest.splitOn "\n").drop 1).takeWhile (fun l => (l.splitOn " = ").length == 2) |>.map fun l =>
      match l.splitOn " = " with
      | [x, v] => (x.trimAscii.toString, v.trimAscii.toString)
      | _ => ("", "")
  | _ => []

private def outcomeOf (r : Except String Flow.Interp.RunResult) : String :=
  match r with
  | .ok r => r.render.replace "\n" "; "
  | .error e => s!"error: {e}"

/-- Do two runs agree in what a caller can observe: trap or not, the value, the `&mut`
outputs (by position; the parameter names may differ)? -/
private def agree (a b : Flow.Interp.RunResult) : Bool :=
  match a.outcome, b.outcome with
  | .error _, .error _ => true
  | .ok x, .ok y => x == y && a.mutated.map (·.2) == b.mutated.map (·.2)
  | _, _ => false

/-- `clever equiv F.clv f g [--n 10000] [--seed S] [--timeout 60]`. -/
def cmdEquiv (file fName gName : String) (n seed timeout : Nat) : IO UInt32 := do
  let src ← try Driver.loadSource file catch e => IO.eprintln s!"clever: cannot read {file}: {e}"; return 2
  let core ← match Driver.frontend src with
    | .ok c => pure c
    | .error e => IO.eprintln (Driver.formatError file e); return 1
  let some f := core.findFunc? fName
    | IO.eprintln s!"clever equiv: {file} has no function named `{fName}`"; return 2
  let some g := core.findFunc? gName
    | IO.eprintln s!"clever equiv: {file} has no function named `{gName}`"; return 2
  if f.isExtern || g.isExtern then
    IO.eprintln "clever equiv: an extern function has no body to compare"; return 2
  unless f.ret == g.ret && f.params.map (fun p => (p.ty, p.mode)) == g.params.map (fun p => (p.ty, p.mode)) do
    IO.eprintln s!"clever equiv: `{fName}` and `{gName}` have different signatures"
    return 2
  -- a call that needs more than this many instructions is skipped, not compared
  let h ← match Harness.build core (fuel := 5000000) with
    | .ok h => pure h
    | .error e => IO.eprintln (Driver.formatError file e); return 1
  if let some p := f.params.find? fun p => !h.gen.canGen p.ty then
    IO.eprintln s!"clever equiv: no generator for parameter `{p.name}: {p.ty}`"; return 2
  -- 1. test
  let differ (args : List Value) : Bool :=
    match h.call fName args, h.call gName args with
    | .ok a, .ok b => !agree a b
    | _, _ => false
  let report (args : List Value) : IO UInt32 := do
    IO.println s!"counterexample: {fName} and {gName} differ"
    for (p, a) in f.params.zip args do IO.println s!"  {p.name} = {a.render}"
    IO.println s!"  {fName}: {outcomeOf (h.call fName args)}"
    IO.println s!"  {gName}: {outcomeOf (h.call gName args)}"
    return 4
  let inputs := if f.params.isEmpty then [[]] else h.gen.inputs (f.params.map (·.ty)) n seed
  let mut tested := 0
  let mut skipped := 0
  for args in inputs do
    match h.call fName args, h.call gName args with
    | .error e, _ | _, .error e =>
      unless (e.splitOn "out of fuel").length > 1 do
        IO.eprintln s!"clever equiv: cannot run the functions: {e}"; return 2
      skipped := skipped + 1
      -- inputs that run this long are not what random testing can cover: stop paying for them
      if skipped ≥ 16 then break
    | .ok a, .ok b =>
      unless agree a b do return ← report (shrink differ args)
      tested := tested + 1
  let agreeText := s!"{tested} inputs agree" ++
    (if skipped > 0 then s!" ({if skipped ≥ 16 then "testing stopped after " else ""}{skipped} inputs skipped: over the instruction budget)" else "")
  if f.params.any (·.ty.isSlice) then
    IO.println s!"unknown: {agreeText}; functions with slice parameters are not sent to Lean"
    return 6
  -- 2. prove
  let model ← match LeanModel.modelParts core Proof.modelName, LeanModel.buildEnv (LeanModel.modelProgram core) Proof.modelName with
    | .ok m, .ok (env, _) => pure (m, env)
    | .error e, _ | _, .error e => IO.eprintln s!"clever equiv: {e}"; return 1
  let (parts, env) := model
  let some sf := env.sig? fName | IO.eprintln "clever equiv: internal error (signature)"; return 1
  let some sg := env.sig? gName | IO.eprintln "clever equiv: internal error (signature)"; return 1
  let names := LeanModel.localNames env (f.params.map (·.name))
  let binders := f.params.map fun p => (names.lookup p.name).getD p.name
  let call (s : LeanModel.FnSig) := if binders.isEmpty then s.lname
    else s!"({s.lname} {" ".intercalate binders})"
  -- a function that cannot trap is a plain value in the model: lift it when the other can
  let side (s other : LeanModel.FnSig) :=
    if !s.mayTrap && other.mayTrap then s!"(Except.ok {call s} : Except Trap _)" else call s
  let bs := LeanModel.binderStr env names f.params
  let stmt := (if bs.isEmpty then "" else s!"∀ {bs}, ") ++ s!"{side sf sg} = {side sg sf}"
  let reach := core.reach [fName, gName]
  let funs := reach.filterMap fun n => (env.sig? n).map (·.lname)
  let consts := (core.constsOf [] reach).filterMap fun c =>
    match core.findConst? c with
    | some d => if d.ty.isUInt || d.ty.isBool then some (env.gname c) else none
    | none => none
  let attempts := (portfolio sf.lname sg.lname funs consts binders).toArray
  -- no Lean, no verdict: say so instead of answering `unknown`
  let lean ← try
      let _ ← Proof.leanVersion
      Proof.leanBinary
    catch e =>
      IO.eprintln s!"clever equiv: {agreeText}, but Lean cannot be run for the proof step (install it with elan, or set CLEVER_LEAN): {e}"
      return 2
  let dir ← IO.FS.createTempDir
  let thm := "clever_equiv"
  for i in [0:attempts.size] do
    let tail := s!"/-! ## `clever equiv {fName} {gName}` -/\n\ntheorem {thm} : {stmt} := by\n" ++
      "\n".intercalate (attempts[i]!.tactic.map ("  " ++ ·)) ++
      s!"\n\n#print axioms {thm}\n\nend {Proof.modelName}\n"
    let text := ({ parts with laws := [], tail } : LeanModel.ModelParts).render
    IO.FS.writeFile (dir / s!"T{i}.lean") text
  -- the verdict of attempt `i`: its axioms if Lean accepted the theorem without `sorry`
  let verdict (i : Nat) (e : JobEnd) : IO (Option (List String)) := do
    if e != .exited 0 then return none
    let out ← try IO.FS.readFile (dir / s!"T{i}.out") catch _ => pure ""
    if (out.splitOn "error").length > 1 then return none
    match axiomsIn out s!"{Proof.modelName}.{thm}" with
    | some axs => pure (if axs.contains "sorryAx" then none else some axs)
    | none => pure none
  let mut proof : Option (String × List String) := none
  let mut bvCex : List (String × String) := []
  let mut timeouts := 0
  let mut next := 0
  while proof.isNone && next < attempts.size do
    let batch := (List.range (min 4 (attempts.size - next))).map (· + next)
    let jobs := batch.toArray.map fun i =>
      ({ cmd := lean, args := #[s!"T{i}.lean"], cwd := some dir, out := dir / s!"T{i}.out" } : Job)
    -- stop the batch once an attempt has succeeded and every earlier one has finished
    let stop (done : Array (Option JobEnd)) : IO Bool := do
      for k in [0:done.size] do
        match done[k]! with
        | none => return false
        | some e => if (← verdict batch[k]! e).isSome then return true
      return false
    let ends ← runAll jobs (timeout * 1000) stop
    for k in [0:ends.size] do
      let i := batch[k]!
      if ends[k]! == .timedOut then timeouts := timeouts + 1
      if proof.isNone then
        if let some axs ← verdict i ends[k]! then proof := some (attempts[i]!.label, axs)
      if bvCex.isEmpty then
        bvCex := bvAssignment (← try IO.FS.readFile (dir / s!"T{i}.out") catch _ => pure "")
    next := next + batch.length
  IO.FS.removeDirAll dir
  match proof with
  | some (label, axs) =>
    let native := axs.any isNativeAxiom
    IO.println (s!"proven by {label}" ++
      (if native then " (native: the Lean compiler is trusted)" else "") ++
      s!"  [axioms: {if axs.isEmpty then "none" else ", ".intercalate axs}]")
    IO.println s!"  {agreeText}; the theorem is about the Lean model: {stmt}"
    return 0
  | none =>
    -- an assignment from the SAT solver is only a candidate: run it
    let cand := f.params.mapM fun p => do
      let lname ← names.lookup p.name
      let v ← bvCex.lookup lname
      (Driver.parseValue core.recordEnv p.ty v).toOption
    if let some args := cand then
      if differ args then return ← report args
    IO.println (s!"unknown: {agreeText}, no tactic closed the goal" ++
      (if timeouts > 0 then s!" ({timeouts} of {attempts.size} timed out after {timeout} s)" else ""))
    return 6

end Clever.Tools
