import Clever.Tools.Mutate
import Clever.Tools.Proc
import Clever.Tools.Laws
import Clever.Tools.ProveRun
import Clever.Tools.SourceMap
import Clever.Hash.Canon
import Clever.Trust.Json

/-!
# Clever.Tools.ProveMutate — `clever mutate` (SPEC-v1 §11.2)

`clever spec-mutate` asks whether the laws, *tested*, would notice a wrong implementation.
This asks whether the laws, *proved*, do: the mutants are the same (`Tools/Mutate.lean`), and
a mutant is decided by proving the laws of the mutated program again, with the same prover
(`Tools/ProveRun.lean`).

**Scope.** The functions of the entry file (not of its dependencies, the prelude or `impl`
members) that a law proven on the unmutated program reaches. Laws that are not proven there
are excluded and listed, and so is every function no proven law reaches.

**What a mutant can come to.**

* *stillborn*: the mutant does not compile.
* *equivalent*: the mutated program is the same Core, or the function is proved equal to
  the original for every argument (the same result, a trap on the same arguments): both
  translated to kernel terms, the difference refuted by the solver and the refutation
  checked by Clever's kernel. Functions outside the word fragment are never called
  equivalent.
* *killed, disproved*: an input (found by the generators of `clever test`, or by the solver
  and checked by evaluating the claim) makes a law of the mutant false.
* *killed, proof no longer holds*: the proof of some law does not check on the mutant, no
  counterexample was found, and `bv` does not prove the law either. The specification with
  its proof noticed the change; that the law is false is not known.
* *survived*: every law is still proven. A law whose proof breaks while `bv` proves its
  claim on the mutant still holds, and does not kill.
* *timeout* / *undecided*: the time limit, a step budget or a crash; not a kill.

Before the proofs a mutant is run on the inputs of `clever test`, which disproves most
mutants cheaply. A proof runs in a child process (`--worker`), which is killed with everything it
started when the time is up; a child that dies decides nothing.

**Slicing.** Only the laws whose statement, or a function it reaches, has another content hash
(`Hash.hashProgram`) in the mutant are proved again, with the laws their proofs name. The
slice is first proved on the unmutated program; if a law of it is not proven there, the
whole program is proved instead, so a mutant is never killed by the slicing.

Owner: tooling.
-/

namespace Clever.Tools

open Clever.Syntax (FunDecl)
open Clever.Proof (Entry)
open Lean (Json)

/-! ## Programs and mutants -/

/-- One mutant: the function as written, the change, and the changed function. -/
structure MutSite where
  decl   : FunDecl
  change : Change
  decl'  : FunDecl
  deriving Inhabited

/-- What a run works on. -/
structure MutProgram where
  file  : String
  src   : String
  files : List SrcFile
  core  : Core.Program
  /-- The functions of the entry file that can be mutated. -/
  funs  : List FunDecl
  /-- The other functions of the entry file, with why they are left out. -/
  left  : List (FunDecl × String)
  /-- `impl` and module members, which the mutator does not enter. -/
  members : Nat

/-- Parse and check a program's text with `d` of the parsed program replaced by `d'`
(`Driver.frontend` with that one change). -/
def frontendMutant (d d' : FunDecl) (text : String) : Except String Core.Program :=
  (do
    let (ast, r?) ← Driver.parseResolved text
    let swap : Syntax.Decl → Syntax.Decl
      | .func x => if x.name == d.name && x.pos == d.pos then .func d' else .func x
      | x => x
    let ast : Syntax.Program := { ast with decls := ast.decls.map swap }
    Driver.sealPackages text (← Driver.checkAst ast) r?).mapError (Pkg.relocate text)

def loadMutProgram (file src : String) : Except String MutProgram := do
  let core ← Driver.frontend src
  let decls ← if Pkg.isCombined src then pure (← Pkg.resolve src).prog.decls
    else pure (← Syntax.Parser.parseProgram src).decls
  let files := sourceFiles file src
  let entryLines := ((files.find? (·.isEntry)).map (·.lines)).getD 0
  let mut funs := #[]
  let mut left := #[]
  let mut members := 0
  for d in decls do
    unless d.pos.line ≥ 1 && d.pos.line ≤ entryLines do continue
    match d with
    | .func f =>
      if f.isExtern || (f.body matches .none) then left := left.push (f, "no body")
      else if f.isComptime || f.isMacro then left := left.push (f, "compile time only")
      else if (mutFun f).isEmpty then left := left.push (f, "nothing to change")
      else funs := funs.push f
    | .impl i => members := members + i.methods.length
    | .module _ _ _ ds => members := members + (ds.filter (· matches .func _)).length
    | _ => pure ()
  return { file, src, files, core, funs := funs.toList, left := left.toList, members }

def MutProgram.sites (p : MutProgram) (only : Option String) : Array MutSite :=
  ((p.funs.filter fun d => only.all (· == d.name)).flatMap fun d =>
    (mutFun d).map fun (change, decl') => { decl := d, change, decl' }).toArray

/-- `file:line:col` of a position of the program's text. -/
def MutProgram.at_ (p : MutProgram) (pos : Clever.Pos) : String :=
  match locate p.files pos with
  | some (f, q) => s!"{f.path}:{q.line}:{q.col}"
  | none => s!"{p.file}:{pos.line}:{pos.col}"

/-! ## Which laws a function is under -/

/-- The functions an entry's statement reaches. -/
def entryReach (p : Core.Program) (e : Entry) : List String :=
  match ensuresOf e, invariantOf e with
  | some (f, k), _ => p.reach [f] ++
      (((p.findFunc? f).bind (·.ensures[k]?)).map (p.reachFrom ·.claim)).getD []
  | _, some (f, k) => p.reach [f] ++
      (((p.findFunc? f).bind (·.loopInvs[k]?)).map (p.reachFrom ·.claim)).getD []
  | _, _ => ((p.findLaw? e.name).map fun l => p.reachFrom l.claim).getD []

/-- Is the Core function `n` the function `f` of the source, or an instance of it? -/
def isOf (p : Core.Program) (f n : String) : Bool :=
  n == f || (p.findFunc? n).any fun g => g.instOf.any (·.1 == f)

abbrev Hashes := Std.HashMap String (String × String)

def hashesOf (p : Core.Program) : Hashes :=
  (Hash.hashProgram p).foldl (fun m e => m.insert e.name (e.code, e.spec)) {}

/-- The laws among `es` that the change from `base` to `core'` can affect: their statement,
or what it reaches, has another content hash, or they reach the mutated function. -/
def affected (base core' : Core.Program) (h h' : Hashes) (fn : String) (es : List Entry) : List Entry :=
  es.filter fun e =>
    let differs (n : String) : Bool := h.get? n != h'.get? n
    (match ensuresOf e, invariantOf e with
      | some (f, _), _ | _, some (f, _) => differs f
      | _, _ => differs e.name) ||
    (entryReach base e).any (isOf base fn) || (entryReach core' e).any (isOf core' fn)

/-! ## Slices -/

/-- The proof text of an entry: a law's, an `ensures` clause's, or an invariant's two. -/
def proofTexts (p : Core.Program) (e : Entry) : List String :=
  match invariantOf e with
  | some (f, k) => (((p.findFunc? f).bind (·.loopInvs[k]?)).map fun i =>
      [i.start, i.step].filterMap id).getD []
  | none => (Proof.proofTextOf p e).toList

/-- `p` with only the laws named in `keep` and those their proofs name, transitively (a name
occurring in the text is enough), and without the proofs of the other `ensures` clauses. -/
def slice (p : Core.Program) (keep : List String) : Core.Program := Id.run do
  let ens := p.funcs.flatMap fun f => (List.range f.ensures.length).map fun k =>
    (Core.ensuresName f.name k, s!"{f.name}.ensures_{k}", (f.ensures[k]?).bind (·.proof))
  let units : List (String × List String × List String) :=
    p.laws.map (fun l => (l.name, [l.name], l.proof.toList)) ++
    ens.map (fun (n, n', t) => (n, [n, n'], t.toList))
  let names (hay needle : String) : Bool := (hay.splitOn needle).length > 1
  let invTexts := p.funcs.flatMap fun f => f.loopInvs.flatMap fun i => [i.start, i.step].filterMap id
  let mut kept : List String := keep
  -- derived instances' laws are used without being named
  kept := kept ++ (p.laws.filter (·.name.contains '<')).map (·.name)
  let mut texts := invTexts ++ (units.filter (kept.contains ·.1)).flatMap (·.2.2)
  let mut more := true
  while more do
    more := false
    for (n, spelled, ts) in units do
      if !kept.contains n && texts.any (fun t => spelled.any (names t)) then
        kept := n :: kept
        texts := ts ++ texts
        more := true
  let ks := kept
  let cut (f : Core.Func) : Core.Func :=
    let ens := f.ensures.zipIdx.map fun (e, k) =>
      if ks.contains (Core.ensuresName f.name k) then e else { e with proof := none }
    { f with ensures := ens }
  return { p with laws := p.laws.filter (ks.contains ·.name), funcs := p.funcs.map cut }

/-! ## Outcomes -/

inductive Outcome where
  | stillborn (why : String)
  | equivalent (how : String)
  | disproved (law detail : String)
  | proofLost (law detail : String)
  | timeout (detail : String)
  | undecided (detail : String)
  /-- `differs`: an input that tells the mutant from the original, when one was found. -/
  | survived (differs : Option String)
  deriving Inhabited

def Outcome.tag : Outcome → String
  | .stillborn _ => "stillborn" | .equivalent _ => "equivalent"
  | .disproved .. => "killed-disproved" | .proofLost .. => "killed-proof"
  | .timeout _ => "timeout" | .undecided _ => "undecided" | .survived _ => "survived"

def Outcome.text : Outcome → String
  | .stillborn _ => "STILLBORN" | .equivalent _ => "EQUIVALENT"
  | .disproved .. => "KILLED (disproved)" | .proofLost .. => "KILLED (proof no longer holds)"
  | .timeout _ => "TIMEOUT" | .undecided _ => "UNDECIDED" | .survived _ => "SURVIVED"

def Outcome.law : Outcome → Option String
  | .disproved l _ | .proofLost l _ => some l
  | _ => none

def Outcome.detail : Outcome → String
  | .stillborn d | .equivalent d | .disproved _ d | .proofLost _ d | .timeout d | .undecided d => d
  | .survived d => d.getD ""

private def oneLine (s : String) : String :=
  let l := ((s.splitOn "\n").headD "").trimAscii.toString
  if l.length > 200 then (l.take 200).toString ++ "..." else l

/-- Did a proof stop for lack of time, steps or size, rather than at something false? -/
def ranOut (msg : String) : Bool :=
  ["timed out", "timeout", "too large for `bv`", "no proof within", "heartbeats", "deep recursion"].any
    fun s => (msg.splitOn s).length > 1

/-! ## The worker: one mutant, by proof -/

/-- The claim that two terms have the same value and trap on the same inputs. -/
def sameTerm : Kernel.FromCore.KT → Kernel.FromCore.KT → Option (Kernel.Tm .bool)
  | ⟨.bool, a⟩, ⟨.bool, b⟩ =>
    let (oa, ob) := (Kernel.FromCore.okTm a, Kernel.FromCore.okTm b)
    some (.band (.beq oa ob) (.bor (.bnot oa)
      (.beq (Kernel.FromCore.strip a) (Kernel.FromCore.strip b))))
  | ⟨.bv w, a⟩, ⟨.bv v, b⟩ =>
    if h : v = w then
      let b : Kernel.Tm (.bv w) := h ▸ b
      let (oa, ob) := (Kernel.FromCore.okTm a, Kernel.FromCore.okTm b)
      some (.band (.beq oa ob) (.bor (.bnot oa)
        (.cmp .eq (Kernel.FromCore.strip a) (Kernel.FromCore.strip b))))
    else none
  | _, _ => none

/-- `sameTerm` of every scalar of two values. -/
def sameValue (a b : Kernel.FromCore.KVal) : Option (Kernel.Tm .bool) := do
  guard (a.leaves.length == b.leaves.length)
  match ← (a.leaves.zip b.leaves).mapM fun (x, y) => sameTerm x y with
  | [] => none
  | t :: ts => pure (ts.foldl .band t)

inductive Same where
  /-- Equal on every input; the refutation of a difference was checked by the kernel. -/
  | proved
  /-- They differ on this input. -/
  | differ (inputs : String)
  | unknown

/-- Are the two versions of function `f` equal? (word kernel only) -/
def sameFunction (core core' : Core.Program) (f : String) (timeout : Nat) : IO Same := do
  match Kernel.FromCore.func core f, Kernel.FromCore.func core' f with
  | .ok (ps, some a), .ok (_, some b) =>
    let some claim := sameValue a b | return .unknown
    match ← Proof.Tactic.searchCex claim (Laws.widthsOf (Kernel.FromCore.scalarsOf ps)) timeout with
    | .none cert =>
      if (Kernel.checkLaw [] claim (.bv claim cert)).isOk then return .proved else return .unknown
    | .found vals => return .differ (Laws.inputsText ps vals)
    | _ => return .unknown
  | _, _ => return .unknown

/-- What a worker is asked. -/
structure MutJob where
  srcHash : String
  /-- The mutant's place in `MutProgram.sites none`. -/
  index   : Nat
  /-- The laws to decide it by. -/
  laws    : List String
  sliced  : Bool
  /-- Seconds for one solver question that only looks for a witness. -/
  bvTimeout : Nat

def MutJob.json (j : MutJob) : Json := .mkObj [
  ("src", .str j.srcHash), ("index", .num j.index), ("laws", .arr (j.laws.map Json.str).toArray),
  ("sliced", .bool j.sliced), ("bvTimeout", .num j.bvTimeout)]

def MutJob.ofJson (j : Json) : Except String MutJob := do
  pure { srcHash := ← j.getObjValAs? String "src", index := ← j.getObjValAs? Nat "index"
         laws := (← j.getObjValAs? (Array String) "laws").toList
         sliced := ← j.getObjValAs? Bool "sliced", bvTimeout := ← j.getObjValAs? Nat "bvTimeout" }

def Outcome.json (o : Outcome) : Json := .mkObj [
  ("outcome", .str o.tag), ("law", .str (o.law.getD "")), ("detail", .str o.detail)]

def Outcome.ofJson (j : Json) : Except String Outcome := do
  let d ← j.getObjValAs? String "detail"
  let l ← j.getObjValAs? String "law"
  match ← j.getObjValAs? String "outcome" with
  | "stillborn" => pure (.stillborn d)
  | "equivalent" => pure (.equivalent d)
  | "killed-disproved" => pure (.disproved l d)
  | "killed-proof" => pure (.proofLost l d)
  | "timeout" => pure (.timeout d)
  | "undecided" => pure (.undecided d)
  | "survived" => pure (.survived (if d.isEmpty then none else some d))
  | s => throw s!"unknown outcome {s}"

/-- What became of one law on the mutant. -/
inductive LawFate where
  | holds
  | disproved (inputs : String)
  | lost (msg : String)
  | ranOut (msg : String)

/-- Decide law `e` of the mutant `core'`, whose proof did not go through. -/
def whyNot (core' : Core.Program) (e : Entry) (timeout : Nat) : IO LawFate := do
  let searched ← match (if e.kind == "invariant" then (.error "" : Except String Kernel.FromCore.KLaw)
      else Proof.kernelLaw core' e) with
    | .error _ => pure LawFate.holds  -- not a claim over words: no search
    | .ok kl =>
      match ← Proof.Tactic.searchCex kl.claim (Laws.widthsOf kl.params) timeout with
      | .found vals =>
        let how := if Kernel.den (Proof.Tactic.envOf vals) kl.claim == none then "traps" else "is false"
        return .disproved (if kl.params.isEmpty then s!"the claim {how}"
          else s!"the claim {how} at {Laws.inputsText kl.shapes vals}")
      | .none cert =>
        if (Kernel.checkLaw [] kl.claim (.bv kl.claim cert)).isOk then return .holds
        pure LawFate.holds
      | .timeout => pure (.ranOut s!"no answer from the solver in {timeout} s")
      | .error _ => pure LawFate.holds
  if ranOut e.message then return .ranOut (oneLine e.message)
  match searched with
  | .ranOut m => if e.message.startsWith "false: the SAT solver" then return .lost (oneLine e.message)
                 else return .ranOut m
  | _ => return .lost (oneLine e.message)

/-- Decide one mutant by proof. -/
def decideByProof (p : MutProgram) (site : MutSite) (job : MutJob) (cache : System.FilePath) : IO Outcome := do
  let d := site.decl
  let core' ← match frontendMutant d site.decl' p.src with
    | .ok c => pure c
    | .error e => return .stillborn (oneLine e)
  let same ← sameFunction p.core core' d.name job.bvTimeout
  if same matches .proved then
    return .equivalent s!"`{d.name}` is proved equal to the original on every argument (kernel)"
  -- a text of its own per mutant: nothing keyed by the source can be shared with another one
  let src' := p.src ++ s!"\n// clever mutate: mutant {job.index} of {job.srcHash}\n"
  let target := if job.sliced then slice core' job.laws else core'
  let run ← try proveProgram src' target cache false (frontendMutant d site.decl')
    catch e => return .undecided s!"the prover stopped: {oneLine (toString e)}"
  let mut lost : Option (String × String) := none
  let mut out : Option String := none
  for n in job.laws do
    match run.entries.find? (·.name == n) with
    | none => out := out.orElse fun _ => some s!"{n}: not stated for the mutant"
    | some e =>
      if isProvenEntry e then continue
      match ← whyNot target e job.bvTimeout with
      | .holds => pure ()
      | .disproved inputs => return .disproved n inputs
      | .lost m => lost := lost.orElse fun _ => some (n, m)
      | .ranOut m => out := out.orElse fun _ => some s!"{n}: {m}"
  if let some (n, m) := lost then return .proofLost n m
  if let some m := out then return .timeout m
  return .survived (match same with | .differ inputs => some inputs | _ => none)

/-- `clever mutate F --worker JOB`: decide one mutant and write the outcome beside the job. -/
def runWorker (file jobFile : String) (cache : System.FilePath) : IO UInt32 := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile jobFile) >>= MutJob.ofJson)
  let src ← Driver.loadSource file
  unless Proof.sourceHash src == j.srcHash do
    IO.eprintln s!"clever mutate: {file} changed during the run"; return 2
  let p ← IO.ofExcept (loadMutProgram file src)
  let some site := (p.sites none)[j.index]?
    | IO.eprintln "clever mutate: no such mutant"; return 2
  let o ← decideByProof p site j cache
  IO.FS.writeFile (jobFile ++ ".out") o.json.compress
  return 0

/-! ## The command -/

structure MutateOpts where
  only    : Option String := none
  /-- At most this many mutants (0: all). -/
  max     : Nat := 0
  /-- Seconds per mutant. -/
  timeout : Nat := 60
  /-- Random inputs per law before the proofs. -/
  n       : Nat := 100
  seed    : Nat := 1
  json    : Bool := false
  all     : Bool := false
  out     : Option String := none
  cache   : Option String := none

structure Result where
  site    : MutSite
  outcome : Outcome
  deriving Inhabited

/-- Interpreter instructions per call, before the proofs. -/
def mutateFuel : Nat := 2000000

private def interpText (r : Except String Flow.Interp.RunResult) : String :=
  match r with
  | .ok r => r.render.replace "\n" "; "
  | .error e => s!"error: {e}"

/-- An input on which the two versions of `f` behave differently. -/
def differsOn (base h : Harness) (f : String) (n seed : Nat) : Option String := Id.run do
  let some fn := base.source.findFunc? f | return none
  if fn.params.any fun q => !base.gen.canGen q.ty then return none
  let differs (args : List Core.Value) : Bool :=
    match base.call f args, h.call f args with
    | .ok a, .ok b => interpText (.ok a) != interpText (.ok b)
    | _, _ => false
  let inputs := if fn.params.isEmpty then [[]] else base.gen.inputs (fn.params.map (·.ty)) n seed
  for args in inputs do
    if differs args then
      let small := shrink differs args
      return some s!"{renderInput fn.params small} (original: {interpText (base.call f small)}; mutant: {interpText (h.call f small)})"
  return none

/-- `clever mutate F`. Exit 0: every mutant run was killed or is equivalent; 5: a mutant
survived; 6: none survived, but a mutant was not decided or there was nothing to decide;
1: compile error; 2: usage or I/O. -/
def cmdProveMutate (file : String) (o : MutateOpts) : IO UInt32 := do
  let src ← try Driver.loadSource file catch e => IO.eprintln s!"clever: cannot read {file}: {e}"; return 2
  let p ← match loadMutProgram file src with
    | .ok p => pure p
    | .error e => IO.eprintln (Driver.formatError file e); return 1
  if let some f := o.only then
    unless (p.funs ++ p.left.map (·.1)).any (·.name == f) do
      IO.eprintln s!"clever mutate: {file} has no function named `{f}`"
      return 2
  let say (s : String) : IO Unit := do
    unless o.json do
      IO.println s
      (← IO.getStdout).flush
  let cache : System.FilePath := o.cache.getD "out/proof-cache"
  -- 1. the laws of the program as written
  let run ← try proveProgram src p.core cache false
    catch e => IO.eprintln s!"clever mutate: {e}"; return 2
  let userEntry (e : Entry) : Bool :=
    (ensuresOf e).isSome || (invariantOf e).isSome || (p.core.findLaw? e.name).isSome
  let entries := run.entries.filter userEntry
  let scope := entries.filter isProvenEntry
  let excluded := entries.filter (!isProvenEntry ·)
  say s!"{scope.length} of {entries.length} laws are proven on the program as written"
  for e in excluded do
    say s!"excluded: {e.name} ({e.status}{if e.message.isEmpty then "" else ": " ++ oneLine e.message})"
  -- 2. the mutants
  let inputs := (p.sites none).zipIdx.filter fun (s, _) => o.only.all (· == s.decl.name)
  let covers (f : FunDecl) : Bool :=
    f.isConst || scope.any fun e => (entryReach p.core e).any (isOf p.core f.name)
  let covered := (p.funs.filter covers).map (·.name)
  let (inside, outside) := inputs.toList.partition fun (s, _) => covered.contains s.decl.name
  let uncovered := (p.funs.filter fun d => o.only.all (· == d.name) && !covered.contains d.name)
  for d in uncovered do
    say s!"not covered: {d.name} ({p.at_ d.pos}), {(outside.filter (·.1.decl.name == d.name)).length} mutants not run: no proven law reaches it"
  for (d, why) in p.left do
    if o.only.all (· == d.name) then say s!"not mutated: {d.name} ({why})"
  if p.members > 0 then say s!"not mutated: {p.members} members of `impl` and module declarations"
  let chosen := if o.max == 0 then inside.toArray else sample inside.toArray o.max o.seed
  if chosen.size < inside.length then
    say s!"not run: {inside.length - chosen.size} of {inside.length} mutants (--max {o.max}, seed {o.seed})"
  -- 3. inputs first
  let base := (Harness.build p.core (fuel := mutateFuel)).toOption
  let mut testable : List String := []
  if let some b := base then
    for lc in b.cases do
      if scope.any (·.name == lc.name) then
        let r := b.testLaw lc o.n o.seed
        if r.status == "ok" then testable := lc.name :: testable
        else if r.status == "fail" then
          IO.eprintln s!"clever mutate: {lc.name} is proven but fails in the interpreter ({r.why}); this is a compiler bug"
          return 2
  let h0 := hashesOf p.core
  let prog := Hash.programHash (Hash.hashProgram p.core)
  let self := (← IO.appPath).toString
  let consensus := if ← Driver.consensusBuild.get then #["--consensus"] else #[]
  let hash := Proof.sourceHash src
  let dir ← IO.FS.createTempDir
  let controls ← IO.mkRef ([] : List (List String × Bool))
  let mut results : Array Result := #[]
  for (site, index) in chosen do
    let d := site.decl
    let decided : Outcome ← do
      match frontendMutant d site.decl' src with
      | .error e => pure (.stillborn (oneLine e))
      | .ok core' =>
        if Hash.programHash (Hash.hashProgram core') == prog then
          pure (Outcome.equivalent "the mutant is the same Core program")
        else
          let laws := affected p.core core' h0 (hashesOf core') d.name scope
          let h := Harness.build core' (fuel := mutateFuel)
          -- an input that falsifies a law
          let cex : Option (String × String) := match h with
            | .error _ => none
            | .ok h => (laws.filter (testable.contains ·.name)).findSome? fun e =>
              (h.cases.find? (·.name == e.name)).bind fun lc =>
                let r := h.testLaw lc o.n o.seed
                -- a resource trap is not in the model the laws are about
                if r.status == "fail" && (r.why.splitOn "out of memory").length == 1 then
                  some (e.name, s!"{r.why}{if r.cex.isEmpty then "" else " at "}" ++
                    ", ".intercalate (r.cex.map fun (x, v) => s!"{x} = {v.render}"))
                else none
          match cex with
          | some (l, m) => pure (Outcome.disproved l (oneLine m))
          | none =>
            if laws.isEmpty then
              pure (Outcome.survived (do differsOn (← base) (← h.toOption) d.name o.n o.seed))
            else
              let names := laws.map (·.name)
              -- does the slice prove what the whole program does, unmutated?
              let sliced ← match (← controls.get).lookup names with
                | some b => pure b
                | none =>
                  let ok ← try
                      let c ← proveProgram src (slice p.core names) cache false
                      pure (names.all fun n => c.entries.any fun e => e.name == n && isProvenEntry e)
                    catch _ => pure false
                  controls.modify ((names, ok) :: ·)
                  pure ok
              let job := dir / s!"job{index}.json"
              let mj : MutJob := { srcHash := hash, index, laws := names, sliced,
                                   bvTimeout := min 10 (max 1 (o.timeout / 4)) }
              IO.FS.writeFile job mj.json.compress
              let log := dir / s!"job{index}.log"
              let ends ← runAll #[{ cmd := self, out := log
                                    args := consensus ++ #["mutate", file, "--worker", job.toString,
                                      "--cache", cache.toString] }] (o.timeout * 1000)
              match ends[0]! with
              | .timedOut => pure (.timeout s!"no verdict in {o.timeout} s")
              | .cancelled => pure (.undecided "cancelled")
              | .exited _ =>
                let text ← try IO.FS.readFile (job.toString ++ ".out") catch _ => pure ""
                match Json.parse text >>= Outcome.ofJson with
                | .ok (.survived w) =>
                  -- an input of the generators shows both results; the solver's is the fallback
                  let shown := do differsOn (← base) (← h.toOption) d.name o.n o.seed
                  pure (.survived (shown.join.orElse fun _ => w))
                | .ok v => pure v
                | .error _ =>
                  let said ← try IO.FS.readFile log catch _ => pure ""
                  pure (.undecided s!"the prover ended without a verdict: {oneLine said}")
    results := results.push { site, outcome := decided }
    let line := s!"{p.at_ site.change.pos}: {site.change.text}  [{decided.text}, in {d.name}]"
    match decided with
    | .survived w =>
      say line
      say (match w with
        | some w => s!"    differs on: {w}"
        | none => "    no input that tells it apart was found; it may be equivalent (not proved)")
    | .timeout m | .undecided m => say line; say s!"    {m}"
    | other =>
      if o.all then
        say line
        unless other.detail.isEmpty do
          say s!"    {(other.law.map (· ++ ": ")).getD ""}{other.detail}"
  IO.FS.removeDirAll dir
  -- 4. the report
  let count (rs : Array Result) (t : String) : Nat := (rs.filter (·.outcome.tag == t)).size
  let summary (rs : Array Result) : String :=
    s!"{rs.size} mutants: killed {count rs "killed-disproved" + count rs "killed-proof"} " ++
    s!"(disproved {count rs "killed-disproved"}, proof no longer holds {count rs "killed-proof"}), " ++
    s!"survived {count rs "survived"}, equivalent {count rs "equivalent"}, " ++
    s!"timeout {count rs "timeout"}, undecided {count rs "undecided"}, stillborn {count rs "stillborn"}"
  for d in p.funs do
    let rs := results.filter (·.site.decl.name == d.name)
    unless rs.isEmpty do say s!"function {d.name} ({p.at_ d.pos}): {summary rs}"
  say s!"total: {summary results}"
  let survived := count results "survived"
  let open_ := count results "timeout" + count results "undecided"
  let killed := count results "killed-disproved" + count results "killed-proof"
  let complete := chosen.size == inside.length && outside.isEmpty && excluded.isEmpty && open_ == 0
  let verdict := if survived > 0 then "survivors" else if open_ > 0 then "undecided"
    else if killed == 0 then "nothing decided" else "all killed"
  say s!"verdict: {verdict}{if complete then "" else " (of the mutants run; see what was not run above)"}"
  let code : UInt32 := if survived > 0 then 5 else if open_ > 0 || killed == 0 then 6 else 0
  let J := Trust.J.str
  let report : Trust.J := .obj [
    ("schema", J "clever-mutate/1"), ("file", J file), ("source_sha256", J hash),
    ("verdict", J verdict), ("complete", .bool complete), ("exit", .num code.toNat),
    ("lean", J run.lean),
    ("options", .obj [("max", .num o.max), ("timeout", .num o.timeout), ("n", .num o.n), ("seed", .num o.seed)]),
    ("laws", .arr (scope.map fun e => J e.name)),
    ("excluded_laws", .arr (excluded.map fun e => .obj [("name", J e.name), ("status", J e.status), ("message", J (oneLine e.message))])),
    ("not_covered", .arr (uncovered.map fun d => .obj [("function", J d.name), ("line", .num d.pos.line),
      ("mutants", .num (outside.filter (·.1.decl.name == d.name)).length)])),
    ("not_mutated", .arr ((p.left.filter fun (d, _) => o.only.all (· == d.name)).map fun (d, why) =>
      .obj [("function", J d.name), ("why", J why)])),
    ("members_not_mutated", .num p.members),
    ("mutants_in_scope", .num inside.length), ("mutants_run", .num chosen.size),
    ("mutants_not_run", .num (inside.length - chosen.size)),
    ("counts", .obj (["killed-disproved", "killed-proof", "survived", "equivalent", "timeout", "undecided", "stillborn"].map
      fun t => (t, .num (count results t)))),
    ("mutants", .arr (results.toList.map fun r =>
      let (f, q) := match locate p.files r.site.change.pos with
        | some (f, q) => (f.path, q)
        | none => (file, r.site.change.pos)
      .obj [("file", J f), ("line", .num q.line), ("col", .num q.col), ("function", J r.site.decl.name),
        ("change", J r.site.change.text), ("outcome", J r.outcome.tag),
        ("law", match r.outcome.law with | some l => J l | none => .null),
        ("detail", J r.outcome.detail)]))]
  if o.json then IO.println report.render
  if let some path := o.out then
    IO.FS.writeFile path (report.render ++ "\n")
    say s!"wrote {path}"
  return code

end Clever.Tools
