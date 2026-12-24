import Clever.Driver

/-!
# Clever.Cli.Sim — deterministic simulation testing (SPEC-v3 §10.6, owner `concurrency`)

    clever sim F --entry f [--seeds N] [--from S] [--expect V] [args..]

runs the exported `suspend fun f` with the arguments under the seeded scheduler of §10.3 for
the seeds `S .. S+N-1` (default 0 .. 999), on the interpreter (the reference). A run fails
when it traps (a `requires` clause of a helper is the program's assertion, a `!!`, an
overflow, a deadlock) or, with `--expect V`, when its result is not `V` (as `clever run`
prints it). The first failing seed is printed with the command that replays it, and the exit
code is 1; otherwise it prints how many seeds passed and how many distinct results they
gave. The C and wasm builds run the same scheduler, so `clever c --seed S` replays a seed
natively (`tests/sim/run.sh` checks that they agree).

Not built: fault-injecting oracle models (`--faults`, they need the `Clock`/`Net` models of
§4.4) and evaluating laws on each run.
-/

namespace Clever.Cli.Sim

def usage : List String :=
  ["clever sim F [--entry f] [--seed S | --seeds N --from S] [--expect V] [args...]"]

structure Opts where
  entry : Option String := none
  seeds : Nat := 1000
  start : Nat := 0
  expect : Option String := none
  args : List String := []

partial def parse : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--entry" :: f :: rest, o => parse rest { o with entry := some f }
  | "--seed" :: n :: rest, o => match Driver.parseNat? n with
    | some k => parse rest { o with start := k, seeds := 1 }
    | none => .error s!"--seed: not a number: {n}"
  | "--seeds" :: n :: rest, o => match Driver.parseNat? n with
    | some k => parse rest { o with seeds := k }
    | none => .error s!"--seeds: not a number: {n}"
  | "--from" :: n :: rest, o => match Driver.parseNat? n with
    | some k => parse rest { o with start := k }
    | none => .error s!"--from: not a number: {n}"
  | "--expect" :: v :: rest, o => parse rest { o with expect := some v }
  | a :: rest, o => parse rest { o with args := o.args ++ [a] }

def cmdSim (file : String) (rest : List String) : IO UInt32 := do
  let o ← match parse rest {} with
    | .ok o => pure o
    | .error e => IO.eprintln s!"clever sim: {e}"; return 2
  let entry := o.entry.getD "main"
  let src ← try Driver.loadSource file catch e => do
    IO.eprintln s!"clever: cannot read {file}: {e}"; return 2
  let core ← match Driver.frontend src with
    | .ok c => pure c
    | .error e => IO.eprintln (Driver.formatError file e); return 1
  if entry == "main" && (core.findFunc? "clever_main").any (·.params.any (·.ty == .record "ThreadsAt")) then
    for k in [0:o.seeds] do
      let seed := o.start + k
      let w : Flow.Interp.World := { seed, traceDomains := o.seeds == 1, args := o.args.toArray.map String.toUTF8 }
      match Driver.runMainCore core w with
      | .error e => IO.eprintln s!"seed {seed}: {e}"; return 1
      | .ok r =>
        if o.seeds == 1 then
          for line in r.world.domainTrace do IO.println line
          (← IO.getStdout).write r.out
          (← IO.getStderr).write r.err
        let ok := o.expect.map (· == r.render) |>.getD (r.outcome matches .ok (.uint .w8 0) | .ok .unit)
        if o.seeds == 1 || !ok then IO.println s!"seed {seed}: {r.render}"
        if !ok then return 1
    IO.println s!"{o.seeds} seeds passed"
    return 0
  unless (core.funcs.find? (·.name == entry)).any (fun f => f.isSuspend && f.isExport) do
    IO.eprintln s!"clever sim: `{entry}` is not an `export suspend fun` of {file}"
    return 2
  let vals ← match Driver.parseCall core entry o.args with
    | .ok v => pure v
    | .error e => IO.eprintln (Driver.formatError file e); return 1
  let mut results : List String := []
  for k in [0:o.seeds] do
    let seed := o.start + k
    let r := do
      let m ← Driver.toFlow core .interp false [] { seed }
      Flow.Interp.runFunction core m entry vals
    match r with
    | .error e => IO.eprintln (Driver.formatError file e); return 1
    | .ok r =>
      let out := r.render
      let bad := match o.expect with
        | some v => v != out
        | none => r.outcome matches .error _
      if bad then
        IO.println s!"seed {seed}: {out}"
        IO.println s!"replay: clever run {file} {entry} {" ".intercalate o.args} --seed {seed}"
        return 1
      unless results.contains out do results := results ++ [out]
  IO.println s!"{o.seeds} seeds passed ({results.length} distinct result{if results.length == 1 then "" else "s"})"
  return 0

def dispatch (argv : List String) : Option (IO UInt32) :=
  match argv with
  | "sim" :: "--seed" :: seed :: file :: rest => some (cmdSim file ("--seed" :: seed :: rest))
  | "sim" :: file :: rest => some (cmdSim file rest)
  | _ => none

end Clever.Cli.Sim
