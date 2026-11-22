import Clever.Driver
import Clever.Flow.NoAbort
import Clever.Cli.Trust

/-!
# Clever.Cli.Effects — the commands of the `effects` stream (SPEC-v3 §4)

    clever check --effects F    every function's inferred effect set (§4.3)
    clever c F --require-noabort ...   fail the build on a failed `@noabort` obligation

Owner: `effects`.
-/

namespace Clever.Cli.Effects

def usage : List String :=
  ["clever check --effects F", "clever c F --require-noabort [options]"]

def readSrc (file : String) : IO (Option String) := do
  try return some (← Driver.loadSource file)
  catch e =>
    IO.eprintln s!"clever: cannot read {file}: {e}"
    return none

/-- `clever check --effects F`. -/
def cmdEffects (file : String) : IO UInt32 := do
  let some src ← readSrc file | return 2
  match Driver.frontend src with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok core => IO.print (Core.Effects.render core); return 0

/-- `clever c|wasm F --require-noabort ...` (SPEC-v3 §4.3): check every `@noabort` obligation
on the build the command makes, then run `k` on the arguments without the flag (the
ordinary compile). The check builds the same Flow module as the command: the route
(`clever c`; `clever wasm`, by C or `--direct`), the optimizer options (`--no-opt`, `-g`,
`--opt-off`, `--check-elisions`, `--caps=host`) and the proof manifest (`--use-proofs`):
its proven `ensures` remove exactly the sites they remove from the emitted code, so the
obligation agrees with `clever trust --use-proofs` and with the code. A manifest that does
not prove the source fails here as it fails the compile. Any other command with the flag
is an error rather than an unchecked build. -/
def requireNoabort (argv : List String) (k : List String → IO UInt32) : IO UInt32 := do
  let rest := argv.filter (· != "--require-noabort")
  let cmd := rest.headD ""
  unless cmd == "c" || cmd == "wasm" do
    IO.eprintln "clever: --require-noabort is an option of `clever c` and `clever wasm`"
    return 2
  let some file := Cli.Trust.sourceOf (rest.drop 1)
    | IO.eprintln s!"clever {cmd}: --require-noabort: no source file"; return 2
  let some src ← readSrc file | return 2
  let core ← match Driver.frontend src (rest.contains "--caps=host") with
    | .ok c => pure c
    | .error e => IO.eprintln (Driver.formatError file e); return 1
  let (manifest, _) := Cli.Trust.takeOpt "--use-proofs" rest
  let proven ← match manifest with
    | none => pure []
    | some m =>
      try pure (← Proof.loadProven core m src).1
      catch e => IO.eprintln s!"clever: cannot use {m}: {e}"; return 1
  let (off, _) := Cli.Trust.takeOpt "--opt-off" rest
  let off := ((off.getD "").splitOn ",").filter (· != "")
  let opts : Flow.Optimize.Options :=
    { checkElisions := rest.contains "--check-elisions", off, sched := !off.contains "sched" }
  let optimize := !rest.contains "--no-opt" && !rest.contains "-g"
  let flow := ((← IO.getEnv "CLEVER_WASM_DIRECT_FLOW").filter (· != "")).getD "hybrid"
  let simd := (← IO.getEnv "CLEVER_WASM_DIRECT_SIMD") != some "0"
  let built : Except String Flow.Module :=
    if cmd == "c" then (Trust.build core .c optimize proven opts).map (·.built.module)
    else if rest.contains "--direct" then Driver.toFlowWasmDirect core optimize proven opts flow simd
    else (Trust.build core .wasmC optimize proven opts).map (·.built.module)
  match built with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok m =>
    let (lines, ok) := Flow.NoAbort.report core m
    unless ok do
      for l in lines do IO.eprintln s!"{file}: {l}"
      IO.eprintln s!"clever {cmd}: --require-noabort: an `@noabort` obligation failed"
      return 1
    k rest

def dispatch (argv : List String) : Option (IO UInt32) :=
  match argv with
  | ["check", "--effects", file] | ["check", file, "--effects"] => some (cmdEffects file)
  | _ => none

end Clever.Cli.Effects
