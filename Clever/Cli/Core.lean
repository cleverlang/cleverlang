import Clever.Proof.ViaLean

/-!
# Clever.Cli.Core — `clever prove` (SPEC-v1 §11.4, §11.5)

    clever prove F.clv [-o F.proofs.json] [--cache DIR]
                                         the laws of F's package: not the impl laws of the prelude
                                         (`impl Eq for I32`, ..) and of other packages (std's too)
    clever prove F.clv --all-deps        every law of the program, those of dependencies included
    clever prove F.clv --strict          exit 4 unless every law is proven: `unproven`, `proven-native`
                                         and `proven (assuming ..)` count as not proven
    clever prove F.clv --incremental     take every verdict the proof cache has, Clever's kernel's
                                         and @noabort's too; writes no manifest
    clever prove F.clv --verify M        rerun Lean ignoring the cache; fail on any difference
    clever prove F.clv --via lean        also prove every law the Clever kernel proved in Lean,
                                         against the model (SPEC-v3 §9.3 K4); a disagreement fails

`clever trust` is in `Clever/Cli/Trust.lean` (SPEC-v3 §6.1).
-/

namespace Clever.Cli.Core

def usage : List String :=
  ["clever prove F [-o F.proofs.json] [--cache DIR] [--verify M] [--via lean] [--incremental] [--all-deps] [--strict]",
   "    --all-deps  also prove the impl laws of the prelude and of dependencies (std included); by default only F's package's laws are proven",
   "    --strict    exit 4 unless every law in scope is proven (by default only a failed law does that, not an unproven one)"]

/-- The value of option `name` and the remaining arguments. -/
def takeOpt (name : String) : List String → Option String × List String
  | a :: v :: rest =>
    if a == name then (some v, rest)
    else let (r, xs) := takeOpt name (v :: rest); (r, a :: xs)
  | xs => (none, xs)

def dispatch (argv : List String) : Option (IO UInt32) :=
  match argv with
  | "prove" :: rest =>
    let (out, rest) := takeOpt "-o" rest
    let (cache, rest) := takeOpt "--cache" rest
    let (verify, rest) := takeOpt "--verify" rest
    let (via, rest) := takeOpt "--via" rest
    let inc := rest.contains "--incremental"
    let allDeps := rest.contains "--all-deps"
    let strict := rest.contains "--strict"
    let rest := rest.filter fun a => a != "--incremental" && a != "--all-deps" && a != "--strict"
    -- what `--incremental` shows licenses nothing: no manifest, no check of one
    if inc && (out.isSome || verify.isSome || via.isSome) then none else
    match rest, via with
    | [file], none => some do
      -- a package directory: every module's laws (one run per file that states one)
      if (← System.FilePath.isDir file) && out.isNone && verify.isNone then
        Proof.cmdProveDir file fun f => Proof.cmdProve f none cache none (incremental := inc) (allDeps := allDeps) (strict := strict)
      else Proof.cmdProve file out cache verify (incremental := inc) (allDeps := allDeps) (strict := strict)
    | [file], some "lean" =>
      some (Proof.cmdProve file out cache verify Proof.ViaLean.report (allDeps := allDeps) (strict := strict))
    | _, _ => none
  | _ => none

end Clever.Cli.Core
