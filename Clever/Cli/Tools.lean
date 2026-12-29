import Clever.Tools.Test
import Clever.Tools.Mutate
import Clever.Tools.ProveMutate
import Clever.Tools.Equiv

/-!
# Clever.Cli.Tools — the law tools (SPEC-v1 §11.1–§11.3)

    clever test [F.clv | DIR] [--law NAME] [--n 1000] [--seed S] [--json] [--skip-proven] [--no-cache]
    clever spec-mutate F.clv [--fn NAME] [--max 200] [--n 300] [--seed S] [--fuel N]
                             [--vectors F.expect | --no-vectors] [--all] [-o R.json]
    clever mutate F.clv [--fn NAME] [--max N] [--timeout 60] [--n 100] [--seed S] [--all]
                        [--json] [-o FILE] [--cache DIR]
    clever equiv F.clv f g [--n 10000] [--seed S] [--timeout 60]

`Main.lean` asks `dispatch` about a command line before the compiler commands.
Exit codes (§11): 0 success; 1 compile error; 2 usage or I/O error; 4 counterexample;
5 surviving mutants; 6 unknown (`mutate`: none survived, but some mutant
was not decided, or none was killed).

Owner: tooling.
-/

namespace Clever.Cli.Tools

def usage : List String :=
  ["clever test [F | DIR] [--law NAME] [--n 1000] [--seed S] [--json] [--skip-proven] [--no-cache]",
   "clever spec-mutate F [--fn NAME] [--max 200] [--n 300] [--seed S] [--fuel N] [--vectors E | --no-vectors] [--all] [-o R.json]",
   "clever equiv F f g [--n 10000] [--seed S] [--timeout 60]",
   "clever mutate F [--fn NAME] [--max N] [--timeout 60] [--n 100] [--seed S] [--all] [--json] [-o FILE] [--cache DIR]"]

/-- Options of a tool command: `--name value` pairs, `--flag`s and positional arguments. -/
structure Args where
  opts  : List (String × String) := []
  flags : List String := []
  pos   : List String := []

/-- Split `argv` given the names of the options that take a value and of the flags.
`none` on an unknown `--option` or a missing value. -/
def parseArgs (valued flags : List String) : List String → Option Args
  | [] => some {}
  | a :: rest =>
    if valued.contains a then
      match rest with
      | v :: rest => (parseArgs valued flags rest).map fun r => { r with opts := (a, v) :: r.opts }
      | [] => none
    else if flags.contains a then
      (parseArgs valued flags rest).map fun r => { r with flags := a :: r.flags }
    else if a.startsWith "--" then none
    else (parseArgs valued flags rest).map fun r => { r with pos := a :: r.pos }

def Args.opt (a : Args) (name : String) : Option String := a.opts.lookup name
def Args.flag (a : Args) (name : String) : Bool := a.flags.contains name

/-- A numeric option: `default` when absent, `none` when it is not a number. -/
def Args.nat (a : Args) (name : String) (default : Nat) : Option Nat :=
  match a.opt name with
  | none => some default
  | some s => s.toNat?

def usageError (line : String) : IO UInt32 := do
  IO.eprintln s!"usage: {line}"
  return 2

def dispatch (argv : List String) : Option (IO UInt32) :=
  match argv with
  | "test" :: rest => some <|
    match parseArgs ["--law", "--n", "--seed"] ["--json", "--all", "--skip-proven", "--no-cache"] rest with
    | some a =>
      match a.pos, a.nat "--n" 1000, a.nat "--seed" 1 with
      | [file], some n, some seed => Tools.cmdTest file (a.opt "--law") n seed (a.flag "--json") (!a.flag "--skip-proven") (!a.flag "--no-cache" && !a.flag "--all")
      | [], some n, some seed => Tools.cmdTest "." (a.opt "--law") n seed (a.flag "--json") (!a.flag "--skip-proven") (!a.flag "--no-cache" && !a.flag "--all")
      | _, _, _ => usageError (usage.headD "")
    | none => usageError (usage.headD "")
  | "spec-mutate" :: rest => some <|
    match parseArgs ["--fn", "--max", "--n", "--seed", "--fuel", "--vectors", "-o"]
        ["--no-vectors", "--all"] rest with
    | some a =>
      match a.pos, a.nat "--max" 200, a.nat "--n" 300, a.nat "--seed" 1, a.nat "--fuel" 2000000 with
      | [file], some max, some n, some seed, some fuel =>
        Tools.cmdMutate file (a.opt "--fn") max n seed fuel (a.opt "--vectors")
          (a.flag "--no-vectors") (a.flag "--all") (a.opt "-o")
      | _, _, _, _, _ => usageError usage[1]!
    | none => usageError usage[1]!
  | "mutate" :: rest => some <|
    match parseArgs ["--fn", "--max", "--timeout", "--n", "--seed", "-o", "--cache", "--worker"]
        ["--json", "--all"] rest with
    | some a =>
      match a.pos, a.nat "--max" 0, a.nat "--timeout" 60, a.nat "--n" 100, a.nat "--seed" 1 with
      | [file], some max, some timeout, some n, some seed =>
        (a.opt "--cache").elim Proof.defaultCacheDir (pure ·) >>= fun cache =>
        match a.opt "--worker" with
        | some job => Tools.runWorker file job cache
        | none => Tools.cmdProveMutate file
          { only := a.opt "--fn", max, timeout, n, seed, json := a.flag "--json",
            all := a.flag "--all", out := a.opt "-o", cache := some cache.toString }
      | _, _, _, _, _ => usageError usage[3]!
    | none => usageError usage[3]!
  | "equiv" :: rest => some <|
    match parseArgs ["--n", "--seed", "--timeout"] [] rest with
    | some a =>
      match a.pos, a.nat "--n" 10000, a.nat "--seed" 1, a.nat "--timeout" 60 with
      | [file, f, g], some n, some seed, some t => Tools.cmdEquiv file f g n seed t
      | _, _, _, _ => usageError usage[2]!
    | none => usageError usage[2]!
  | _ => none

end Clever.Cli.Tools
