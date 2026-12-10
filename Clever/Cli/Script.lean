import Clever.Driver
import Clever.Fmt.Format
import Clever.Lsp.Server
import Clever.Tools.Laws
import Clever.Script.Run
import Clever.Script.Native

/-!
# Clever.Cli.Script — the commands of the `script` stream (SPEC-v3 §7)

    clever fmt [--check | --stdout] F...   the canonical layout (§7.5)
    clever lsp                             a Language Server on stdin/stdout (§7.6)
    clever gen [--update] F.clv            the `generate` expansions; --update writes
                                           F.gen.clv (§7.4)
    clever const F NAME                    the value of constant NAME, computed at compile
                                           time (§7.3), rendered like `clever run`
    clever laws F --explain|--vacuity|--cex   law-quality tools (§7.7)
    clever script [--test] F.clvs          run a script's top-level statements (§7.1)
    clever script --native F.clvs          the same, built through C (binary cached by content)
    clever promote F.clvs [-o F.clv]       the typed program of a script (§7.1)

Owner: `script`.
-/

namespace Clever.Cli.Script

def usage : List String :=
  ["clever fmt [--check | --stdout] F...", "clever lsp", "clever const F NAME",
   "clever gen [--update] F.clvr",
   "clever laws F (--explain | --vacuity | --cex) [-n N] [--seed S]",
   "clever script [--native | --interp=spec] F.clvs [--root DIR] [--net FILE] [-- ARGS]",
   "clever script --test F.clvs [--law NAME] [--seed S] [--n N]",
   "clever promote F.clvs [-o F.clvr]"]

/-- `clever gen [--update] F.clv` (SPEC-v3 §7.4): print the expansions of the `generate`
lines of F.clv, or write them to F.gen.clv. -/
def cmdGen (file : String) (update : Bool) : IO UInt32 := do
  let text ← try IO.FS.readFile file catch e =>
    IO.eprintln s!"clever: cannot read {file}: {e}"; return 2
  match Macro.expand text "" with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok (_, gen) =>
    if update then IO.FS.writeFile (Driver.genFileOf file) gen
    else IO.print gen
    return 0

/-- `clever const F NAME`: the value of a constant (SPEC-v3 §7.3). -/
def cmdConst (file name : String) : IO UInt32 := do
  let src ← try Driver.loadSource file catch e =>
    IO.eprintln s!"clever: cannot read {file}: {e}"; return 2
  match Driver.frontend src with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok core =>
    match core.consts.find? (·.name == name) with
    | some c => IO.println (Core.Value.render c.value); return 0
    | none => IO.eprintln s!"{file}: no constant named `{name}`"; return 1

/-- `clever fmt`: rewrite each file in place; `--check` exits 1 if any file would change
(and names it); `--stdout` prints the formatted text instead. -/
def cmdFmt (args : List String) : IO UInt32 := do
  let check := args.contains "--check"
  let stdout := args.contains "--stdout"
  let files := args.filter (fun a => !a.startsWith "--")
  if files.isEmpty then
    IO.eprintln "usage: clever fmt [--check | --stdout] F..."
    return 2
  let mut code : UInt32 := 0
  for f in files do
    let src ← try IO.FS.readFile f catch e =>
      IO.eprintln s!"clever: cannot read {f}: {e}"; return 2
    match Fmt.format src with
    | .error e =>
      IO.eprintln (Driver.formatError f e)
      code := max code 1
    | .ok out =>
      if stdout then IO.print out
      else if check then
        if out != src then
          IO.println s!"{f}: not formatted"
          code := max code 1
      else if out != src then
        IO.FS.writeFile f out
  return code

def dispatch (argv : List String) : Option (IO UInt32) :=
  match argv with
  | "fmt" :: rest => some (cmdFmt rest)
  | ["lsp"] => some Lsp.main
  | ["const", file, name] => some (cmdConst file name)
  | ["gen", file] => some (cmdGen file false)
  | ["gen", "--update", file] | ["gen", file, "--update"] => some (cmdGen file true)
  | "laws" :: file :: rest => some (Tools.Laws.cmdLaws file rest)
  | "script" :: "--test" :: rest =>
    -- options before or after the file: `--seed S`, `--n N` (or `-n N`), `--law NAME`
    let rec goT : List String → Option String → Option String → Option String → Option String →
        Option (String × Option String × Option String × Option String)
      | "--law" :: x :: r, f, _, s, k => goT r f (some x) s k
      | "--seed" :: x :: r, f, l, _, k => goT r f l (some x) k
      | "--n" :: x :: r, f, l, s, _ | "-n" :: x :: r, f, l, s, _ => goT r f l s (some x)
      | x :: r, none, l, s, k => if x.startsWith "-" then none else goT r (some x) l s k
      | _ :: _, some _, _, _, _ => none
      | [], some f, l, s, k => some (f, l, s, k)
      | [], none, _, _, _ => none
    match goT rest none none none none with
    | some (file, law, s, k) =>
      match (s.getD "1").toNat?, (k.getD "1000").toNat? with
      | some seed, some n => some (Script.cmdTest file n seed law)
      | _, _ => none
    | none => none
  | "script" :: rest =>
    -- `clever script [--native | --interp=spec] F.clvs [--root DIR] [--net FILE] [-- ARGS]`
    let k := rest.idxOf "--"
    let (opts, progArgs) := (rest.take k, rest.drop (k + 1))
    let rec go : List String → Option String → Option String → Option String → Bool → Bool →
        Option (String × Option String × Option String × Bool × Bool)
      | "--native" :: r, f, d, n, _, s => go r f d n true s
      | "--interp=spec" :: r, f, d, n, nat, _ => go r f d n nat true
      | "--root" :: x :: r, f, _, n, nat, s => go r f (some x) n nat s
      | "--net" :: x :: r, f, d, _, nat, s => go r f d (some x) nat s
      | x :: r, none, d, n, nat, s => if x.startsWith "-" then none else go r (some x) d n nat s
      | _ :: _, some _, _, _, _, _ => none
      | [], some f, d, n, nat, s => some (f, d, n, nat, s)
      | [], none, _, _, _, _ => none
    match go opts none none none false false with
    | some (file, root, net, true, _) => some (Script.Native.cmdRun file root net progArgs)
    | some (file, root, net, false, spec) =>
      some (Script.cmdRun file (if spec then .spec else .fast) root net progArgs)
    | none => none
  | ["promote", file] => some (Script.cmdPromote file none)
  | ["promote", file, "-o", out] => some (Script.cmdPromote file (some out))
  | _ => none

end Clever.Cli.Script
