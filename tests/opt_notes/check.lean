import Lean.Data.Json

-- `lake env lean --run tests/opt_notes/check.lean` after `lake build clever`.
open Lean (Json)

private def run (args : Array String) (code : UInt32 := 0) : IO IO.Process.Output := do
  let r ← IO.Process.output { cmd := ".lake/build/bin/clever", args }
  unless r.exitCode == code do throw (IO.userError s!"{args}: exit {r.exitCode}\n{r.stderr}\n{r.stdout}")
  return r

def main : IO Unit := do
  let args := #["c", "tests/opt_notes/decisions.clvr"]
  IO.FS.withTempFile fun _ path => do
    let report := args ++ #["--opt-notes", path.toString]
    let annotated ← run report
    unless annotated.stdout == (← run args).stdout do throw (IO.userError "notes changed the emitted C")
    let mut decisions := #[]
    for line in ← IO.FS.lines path do
      let j ← IO.ofExcept (Json.parse line)
      let get := fun key => IO.ofExcept (j.getObjValAs? String key)
      unless (← IO.ofExcept (j.getObjValAs? Nat "v")) == 1 && (j.getObjVal? "site").isOk &&
          !(← get "reason").isEmpty do throw (IO.userError line)
      decisions := decisions.push (← get "func", ← get "kind", ← get "status")
    for expected in [("guarded", "bounds", "proved"), ("unchecked", "bounds", "kept"),
        ("guarded", "alias", "proved"), ("guarded", "noabort", "proved"),
        ("unchecked", "noabort", "failed"), ("twice", "cow", "kept"), ("twice", "cow", "proved")] do
      unless decisions.contains expected do throw (IO.userError s!"missing {expected}")
    let _ ← run (report.push "--require-noabort") 1
    IO.println s!"ok: {decisions.size} JSONL records, C unchanged and noabort enforced"
