import Clever.Pkg.Build
import Clever.Hash.Fast

/-!
# Clever.Build.TestCache — the tests that passed

One small file per PASS in `$CLEVER_CACHE/tests` (else `~/.clever/cache/tests`), named by the key
of the run (`Proof.TestKey`), which names everything the run depends on. Only a PASS is ever
written: a test that failed, could not be run or was not tested runs again every time.

A record holds its own key and a digest of its text; one that is truncated, damaged or copied
under another name is none, and the test runs. It is written to a temporary name and renamed. The
directory is made for its owner alone (`0700`): whoever can write it can say that a test passed.
A cache that cannot be read or written is one that has nothing.
-/

namespace Clever.Build.TestCache
open System (FilePath)

/-- The root of what has no other place (`$CLEVER_CACHE`, else `~/.clever/cache`). -/
def root : IO FilePath := do
  if let some c ← IO.getEnv "CLEVER_CACHE" then
    if !c.isEmpty then return (c : FilePath)
  return ((← IO.getEnv "HOME").getD "." : FilePath) / ".clever" / "cache"

def dir : IO FilePath := return (← root) / "tests"

/-- What a record says of the run: inputs run, and those the claim was evaluated on. -/
structure Pass where
  inputs : Nat
  accepted : Nat

private def body (key : String) (p : Pass) : String :=
  s!"clever test pass v1\n{key}\n{p.inputs} {p.accepted}\n"

private def pathOf (dir : FilePath) (key : String) : FilePath := Pkg.Build.entryPath dir key ".pass"

def read? (dir : FilePath) (key : String) : IO (Option Pass) := do
  let some t ← (try some <$> IO.FS.readFile (pathOf dir key) catch _ => pure none) | return none
  let [_, _, counts, _, _] := t.splitOn "\n" | return none
  let [a, b] := counts.splitOn " " | return none
  let (some inputs, some accepted) := (a.toNat?, b.toNat?) | return none
  let p : Pass := { inputs, accepted }
  return if t == body key p ++ Hash.Fast.hexStr (body key p) ++ "\n" then some p else none

/-- Make `d` and what is missing above it, for this user alone. -/
private partial def makeOwn (d : FilePath) : IO Unit := do
  if ← d.isDir then return
  if let some up := d.parent then
    if !up.toString.isEmpty then makeOwn up
  try IO.FS.createDir d catch e => if !(← d.isDir) then throw e
  IO.setAccessRights d { user := { read := true, write := true, execution := true } }

/-- Everything in a file passed: each test (`true`) or law with its name, for the next run of the
same source. -/
def readSuite? (dir : FilePath) (key : String) : IO (Option (List (Bool × String × Pass))) := do
  let some t ← (try some <$> IO.FS.readFile (pathOf dir key) catch _ => pure none) | return none
  match t.splitOn "\n" with
  | sum :: k :: rest =>
    if k != key || sum != Hash.Fast.hexStr ("\n".intercalate (k :: rest)) then return none
    return rest.mapM fun l => match l.splitOn " " with
      | kind :: a :: b :: name => do
        pure (kind == "test", " ".intercalate name, { inputs := ← a.toNat?, accepted := ← b.toNat? })
      | _ => none
  | _ => return none

private def put (dir : FilePath) (key text : String) : IO Unit := do
  try
    let f := pathOf dir key
    if let some d := f.parent then makeOwn d
    Pkg.Build.writeAtomic f text.toUTF8
  catch _ => pure ()

def writeSuite (dir : FilePath) (key : String) (rs : List (Bool × String × Pass)) : IO Unit := do
  if rs.isEmpty || rs.any fun (_, n, _) => n.contains '\n' then return
  let t := "\n".intercalate (key :: rs.map fun (test, n, p) =>
    s!"{if test then "test" else "law"} {p.inputs} {p.accepted} {n}")
  put dir key (Hash.Fast.hexStr t ++ "\n" ++ t)

def write (dir : FilePath) (key : String) (p : Pass) : IO Unit :=
  put dir key (body key p ++ Hash.Fast.hexStr (body key p) ++ "\n")

end Clever.Build.TestCache
