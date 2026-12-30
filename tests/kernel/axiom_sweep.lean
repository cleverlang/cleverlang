import Lean

/-! Axiom sweep over the whole Clever kernel. tests/kernel/run.sh prepends an `import` of every
module under `Clever/Kernel/` (listed from the file system, so a new kernel file is swept
without editing this one) and fails unless every theorem defined in those modules depends only
on `propext`, `Classical.choice` and `Quot.sound`. This complements tests/kernel/audit.lean,
which names the top-level soundness theorems one by one. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut nThm := 0
  let mut nMod : Std.HashSet Name := {}
  let mut bad : Array (Name × List Name) := #[]
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`Clever.Kernel).isPrefixOf mod do continue
    unless ci matches .thmInfo _ do continue
    if n.isInternal then continue
    nThm := nThm + 1
    nMod := nMod.insert mod
    let extra := (← liftCoreM (collectAxioms n)).toList.filter (!allowed.contains ·)
    unless extra.isEmpty do bad := bad.push (n, extra)
  for (n, e) in bad do logError m!"{n} depends on {e}"
  logInfo m!"axiom sweep: {nThm} theorems in {nMod.size} kernel modules, {bad.size} beyond propext/Classical.choice/Quot.sound"
