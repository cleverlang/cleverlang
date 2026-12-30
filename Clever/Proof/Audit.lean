import Lean
import Lean.Replay

/-!
# Clever.Proof.Audit — native in-process audit of compiled Lean models

Implements the exact same checks as `tools/proof_audit.lean` in compiled native code, reading
`real/Model.olean` and `skel/Model.olean` directly via `Lean.readModuleData` and importing the
model's base imports (`Std.Tactic.BVDecide`, etc.) once instead of three times.
-/

namespace Clever.Proof.Audit

open Lean

private def hasComponent (c : Name) (s : String) : Bool :=
  match c with
  | .anonymous => false
  | .str p seg => seg == s || hasComponent p s
  | .num p _ => hasComponent p s

private def auxOf (laws : List Name) (c : Name) : Bool :=
  let c := (privateToUserName? c).getD c
  if (`Model.kernel).isPrefixOf c || (`Model.extern).isPrefixOf c || hasComponent c "extern" then
    false
  else
    laws.any fun l => l != c && l.isPrefixOf c && !(l ++ `stmt).isPrefixOf c

private def sameConst (a b : ConstantInfo) : Bool :=
  a.name == b.name && a.levelParams == b.levelParams && a.type == b.type &&
  match a, b with
  | .thmInfo _, .thmInfo _ => true
  | .axiomInfo x, .axiomInfo y => x.isUnsafe == y.isUnsafe
  | .defnInfo x, .defnInfo y => x.value == y.value && x.safety == y.safety
  | .opaqueInfo x, .opaqueInfo y => x.value == y.value && x.isUnsafe == y.isUnsafe
  | .quotInfo _, .quotInfo _ => true
  | .inductInfo x, .inductInfo y =>
    x.numParams == y.numParams && x.numIndices == y.numIndices && x.all == y.all &&
      x.ctors == y.ctors && x.numNested == y.numNested && x.isRec == y.isRec &&
      x.isUnsafe == y.isUnsafe && x.isReflexive == y.isReflexive
  | .ctorInfo x, .ctorInfo y =>
    x.induct == y.induct && x.cidx == y.cidx && x.numParams == y.numParams &&
      x.numFields == y.numFields && x.isUnsafe == y.isUnsafe
  | .recInfo x, .recInfo y =>
    x.all == y.all && x.numParams == y.numParams && x.numIndices == y.numIndices &&
      x.numMotives == y.numMotives && x.numMinors == y.numMinors && x.k == y.k &&
      x.isUnsafe == y.isUnsafe && x.rules.length == y.rules.length &&
      (x.rules.zip y.rules).all fun (r, s) =>
        r.ctor == s.ctor && r.nfields == s.nfields && r.rhs == s.rhs
  | _, _ => false

/-- Replay `real/Model.olean` against `skel/Model.olean` through Lean's kernel and return the
audit lines (`EXTRA ...`, `LAW ... ok ...`, `LAW ... bad ...`). -/
def run (realDir skelDir sysroot : System.FilePath) (lawArgs : List String) : IO (List String) := do
  let laws := lawArgs.map String.toName
  let (realData, _rReal) ← readModuleData (realDir / "Model.olean")
  let (skelData, _rSkel) ← readModuleData (skelDir / "Model.olean")
  let known : Std.HashSet Name := skelData.constNames.foldl (·.insert ·) {}
  let mut realMap : Std.HashMap Name ConstantInfo := {}
  for c in realData.constants do
    realMap := realMap.insert c.name c
  let mut lines : Array String := #[]
  for c in realData.constNames do
    unless known.contains c do
      let forbiddenKind := match realMap[c]? with
        | some (.axiomInfo _) | some (.opaqueInfo _) => true
        | _ => false
      if forbiddenKind || !auxOf laws c then
        lines := lines.push s!"EXTRA {c}"
  if let some a := skelData.constants.find? fun a => !(realMap[a.name]?).any (sameConst a) then
    for arg in lawArgs do
      lines := lines.push s!"LAW {arg} bad proof text changes declaration {a.name} of the model"
    return lines.toList
  let replay : IO Kernel.Environment := do
    unless realData.imports.map (·.module) == skelData.imports.map (·.module) do
      throw <| IO.userError "the model's imports are not the skeleton's"
    unless realData.constNames == realData.constants.map (·.name) do
      throw <| IO.userError "the model's constant names do not match its constants"
    let mut consts : Std.HashMap Name ConstantInfo := {}
    for c in realData.constants do
      if consts.contains c.name then
        throw <| IO.userError s!"the model declares {c.name} twice"
      consts := consts.insert c.name c
    initSearchPath sysroot
    let base ← importModules skelData.imports {} (trustLevel := 0)
    base.toKernelEnv.replay consts
  let kenv ← match ← replay.toBaseIO with
    | .ok env => pure env
    | .error e =>
      let why := " ".intercalate (((toString e).splitOn "\n").map (·.trimAscii.toString))
      for arg in lawArgs do
        lines := lines.push s!"LAW {arg} bad Lean's kernel rejects the compiled model: {why}"
      return lines.toList
  for (l, arg) in laws.zip lawArgs do
    match kenv.find? l with
    | some (.thmInfo info) =>
      if info.type != mkConst (l ++ `stmt) then
        lines := lines.push s!"LAW {arg} bad its type is not the constant {arg}.stmt"
      else
        let (axs, _) ← (collectAxioms l : CoreM (Array Name)).toIO
          { fileName := "<audit>", fileMap := default } { env := .ofKernelEnv kenv }
        let axs := axs.toList.map toString
        lines := lines.push s!"LAW {arg} ok {" ".intercalate axs}"
    | some _ => lines := lines.push s!"LAW {arg} bad it is not a theorem"
    | none => lines := lines.push s!"LAW {arg} bad it is not declared"
  return lines.toList

end Clever.Proof.Audit
