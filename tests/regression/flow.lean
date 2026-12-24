import Clever.Driver

open Clever Clever.Flow

-- Compile natively like Clever.Tests.Optimize: InterpFast uses inline accessors.
-- Two calls per level, but exactly one fact per summary, not one per path.
private def diamond (depth : Nat) : String := Id.run do
  let mut src := "fun lvl0(b: &mut Buf<U8>) { b[0] = 7u8 }\n"
  for i in [:depth] do
    src := src ++ s!"fun lvl{i+1}(b: &mut Buf<U8>) \{\n  lvl{i}(b)\n  lvl{i}(b)\n  val done = 1u8\n}\n"
  return src

def main : IO Unit := do
  let p ← IO.ofExcept (Driver.frontend (diamond 24))
  let summaries := Lower.cowSummaries (p.funcs.foldl (fun m f => m.insert f.name f) {})
  for i in [:25] do
    unless (summaries[s!"lvl{i}"]?).map (·.est) == some [["b"]] do
      throw (IO.userError s!"lvl{i} lost or duplicated the established uniqueness fact")
  -- Isolate an explicit stack guard from the implicit recursion check points.
  let m : Module := { funcs := [{
    name := "f", params := [], results := [], locals := [],
    body := [.trap .stackOverflow 0], export_ := some "f" }] }
  for strict in [false, true] do
    let core : Core.Program := { funcs := [{
      name := "f", params := [], ret := .unit, body := none,
      noabort := true, noabortStrict := strict }] }
    let [v] := NoAbort.verdicts core m | throw (IO.userError "missing noabort verdict")
    unless v.ok == !strict && v.reach.checkPoints == 1 && v.reach.sites.isEmpty do
      throw (IO.userError v.line)
  if (NoAbort.checkFreestanding m).2 then throw (IO.userError "freestanding accepted a stack trap")
  -- A two-word immediate must not collide with a case matching its low word.
  let hi : Nat := 1 <<< 64
  for (scrut, want) in [(0, 10), (hi, 20), (hi + 1, 30)] do
    let m : Module := { funcs := [{
      name := "sw", params := [], results := [.bv .w64], locals := [],
      body := [.switch (.imm .w128 scrut) .w128
        [([hi], [.ret [.imm .w64 20]]), ([0], [.ret [.imm .w64 10]])] [.ret [.imm .w64 30]]] }] }
    let cfg : Interp.Config := { fuel := 10000 }
    let result ← IO.ofExcept (InterpFast.callFuncWith cfg m "sw" [] .empty {} [] (strict := true))
    let .returned [.bv .w64 actual] := result.outcome | throw (IO.userError "switch trapped")
    unless actual == want do throw (IO.userError s!"switch({scrut}) = {actual}, expected {want}")
  IO.println "ok: 25 exact COW summaries, stack obligations, 128-bit switch"
