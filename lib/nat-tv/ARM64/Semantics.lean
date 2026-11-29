import ARM64.Decode

namespace NatIR.Arm64

/-- CMP snapshots the branch-relevant predicates for the subtraction. Complementary
condition codes share a predicate, and branch successors are swapped for the complement. -/
private def comparisonSlots : List (Cmp × Reg) :=
  [(.eq, 32), (.uge, 33), (.ule, 34), (.slt, 35), (.sle, 36)]

private def branchPredicate : Cmp → Reg × Bool
  | .eq => (32, true) | .ne => (32, false)
  | .uge => (33, true) | .ult => (33, false)
  | .ule => (34, true) | .ugt => (34, false)
  | .slt => (35, true) | .sge => (35, false)
  | .sle => (36, true) | .sgt => (36, false)

private def controlCarry : List Reg := List.range 18 ++ comparisonSlots.map Prod.snd

private def target (pc length : Nat) (displacement : Int) : Option Label :=
  let index := Int.ofNat pc + displacement
  if 0 ≤ index && index.toNat < length then some index.toNat else none

private def compareCode (size : Size) (lhs : Reg) (rhs : Operand) (next : Code) : Option Code := do
  if !usable lhs || !Alu.checkRhs .sub size rhs then none
  else
    let b ← rhs.expr size
    pure (comparisonSlots.foldr (fun (cc, reg) tail =>
      .assign reg (.cmp cc size.width (read lhs) b) tail) next)

private def Instr.controlCode (pc length : Nat) (sig : Signature) : Instr → Option Code
  | .ret => some (.exit (.ret ((List.range sig.results.length).map read)))
  | .branch offset => (target pc length offset).map fun dest => .exit (.br dest)
  | .bcond cc offset => do
    let taken ← target pc length offset
    let fallthrough ← target pc length 1
    let (predicate, sense) := branchPredicate cc
    pure (.exit (if sense then .cbr (.var predicate) taken fallthrough
      else .cbr (.var predicate) fallthrough taken))
  | .cbz size reg nonzero offset => do
    if !usable reg then none
    else
      let taken ← target pc length offset
      let fallthrough ← target pc length 1
      let zero := Expr.cmp .eq size.width (read reg) (.lit 0)
      pure (.exit (if nonzero then .cbr zero fallthrough taken else .cbr zero taken fallthrough))
  | .cmp size lhs rhs => do
    let next ← target pc length 1
    compareCode size lhs rhs (.exit (.br next))
  | instr => do
    let next ← target pc length 1
    instr.prepend (.exit (.br next))

abbrev ControlBlocks := List (Label × (List Phi × Code))

def Program.controlBlocks (program : Program) (sig : Signature) : Option ControlBlocks :=
  program.zipIdx.mapM fun (instr, pc) => do
    let code ← instr.controlCode pc program.length sig
    pure (pc, [], code)

private def runControlBlocks (blocks : ControlBlocks) (sig : Signature) (fuel : Nat)
    (input : Inputs) (scratch : Regs) (mem : Memory) : Outcome :=
  runCFG blocks (fun code regs => code.run input controlCarry regs regs)
    fuel 0 none ((argSubst sig).eval input scratch) mem

def Program.controlRun (program : Program) (sig : Signature) (fuel : Nat)
    (input : Inputs) (scratch : Regs) (mem : Memory) : Outcome :=
  match program.controlBlocks sig with
  | none => .failed .badCFG mem
  | some blocks => runControlBlocks blocks sig fuel input scratch mem

private def symbolizeControl (code : Code) : Trace :=
  code.symbolize controlCarry (fun id => .var (.incoming id))

def Program.controlReplay (program : Program) (sig : Signature) (fuel : Nat) : Option Flow :=
  match program.controlBlocks sig with
  | none => none
  | some blocks =>
    replayCFG (blocks.map fun (pc, phis, code) => (pc, phis, symbolizeControl code))
      fuel 0 none (argSubst sig)

theorem Program.controlReplay_sound (program : Program) (sig : Signature) (fuel : Nat)
    (input : Inputs) (scratch : Regs) (mem : Memory) {flow : Flow}
    (h : program.controlReplay sig fuel = some flow) :
    program.controlRun sig fuel input scratch mem = flow.run input scratch mem := by
  unfold Program.controlReplay at h
  unfold Program.controlRun
  cases hc : program.controlBlocks sig with
  | none => simp [hc] at h
  | some blocks =>
    simp only [hc] at h
    change runControlBlocks blocks sig fuel input scratch mem = _
    have replay := replayCFG_sound _ input scratch fuel 0 none (argSubst sig) mem h
    have normalized := runCFG_map blocks symbolizeControl
      (fun code regs => code.run input controlCarry regs regs)
      (fun trace regs => trace.run input regs (fun _ => 0) regs)
      (fun code regs m => code.run_symbolize input controlCarry regs regs regs
        (fun _ => 0) m _ (fun _ => rfl))
      fuel 0 none ((argSubst sig).eval input scratch) mem
    exact normalized.symm.trans replay

theorem Program.controlRun_stable (program : Program) (sig : Signature) (fuel extra : Nat)
    (input : Inputs) (scratch : Regs) (mem : Memory)
    (h : (program.controlRun sig fuel input scratch mem).final) :
    program.controlRun sig (fuel + extra) input scratch mem =
      program.controlRun sig fuel input scratch mem := by
  unfold Program.controlRun at h ⊢
  cases hc : program.controlBlocks sig with
  | none => rfl
  | some blocks =>
    exact runCFG_stable blocks _ fuel extra 0 none ((argSubst sig).eval input scratch) mem
      (by simpa only [hc] using h : (runControlBlocks blocks sig fuel input scratch mem).final)

end NatIR.Arm64
