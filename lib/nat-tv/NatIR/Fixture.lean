import Lean
import NatIR.Dump

namespace NatIR

deriving instance Lean.ToExpr for Bin
deriving instance Lean.ToExpr for Cmp
deriving instance Lean.ToExpr for Cast
deriving instance Lean.ToExpr for Expr
deriving instance Lean.ToExpr for Fault
deriving instance Lean.ToExpr for Exit
deriving instance Lean.ToExpr for Code
deriving instance Lean.ToExpr for Phi
deriving instance Lean.ToExpr for Block
deriving instance Lean.ToExpr for Signature
deriving instance Lean.ToExpr for Function

open Lean Elab Term in
/-- Parse a diagnostic dump at elaboration and emit an ordinary Lean constructor term.
The kernel checks the resulting validation theorem on that term. -/
elab "natir_dump " relative:str : term => do
  let source := System.FilePath.mk (← readThe Core.Context).fileName
  let some dir := source.parent | throwError "cannot locate NatIR fixture directory"
  let path := dir / relative.getString
  match Dump.parseFunction (← IO.FS.readFile path) with
  | .ok f => pure (Lean.toExpr f)
  | .error message => throwError "invalid NatIR dump {path}\n{message}"

end NatIR
