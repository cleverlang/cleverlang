import Lean
import ARM64.Validation

namespace NatIR.Arm64

open Lean Elab Term in
/-- Embed the file's bytes as a Lean literal. Instruction decoding runs in the kernel. -/
elab "arm64_bytes " relative:str : term => do
  let source := System.FilePath.mk (← readThe Core.Context).fileName
  let some dir := source.parent | throwError "cannot locate ARM64 byte fixture directory"
  let bytes ← IO.FS.readBinFile (dir / relative.getString)
  pure (mkApp (mkConst ``ByteArray.mk) (toExpr bytes.data))

end NatIR.Arm64
