import NatIR.Fixture
import NatIR.Arm64

namespace NatIR.Arm64

private def integer (text : String) : Option Nat := do
  let text := if text.startsWith "#" then (text.drop 1).toString else text
  if text.startsWith "0x" then
    ((text.drop 2).toString.toList).foldlM (fun acc ch => do
      let n ← if '0' ≤ ch && ch ≤ '9' then some (ch.toNat - '0'.toNat)
        else if 'a' ≤ ch && ch ≤ 'f' then some (ch.toNat - 'a'.toNat + 10) else none
      pure (16 * acc + n)) 0
  else text.toNat?

private def reg (text : String) : Option (Size × Nat) := do
  let first :: rest := text.toList | none
  let size ← match first with
    | 'x' => some Size.x
    | 'w' => some Size.w
    | _ => none
  let num := String.ofList rest
  if num == "zr" then some (size, 31) else
    let n ← num.toNat?
    if n < 31 then some (size, n) else none

private def typedReg (size : Size) (text : String) : Option Nat := do
  let (actual, idx) ← reg text
  if size = actual then some idx else none

private def operand (size : Size) (text : String) : Option Operand :=
  if text.startsWith "#" then
    (integer text).bind fun n =>
      if n < 2^size.width then some (.imm (BitVec.ofNat 64 n)) else none
  else (typedReg size text).map Operand.reg

private def alu : String → Option Alu
  | "add" => some .add | "sub" => some .sub
  | "eor" => some .eor | "orr" => some .orr | "and" => some .and
  | "lsl" => some .lsl | "lsr" => some .lsr | "ror" => some .ror
  | _ => none

private def looseTokens (line : String) : List String :=
  ((((line.replace "\t" " ").replace "," " ").splitOn ";").headD "").splitOn " "
    |>.filter (!·.isEmpty)

private def instruction : List String → Option Instr
  | ["ret"] => some .ret
  | ["mov", dst, src] => do
    let (size, dst) ← reg dst
    pure (.mov size dst (← operand size src))
  | [op, dst, imm] => do
    let (size, dst) ← reg dst
    let imm ← integer imm
    if op == "movz" then some (.movz size dst imm 0)
    else if op == "movn" then some (.movn size dst imm 0)
    else if op == "movk" then some (.movk size dst imm 0) else none
  | [op, dst, imm, "lsl", shift] => do
    let (size, dst) ← reg dst
    let imm ← integer imm
    let shift ← integer shift
    if op == "movz" then some (.movz size dst imm shift)
    else if op == "movn" then some (.movn size dst imm shift)
    else if op == "movk" then some (.movk size dst imm shift) else none
  | [op, dst, lhs, rhs] => do
    let (size, dst) ← reg dst
    pure (.alu (← alu op) size dst (← typedReg size lhs) (← operand size rhs))
  | _ => none

/-- Parse LLVM's instruction rows including their address and 32-bit encoding columns. -/
def parseAssembly (text : String) : Except String Program :=
  (text.splitOn "\n").filterMapM fun line =>
    if line.trimAscii.isEmpty then pure none
    else match looseTokens line with
      | address :: encoding :: body =>
        if address.endsWith ":" && encoding.length == 8 &&
            (integer ("0x" ++ encoding)).isSome then
          match instruction body with
          | some instr => pure (some instr)
          | none => throw s!"unsupported ARM64 instruction {line}"
        else throw s!"malformed ARM64 instruction row {line}"
      | _ => throw s!"malformed ARM64 instruction row {line}"

deriving instance Lean.ToExpr for Size
deriving instance Lean.ToExpr for Alu
deriving instance Lean.ToExpr for Shift
deriving instance Lean.ToExpr for Operand
deriving instance Lean.ToExpr for Instr

open Lean Elab Term in
elab "arm64_dump " relative:str : term => do
  let source := System.FilePath.mk (← readThe Core.Context).fileName
  let some dir := source.parent | throwError "cannot locate ARM64 fixture directory"
  let path := dir / relative.getString
  match parseAssembly (← IO.FS.readFile path) with
  | .ok p => pure (Lean.toExpr p)
  | .error message => throwError "invalid ARM64 dump {path}\n{message}"

end NatIR.Arm64
