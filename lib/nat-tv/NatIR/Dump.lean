import NatIR.Soundness

namespace NatIR

namespace Dump

/-- Structural character processing also runs by kernel reduction on dump literals. -/
private def split (delimiter : Char → Bool) (s : String) : List String :=
  let (parts, current) := s.toList.foldl (fun (parts, current) c =>
    if delimiter c then (String.ofList current.reverse :: parts, [])
    else (parts, c :: current)) ([], [])
  (String.ofList current.reverse :: parts).reverse

private def whitespace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r'

private def tokens (line : String) : List String :=
  (split (fun c => whitespace c || c == ',' || c == '[' || c == ']') line).filter (· != "")

private def trim (s : String) : String :=
  String.ofList ((s.toList.dropWhile whitespace).reverse.dropWhile whitespace).reverse

private def numbered (marker : Char) (s : String) (limit : Nat) : Except String Nat := do
  let first :: digits := s.toList | throw s!"expected {marker} number"
  unless first == marker && !digits.isEmpty do throw s!"expected {marker} number, got {s}"
  let n ← digits.foldlM (fun acc c =>
    let digit := c.toNat
    if 48 ≤ digit && digit ≤ 57 then pure (10 * acc + (digit - 48))
    else throw s!"invalid number {s}") 0
  if n < limit then pure n else throw s!"number out of range {s}"

private def reg (s : String) : Except String Reg := numbered '%' s (2^32 - 1)
private def label (s : String) : Except String Label := numbered 'b' s (2^32 - 1)
private def imm (s : String) : Except String Nat := numbered '#' s (2^64)

private def width : String → Except String Width
  | "i1" => pure 1 | "i8" => pure 8 | "i16" => pure 16
  | "i32" => pure 32 | "i64" => pure 64
  | t => throw s!"unsupported scalar type {t}"

private def bin? : String → Option Bin
  | "add" => some .add | "sub" => some .sub | "mul" => some .mul
  | "udiv" => some .udiv | "sdiv" => some .sdiv | "urem" => some .urem | "srem" => some .srem
  | "and" => some .band | "or" => some .bor | "xor" => some .bxor
  | "shl" => some .shl | "lshr" => some .lshr | "ashr" => some .ashr
  | "rotl" => some .rotl | "rotr" => some .rotr
  | "umulh" => some .umulh | "smulh" => some .smulh
  | "umin" => some .umin | "umax" => some .umax
  | _ => none

private def cmp : String → Except String Cmp
  | "eq" => pure .eq | "ne" => pure .ne
  | "ult" => pure .ult | "ule" => pure .ule | "ugt" => pure .ugt | "uge" => pure .uge
  | "slt" => pure .slt | "sle" => pure .sle | "sgt" => pure .sgt | "sge" => pure .sge
  | cc => throw s!"unknown integer condition {cc}"

private abbrev Types := List (Reg × Width)

private def lookup (types : Types) (s : String) : Except String (Reg × Width) := do
  let r ← reg s
  let some t := types.find? (fun t => t.1 == r) | throw s!"undefined register {s}"
  pure t

private def operand (types : Types) (w : Width) (s : String) : Except String (Expr Reg) := do
  let (r, actual) ← lookup types s
  unless w == actual do throw s!"wrong operand width for {s}. Expected i{w}, saw i{actual}"
  pure (.var r)

private def lit (n : Nat) : Expr Reg := .lit (BitVec.ofNat 64 n)

private def address (types : Types) (offset base : String) : Except String (Expr Reg) := do
  let base ← operand types 64 base
  let offset ← imm offset
  pure (if offset == 0 then base else .bin .add 64 base (lit offset))

private def checkedBin (dst : Reg) (op : Bin) (w : Width) (a b : Expr Reg) : Code → Code :=
  let assign := Code.assign dst (.bin op w a b)
  let zeroDivisor := Expr.cmp .eq w b (lit 0)
  let guard := fun cond next => Code.guard cond .undefinedArithmetic next
  match op with
  | .shl | .lshr | .ashr => fun next => guard (.cmp .uge w b (lit w)) (assign next)
  | .udiv | .urem => fun next => guard zeroDivisor (assign next)
  | .sdiv | .srem =>
    let min := Expr.cmp .eq w a (lit (2^(w - 1)))
    let negOne := Expr.cmp .eq w b (lit (2^w - 1))
    fun next => guard zeroDivisor (guard (.bin .band 1 min negOne) (assign next))
  | _ => assign

private def assignment (types : Types) (args : List Width) (dst : Reg)
    (op : String) (w : Width) (operands : List String) : Except String (Code → Code) := do
  let bind := Code.assign dst
  match op, operands with
  | "const", [num] => pure (bind (.lit (narrow w (BitVec.ofNat 64 (← imm num)))))
  | "param", [num] => do
    let i ← imm num
    unless args[i]? == some w do throw s!"parameter {i} disagrees with signature"
    pure (bind (.param w i))
  | "copy", [a] => pure (bind (← operand types w a))
  | "icmp", [cc, a, b] => do
    unless w == 1 do throw "icmp result must be i1"
    let (r, ow) ← lookup types a
    pure (bind (.cmp (← cmp cc) ow (.var r) (← operand types ow b)))
  | "select", [c, a, b] =>
    pure (bind (.select (← operand types 1 c) (← operand types w a) (← operand types w b)))
  | "gaddr", [n] => do
    unless w == 64 do throw "gaddr result must be i64"
    pure (bind (.global (← imm n)))
  | "slotaddr", [n] => do
    unless w == 64 do throw "slotaddr result must be i64"
    pure (bind (.slot (← imm n)))
  | "zext", [a] | "sext", [a] | "trunc", [a] => do
    let (r, src) ← lookup types a
    unless (if op == "trunc" then w < src else w > src) do
      throw s!"invalid width change for {op}"
    pure (bind (.cast (if op == "sext" then .signed else .unsigned) src w (.var r)))
  | "bswap", [a] => do
    unless w == 16 || w == 32 || w == 64 do throw "unsupported bswap width"
    pure (bind (.bswap w (← operand types w a)))
  | "load", [offset, addr] => pure (Code.load dst w (← address types offset addr))
  | _, [a, b] =>
    let some bin := bin? op | throw s!"unsupported value instruction {op}"
    pure (checkedBin dst bin w (← operand types w a) (← operand types w b))
  | _, _ => throw s!"unsupported or malformed value instruction {op} {operands}"

private def effect (types : Types) (args : List Width) :
    List String → Except String (Code → Code)
  | dst :: "=" :: op :: ty :: operands => do
    assignment types args (← reg dst) op (← width ty) operands
  | ["store", offset, value, base] => do
    let (r, w) ← lookup types value
    pure (Code.store w (← address types offset base) (.var r))
  | ["trapif", code, cond] => do
    pure (Code.guard (← operand types 1 cond) (.trap (← imm code)))
  | line => throw s!"unsupported or misplaced instruction {line}"

private def terminator (types : Types) : List String → Except String (Exit Reg × Option (List Width))
  | "ret" :: values => do
    let ts ← values.mapM (lookup types)
    pure (.ret (ts.map fun (r, _) => .var r), some (ts.map Prod.snd))
  | ["br", b] => do pure (.br (← label b), none)
  | ["cbr", c, y, n] => do pure (.cbr (← operand types 1 c) (← label y) (← label n), none)
  | ["trap", n] => do pure (.trap (← imm n), none)
  | line => throw s!"unsupported block terminator {line}"

private def phiArgs (types : Types) (w : Width) : List String → Except String (List (Label × Reg))
  | [] => pure []
  | pred :: value :: rest => do
    unless pred.toList.getLast? == some ':' do throw "missing colon in phi edge"
    let edge ← label (String.ofList pred.toList.dropLast)
    let (r, actual) ← lookup types value
    unless w == actual do throw "phi operands must match its result width"
    pure ((edge, r) :: (← phiArgs types w rest))
  | _ => throw "malformed phi operands"

private def isPhi : List String → Bool
  | _ :: "=" :: "phi" :: _ => true
  | _ => false

private def phi (types : Types) : List String → Except String Phi
  | dst :: "=" :: "phi" :: ty :: operands => do
    let w ← width ty
    pure ⟨← reg dst, w, ← phiArgs types w operands⟩
  | _ => throw "malformed phi"

private abbrev RawBlock := Label × List (List String)

private def readBlocks (lines : List String) : Except String (List RawBlock) := do
  let mut done : List RawBlock := []
  let mut current : Option Label := none
  let mut body := []
  for line in lines do
    let line := trim line
    if line.toList.getLast? == some ':' then
      if let some b := current then done := (b, body.reverse) :: done
      current := some (← label (String.ofList line.toList.dropLast))
      body := []
    else if line != "" then
      if current.isNone then throw "instruction before entry label"
      body := tokens line :: body
  let some b := current | throw "no blocks"
  pure ((b, body.reverse) :: done).reverse

private def defType : List String → Except String (Option (Reg × Width))
  | dst :: "=" :: _ :: ty :: _ => do pure (some (← reg dst, ← width ty))
  | _ => pure none

private def readBlock (types : Types) (args : List Width) (block : RawBlock) :
    Except String (Label × Block × Option (List Width)) := do
  let (b, lines) := block
  let (phis, body) := lines.span isPhi
  let some last := body.getLast? | throw s!"b{b} has no terminator"
  let (term, results) ← terminator types last
  let code ← body.dropLast.foldrM (fun line next => do pure ((← effect types args line) next))
    (.exit term)
  pure (b, ⟨← phis.mapM (phi types), code⟩, results)

private def targets : Code → List Label
  | .exit (.br b) => [b]
  | .exit (.cbr _ y n) => [y, n]
  | .exit _ => []
  | .assign _ _ next | .load _ _ _ next | .store _ _ _ next | .guard _ _ next => targets next

private def renameExpr (name : Reg → Reg) : Expr Reg → Expr Reg
  | .var id => .var (name id)
  | .lit x => .lit x
  | .param w i => .param w i
  | .global i => .global i
  | .slot i => .slot i
  | .bin op w a b => .bin op w (renameExpr name a) (renameExpr name b)
  | .cmp op w a b => .cmp op w (renameExpr name a) (renameExpr name b)
  | .bswap w a => .bswap w (renameExpr name a)
  | .cast k s d a => .cast k s d (renameExpr name a)
  | .select c y n => .select (renameExpr name c) (renameExpr name y) (renameExpr name n)

private def renameExit (name : Reg → Reg) : Exit Reg → Exit Reg
  | .ret values => .ret (values.map (renameExpr name))
  | .cbr cond y n => .cbr (renameExpr name cond) y n
  | .br target => .br target
  | .trap code => .trap code

private def renameCode (name : Reg → Reg) : Code → Code
  | .exit term => .exit (renameExit name term)
  | .assign dst rhs next => .assign (name dst) (renameExpr name rhs) (renameCode name next)
  | .load dst w addr next => .load (name dst) w (renameExpr name addr) (renameCode name next)
  | .store w addr value next =>
    .store w (renameExpr name addr) (renameExpr name value) (renameCode name next)
  | .guard cond fault next => .guard (renameExpr name cond) fault (renameCode name next)

/-- Intern SSA names by definition order, with the cross-block interface and phi results first. Diagnostic
arena numbers can differ when earlier passes allocate additional instructions. -/
private def internRegs (f : Function) (ids : List Reg) : Function :=
  let phiDests := f.blocks.flatMap fun (_, b) => b.phis.map Phi.dst
  let interface := f.carry ++ phiDests
  let (crossBlock, localOnly) := ids.partition interface.contains
  -- All identifiers in a parsed use or definition are in ids, and definitions are distinct.
  let name := fun r => (crossBlock ++ localOnly).idxOf r
  let blocks := f.blocks.map fun (b, block) =>
    let phis := block.phis.map fun phi =>
      { phi with dst := name phi.dst
                 incoming := phi.incoming.map fun (pred, r) => (pred, name r) }
    (b, ⟨phis, renameCode name block.code⟩)
  { f with blocks }

/-- Parse one function from the compiler's diagnostic SSA dump (arena IDs, first result in header). -/
def parseFunction (text : String) : Except String Function := do
  let header :: lines := split (· == '\n') text | throw "missing function header"
  let [name, params, result] := split (fun c => c == '(' || c == ')') header
    | throw "malformed function header"
  let 'f' :: 'u' :: 'n' :: ' ' :: '@' :: _ :: _ := name.toList
    | throw "missing function name"
  let [":", result, "{"] := tokens result | throw "malformed result header"
  let primary ← if result == "void" then pure [] else do pure [← width result]
  let args ← (tokens params).mapM width
  let rest := lines.filter (fun line => trim line != "")
  unless rest.getLast? == some "}" do throw "missing closing brace"
  let raw ← readBlocks rest.dropLast
  let some (entry, _) := raw.head? | throw "no entry block"
  let labels := raw.map Prod.fst
  unless labels.eraseDups == labels do throw "duplicate block label"
  let types ← (raw.flatMap Prod.snd).filterMapM defType
  let ids := types.map Prod.fst
  unless ids.eraseDups == ids do throw "duplicate register definition"
  let parsed ← raw.mapM (readBlock types args)
  let returns := parsed.filterMap (fun (_, _, types) => types)
  let results := returns.headD primary
  unless results.take 1 == primary && returns.all (· == results) do
    throw "inconsistent return signature"
  let blocks := parsed.map fun (b, block, _) => (b, block)
  let edges := blocks.flatMap fun (b, block) => (targets block.code).map fun dst => (b, dst)
  unless edges.all (fun (_, dst) => labels.contains dst) do throw "unknown branch target"
  for (b, block) in blocks do
    let preds := ((edges.filter (fun (_, dst) => b == dst)).map Prod.fst).eraseDups.mergeSort
    for p in block.phis do
      unless b != entry && (p.incoming.map Prod.fst).mergeSort == preds do
        throw s!"incorrect predecessor list for phi %{p.dst}"
  pure (internRegs ⟨⟨args, results⟩, entry, blocks⟩ ids)

end Dump

def validateDumps (pre post : String) : Bool :=
  match Dump.parseFunction pre, Dump.parseFunction post with
  | .ok p, .ok q => validate p q
  | _, _ => false

def DumpEquiv (pre post : String) : Prop :=
  ∃ p q, Dump.parseFunction pre = .ok p ∧ Dump.parseFunction post = .ok q ∧ SemEquiv p q

theorem validate_dumps_sound {pre post : String} (accepted : validateDumps pre post = true) :
    DumpEquiv pre post := by
  unfold validateDumps at accepted
  split at accepted
  · rename_i p q hp hq
    exact ⟨p, q, hp, hq, validate_sound accepted⟩
  · contradiction

end NatIR
