import Clever.Syntax.AST

/-!
# Clever.Syntax.Print — surface AST → Clever source text

Prints declarations the compiler writes itself as Clever text, for reading: `clever expand
--derive F` prints the impls `@derive(...)` generates (SPEC-v3 §3.6, `Core.Derive`). It covers
every expression and statement form; binary operands are parenthesized by precedence (and
comparisons and mixed bitwise operators always, which the parser asks for). Names the compiler
makes up carry a `$` (`show$t0`, `append$`): they keep generated code apart from the user's
names, and are printed as they are, so the text reads as written but does not parse.
-/

namespace Clever.Syntax.Print

/-- `n` levels of two-space indentation. -/
def pad (n : Nat) : String := "".pushn ' ' (2 * n)

def arrayLen : ArrayLen → String
  | .lit n => toString n
  | .name _ n => n

partial def ty : TypeExpr → String
  | .named _ n => n
  | .array _ e l => s!"Array<{ty e}, {arrayLen l}>"
  | .app _ n as => s!"{n}<{", ".intercalate (as.map ty)}>"
  | .intArg _ v => toString v
  | .tuple _ ts => s!"({", ".intercalate (ts.map ty)})"
  | .optional _ t => s!"{ty t}?"
  | .fn _ ps r once recv =>
    let mode : BorrowKind → String
      | .own => "" | .ref => "&" | .refMut => "&mut "
    let args := ps.map fun (m, t) => mode m ++ ty t
    let (recvS, args) := if recv then
        match args with
        | a :: rest => (s!"({a}).", rest)
        | [] => ("", [])
      else ("", args)
    (if once then "once " else "") ++ recvS ++ s!"({", ".intercalate args}) -> {ty r}"

/-- A byte string as a literal: `b"text"` when it is printable ASCII, else `x"hex"`. -/
def bytes (bs : List Nat) : String :=
  if bs.all fun b => b == 9 || b == 10 || b == 13 || (b ≥ 32 && b < 127) then
    "b\"" ++ String.join (bs.map fun b =>
      if b == 10 then "\\n" else if b == 9 then "\\t" else if b == 13 then "\\r"
      else if b == 34 then "\\\"" else if b == 92 then "\\\\"
      else (Char.ofNat b).toString) ++ "\""
  else
    let hex (n : Nat) : String := (Nat.toDigits 16 n).asString
    "x\"" ++ String.join (bs.map fun b => (if b < 16 then "0" else "") ++ hex b) ++ "\""

/-- The text of a string literal piece (UTF-8 bytes) with its escapes. -/
def strText (bs : List Nat) : String :=
  let s := (String.fromUTF8? ⟨bs.toArray.map (·.toUInt8)⟩).getD ""
  String.join (s.toList.map fun c =>
    if c == '\n' then "\\n" else if c == '\t' then "\\t" else if c == '\r' then "\\r"
    else if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '$' then "\\$"
    else c.toString)

def unOp : UnOp → String
  | .neg => "-" | .not => "!" | .bnot => "~"

/-- Does an operand need parentheses under an operator of precedence `outer`? -/
def needsParens (inner : BinOp) (outer : BinOp) (right : Bool) : Bool :=
  -- comparisons do not chain, and a bitwise operator mixed with another reads ambiguously
  let cmp (o : BinOp) := o.prec == 3 || o.prec == 4
  let bit (o : BinOp) := o.prec ≥ 5 && o.prec ≤ 8
  inner.prec < outer.prec || (right && inner.prec == outer.prec) ||
    (cmp inner && cmp outer) || (bit inner && bit outer && inner != outer)

mutual

partial def args (as : List Arg) (ind : Nat) : String :=
  ", ".intercalate (as.map fun (.mk _ n v _) => (n.map (· ++ " = ")).getD "" ++ expr v ind)

/-- An operand of a postfix form (`e.f`, `e[i]`, `e?`): parenthesized unless atomic. -/
partial def atom (e : Expr) (ind : Nat) : String :=
  match e with
  | .intLit .. | .floatLit .. | .boolLit .. | .unitLit .. | .ident .. | .call .. | .tyCall ..
  | .methodCall .. | .field .. | .index .. | .arrayLit .. | .tuple .. | .tupleField ..
  | .bytesLit .. | .strLit .. | .null .. | .safeMember .. | .tryE .. | .unwrap .. | .vecCons ..
  | .bufCons .. => expr e ind
  | _ => s!"({expr e ind})"

partial def operand (e : Expr) (outer : BinOp) (right : Bool) (ind : Nat) : String :=
  match e with
  | .binary _ op .. => if needsParens op outer right then s!"({expr e ind})" else expr e ind
  | .elvis .. | .isE .. | .ifE .. | .whenS .. | .whenE .. | .lambda .. => s!"({expr e ind})"
  | _ => expr e ind

/-- `{ stmts }` at indentation `ind` (the braces' line), the statements one level deeper. -/
partial def block (ss : List Stmt) (ind : Nat) : String :=
  if ss.isEmpty then "{}" else
  "{\n" ++ String.join (ss.map fun s => pad (ind + 1) ++ stmt s (ind + 1) ++ "\n") ++ pad ind ++ "}"

/-- A branch or body: a block as `{ .. }`, anything else as it is. -/
partial def body (e : Expr) (ind : Nat) : String :=
  match e with
  | .block _ ss => block ss ind
  | e => expr e ind

partial def whenPat : WhenPat → String
  | .name _ q => q
  | .isV _ q => s!"is {q}"
  | .lit e => expr e 0

partial def expr (e : Expr) (ind : Nat) : String :=
  match e with
  | .intLit _ v s => toString v ++ (s.map toString).getD ""
  | .floatLit _ m e b =>
    let num := if e == 0 then s!"{m}.0" else s!"{m}e{e}"
    num ++ ((b.map fun n => s!"f{n}").getD "")
  | .boolLit _ b => if b then "true" else "false"
  | .unitLit _ => "()"
  | .ident _ n => n
  | .unary _ op a => unOp op ++ atom a ind
  | .binary _ op l r => s!"{operand l op false ind} {op.toString} {operand r op true ind}"
  | .call _ f as => s!"{f}({args as ind})"
  | .tyCall _ f ts as => s!"{f}<{", ".intercalate (ts.map ty)}>({args as ind})"
  | .methodCall _ r m as => s!"{atom r ind}.{m}({args as ind})"
  | .field _ r n => s!"{atom r ind}.{n}"
  | .index _ a i => s!"{atom a ind}[{expr i ind}]"
  | .ifE _ c t el =>
    s!"if ({expr c ind}) {body t ind}" ++
      ((el.map fun x => s!" else {body x ind}").getD "")
  | .whenE _ arms el =>
    "when {\n" ++ String.join (arms.map fun (.mk _ c b) =>
      pad (ind + 1) ++ s!"{expr c (ind + 1)} -> {body b (ind + 1)}\n") ++
      ((el.map fun x => pad (ind + 1) ++ s!"else -> {body x (ind + 1)}\n").getD "") ++ pad ind ++ "}"
  | .block _ ss => block ss ind
  | .arena _ b => s!"arena {body b ind}"
  | .arrayLit _ es => s!"[{", ".intercalate (es.map (expr · ind))}]"
  | .arrayRepeat _ x n => s!"[{expr x ind}; {arrayLen n}]"
  | .tuple _ es => s!"({", ".intercalate (es.map (expr · ind))})"
  | .tupleField _ r k => s!"{atom r ind}.{k}"
  | .vecCons _ l n m as =>
    s!"Vec<{ty l}, {ty n}>" ++ ((m.map ("." ++ ·)).getD "") ++ s!"({args as ind})"
  | .bytesLit _ bs => bytes bs
  | .strLit _ texts es =>
    let rec go : List (List Nat) → List Expr → String
      | t :: ts, x :: xs => strText t ++ "${" ++ expr x ind ++ "}" ++ go ts xs
      | t :: _, [] => strText t
      | [], _ => ""
    "\"" ++ go texts es ++ "\""
  | .bufCons _ el m as => s!"Buf<{ty el}>" ++ ((m.map ("." ++ ·)).getD "") ++ s!"({args as ind})"
  | .null _ => "null"
  | .safeMember _ r n as => s!"{atom r ind}?.{n}" ++ ((as.map fun a => s!"({args a ind})").getD "")
  | .elvis _ l r => s!"{atom l ind} ?: {atom r ind}"
  | .tryE _ x => s!"{atom x ind}?"
  | .unwrap _ x => s!"{atom x ind}!!"
  | .isE _ x neg q => s!"{atom x ind} {if neg then "!is" else "is"} {q}"
  | .whenS _ subj arms el =>
    s!"when ({expr subj ind}) " ++ "{\n" ++ String.join (arms.map fun (.mk _ ps b) =>
      pad (ind + 1) ++ s!"{", ".intercalate (ps.map whenPat)} -> {body b (ind + 1)}\n") ++
      ((el.map fun x => pad (ind + 1) ++ s!"else -> {body x (ind + 1)}\n").getD "") ++ pad ind ++ "}"
  | .parReduce _ gpu grain idx srcs b =>
    let head := if gpu then "par(gpu) reduce" else "par reduce"
    let g := (grain.map fun x => s!"(grain = {expr x ind}) ").getD ""
    s!"{head} {g}for ({", ".intercalate (idx :: srcs.map (chunkSrc · ind))}) {body b ind}"
  | .lambda _ ps ss =>
    let head := (ps.map fun ps => ", ".intercalate (ps.map (·.2)) ++ " ->").getD ""
    match ss with
    | [.expr _ x] => "{ " ++ (if head.isEmpty then "" else head ++ " ") ++ expr x ind ++ " }"
    | _ =>
      "{ " ++ head ++ "\n" ++ String.join (ss.map fun s => pad (ind + 1) ++ stmt s (ind + 1) ++ "\n") ++
        pad ind ++ "}"

partial def chunkSrc (c : ChunkSrc) (ind : Nat) : String :=
  match c with
  | .mk _ n src size exact elems =>
    if elems then s!"{n} in {atom src ind}.elements()"
    else s!"{n} in {atom src ind}.{if exact then "chunksExact" else "chunks"}({expr size ind})"

partial def lvalue : LValue → String
  | .var _ n => n
  | .index _ b i => s!"{lvalue b}[{expr i 0}]"
  | .field _ b n => s!"{lvalue b}.{n}"

partial def stmt (s : Stmt) (ind : Nat) : String :=
  let annot (t : Option TypeExpr) : String := (t.map fun t => s!": {ty t}").getD ""
  match s with
  | .valDecl _ n t x => s!"val {n}{annot t} = {expr x ind}"
  | .varDecl _ n t x => s!"var {n}{annot t} = {expr x ind}"
  | .assign _ lv op x => s!"{lvalue lv} {(op.map (·.toString)).getD ""}= {expr x ind}"
  | .forRange _ v t lo hi b => s!"for ({v}{annot t} in {expr lo ind} until {expr hi ind}) {block b ind}"
  | .lanesFor _ _ v t lo hi b =>
    s!"lanes for ({v}{annot t} in {expr lo ind} until {expr hi ind}) {block b ind}"
  | .ret _ x => "return" ++ ((x.map fun x => " " ++ expr x ind).getD "")
  | .expr _ x => expr x ind
  | .valTuple _ ps x => s!"val ({", ".intercalate (ps.map (·.getD "_"))}) = {expr x ind}"
  | .forChunks _ m idx srcs b =>
    let head := match m with | .seq => "for" | .cpu => "par for" | .gpu => "par(gpu) for"
    s!"{head} ({", ".intercalate (idx :: srcs.map (chunkSrc · ind))}) {block b ind}"
  | .whileLoop _ c m b =>
    s!"while ({expr c ind}) " ++ ((m.map fun m => s!"decreases ({expr m ind}) ").getD "") ++ block b ind
  | .brk _ => "break"
  | .cont _ => "continue"
  | .forIn _ vs src b =>
    let v := match vs with
      | [x] => x
      | xs => s!"({", ".intercalate xs})"
    s!"for ({v} in {expr src ind}) {block b ind}"

end

/-- `<T: A + B, U>`, or nothing. -/
def tparams (tps : List (Pos × String)) (bounds : List (String × List String)) : String :=
  if tps.isEmpty then "" else
  "<" ++ ", ".intercalate (tps.map fun (_, t) =>
    match bounds.find? (·.1 == t) with
    | some (_, bs@(_ :: _)) => s!"{t}: {" + ".intercalate bs}"
    | _ => t) ++ ">"

def param (p : Param) : String :=
  let m := match p.mode with | .own => "" | .ref => "&" | .refMut => "&mut "
  s!"{p.name}: {m}{ty p.ty}" ++ ((p.default.map fun d => s!" = {expr d 0}").getD "")

/-- A function declaration at indentation `ind`. -/
def funDecl (f : FunDecl) (ind : Nat) : String :=
  let mods := (if f.isExport then "export " else "") ++ (if f.isInline then "inline " else "") ++
    (if f.isPartial then "partial " else "")
  let tps := tparams f.tparams f.bounds
  let tps := if tps.isEmpty then "" else tps ++ " "
  let head := s!"{mods}fun {tps}{f.name}({", ".intercalate (f.params.map param)})" ++
    ((f.ret.map fun t => s!": {ty t}").getD "")
  let dec := if f.decreases.isEmpty then "" else
    s!" decreases ({", ".intercalate (f.decreases.map (expr · ind))})"
  let reqs := String.join (f.requires.map fun (_, c) => s!" requires {expr c ind}")
  let head := head ++ dec ++ reqs
  match f.body with
  | .expr e => s!"{head} = {expr e ind}"
  | .block _ ss => s!"{head} {block ss ind}"
  | .none => head

/-- An `impl` block. -/
def implDecl (d : ImplDecl) : String :=
  let tps := tparams d.tparams d.bounds
  let ms := d.methods.map fun m => pad 1 ++ funDecl m 1
  let laws := d.laws.map fun (_, n, pf, _) => pad 1 ++ s!"law {n} proof by {pf}"
  s!"impl{tps} {d.trait} for {ty d.head} " ++ "{\n" ++ "\n".intercalate (ms ++ laws) ++ "\n}"

/-- A top-level declaration the compiler generated (`impl` or `fun`); other forms are named
in a comment. -/
def decl : Decl → String
  | .impl d => implDecl d
  | .func f => funDecl f 0
  | d => s!"// {d.name}"

end Clever.Syntax.Print
