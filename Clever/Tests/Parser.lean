import Clever.Syntax.Parser

/-!
# Parser / lexer tests

Not part of the main build. Run with

    lake build Clever.Syntax.Parser && lake env lean Clever/Tests/Parser.lean

Every `#guard` must hold; the file fails to elaborate otherwise. ASTs are compared through a
position-free S-expression printer (`showExpr`, `showStmt`, `showDecl`), plus explicit
position checks.
-/

namespace Clever.Tests.Parser
open Clever Clever.Syntax

/-! ## Position-free printer -/

partial def showTy : TypeExpr → String
  | .named _ n => n
  | .array _ e (.lit n) => s!"Array<{showTy e}, {n}>"
  | .array _ e (.name _ n) => s!"Array<{showTy e}, {n}>"
  | .app _ n args => s!"{n}<{", ".intercalate (args.map showTy)}>"
  | .intArg _ v => toString v
  | .tuple _ ts => s!"({", ".intercalate (ts.map showTy)})"
  | .optional _ i => s!"{showTy i}?"
  | .fn _ ps r once hr =>
    let fmt (m : BorrowKind) (t : TypeExpr) :=
      (match m with | .own => "" | .ref => "&" | .refMut => "&mut ") ++ showTy t
    let pre := if once then "once " else ""
    match hr, ps with
    | true, (rm, rt) :: rest =>
      s!"{pre}({fmt rm rt}).({", ".intercalate (rest.map fun (m, t) => fmt m t)}) -> {showTy r}"
    | _, _ =>
      s!"{pre}({", ".intercalate (ps.map fun (m, t) => fmt m t)}) -> {showTy r}"

def showLen : ArrayLen → String
  | .lit n => toString n
  | .name _ n => n

def showUn : UnOp → String
  | .neg => "neg" | .not => "!" | .bnot => "~"

mutual
partial def showExpr : Expr → String
  | .intLit _ v none => toString v
  | .intLit _ v (some s) => s!"{v}:{s}"
  | .boolLit _ b => toString b
  | .unitLit _ => "()"
  | .ident _ n => n
  | .unary _ op a => s!"({showUn op} {showExpr a})"
  | .binary _ op l r => s!"({op.toString} {showExpr l} {showExpr r})"
  | .call _ f args => s!"(call {f}{showArgs args})"
  | .methodCall _ r m args => s!"(.{m} {showExpr r}{showArgs args})"
  | .field _ r n => s!"(. {showExpr r} {n})"
  | .index _ a i => s!"(idx {showExpr a} {showExpr i})"
  | .ifE _ c t none => s!"(if {showExpr c} {showExpr t})"
  | .ifE _ c t (some e) => s!"(if {showExpr c} {showExpr t} {showExpr e})"
  | .whenE _ arms e =>
    let as := arms.map fun a => s!" ({showExpr a.cond} -> {showExpr a.body})"
    let el := match e with | some e => s!" (else -> {showExpr e})" | none => ""
    s!"(when{String.join as}{el})"
  | .block _ ss => "{" ++ "; ".intercalate (ss.map showStmt) ++ "}"
  | .arrayLit _ es => "[" ++ ", ".intercalate (es.map showExpr) ++ "]"
  | .arrayRepeat _ e n => s!"[{showExpr e}; {showLen n}]"
  | .tuple _ es => "(tuple " ++ " ".intercalate (es.map showExpr) ++ ")"
  | .tupleField _ r k => s!"(.{k} {showExpr r})"
  | .vecCons _ l n m args =>
    s!"(Vec<{showTy l}, {showTy n}>{(m.map ("." ++ ·)).getD ""}{showArgs args})"
  | _ => "<expr>"

partial def showArgs (args : List Arg) : String :=
  String.join <| args.map fun a =>
    match a.name with
    | some n => s!" {n}={showExpr a.value}"
    | none => s!" {showExpr a.value}"

partial def showLV : LValue → String
  | .var _ n => n
  | .index _ b i => s!"(idx {showLV b} {showExpr i})"
  | .field _ b n => s!"(. {showLV b} {n})"

partial def showStmt : Stmt → String
  | .valDecl _ n t e => s!"(val {n}{showOptTy t} {showExpr e})"
  | .varDecl _ n t e => s!"(var {n}{showOptTy t} {showExpr e})"
  | .assign _ lv none e => s!"(= {showLV lv} {showExpr e})"
  | .assign _ lv (some op) e => s!"({op.toString}= {showLV lv} {showExpr e})"
  | .forRange _ v t lo hi body =>
    s!"(for {v}{showOptTy t} {showExpr lo} {showExpr hi} " ++ "{" ++
      "; ".intercalate (body.map showStmt) ++ "})"
  | .ret _ none => "(return)"
  | .ret _ (some e) => s!"(return {showExpr e})"
  | .valTuple _ pats e =>
    s!"(val ({", ".intercalate (pats.map (·.getD "_"))}) {showExpr e})"
  | .forChunks _ par idx srcs body =>
    let ss := srcs.map fun s =>
      s!"{s.name} in {showExpr s.src}.{if s.exact then "chunksExact" else "chunks"}({showExpr s.size})"
    s!"({match par with | .seq => "" | .cpu => "par " | .gpu => "par(gpu) "}for {idx}, {", ".intercalate ss} " ++ "{" ++
      "; ".intercalate (body.map showStmt) ++ "})"
  | .lanesFor _ _ v t lo hi body =>
    s!"(lanes for {v}{showOptTy t} {showExpr lo} {showExpr hi} " ++ "{" ++
      "; ".intercalate (body.map showStmt) ++ "})"
  | .expr _ e => showExpr e
  | _ => "<stmt>"

partial def showOptTy : Option TypeExpr → String
  | some t => s!": {showTy t}"
  | none => ""
end

def showMode : BorrowKind → String
  | .own => "" | .ref => "&" | .refMut => "&mut "

def showParams (ps : List Param) : String :=
  ", ".intercalate (ps.map fun p => s!"{p.name}: {showMode p.mode}{showTy p.ty}")

partial def showDecl : Decl → String
  | .const d => s!"(const {d.name}: {showTy d.ty} {showExpr d.value})"
  | .data d =>
    let fs := d.fields.map fun f =>
      s!"{if f.mutable then "var" else "val"} {f.name}: {showTy f.ty}"
    s!"(data {d.name}({", ".intercalate fs}))"
  | .func d =>
    let mods := (if d.isExport then "export " else "") ++ (if d.isExtern then "extern " else "") ++
      (if d.isConst then "const " else "")
    let ret := match d.ret with | some t => s!": {showTy t}" | none => ""
    let body := match d.body with
      | .expr e => s!" = {showExpr e}"
      | .block _ ss => " {" ++ "; ".intercalate (ss.map showStmt) ++ "}"
      | .none => ""
    s!"({mods}fun {d.name}({showParams d.params}){ret}{body})"
  | .law d =>
    let pr := match d.proof with | some p => s!" proof[{p}]" | none => ""
    s!"(law {d.name}({showParams d.params}): {showExpr d.claim}{pr})"
  | .module _ n ps ds => s!"(module {n}({showParams ps}) {"{"}{"; ".intercalate (ds.map showDecl)}})"
  | .inst d => s!"(instance {d.name} = {d.module}({", ".intercalate (d.args.map showExpr)}))"
  | _ => "<decl>"

/-! ## Helpers -/

def prog (src : String) : String :=
  match Parser.parseProgram src with
  | .ok p => "\n".intercalate (p.decls.map showDecl)
  | .error e => s!"ERR {e}"

/-- Parse `src` as the body expression of a function. -/
def pexpr (src : String) : String :=
  match Parser.parseProgram ("fun t() = " ++ src) with
  | .ok { decls := [.func { body := .expr e, .. }], .. } => showExpr e
  | .ok p => s!"UNEXPECTED {"\n".intercalate (p.decls.map showDecl)}"
  | .error e => s!"ERR {e}"

/-- Parse `src` as the statements of a block body (the block starts on line 1, so the
statements start on line 2). -/
def pstmts (src : String) : String :=
  match Parser.parseProgram ("fun t() {\n" ++ src ++ "\n}") with
  | .ok { decls := [.func { body := .block _ ss, .. }], .. } => " | ".intercalate (ss.map showStmt)
  | .ok p => s!"UNEXPECTED {"\n".intercalate (p.decls.map showDecl)}"
  | .error e => s!"ERR {e}"

/-- The error message (or `OK`). -/
def perr (src : String) : String :=
  match Parser.parseProgram src with
  | .ok _ => "OK"
  | .error e => e

def lexToks (src : String) : List Tok :=
  match Lexer.tokenize src with
  | .ok ts => ts.toList.map (·.tok)
  | .error _ => []

def lexErr (src : String) : String :=
  match Lexer.tokenize src with
  | .ok _ => "OK"
  | .error e => e

def lexPos (src : String) : List (Nat × Nat × Nat × Nat) :=
  match Lexer.tokenize src with
  | .ok ts => ts.toList.map fun t => (t.pos.line, t.pos.col, t.stop.line, t.stop.col)
  | .error _ => []

def firstDecl (src : String) : Option Decl :=
  match Parser.parseProgram src with
  | .ok { decls := d :: _, .. } => some d
  | _ => none

/-! ## Lexer -/

-- integer literals
#guard lexToks "0" == [.intLit 0 none "0", .eof]
#guard lexToks "1_000_000" == [.intLit 1000000 none "1_000_000", .eof]
#guard lexToks "0xFF" == [.intLit 255 none "0xFF", .eof]
#guard lexToks "0XfFu8" == [.intLit 255 (some .u8) "0XfFu8", .eof]
#guard lexToks "0b1010" == [.intLit 10 none "0b1010", .eof]
#guard lexToks "0B1111_0000u16" == [.intLit 240 (some .u16) "0B1111_0000u16", .eof]
#guard lexToks "1u8 2u16 3u32 4u64 5u128" ==
  [.intLit 1 (some .u8) "1u8", .intLit 2 (some .u16) "2u16", .intLit 3 (some .u32) "3u32",
   .intLit 4 (some .u64) "4u64", .intLit 5 (some .u128) "5u128", .eof]
#guard lexToks "0xFFFF_FFFF_0000_0001u64" ==
  [.intLit 0xFFFFFFFF00000001 (some .u64) "0xFFFF_FFFF_0000_0001u64", .eof]
-- unbounded: range checking is Elab's job
#guard lexToks "340282366920938463463374607431768211456" ==
  [.intLit (2^128) none "340282366920938463463374607431768211456", .eof]
#guard lexToks "0xb" == [.intLit 11 none "0xb", .eof]
#guard lexToks "007" == [.intLit 7 none "007", .eof]
#guard lexErr "x = 12abc" == "1:5: invalid suffix `abc` on integer literal `12abc` (expected u8 .. u128 or i8 .. i128)"
#guard lexErr "1u7" == "1:1: invalid suffix `u7` on integer literal `1u7` (expected u8 .. u128 or i8 .. i128)"
#guard lexErr "0x" == "1:1: expected digits after `0x` in integer literal `0x`"
#guard lexErr "0xu8" == "1:1: expected digits after `0x` in integer literal `0xu8`"
#guard lexErr "0b102" == "1:1: invalid digit `2` in binary literal `0b102`"
#guard lexErr "1_" == "1:1: `_` in integer literal `1_` must be between digits"
#guard lexErr "1_u8" == "1:1: `_` in integer literal `1_u8` must be between digits"
#guard lexErr "0x_FF" == "1:1: `_` in integer literal `0x_FF` must be between digits"
#guard (lexToks "_x1 x_2").take 2 == [.ident "_x1", .ident "x_2"]

-- keywords vs contextual words
#guard lexToks "fun val var mut by copy U64 Array proof" ==
  [.kw .fun, .kw .val, .kw .var, .kw .mut, .ident "by", .ident "copy", .ident "U64",
   .ident "Array", .ident "proof", .eof]

-- operators, maximal munch
#guard lexToks "+ +% += +%= - -% -= -%= -> * *% *= *%= / /= % %=" ==
  [.plus, .plusWrap, .plusEq, .plusWrapEq, .minus, .minusWrap, .minusEq, .minusWrapEq, .arrow,
   .star, .starWrap, .starEq, .starWrapEq, .slash, .slashEq, .percent, .percentEq, .eof]
#guard lexToks "& && &= | || |= ^ ^= ~ << <<= >> >>= < <= > >= == != ! =" ==
  [.amp, .andAnd, .ampEq, .pipe, .orOr, .pipeEq, .caret, .caretEq, .tilde, .shl, .shlEq,
   .shr, .shrEq, .lt, .le, .gt, .ge, .eqEq, .bangEq, .bang, .assign, .eof]
#guard lexToks "(){}[],:;." ==
  [.lparen, .rparen, .lbrace, .rbrace, .lbracket, .rbracket, .comma, .colon, .semi, .dot, .eof]
#guard lexToks "a+%b" == [.ident "a", .plusWrap, .ident "b", .eof]
#guard lexToks "x.toU64()" == [.ident "x", .dot, .ident "toU64", .lparen, .rparen, .eof]
#guard lexToks "1.toU64()" ==
  [.intLit 1 none "1", .dot, .ident "toU64", .lparen, .rparen, .eof]

-- comments and newlines
#guard lexToks "a // comment\nb" == [.ident "a", .newline, .ident "b", .eof]
#guard lexToks "a\n\n\n  \n b" == [.ident "a", .newline, .ident "b", .eof]
#guard lexToks "a\n// c\n\n// d\nb" == [.ident "a", .newline, .ident "b", .eof]
#guard lexToks "a /* x */ b" == [.ident "a", .ident "b", .eof]
#guard lexToks "a /* x\n y */ b" == [.ident "a", .newline, .ident "b", .eof]
#guard lexToks "a /* /* nested */ still comment */ b" == [.ident "a", .ident "b", .eof]
#guard lexToks "a\r\nb" == [.ident "a", .newline, .ident "b", .eof]
#guard lexToks "" == [.eof]
#guard lexToks "a // trailing" == [.ident "a", .eof]
#guard lexErr "a /* never closed" == "1:3: unterminated block comment"
#guard lexErr "a /* /* */" == "1:3: unterminated block comment"
#guard lexErr "val s = \"str\"" == "OK"
#guard lexErr "a\n  @" == "2:3: expected an attribute name after `@`"
#guard lexErr "a\tb\x01" == "1:4: unexpected character `U+1`"

-- positions: (line, col, stopLine, stopCol)
#guard lexPos "val x = 0xFF\n  y" ==
  [(1, 1, 1, 4), (1, 5, 1, 6), (1, 7, 1, 8), (1, 9, 1, 13), (1, 13, 2, 1), (2, 3, 2, 4),
   (2, 4, 2, 4)]
#guard lexPos "a +%= b" == [(1, 1, 1, 2), (1, 3, 1, 6), (1, 7, 1, 8), (1, 8, 1, 8)]
-- columns count code points
#guard lexPos "/* é */ x" == [(1, 9, 1, 10), (1, 10, 1, 10)]

-- proof text
#guard lexToks "law l(x: U64): x == x proof by simp" ==
  [.kw .law, .ident "l", .lparen, .ident "x", .colon, .ident "U64", .rparen, .colon,
   .ident "x", .eqEq, .ident "x", .proofText "simp", .eof]
#guard lexToks "law l: true\n  proof by\n    intro x\n\n    simp [foo]  \n      <;> omega\nfun f() = 1" ==
  [.kw .law, .ident "l", .colon, .kw .true, .newline,
   .proofText "intro x\n\nsimp [foo]\n  <;> omega", .newline,
   .kw .fun, .ident "f", .lparen, .rparen, .assign, .intLit 1 none "1", .eof]
-- trailing blank lines are not part of the block; the block ends at a dedent
#guard lexToks "law l: true\n  proof by decide\n\n\nlaw m: false" ==
  [.kw .law, .ident "l", .colon, .kw .true, .newline, .proofText "decide", .newline,
   .kw .law, .ident "m", .colon, .kw .false, .eof]
-- rest of line plus an indented continuation
#guard lexToks "law l: true\n  proof by simp\n    omega" ==
  [.kw .law, .ident "l", .colon, .kw .true, .newline, .proofText "simp\nomega", .eof]
-- `proof` outside a law, or not followed by `by`, is an identifier
#guard lexToks "fun f(proof: U64) = proof" ==
  [.kw .fun, .ident "f", .lparen, .ident "proof", .colon, .ident "U64", .rparen, .assign,
   .ident "proof", .eof]
#guard (lexToks "law l(proof: Bool): proof").contains (.ident "proof")
#guard lexToks "fun f() = proof by" ==
  [.kw .fun, .ident "f", .lparen, .rparen, .assign, .ident "proof", .ident "by", .eof]
#guard (lexToks "law l: true proof byx").contains (.ident "byx")
-- proof text keeps Lean syntax verbatim (`--` comments, `//`, braces)
#guard lexToks "law l: true proof by simp -- done {x} // y" ==
  [.kw .law, .ident "l", .colon, .kw .true, .proofText "simp -- done {x} // y", .eof]
#guard lexPos "law l: true\n  proof by rfl\nx" ==
  [(1, 1, 1, 4), (1, 5, 1, 6), (1, 6, 1, 7), (1, 8, 1, 12), (1, 12, 2, 1), (2, 3, 2, 15),
   (2, 15, 3, 1), (3, 1, 3, 2), (3, 2, 3, 2)]

/-! ## Expressions: precedence and associativity -/

#guard pexpr "1 + 2 * 3" == "(+ 1 (* 2 3))"
#guard pexpr "1 * 2 + 3" == "(+ (* 1 2) 3)"
#guard pexpr "a - b - c" == "(- (- a b) c)"
#guard pexpr "a / b % c *% d" == "(*% (% (/ a b) c) d)"
#guard pexpr "a +% b -% c * d" == "(-% (+% a b) (* c d))"
#guard pexpr "a << 1 + b" == "(<< a (+ 1 b))"
#guard pexpr "a & b ^ c | d" == "(| (^ (& a b) c) d)"
#guard pexpr "a | b ^ c & d" == "(| a (^ b (& c d)))"
#guard pexpr "x & m == 0" == "(== (& x m) 0)"
#guard pexpr "a < b == c >= d" == "(== (< a b) (>= c d))"
#guard pexpr "a || b && c" == "(|| a (&& b c))"
#guard pexpr "a && b || c && d" == "(|| (&& a b) (&& c d))"
#guard pexpr "a >> 3 << 2" == "(<< (>> a 3) 2)"
#guard pexpr "a == b != c" == "(!= (== a b) c)"
#guard pexpr "-a * b" == "(* (neg a) b)"
#guard pexpr "!a && ~b == c" == "(&& (! a) (== (~ b) c))"
#guard pexpr "- -x" == "(neg (neg x))"
#guard pexpr "-x.toU64()" == "(neg (.toU64 x))"
#guard pexpr "(a + b) * c" == "(* (+ a b) c)"
#guard pexpr "((a))" == "a"
#guard pexpr "()" == "()"
#guard pexpr "true && false" == "(&& true false)"
#guard pexpr "0xFFu8 +% 1u8" == "(+% 255:u8 1:u8)"

/-! ## Expressions: postfix, calls, literals -/

#guard pexpr "f()" == "(call f)"
#guard pexpr "mulHi(a, b)" == "(call mulHi a b)"
#guard pexpr "R(f1 = a, f2 = b + 1)" == "(call R f1=a f2=(+ b 1))"
#guard pexpr "R(1, x = 2,)" == "(call R 1 x=2)"
#guard pexpr "f(a == b)" == "(call f (== a b))"
#guard pexpr "x.toU64()" == "(.toU64 x)"
#guard pexpr "x.truncU32().toU128()" == "(.toU128 (.truncU32 x))"
#guard pexpr "r.copy(f2 = b)" == "(.copy r f2=b)"
#guard pexpr "r.f.g" == "(. (. r f) g)"
#guard pexpr "a[i][j + 1]" == "(idx (idx a i) (+ j 1))"
#guard pexpr "s[i].x.toU64()" == "(.toU64 (. (idx s i) x))"
#guard pexpr "f(x)[0].y" == "(. (idx (call f x) 0) y)"
#guard pexpr "[1, 2, 3]" == "[1, 2, 3]"
#guard pexpr "[1, 2, 3,]" == "[1, 2, 3]"
#guard pexpr "[]" == "[]"
#guard pexpr "[0u64; 12]" == "[0:u64; 12]"
#guard pexpr "[[0; 4]; N]" == "[[0; 4]; N]"
#guard pexpr "[a + 1; WIDTH]" == "[(+ a 1); WIDTH]"
#guard pexpr "(1).toU64()" == "(.toU64 1)"
#guard pexpr "rotl(x, 3u32) ^ rotr(x, 5u32)" == "(^ (call rotl x 3:u32) (call rotr x 5:u32))"

/-! ## Newlines inside brackets and after operators -/

#guard pexpr "f(\n  a,\n  b\n)" == "(call f a b)"
#guard pexpr "[\n 1,\n 2,\n]" == "[1, 2]"
#guard pexpr "(a\n + b)" == "(+ a b)"
#guard pexpr "(a\n - b)" == "(- a b)"
#guard pexpr "a +\n  b" == "(+ a b)"
#guard pexpr "a &&\n\n b" == "(&& a b)"
#guard pexpr "a\n  && b\n  || c" == "(|| (&& a b) c)"
#guard pexpr "a\n  +% b" == "(+% a b)"
#guard pexpr "x\n  .toU64()\n  .truncU32()" == "(.truncU32 (.toU64 x))"
#guard pexpr "R(\n  f1 =\n    a,\n  f2 = b)" == "(call R f1=a f2=b)"
#guard pexpr "\n  42" == "42"
-- a call's `(` must be on the same line; `-` on a new line starts a new statement
#guard pstmts "val x = a\n(b)" == "(val x a) | b"
#guard pstmts "val x = a\n- b" == "(val x a) | (neg b)"
#guard pstmts "val x = a\n[0]" == "(val x a) | [0]"
-- blocks inside parens are newline-sensitive again
#guard pexpr "f(when {\n  a -> 1\n  else -> 2\n})" == "(call f (when (a -> 1) (else -> 2)))"
#guard pexpr "f({\n val y = 1\n y\n})" == "(call f {(val y 1); y})"

/-! ## if / when -/

#guard pexpr "if (c) a else b" == "(if c a b)"
#guard pexpr "if (c) { a } else { b }" == "(if c {a} {b})"
#guard pexpr "if (a) 1 else if (b) 2 else 3" == "(if a 1 (if b 2 3))"
#guard pexpr "if (c) {\n  a\n}\nelse {\n  b\n}" == "(if c {a} {b})"
#guard pexpr "if (c)\n  a\nelse\n  b" == "(if c a b)"
#guard pexpr "if (c) a else b + 1" == "(if c a (+ b 1))"
#guard pexpr "if (\n  c\n) a else b" == "(if c a b)"
#guard pstmts "if (c) { x = 1 }" == "(if c {(= x 1)})"
#guard pstmts "if (c) return 1\nfoo()" == "(if c {(return 1)}) | (call foo)"
#guard pstmts "if (c) x = 1 else x = 2" == "(if c {(= x 1)} {(= x 2)})"
#guard pexpr "when { a -> 1  b -> 2  else -> 3 }" == "(when (a -> 1) (b -> 2) (else -> 3))"
#guard pexpr "when {\n  x < 5 -> a\n  x == 5 -> {\n    val t = a\n    t\n  }\n  else -> b\n}" ==
  "(when ((< x 5) -> a) ((== x 5) -> {(val t a); t}) (else -> b))"
#guard pexpr "when { a -> 1; b -> 2 }" == "(when (a -> 1) (b -> 2))"
#guard pexpr "when {\n}" == "(when)"
#guard pexpr "when\n{ a ->\n 1 }" == "(when (a -> 1))"
-- `else ->` after an if inside a when arm belongs to the when
#guard pexpr "when {\n  a -> if (b) 1 else 2\n  c -> if (d) 3\n  else -> 4\n}" ==
  "(when (a -> (if b 1 2)) (c -> (if d 3)) (else -> 4))"
#guard pexpr "when { a -> if (b) 1 else -> 2 }" == "(when (a -> (if b 1)) (else -> 2))"
#guard pexpr "when { a -> return 1 }" == "(when (a -> {(return 1)}))"
-- inside parentheses, `else` may follow on a later line too
#guard pexpr "f(if (c) { 1 }\n  else { 2 })" == "(call f (if c {1} {2}))"
#guard pexpr "f(\n  if (c) 1\n  else 2,\n  3)" == "(call f (if c 1 2) 3)"
-- `if` without `else`, then a new statement
#guard pstmts "if (c) { a }\nb" == "(if c {a}) | b"

/-! ## Statements -/

#guard pstmts "val x = 1" == "(val x 1)"
#guard pstmts "val x: U64 = 1\nvar y: Array<U8, 4> = [0; 4]" ==
  "(val x: U64 1) | (var y: Array<U8, 4> [0; 4])"
#guard pstmts "val x =\n  1 + 2" == "(val x (+ 1 2))"
#guard pstmts "x = 1; y = 2;; z = 3" == "(= x 1) | (= y 2) | (= z 3)"
#guard pstmts "a[i] = e\na[i][j] = e\nr.f = e\ns[0].g = e" ==
  "(= (idx a i) e) | (= (idx (idx a i) j) e) | (= (. r f) e) | (= (. (idx s 0) g) e)"
#guard pstmts "x += 1\nx -= 1\nx *= 2\nx /= 2\nx %= 3" ==
  "(+= x 1) | (-= x 1) | (*= x 2) | (/= x 2) | (%= x 3)"
#guard pstmts "x +%= 1\nx -%= 1\nx *%= 2\nx &= m\nx |= m\nx ^= m\nx <<= 1\nx >>= 1" ==
  "(+%= x 1) | (-%= x 1) | (*%= x 2) | (&= x m) | (|= x m) | (^= x m) | (<<= x 1) | (>>= x 1)"
#guard pstmts "x =\n  y" == "(= x y)"
#guard pstmts "for (i in 0 until 12) {\n  s[i] = s[i] +% rc[i]\n}" ==
  "(for i 0 12 {(= (idx s i) (+% (idx s i) (idx rc i)))})"
#guard pstmts "for (i: U32 in 0u32 until n) { }" == "(for i: U32 0:u32 n {})"
#guard pstmts "for (\n  i in a + 1 until b * 2\n)\n{\n  f(i)\n}" ==
  "(for i (+ a 1) (* b 2) {(call f i)})"
#guard pstmts "for (i in 0 until n) acc = acc + i" == "(for i 0 n {(= acc (+ acc i))})"
#guard pstmts "for (i in 0 until 4) {\n  for (j in 0 until 4) {\n    m[i][j] = 0\n  }\n}" ==
  "(for i 0 4 {(for j 0 4 {(= (idx (idx m i) j) 0)})})"
#guard pstmts "return" == "(return)"
#guard pstmts "return x + 1" == "(return (+ x 1))"
#guard pstmts "return\nx" == "(return) | x"
#guard pstmts "return -x" == "(return (neg x))"
#guard pstmts "{\n  val y = 1\n}\ny" == "{(val y 1)} | y"
#guard pstmts "" == ""
#guard pstmts "\n\n;\n" == ""
#guard pstmts "f(x)\ng(y)" == "(call f x) | (call g y)"
#guard pstmts "val x = a\n  .toU64()" == "(val x (.toU64 a))"

/-! ## Types -/

#guard pstmts "val a: Array<Array<U8, 4>, 4> = x" == "(val a: Array<Array<U8, 4>, 4> x)"
#guard pstmts "val a: Array<Array<U8, 4>, N> = x" == "(val a: Array<Array<U8, 4>, N> x)"
-- `>>` closing two type-argument lists (not valid here, but must lex/parse as two `>`)
#guard prog "fun f(a: Array<Array<U8, 4>>) = a" == "ERR 1:28: expected `,` and the length in `Array<T, N>`, got `>`"
-- `>=` directly after a type: split into `>` and `=`
#guard pstmts "val a: Array<U8, 4>= x" == "(val a: Array<U8, 4> x)"
#guard pstmts "val a: Array<\n  U64,\n  12\n> = x" == "(val a: Array<U64, 12> x)"

-- function types and receiver function types
#guard prog "fun f(g: (U32, &String) -> Bool) = g" ==
  "(fun f(g: (U32, &String) -> Bool) = g)"
#guard prog "fun f(g: (&mut Ui).() -> Unit) = g" ==
  "(fun f(g: (&mut Ui).() -> Unit) = g)"
#guard prog "fun f(g: (&Ui).(U32, &String) -> Bool) = g" ==
  "(fun f(g: (&Ui).(U32, &String) -> Bool) = g)"
#guard prog "fun f(g: (Ui).() -> Unit) = g" ==
  "(fun f(g: (Ui).() -> Unit) = g)"
-- unparenthesized receiver function types
#guard prog "fun f(g: Ui.() -> Unit) = g" ==
  "(fun f(g: (Ui).() -> Unit) = g)"
#guard prog "fun f(g: Box<T>.(U32) -> R) = g" ==
  "(fun f(g: (Box<T>).(U32) -> R) = g)"
#guard prog "fun f(g: Mod.Ui.() -> Unit) = g" ==
  "(fun f(g: (Mod.Ui).() -> Unit) = g)"
#guard prog "fun f(g: Mod.Box<T>.() -> Unit) = g" ==
  "(fun f(g: (Mod.Box<T>).() -> Unit) = g)"
#guard prog "fun f(g: Array<U8, 4>.() -> Unit) = g" ==
  "(fun f(g: (Array<U8, 4>).() -> Unit) = g)"
#guard prog "fun f(g: Ui.() -> U32?) = g" ==
  "(fun f(g: (Ui).() -> U32?) = g)"
#guard prog "fun f(g: Ui?.() -> U32?) = g" ==
  "(fun f(g: (Ui?).() -> U32?) = g)"
#guard prog "fun f(g: (U32, U64)?) = g" ==
  "(fun f(g: (U32, U64)?) = g)"
#guard prog "fun f(g: U32?.() -> Unit) = g" ==
  "(fun f(g: (U32?).() -> Unit) = g)"
#guard prog "fun f(g: Box<T>?.() -> Unit) = g" ==
  "(fun f(g: (Box<T>?).() -> Unit) = g)"
#guard prog "fun f(g: Mod.Ui?.() -> Unit) = g" ==
  "(fun f(g: (Mod.Ui?).() -> Unit) = g)"
#guard prog "fun f(g: Array<U8, 4>?.() -> Unit) = g" ==
  "(fun f(g: (Array<U8, 4>?).() -> Unit) = g)"
-- `once` function and receiver function types (with and without space before `(`)
#guard prog "fun f(g: once () -> U64) = g" ==
  "(fun f(g: once () -> U64) = g)"
#guard prog "fun f(g: once() -> U64) = g" ==
  "(fun f(g: once () -> U64) = g)"
#guard prog "fun f(g: once (&mut Ui).() -> Unit) = g" ==
  "(fun f(g: once (&mut Ui).() -> Unit) = g)"
#guard prog "fun f(g: once(&mut Ui).() -> Unit) = g" ==
  "(fun f(g: once (&mut Ui).() -> Unit) = g)"
#guard prog "fun f(g: once Ui.() -> Unit) = g" ==
  "(fun f(g: once (Ui).() -> Unit) = g)"
#guard prog "fun f(g: once U32?.() -> Unit) = g" ==
  "(fun f(g: once (U32?).() -> Unit) = g)"
#guard prog "fun f(g: once Box<T>.(U32) -> R) = g" ==
  "(fun f(g: once (Box<T>).(U32) -> R) = g)"
#guard prog "fun f(g: once Mod.Ui.() -> Unit) = g" ==
  "(fun f(g: once (Mod.Ui).() -> Unit) = g)"
#guard prog "fun f(g: once Mod.Box<T>.() -> Unit) = g" ==
  "(fun f(g: once (Mod.Box<T>).() -> Unit) = g)"
#guard prog "fun f(g: once Array<U8, 4>.() -> Unit) = g" ==
  "(fun f(g: once (Array<U8, 4>).() -> Unit) = g)"
#guard prog "fun f(g: once?.() -> Unit) = g" ==
  "(fun f(g: (once?).() -> Unit) = g)"
#guard prog "fun f(g: once once.() -> Unit) = g" ==
  "(fun f(g: once (once).() -> Unit) = g)"
#guard prog "fun f(g: once (once () -> Unit) -> Unit) = g" ==
  "(fun f(g: once (once () -> Unit) -> Unit) = g)"
-- `once` remains strictly contextual
#guard prog "fun f(x: once): once = x" == "(fun f(x: once): once = x)"
#guard prog "fun f(): once { return x }" == "(fun f(): once {(return x)})"
#guard prog "fun f(x: once): once requires true = x" == "(fun f(x: once): once = x)"
#guard prog "fun f(x: once): once ensures true = x" == "(fun f(x: once): once = x)"
#guard prog "fun f(x: once?): Array<once, 4> = y" == "(fun f(x: once?): Array<once, 4> = y)"
#guard prog "fun f() = invariant { 1 }" == "(fun f() = (call invariant <expr>))"
#guard perr "fun f(a: once b: U64) = a" == "1:15: expected `,` or `)`, got identifier `b`"
-- receiver function type errors and missing-parentheses hints
#guard perr "fun f(body: &mut Ui.() -> Unit) = 0" ==
  "1:13: a borrowed receiver in a function type needs parentheses: write `(&mut Ui).() -> Unit`"
#guard perr "fun f(body: &mut U32?.() -> Unit) = 0" ==
  "1:13: a borrowed receiver in a function type needs parentheses: write `(&mut U32?).() -> Unit`"
#guard perr "fun f(body: once &mut U32?.() -> Unit) = 0" ==
  "1:18: a borrowed receiver in a function type needs parentheses: write `once (&mut U32?).() -> Unit`"
#guard perr "fun f() {\n  val g: &mut U32?.() -> Unit = h\n}" ==
  "2:10: a borrowed receiver in a function type needs parentheses: write `(&mut U32?).() -> Unit`"
#guard perr "fun f(body: &Ui.(U32) -> Bool) = 0" ==
  "1:13: a borrowed receiver in a function type needs parentheses: write `(&Ui).(U32) -> Bool`"
#guard perr "fun f(body: once &mut Ui.() -> Unit) = 0" ==
  "1:18: a borrowed receiver in a function type needs parentheses: write `once (&mut Ui).() -> Unit`"
#guard perr "fun f(body: once &Ui.(U32) -> Bool) = 0" ==
  "1:18: a borrowed receiver in a function type needs parentheses: write `once (&Ui).(U32) -> Bool`"
#guard perr "fun f(body: (&mut Ui.() -> Unit) -> Unit) = 0" ==
  "1:14: a borrowed receiver in a function type needs parentheses: write `(&mut Ui).() -> Unit`"
#guard perr "fun f() {\n  val g: &mut Ui.() -> Unit = h\n}" ==
  "2:10: a borrowed receiver in a function type needs parentheses: write `(&mut Ui).() -> Unit`"
#guard perr "fun f() {\n  val g: Fn<&mut Ui.() -> Unit> = h\n}" ==
  "2:13: a borrowed receiver in a function type needs parentheses: write `(&mut Ui).() -> Unit`"
#guard perr "fun f(g: ().() -> Unit) = g" ==
  "1:10: a receiver function type takes exactly one receiver before `.(..)`: `(&mut T).(A) -> R`"
#guard perr "fun f(g: (U32, U64).() -> Unit) = g" ==
  "1:10: a receiver function type takes exactly one receiver before `.(..)`: `(&mut T).(A) -> R`"
#guard perr "fun f(g: once &U64) = g" ==
  "1:10: `once` must be followed by a function type `(..) -> R`"
#guard perr "fun f(g: once U64) = g" ==
  "1:10: `once` must be followed by a function type `(..) -> R`"
#guard perr "fun f(g: once once () -> Unit) = g" ==
  "1:10: `once` must be followed by a function type `(..) -> R`"
#guard perr "fun f(g: once once Ui.() -> Unit) = g" ==
  "1:10: `once` must be followed by a function type `(..) -> R`"

/-! ## Declarations -/

#guard prog "const P: U64 = 0xFFFF_FFFF_0000_0001u64" == "(const P: U64 18446744069414584321:u64)"
#guard prog "const RC: Array<U64, 3> = [\n  1,\n  2,\n  3,\n]" == "(const RC: Array<U64, 3> [1, 2, 3])"

-- v2 §3: `module`, `instance`, `const fun`, dotted type names and array lengths
#guard prog "module F(M: U64) {\n  const H: U64 = M\n  fun f(x: F2.R): Array<U64, F2.N> = x\n}\ninstance Fp = F(7)\nconst fun g(x: U64): U64 = x" ==
  "(module F(M: U64) {(const H: U64 M); (fun f(x: F2.R): Array<U64, F2.N> = x)})\n(instance Fp = F(7))\n(const fun g(x: U64): U64 = x)"
#guard prog "module F(M: U64) {\n  export fun f(): U64 = M\n}" ==
  "ERR 2:3: `export` is not allowed inside a module: write the export at top level and call `X.f`"
#guard prog "data Pt(val x: U64, val y: U64)" == "(data Pt(val x: U64, val y: U64))"
#guard prog "data S(\n  val a: Array<U64, 12>,\n  val b: Bool,\n)" ==
  "(data S(val a: Array<U64, 12>, val b: Bool))"
#guard prog "data E()" == "(data E())"
#guard prog "data M(var x: U8)" == "(data M(var x: U8))"
#guard prog "fun add(a: U64, b: U64): U64 = a + b" == "(fun add(a: U64, b: U64): U64 = (+ a b))"
#guard prog "fun f(x: U64) = x" == "(fun f(x: U64) = x)"
#guard prog "fun f(p: U64, q: &Array<U64, 12>, r: &mut Array<U64, 12>): U64 { return p }" ==
  "(fun f(p: U64, q: &Array<U64, 12>, r: &mut Array<U64, 12>): U64 {(return p)})"
#guard prog "fun f() {}" == "(fun f() {})"
#guard prog "fun f()\n{\n}" == "(fun f() {})"
#guard prog "fun f(): U64 =\n  1" == "(fun f(): U64 = 1)"
#guard prog "fun f(\n  a: U64,\n  b: U64,\n): U64 = a" == "(fun f(a: U64, b: U64): U64 = a)"
#guard prog "export fun f(): Unit {}" == "(export fun f(): Unit {})"
#guard prog "extern fun g(x: U32): U32\nfun h() = g(1u32)" ==
  "(extern fun g(x: U32): U32)\n(fun h() = (call g 1:u32))"
#guard prog "extern fun g()" == "(extern fun g())"
#guard prog "law comm(x: U64, y: U64): x +% y == y +% x" ==
  "(law comm(x: U64, y: U64): (== (+% x y) (+% y x)))"
#guard prog "law comm(x: U64, y: U64): x +% y == y +% x\n  proof by\n    simp [Nat.add_comm]\n    omega\nfun f() = 1" ==
  "(law comm(x: U64, y: U64): (== (+% x y) (+% y x)) proof[simp [Nat.add_comm]\nomega])\n(fun f() = 1)"
#guard prog "law l(x: U64): x == x proof by rfl" == "(law l(x: U64): (== x x) proof[rfl])"
#guard prog "law l: true\n  proof by decide" == "(law l(): true proof[decide])"
#guard prog "law l():\n  a &&\n  b\n  proof by simp" == "(law l(): (&& a b) proof[simp])"
#guard prog "law a: true\nlaw b: false proof by decide" ==
  "(law a(): true)\n(law b(): false proof[decide])"
#guard prog "const A: U8 = 1; const B: U8 = 2" == "(const A: U8 1)\n(const B: U8 2)"
#guard prog "" == ""
#guard prog "\n// only a comment\n" == ""

/-! ## Positions -/

def funBodyStmts (src : String) : List Stmt :=
  match firstDecl src with
  | some (.func { body := .block _ ss, .. }) => ss
  | _ => []

#guard (firstDecl "\n  fun f() = 1").map Decl.pos == some ⟨2, 3⟩
-- binary / postfix nodes start at their first token, even a parenthesised left operand
#guard (match firstDecl "fun f() = (a) + b" with
  | some (.func { body := .expr (.binary p _ (.ident pa _) _), .. }) => p == ⟨1, 11⟩ && pa == ⟨1, 12⟩
  | _ => false)
#guard (match firstDecl "fun f() = (a + b).toU64()" with
  | some (.func { body := .expr (.methodCall p (.binary pb _ _ _) _ _), .. }) =>
    p == ⟨1, 11⟩ && pb == ⟨1, 12⟩
  | _ => false)
#guard (match firstDecl "fun f() = -x.y" with
  | some (.func { body := .expr (.unary p _ (.field pf _ _)), .. }) => p == ⟨1, 11⟩ && pf == ⟨1, 12⟩
  | _ => false)
#guard (firstDecl "export fun f() = 1").map Decl.pos == some ⟨1, 1⟩
#guard (match firstDecl "fun f(a: U64,\n      b: &mut U8) = a" with
  | some (.func d) => d.params.map (fun p => (p.pos, p.ty.pos)) == [(⟨1, 7⟩, ⟨1, 10⟩), (⟨2, 7⟩, ⟨2, 15⟩)]
  | _ => false)
#guard (match firstDecl "fun f() = a +\n b * c" with
  | some (.func { body := .expr (.binary p .add (.ident pa _) (.binary pm .mul (.ident pb _) _)), .. }) =>
    p == ⟨1, 11⟩ && pa == ⟨1, 11⟩ && pm == ⟨2, 2⟩ && pb == ⟨2, 2⟩
  | _ => false)
#guard (match funBodyStmts "fun f() {\n  val x = 1\n    y[i] += x.toU64()\n  return\n}" with
  | [s1, s2@(.assign _ (.index pl (.var pv _) _) _ (.methodCall pm _ _ _)), s3] =>
    s1.pos == ⟨2, 3⟩ && s2.pos == ⟨3, 5⟩ && pl == ⟨3, 5⟩ && pv == ⟨3, 5⟩ && pm == ⟨3, 13⟩ &&
    s3.pos == ⟨4, 3⟩
  | _ => false)
#guard (match funBodyStmts "fun f() {\n  if (c) { a } else { b }\n}" with
  | [.expr p (.ifE pi _ (.block pt _) (some (.block pe _)))] =>
    p == ⟨2, 3⟩ && pi == ⟨2, 3⟩ && pt == ⟨2, 10⟩ && pe == ⟨2, 21⟩
  | _ => false)
#guard (match firstDecl "law l(x: U64): x == x\n  proof by simp" with
  | some (.law d) => d.pos == ⟨1, 1⟩ && d.proofPos == ⟨2, 3⟩ && d.claim.pos == ⟨1, 16⟩
  | _ => false)
#guard (match firstDecl "fun f() = R(a = 1,\n  b = 2)" with
  | some (.func { body := .expr (.call p _ [a1, a2]), .. }) =>
    p == ⟨1, 11⟩ && a1.pos == ⟨1, 13⟩ && a2.pos == ⟨2, 3⟩ && a2.value.pos == ⟨2, 7⟩
  | _ => false)
#guard (match firstDecl "fun f() = when {\n  a -> 1\n  else -> 2\n}" with
  | some (.func { body := .expr (.whenE p [arm] (some e)), .. }) =>
    p == ⟨1, 11⟩ && arm.pos == ⟨2, 3⟩ && arm.body.pos == ⟨2, 8⟩ && e.pos == ⟨3, 11⟩
  | _ => false)
#guard (match funBodyStmts "fun f() {\n  for (i in 0 until 4) { }\n}" with
  | [.forRange p _ _ lo hi _] => p == ⟨2, 3⟩ && lo.pos == ⟨2, 13⟩ && hi.pos == ⟨2, 21⟩
  | _ => false)
#guard (match firstDecl "fun f() = [1, 2]" with
  | some (.func { body := .expr (.arrayLit p [e1, e2]), .. }) =>
    p == ⟨1, 11⟩ && e1.pos == ⟨1, 12⟩ && e2.pos == ⟨1, 15⟩
  | _ => false)
#guard (match firstDecl "data P(val x: U64,\n val y: U8)" with
  | some (.data d) => d.fields.map (·.pos) == [⟨1, 8⟩, ⟨2, 2⟩]
  | _ => false)

/-! ## Errors -/

#guard perr "fun f(a: U64 b: U64) = a" == "1:14: expected `,` or `)`, got identifier `b`"
#guard perr "fun f(a U64) = a" == "1:9: expected `:` and a type after parameter `a`, got identifier `U64`"
#guard perr "fun f() = (1 2)" == "1:14: expected `)` to close the `(` at 1:11, got integer `2`"
#guard perr "fun f(a: U64): U64 {\n  val x = (a + 1\n  return x\n}" == "3:3: expected `)` to close the `(` at 2:11, got `return`"
#guard perr "fun f() = 1 +" == "1:14: expected an expression, got end of file"
#guard perr "fun f() {\n  val x = 1" == "2:12: expected `}` to close the block opened at 1:9, got end of file"
#guard perr "fun f() {\n  val x 1\n}" == "2:9: expected `=` and an initial value for `x`, got integer `1`"
#guard perr "fun f() {\n  val = 1\n}" == "2:7: expected a variable name after `val`, got `=`"
#guard perr "fun f() {\n  a b\n}" == "2:5: expected a newline, `;` or `}` after the statement, got identifier `b`"
#guard perr "fun f() {\n  1 = 2\n}" == "2:3: invalid assignment target (expected a variable, `a[i]` or `r.f`)"
#guard perr "fun f() {\n  f(x) = 2\n}" == "2:3: invalid assignment target (expected a variable, `a[i]` or `r.f`)"
#guard perr "fun f() {\n  for (i in 0..n) {}\n}" == "2:15: `..` ranges are not supported; write `lo until hi`"
#guard perr "fun f() {\n  for (i in 0 to n) {}\n}" == "2:15: expected `until` (loops are written `for (i in lo until hi)` or `for (x in buffer)`), got identifier `to`"
#guard perr "fun f() {\n  for i in 0 until n {}\n}" == "2:7: expected `(` after `for`, got identifier `i`"
#guard perr "fun f() = if c 1 else 2" == "1:14: expected `(` after `if`, got identifier `c`"
-- `when` with a subject (SPEC-v3 §1.1)
#guard perr "fun f() = when (x) { 1 -> 2 }" == "OK"
#guard perr "fun f() = when (x) { is E.A, E.B -> 2\n null -> 3\n else -> 4 }" == "OK"
#guard perr "fun f() = when (x) { else -> 1\n E.A -> 2 }" == "2:2: the `else` arm must be the last arm of `when`"
#guard perr "fun f() = when (x) { E.A 1 }" == "1:26: expected `->` after the `when` pattern, got integer `1`"
#guard perr "enum E { A, B(val x: U8), C = 3 }" == "OK"
#guard perr "enum E { }" == "1:1: `enum E` needs at least one variant"
#guard perr "fun f(x: U32?, y: Result<U8, E>) = x ?: y!!.z?.w ?: (y?).v" == "OK"
#guard perr "fun f() = when { a 1 }" == "1:20: expected `->` after the `when` condition, got integer `1`"
#guard perr "fun f() = when { else -> 1\n a -> 2 }" == "2:2: the `else` arm must be the last arm of `when`"
#guard perr "fun f() = when { else -> 1\n else -> 2 }" == "2:2: duplicate `else` arm in `when`"
#guard perr "fun f() = when {\n a -> 1" == "2:8: expected `}` to close the `when` opened at 1:16, got end of file"
#guard perr "fun f(): U64" == "1:13: expected `=` or `{` to start the body of `f`, got end of file"
#guard perr "fun f() = 1 2" == "1:13: expected a newline after the declaration, got integer `2`"
#guard perr "extern fun g(): U64 { }" == "1:21: `extern fun g` cannot have a body"
#guard perr "extern fun g() = 1" == "1:16: `extern fun g` cannot have a body"
#guard perr "export extern fun g()" == "1:8: expected `fun` after `export`, got `extern`"
#guard perr "val x = 1" == "1:1: top-level `val`/`var` is not supported; use `const NAME: T = value`"
#guard perr "x = 1" == "1:1: expected a declaration (`const`, `data`, `fun`, `export fun`, `extern fun`, `law`, `module` or `instance`), got identifier `x`"
#guard perr "const N = 1" == "1:9: expected `:` and a type after `const N` (constants need a type), got `=`"
#guard perr "const N: U64" == "1:13: expected `=` and a value for `const N`, got end of file"
#guard perr "data P(x: U64)" == "1:8: expected `val` before record field `x` (write `val x: T`)"
#guard perr "data P val x: U64" == "1:8: expected `(` and the field list (`data P(val f: T, ...)`), got `val`"
#guard perr "fun f(a: Array<U64>) = a" == "1:19: expected `,` and the length in `Array<T, N>`, got `>`"
#guard perr "fun f(a: Array<U64, 3) = a" == "1:22: expected `>` to close `Array<T, N>`, got `)`"
#guard perr "fun f(a: Array) = a" == "1:15: expected `<` after `Array` (write `Array<T, N>`), got `)`"
#guard perr "fun f(a: &&U64) = a" == "1:10: `&&`: a parameter cannot borrow a borrow"
#guard perr "fun f() {\n  val x: &U64 = y\n}" == "2:10: borrow types (`&T`, `&mut T`) are only allowed on function parameters"
#guard perr "fun f(a: 3) = a" == "1:10: expected a type, got integer `3`"
#guard perr "fun f() = x.+" == "1:13: expected a field or method name after `.`, got `+`"
#guard perr "fun f() = [1, 2; 3]" == "1:16: expected `,` or `]` in array literal, got `;`"
#guard perr "fun f() = [0; x + 1]" == "1:17: expected `]` to close `[e; N]`, got `+`"
#guard perr "fun f() = a[1" == "1:14: expected `]` to close the index, got end of file"
#guard perr "law l(x: U64) x == x" == "1:15: expected `:` and the claim (`law l(params): <Bool expression>`), got identifier `x`"
#guard perr "law l: true proof by\nfun f() = 1" == "1:13: expected Lean tactics after `proof by`"
#guard perr "fun f() = 1 +% \n\n" == "3:1: expected an expression, got end of file"
#guard perr "fun f() = 12abc" == "1:11: invalid suffix `abc` on integer literal `12abc` (expected u8 .. u128 or i8 .. i128)"
#guard perr "fun f() = a ++ b" == "1:14: expected an expression, got `+`\n  help: Clever has no `++` or `--`: write `x += 1` or `x -= 1`"
#guard pexpr "a -% -b" == "(-% a (neg b))"
#guard perr "fun f() {\n  if (x = 1) {}\n}" == "2:9: expected `)` to close the `if` condition, got `=`"
#guard perr "fun f() = f(a, b" == "1:17: expected `,` or `)`, got end of file"

/-! ## A realistic program -/

def goldilocks : String := "
// Goldilocks field: p = 2^64 - 2^32 + 1
const P: U64 = 0xFFFF_FFFF_0000_0001u64
const EPS: U64 = 0xFFFF_FFFFu64   /* 2^32 - 1 */

data Pair(val lo: U64, val hi: U64)

fun reduce128(lo: U64, hi: U64): U64 {
  val hiHi = hi >> 32
  val hiLo = hi & EPS
  var t0 = lo -% hiHi
  if (hiHi > lo) {
    t0 = t0 -% EPS
  }
  val t1 = hiLo *% EPS
  var t2 = t0 +% t1
  if (t2 < t1) { t2 = t2 +% EPS }
  return t2
}

export fun add(a: U64, b: U64): U64 {
  val s = a +% b
  val c = s < a
  var r = s +% (c.toU64() *% EPS)
  if (r >= P) r = r -% P
  return r
}

export fun mul(a: U64, b: U64): U64 = reduce128(a *% b, mulHi(a, b))

fun canonical(x: U64): U64 = when {
  x >= P -> x - P
  else -> x
}

fun sbox(s: &mut Array<U64, 12>) {
  for (i in 0 until 12) {
    val x = s[i]
    val x2 = mul(x, x)
    s[i] = mul(mul(x2, x2), mul(x2, x))
  }
}

law add_comm(a: U64, b: U64): add(a, b) == add(b, a)
  proof by
    unfold add
    simp [Nat.add_comm]

law mul_one(a: U64): canonical(mul(a, 1)) == canonical(a)
"

#guard prog goldilocks ==
"(const P: U64 18446744069414584321:u64)
(const EPS: U64 4294967295:u64)
(data Pair(val lo: U64, val hi: U64))
(fun reduce128(lo: U64, hi: U64): U64 {(val hiHi (>> hi 32)); (val hiLo (& hi EPS)); (var t0 (-% lo hiHi)); (if (> hiHi lo) {(= t0 (-% t0 EPS))}); (val t1 (*% hiLo EPS)); (var t2 (+% t0 t1)); (if (< t2 t1) {(= t2 (+% t2 EPS))}); (return t2)})
(export fun add(a: U64, b: U64): U64 {(val s (+% a b)); (val c (< s a)); (var r (+% s (*% (.toU64 c) EPS))); (if (>= r P) {(= r (-% r P))}); (return r)})
(export fun mul(a: U64, b: U64): U64 = (call reduce128 (*% a b) (call mulHi a b)))
(fun canonical(x: U64): U64 = (when ((>= x P) -> (- x P)) (else -> x)))
(fun sbox(s: &mut Array<U64, 12>) {(for i 0 12 {(val x (idx s i)); (val x2 (call mul x x)); (= (idx s i) (call mul (call mul x2 x2) (call mul x2 x)))})})
(law add_comm(a: U64, b: U64): (== (call add a b) (call add b a)) proof[unfold add
simp [Nat.add_comm]])
(law mul_one(a: U64): (== (call canonical (call mul a 1)) (call canonical a)))"

/-! ## Scale: long inputs must not overflow the stack -/

def bigArray (n : Nat) : String :=
  "const RC: Array<U64, " ++ toString n ++ "> = [\n" ++
    String.join ((List.range n).map fun i => s!"  0x{i}u64,\n") ++ "]\n"

#guard (match Parser.parseProgram (bigArray 5000) with
  | .ok { decls := [.const { value := .arrayLit _ es, .. }], .. } => es.length == 5000
  | _ => false)

def manyStmts (n : Nat) : String :=
  "fun f(): U64 {\n  var x = 0u64\n" ++
    String.join ((List.range n).map fun i => s!"  x = x +% {i}u64 *% rotl(x, 3u32)\n") ++
    "  return x\n}\n"

#guard (match Parser.parseProgram (manyStmts 5000) with
  | .ok { decls := [.func { body := .block _ ss, .. }], .. } => ss.length == 5002
  | _ => false)

#guard (match Lexer.tokenize (String.join (List.replicate 20000 "a /* c */ +% 0x1u8 // x\n")) with
  | .ok ts => ts.size == 20000 * 4 + 1
  | _ => false)

end Clever.Tests.Parser
