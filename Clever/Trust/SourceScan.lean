import Clever.Tools.SourceMap

/-!
# Clever.Trust.SourceScan — words of the source: `unsafe`, `sorry`, `axiom`, `declassify`

`clever gate` looks for them in the **tokens** of every source file of a program, so a
comment or a string does not count. A `proof by` text is one token of Clever; inside it the
words are read as Lean identifiers, without Lean's comments and strings (`Foo.sorry` and
`«sorry»` count). `sorryAx` and `admit` count as `sorry`.

A file of the entry's package counts as a whole. A file of another package counts only
where a declaration belongs to the resolved program (`Pkg.Resolve` drops the others, and
nothing of them is compiled).

Owner: `gate`.
-/

namespace Clever.Trust.SourceScan

open Clever.Syntax (Token Tok)
open Clever.Tools (SrcFile)

/-- A word found: its file, its position there, and the declaration it is in. -/
structure Hit where
  word : String
  file : String
  pos  : Clever.Pos
  decl : String
  deriving Repr, Inhabited

/-- Identifiers whose string argument is interpolated without a `!` in their name. -/
def interpolating : List String :=
  ["throwError", "throwErrorAt", "logInfo", "logInfoAt", "logWarning", "logWarningAt", "logError",
   "logErrorAt", "throwUnsupportedSyntax", "println"]

mutual
/-- The identifiers from `i` on, added to `out`; with `inner` (the code of an interpolation),
up to its closing brace. Returns the position after what it read. -/
partial def leanCode (cs : Array Char) (start : Nat) (inner : Bool) (out0 : Array String) :
    Nat × Array String := Id.run do
  let mut out := out0
  let mut i := start
  let mut depth := 0
  -- the identifier just before a string says whether `{..}` in it is code
  let mut last := ""
  while i < cs.size do
    let c := cs[i]!
    if c == '-' && cs[i + 1]? == some '-' then
      while i < cs.size && cs[i]! != '\n' do i := i + 1
    else if c == '/' && cs[i + 1]? == some '-' then
      let mut nest := 1
      i := i + 2
      while i < cs.size && nest > 0 do
        if cs[i]! == '-' && cs[i + 1]? == some '/' then
          nest := nest - 1
          i := i + 2
        else if cs[i]! == '/' && cs[i + 1]? == some '-' then
          nest := nest + 1
          i := i + 2
        else
          i := i + 1
    else if c == '«' then
      -- anything up to `»` is one name part, quotes and dashes included
      let mut j := i + 1
      while j < cs.size && cs[j]! != '»' do j := j + 1
      last := String.ofList (cs.extract (i + 1) j).toList
      out := out.push last
      i := j + 1
    else if c == '\'' && cs[i + 1]? == some '\\' then
      -- `'\n'`, `'\''`, `'\x41'`, `'\u03b1'`: to the closing quote
      let mut j := i + 3
      while j < cs.size && j < i + 12 && cs[j]! != '\'' do j := j + 1
      i := if cs[j]? == some '\'' then j + 1 else i + 3
      last := ""
    else if c == '\'' && cs[i + 2]? == some '\'' then
      i := i + 3
      last := ""
    else if c == '"' then
      let (j, more) := leanString cs (i + 1) (last.endsWith "!" || interpolating.contains last) out
      i := j
      out := more
      last := ""
    else if c.isAlpha || c == '_' then
      -- `r"..."` and `r#"..."#`: no escapes, closed by a quote and as many `#`
      let mut h := i + 1
      while cs[h]? == some '#' do h := h + 1
      if c == 'r' && cs[h]? == some '"' then
        let hashes := h - (i + 1)
        i := h + 1
        while i < cs.size && !(cs[i]! == '"' &&
            (List.range hashes).all fun k => cs[i + 1 + k]? == some '#') do i := i + 1
        i := i + 1 + hashes
        last := ""
      else
        let mut j := i
        while j < cs.size && (cs[j]!.isAlphanum || cs[j]! == '_' || cs[j]! == '\'' || cs[j]! == '!' || cs[j]! == '?') do
          j := j + 1
        last := String.ofList (cs.extract i j).toList
        out := out.push last
        i := j
    else
      if inner && c == '{' then depth := depth + 1
      if inner && c == '}' then
        if depth == 0 then return (i + 1, out)
        depth := depth - 1
      unless c.isWhitespace do last := ""
      i := i + 1
  return (i, out)

/-- Past the string whose text starts at `start`. The code between the braces of an
interpolated one is Lean like any other. -/
partial def leanString (cs : Array Char) (start : Nat) (interpolated : Bool) (out0 : Array String) :
    Nat × Array String := Id.run do
  let mut out := out0
  let mut i := start
  while i < cs.size && cs[i]! != '"' do
    if cs[i]! == '\\' then i := i + 2
    else if interpolated && cs[i]! == '{' then
      let (j, more) := leanCode cs (i + 1) true out
      i := j
      out := more
    else i := i + 1
  return (i + 1, out)
end

/-- The identifiers of a Lean text (each part of a dotted name, and what `«..»` quotes);
comments, strings and character literals are skipped, the code in interpolated ones is not. -/
def leanIdents (text : String) : List String := (leanCode text.toList.toArray 0 false #[]).2.toList

#guard (leanIdents "have «\"» : True := trivial; sorry -- \"").contains "sorry"
#guard (leanIdents "exact r\"\\\"; sorry").contains "sorry"
#guard (leanIdents "exact r#\"a\"b\\\"#; sorry").contains "sorry"
#guard (leanIdents "exact s!\"x{f {sorry}} y\"").contains "sorry"
#guard (leanIdents "f '\\\\' '\"' '\\x41' '\\\"'; sorry").contains "sorry"
#guard (leanIdents "Foo.«sorry»").contains "sorry"
#guard !(leanIdents "exact \"sorry {sorry}\" /- sorry /- -/ sorry -/ -- sorry").contains "sorry"
#guard !(leanIdents "exact s!\"\\{sorry}\" r#\"\"sorry\"#").contains "sorry"

/-- The words of one token: a Clever identifier or attribute, those of a string's `${..}`
code, or of a proof's text (at the position of `proof`). -/
partial def words (t : Token) : List (String × Clever.Pos) :=
  match t.tok with
  | .ident n => [(n, t.pos)]
  | .attr n _ => [(n, t.pos)]
  | .proofText s => (leanIdents s).map (·, t.pos)
  | .strLit _ codes => codes.flatMap fun (code, l, c) =>
    match Syntax.Lexer.tokenizeAt code l c with
    | .ok ts => ts.toList.flatMap words
    | .error _ => []
  | _ => []

/-- The word a source word counts as. -/
def counted : String → Option String
  | "unsafe" => some "unsafe"
  | "sorry" | "sorryAx" | "admit" => some "sorry"
  | "axiom" => some "axiom"
  | _ => none

/-- What a file's tokens say. -/
structure FileWords where
  hits       : List Hit := []
  declassify : List Hit := []
  deriving Inhabited

/-- The text of a token inside a type, without spaces (`Box<T>`, `Array<U8,32>`). -/
def tyText : Tok → String
  | .ident n => n
  | .intLit _ _ t => t
  | .lt => "<"
  | .gt => ">"
  | .shr => ">>"
  | .comma => ","
  | .dot => "."
  | .question => "?"
  | .lbracket => "["
  | .rbracket => "]"
  | _ => "_"

/-- The index after the `<..>` that starts at `i`; `i` when none does. -/
def afterAngles (toks : Array Token) (i : Nat) : Nat := Id.run do
  let mut depth : Nat := 0
  for j in [i:toks.size] do
    match toks[j]!.tok with
    | .lt => depth := depth + 1
    | .gt => depth := depth - 1
    | .shr => depth := depth - 2
    | .lbrace | .rbrace | .eof => return i
    | _ => pure ()
    if depth == 0 then return if j == i then i else j + 1
  return i

/-- The text of the tokens from `i` up to `j`. -/
def tyTexts (toks : Array Token) (i j : Nat) : String :=
  String.join ((toks.extract i j).toList.map fun t => tyText t.tok)

/-- The name declared by the `fun`, `law` or `const` at `k`, as written there: `f`, `T.f`,
`Box<T>.f`; the type parameters after the keyword are skipped. -/
def declName? (toks : Array Token) (k : Nat) : Option String := do
  let i := afterAngles toks (k + 1)
  let .ident a := (← toks[i]?).tok | none
  let j := afterAngles toks (i + 1)
  match (toks[j]?).map (fun (t : Token) => t.tok), (toks[j + 1]?).map (fun (t : Token) => t.tok) with
  | some .dot, some (.ident b) => return s!"{tyTexts toks i j}.{b}"
  | _, _ => return a

/-- What the functions in a `{ .. }` body are members of. -/
structure Owner where
  /-- The type or module, or the trait of an `impl Tr for H`. -/
  name : String
  /-- `H` of an `impl Tr for H`. -/
  head : Option String := none

/-- The owner whose header starts at token `k`: a `data`, `enum`, `class` (`value`, `cap`,
`actor`, `locked`), `trait`, `module` or `impl`. The words that are no keywords count only
before a name. -/
def owner? (toks : Array Token) (k : Nat) : Option Owner := do
  let named : Option Owner := match (toks[k + 1]?).map (fun (t : Token) => t.tok) with
    | some (.ident n) => some { name := n }
    | _ => none
  match (← toks[k]?).tok with
  | .kw .data | .kw .enum | .ident "class" | .ident "trait" | .ident "module" => named
  | .ident "impl" =>
    -- `impl<T: B> H<T> {`, `impl<T: B> Tr for H<T> {`
    let i := afterAngles toks (k + 1)
    let .ident _ := (← toks[i]?).tok | none
    let mut stop := i
    let mut for? : Option Nat := none
    while stop < toks.size && !(toks[stop]!.tok matches .lbrace | .eof | .ident "where") do
      if toks[stop]!.tok == .kw .for then for? := some stop
      stop := stop + 1
    let text (a b : Nat) : String :=
      String.join (((toks.extract a b).toList.filter (·.tok != .newline)).map fun t => tyText t.tok)
    match for? with
    | some f => return { name := text i f, head := some (text (f + 1) stop) }
    | none => return { name := text i stop }
  | _ => none

/-- Member `n` of the bodies `os` (innermost first): `T.n`, `M.T.n`, and `Tr.n<H>` in an
`impl Tr for H` (as `Core.Traits.implName` names it). -/
def qualified (os : List Owner) (n : String) : String :=
  os.foldl (fun n o => s!"{o.name}.{n}" ++ (o.head.map fun h => s!"<{h}>").getD "") n

/-- The last name of a declaration `qualified` wrote: `n`. -/
def bareName (decl : String) : String :=
  let out := decl.foldl (fun (s : Nat × String) c =>
    if c == '<' then (s.1 + 1, s.2) else if c == '>' then (s.1 - 1, s.2)
    else if s.1 == 0 then (0, s.2.push c) else s) (0, "")
  (out.2.splitOn ".").getLastD out.2

#guard bareName "Box<Array<U8,2>>.open" == "open"
#guard bareName "Op.open<dep.A>" == "open"
#guard bareName "f" == "f"

/-- Scan one file. `used l` says whether the top-level declaration that starts at line `l` of
the program's text is part of the program (asked for files of other packages only);
`starts` are the lines of the program's text where declarations start. -/
def scanFile (f : SrcFile) (starts : List Nat) (used : Nat → Bool) : Except String FileWords := do
  let toks ← Syntax.Lexer.tokenize f.text
  let mut out : FileWords := {}
  let mut decl := "(top level)"
  let mine := starts.filter f.holds
  -- the open braces, innermost first: whose body each one opens, and the open parentheses
  -- outside it; `owner` is the header read last, whose body the next `{` opens
  let mut braces : List (Option Owner × Nat) := []
  let mut parens := 0
  let mut owner : Option Owner := none
  for h : i in [0:toks.size] do
    let t := toks[i]
    let next (k : Nat) : Option Tok := (toks[i + k]?).map (·.tok)
    let owners := braces.filterMap (·.1)
    if parens == 0 then
      if let some o := owner? toks i then owner := some o
    -- the declaration a token is in: the nearest `fun`, `law` or `const` before it, with the
    -- type it is a member of (`A.open` and `B.open` are two functions)
    match t.tok with
    | .lparen => parens := parens + 1
    | .rparen => parens := parens - 1
    | .lbrace =>
      braces := (if parens == 0 then owner else none, parens) :: braces
      if parens == 0 then owner := none
      parens := 0
    | .rbrace =>
      if let (_, n) :: rest := braces then
        braces := rest
        parens := n
    | .kw .fun | .kw .law | .kw .const =>
      let pre := if t.tok == .kw .law then "law " else if t.tok == .kw .const then "const " else ""
      -- (a declaration with no body, `data A(..)`, ends where the next one starts)
      if parens == 0 then owner := none
      if let some n := declName? toks i then decl := pre ++ qualified owners n
    | .ident "unsafe" =>
      -- `unsafe fun f`: the word belongs to `f`
      if next 1 == some (.kw .fun) then
        if let some n := declName? toks (i + 1) then decl := qualified owners n
    | _ => pure ()
    let counts := f.isRoot || (
      match (mine.filter (· ≤ t.pos.line + f.start - 1)).getLast? with
      | some l => used l
      | none => false)
    if counts then
      for (w, p) in words t do
        if let some k := counted w then
          out := { out with hits := { word := k, file := f.label, pos := p, decl } :: out.hits }
        if w == "declassify" then
          out := { out with declassify := { word := w, file := f.label, pos := p, decl } :: out.declassify }
  return { hits := out.hits.reverse, declassify := out.declassify.reverse }

/-- The scan of a program: its text, as `Driver.loadSource` gave it. -/
def scan (files : List SrcFile) (src : String) : Except String FileWords := do
  let (starts, usedLines) ← if Pkg.isCombined src then do
      let r ← Pkg.resolve src
      let all ← Pkg.parseFiles r.segs
      pure (((all.toList.flatMap (·.decls)).map (·.pos.line)).mergeSort (· ≤ ·),
        (r.prog.decls.map (·.pos.line)))
    else pure ([], [])
  let mut out : FileWords := {}
  for f in files do
    match scanFile f starts (usedLines.contains ·) with
    | .ok w => out := { hits := out.hits ++ w.hits, declassify := out.declassify ++ w.declassify }
    | .error e => throw s!"{f.path}: {e}"
  return out

/-- The `declassify` inventory: `FILE FUNCTION COUNT`, one line per function, files and
functions in source order. A method is named with its type (`A.open`, `Op.open<A>`), so that a
`declassify` moved to another type's method of the same name is another line. -/
def inventory (hs : List Hit) : List String := Id.run do
  let mut rows : Array (String × String × Nat) := #[]
  for h in hs do
    match rows.findIdx? fun (f, d, _) => f == h.file && d == h.decl with
    | some i => rows := rows.modify i fun (f, d, n) => (f, d, n + 1)
    | none => rows := rows.push (h.file, h.decl, 1)
  return rows.toList.map fun (f, d, n) => s!"{f} {d} {n}"

end Clever.Trust.SourceScan
