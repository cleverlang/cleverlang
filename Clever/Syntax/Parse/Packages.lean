import Clever.Syntax.Token

/-!
# Clever.Syntax.Parse.Packages — file headers and visibility modifiers (SPEC-v3 §8.1)

Owner: `packages`. Works on a file's token stream before `Parser.parseTokens` sees it, so the
shared parser is unchanged (SPEC-v3 §0.9: wave-2 grammar lives in `Parse/<Owner>.lean`).

* The **header** is an optional `package a.b` line followed by any number of import lines:
  `import a.b.name`, `import a.b.{x, y}` and `import a.b.*`, each of which may be
  `public import ..` (a re-export). `splitHeader` removes it and
  returns the remaining tokens. Which prefix of an import path is the package is decided
  later, against the packages the build knows (`Pkg.Resolve`).
* A **modifier** `private`, `internal` or `transparent` (contextual words) directly before a
  top-level declaration is removed by `stripModifiers`, which returns the position of the
  token that follows it: the declaration's own position (`Parser` gives a declaration the
  position of its first token).
-/

namespace Clever.Syntax.Parse.Packages

/-- One import line. `path` is every dotted segment before the selector. -/
structure Import where
  pos  : Pos
  path : List String
  /-- `none` is `.*`; `some xs` the names of `.x` or `.{x, y}` with their positions. -/
  names : Option (List (Pos × String))
  /-- `public import ..`: the names are also this module's, for whoever imports it
  (a re-export, SPEC-v3 §8.1). -/
  pub : Bool := false
  /-- `x as y`: the name `x` of the target is `y` in this file (and, for `public import`, in
  this module's exports): (source name, local name). -/
  aliases : List (String × String) := []
  deriving Repr, BEq, Inhabited

/-- The name an import's declaration `n` has in the importing file. -/
def Import.localName (im : Import) (n : String) : String :=
  ((im.aliases.find? (·.1 == n)).map (·.2)).getD n

structure Header where
  /-- `package a.b`, with the position of the keyword. -/
  pkg : Option (Pos × String) := none
  imports : List Import := []
  deriving Repr, BEq, Inhabited

/-- `private`, `internal` or `transparent`. -/
inductive Modifier where
  | priv | internal | transparent
  deriving Repr, BEq, Inhabited

def Modifier.toString : Modifier → String
  | .priv => "private" | .internal => "internal" | .transparent => "transparent"

private def tokAt (ts : Array Token) (j : Nat) : Token :=
  ts[j]?.getD { tok := .eof, pos := (ts.back?.map (·.pos)).getD {} }

private def skipNl (ts : Array Token) (j : Nat) : Nat := Id.run do
  let mut k := j
  while (tokAt ts k).tok == .newline do k := k + 1
  return k

/-- A dotted name `a.b.c` starting at `j`: the segments and the index after them. A segment
may be followed by `.` and then `*` or `{`, which ends the name (the dot is consumed). -/
private def dotted (ts : Array Token) (j : Nat) (what : String) :
    Except String (List String × Nat × Bool) := do
  let mut k := j
  let mut segs : Array String := #[]
  repeat
    let t := tokAt ts k
    match t.tok with
    | .ident n => segs := segs.push n; k := k + 1
    | _ => throw (t.pos.errorAt s!"expected {what}, got {t.tok.describe}")
    if (tokAt ts k).tok != .dot then return (segs.toList, k, false)
    match (tokAt ts (k + 1)).tok with
    | .star | .lbrace => return (segs.toList, k + 1, true)
    | _ => k := k + 1
  return (segs.toList, k, false)

private def endOfLine (ts : Array Token) (k : Nat) (what : String) : Except String Nat := do
  let t := tokAt ts k
  match t.tok with
  | .newline | .semi => return k + 1
  | .eof => return k
  | _ => throw (t.pos.errorAt s!"expected a newline after {what}, got {t.tok.describe}")

/-- Split the header off a file's tokens. The rest starts at the first declaration. -/
def splitHeader (ts : Array Token) : Except String (Header × Array Token) := do
  let mut k := skipNl ts 0
  let mut h : Header := {}
  if (tokAt ts k).tok == .ident "package" then
    let p := (tokAt ts k).pos
    let (segs, k', sel) ← dotted ts (k + 1) "a package name after `package`"
    if sel then throw (p.errorAt "a package name has no `*` or `{..}`")
    h := { h with pkg := some (p, ".".intercalate segs) }
    k := skipNl ts (← endOfLine ts k' "the package name")
  while (tokAt ts k).tok == .ident "import" ||
      ((tokAt ts k).tok == .ident "public" && (tokAt ts (k + 1)).tok == .ident "import") do
    let pub := (tokAt ts k).tok == .ident "public"
    if pub then k := k + 1
    let p := (tokAt ts k).pos
    let (segs, k', sel) ← dotted ts (k + 1) "a package path after `import`"
    let mut k2 := k'
    let mut names : Option (List (Pos × String)) := none
    let mut aliases : List (String × String) := []
    if sel then
      let t := tokAt ts k2
      if t.tok == .star then
        k2 := k2 + 1
      else
        -- `{x, y}`
        k2 := k2 + 1
        let mut ns : Array (Pos × String) := #[]
        repeat
          k2 := skipNl ts k2
          let t := tokAt ts k2
          match t.tok with
          | .ident n =>
            ns := ns.push (t.pos, n); k2 := k2 + 1
            if (tokAt ts k2).tok == .ident "as" then
              match (tokAt ts (k2 + 1)).tok with
              | .ident a =>
                if aliases.any (·.2 == a) then throw ((tokAt ts (k2 + 1)).pos.errorAt s!"`{a}` names two imports of this line")
                aliases := aliases ++ [(n, a)]; k2 := k2 + 2
              | _ => throw ((tokAt ts k2).pos.errorAt "expected a name after `as`")
          | .rbrace => break
          | _ => throw (t.pos.errorAt s!"expected a name in `import ..{"{"}..}`, got {t.tok.describe}")
          k2 := skipNl ts k2
          match (tokAt ts k2).tok with
          | .comma => k2 := k2 + 1
          | .rbrace => break
          | _ => throw ((tokAt ts k2).pos.errorAt "expected `,` or `}` in `import ..{..}`")
        k2 := k2 + 1
        if ns.isEmpty then throw (p.errorAt "an import list `{..}` names at least one declaration")
        names := some ns.toList
    else
      -- `import a.b.name`: the last segment is the name
      if segs.length < 2 then
        throw (p.errorAt s!"`import {".".intercalate segs}` names a package only; write `import {".".intercalate segs}.*` or `import {".".intercalate segs}.{"{"}x, y}`")
      names := some [(p, segs.getLast!)]
      if (tokAt ts k2).tok == .ident "as" then
        match (tokAt ts (k2 + 1)).tok with
        | .ident a => aliases := [(segs.getLast!, a)]; k2 := k2 + 2
        | _ => throw ((tokAt ts k2).pos.errorAt "expected a name after `as`")
    if sel && names.isNone && (tokAt ts k2).tok == .ident "as" then
      throw ((tokAt ts k2).pos.errorAt "`import ..* as ..` has no single name to rename; rename names one by one (`import ..{x as y}`)")
    let path := if sel then segs else segs.dropLast
    h := { h with imports := h.imports ++ [{ pos := p, path, names, pub, aliases }] }
    k := skipNl ts (← endOfLine ts k2 "the import")
  -- a `package` or `import` line after the header is an error, not a declaration
  return (h, ts.extract k ts.size)

/-- Remove `private` / `internal` / `transparent` before top-level declarations (brace depth
0, at the start of a line). Returns the tokens and, per removed modifier, the position of the
declaration it applies to. Two modifiers may be combined (`private transparent fun`), except
`private` with `internal`. -/
def stripModifiers (ts : Array Token) : Except String (Array Token × List (Pos × Modifier)) := do
  let mut out : Array Token := #[]
  let mut mods : List (Pos × Modifier) := []
  let mut depth : Int := 0
  let mut lineStart := true
  let mut j := 0
  while j < ts.size do
    let t := ts[j]!
    let m? : Option Modifier := match t.tok with
      | .ident "private" => some .priv
      | .ident "internal" => some .internal
      | .ident "transparent" => some .transparent
      | _ => none
    match m? with
    | some m =>
      if depth == 0 && lineStart then
        -- the declaration starts at the next token that is not a modifier
        let mut k := j + 1
        let mut here : List Modifier := [m]
        repeat
          match (tokAt ts k).tok with
          | .ident "private" => here := here ++ [.priv]; k := k + 1
          | .ident "internal" => here := here ++ [.internal]; k := k + 1
          | .ident "transparent" => here := here ++ [.transparent]; k := k + 1
          | _ => break
        if here.contains .priv && here.contains .internal then
          throw (t.pos.errorAt "`private` and `internal` cannot be combined")
        let next := tokAt ts k
        match next.tok with
        | .newline | .eof => throw (t.pos.errorAt s!"`{m.toString}` must be followed by a declaration on the same line")
        | _ => pure ()
        for x in here.eraseDups do mods := mods ++ [(next.pos, x)]
        j := k
        lineStart := false
        continue
      out := out.push t
      lineStart := false
    | none =>
      match t.tok with
      | .lbrace | .lparen | .lbracket => depth := depth + 1
      | .rbrace | .rparen | .rbracket => depth := depth - 1
      | _ => pure ()
      lineStart := t.tok == .newline || t.tok == .semi
      out := out.push t
    j := j + 1
  return (out, mods)

/-- `t` with its positions moved down by `dl` lines (a file inside a combined source), those of
the code in a string's templates too. -/
def shiftTok (dl : Nat) (t : Token) : Token :=
  { t with tok := match t.tok with
             | .strLit texts codes => .strLit texts (codes.map fun (c, l, k) => (c, l + dl, k))
             | x => x
           pos := { t.pos with line := t.pos.line + dl },
           stop := { t.stop with line := t.stop.line + dl } }

end Clever.Syntax.Parse.Packages
