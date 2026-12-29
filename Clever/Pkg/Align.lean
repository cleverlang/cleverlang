import Clever.Pkg.Resolve
import Clever.Hash.Fast

/-!
# Clever.Pkg.Align — an edited program, read in the lines of the last build

Every position of a build is a line of its combined source, so one line more moves the positions
of everything after it: in the rest of its file and in every file that follows. None of that means
anything to the front end, which only asks whether two positions are the same and which of two
comes first. So a build that starts from the last one (`Build.ElabCache`) need not have its own
lines: it can have the last one's, where everything that only moved is at the place it was, and is
then found in the caches as it is, no copy made.

`align` gives an edited file's tokens such places, before they are parsed:

* a token the file had is where it was. Which ones it had: the files are cut at the tokens in
  column 1, the pieces matched by what they say (`lcs`) or, between two that match, by what they
  declare, and the tokens of a changed piece from both its ends;
* a new token is on the line of the last one the file had, in a column past every written one
  (`far`) and further the further down it is.

So the places have the order of the tokens, and no two tokens share one (`align` checks the
order, and answers `none` where it cannot have it). A comment and the shape of the text say nothing here:
a declaration that was only laid out anew is the declaration it was. What was said about the
places of unchanged tokens is a guess that needs no trust: the elaborator compares the
declarations, positions and all, and takes one for unchanged only if it is
(`Core.Elab.Snapshot.changed?`).

`Moved.real` is the way back, for what leaves the front end: warnings and trap sites. An error does not come back: whatever goes wrong in a build read this way, it is done again
from the source as it stands, so every message is the one a build from nothing prints.
-/

namespace Clever.Pkg
open Clever.Syntax

/-- What a build keeps of its files for `Align`: where each began, its lines, and its name in
`Build.AstCache` (`PFile.key`). -/
structure Place where
  start : Nat
  lines : Nat
  key   : String
  deriving Inhabited, Repr, BEq

/-- Where the lines of the last build are in this one's combined source. -/
structure Moved where
  /-- The files: their places in the last build, their first lines now, and, of an edited one, its
  tokens: where they are said to be and where they are. -/
  files : Array (Place × Nat × Array (Pos × Pos))
  deriving Inhabited

namespace Align

/-- A column no source has: the start of a line that is told apart by its column. -/
def far : Nat := 2 ^ 20

/-- `t` without its place: what a template says of the places of its pieces of code, from the
token's own. -/
def said (t : Token) : Tok :=
  match t.tok with
  | .strLit texts codes => .strLit texts (codes.map fun (c, l, k) => (c, l - t.pos.line, k - t.pos.col))
  | t => t

/-- `t` at another place, the token starting at `p` and ending at `q`. -/
private def put (t : Token) (p q : Pos) : Token :=
  { tok := match t.tok with
      | .strLit texts codes => .strLit texts (codes.map fun (c, l, k) =>
          (c, p.line + (l - t.pos.line), p.col + (k - t.pos.col)))
      | t => t
    pos := p, stop := q }

/-- A hash of what a token says; two tokens of one hash are still compared. -/
private def hashTok (t : Token) : UInt64 :=
  mixHash (hash t.tok.ctorIdx) <| match t.tok with
    | .ident n | .intLit _ _ n | .floatLit _ _ _ n | .proofText n | .attr n none => hash n
    | .attr n (some a) => mixHash (hash n) (hash a)
    | .kw k => hash k.toString
    | .bytesLit bs => hash bs
    | .strLit texts codes => mixHash (hash texts) (hash (codes.map (·.1)))
    | _ => 7

/-- A piece of a file: the tokens from `a` to before `b`. -/
structure Piece where
  a : Nat
  b : Nat
  /-- Of all it says, and of what comes before its first bracket, `:` or `=`. -/
  all : UInt64
  head : UInt64
  deriving Inhabited

private def pieces (ts : Array Token) : Array Piece := Id.run do
  let mut out := #[]
  let mut p : Piece := { a := 0, b := 0, all := 0, head := 0 }
  let mut inHead := true
  for h : i in [0:ts.size] do
    let t := ts[i]
    if t.pos.col == 1 && i > p.a && !(t.tok matches .newline | .rbrace | .rparen | .rbracket) then
      out := out.push { p with b := i }
      p := { a := i, b := i, all := 0, head := 0 }
      inHead := true
    if t.tok matches .lparen | .lbrace | .colon | .assign then inHead := false
    let x := hashTok t
    p := { p with all := mixHash p.all x, head := if inHead then mixHash p.head x else p.head }
  return out.push { p with b := ts.size }

/-- The most pairs `(i, j)` with `xs[i]` and `ys[j]` alike, both ascending. `none`: too much to
compare. -/
private def lcs (xs ys : Array UInt64) : Option (Array (Nat × Nat)) := Id.run do
  let (n, m) := (xs.size, ys.size)
  if n == 0 || m == 0 then return some #[]
  if n * m > 400000 then return none
  let w := m + 1
  let mut t : Array Nat := Array.replicate ((n + 1) * w) 0
  for i' in [0:n] do
    let i := n - 1 - i'
    for j' in [0:m] do
      let j := m - 1 - j'
      let v := if xs[i]! == ys[j]! then t[(i + 1) * w + j + 1]! + 1
        else max t[(i + 1) * w + j]! t[i * w + j + 1]!
      t := t.set! (i * w + j) v
  let mut out := #[]
  let mut (i, j) := (0, 0)
  while i < n && j < m do
    if xs[i]! == ys[j]! then
      out := out.push (i, j)
      i := i + 1
      j := j + 1
    else if t[(i + 1) * w + j]! ≥ t[i * w + j + 1]! then i := i + 1
    else j := j + 1
  return some out

/-- For every token of `new`, the token of `old` it is, if it is one of those (ascending). -/
private def tokens (old new : Array Token) : Option (Array (Option Nat)) := do
  let ps := pieces old
  let qs := pieces new
  let mut out : Array (Option Nat) := Array.replicate new.size none
  -- the tokens `a..b` of `old` and `c..d` of `new`, from both ends
  let ends (out : Array (Option Nat)) (a b c d : Nat) : Array (Option Nat) := Id.run do
    let mut out := out
    let mut (a, b, c, d) := (a, b, c, d)
    while a < b && c < d && said old[a]! == said new[c]! do
      out := out.set! c (some a)
      a := a + 1
      c := c + 1
    while a < b && c < d && said old[b - 1]! == said new[d - 1]! do
      b := b - 1
      d := d - 1
      out := out.set! d (some b)
    -- what is between, where that is little
    if a < b && c < d && (b - a) * (d - c) ≤ 40000 then
      if let some mid := lcs ((old.extract a b).map hashTok) ((new.extract c d).map hashTok) then
        for (i, j) in mid do
          if said old[a + i]! == said new[c + j]! then out := out.set! (c + j) (some (a + i))
    return out
  let mut from_ := 0
  while from_ < ps.size && from_ < qs.size && ps[from_]!.all == qs[from_]!.all do from_ := from_ + 1
  let mut tail := 0
  while tail < ps.size - from_ && tail < qs.size - from_ &&
      ps[ps.size - 1 - tail]!.all == qs[qs.size - 1 - tail]!.all do tail := tail + 1
  let mid ← lcs ((ps.extract from_ (ps.size - tail)).map (·.all)) ((qs.extract from_ (qs.size - tail)).map (·.all))
  let same := (Array.range from_).map (fun k => (k, k)) ++ mid.map (fun (i, j) => (i + from_, j + from_)) ++
    (Array.range tail).map fun k => (ps.size - tail + k, qs.size - tail + k)
  -- the pieces between two that are the same, by their heads
  let mut (i, j) := (0, 0)
  for (i', j') in same.push (ps.size, qs.size) do
    let some between := lcs ((ps.extract i i').map (·.head)) ((qs.extract j j').map (·.head)) | none
    for (a, b) in between do
      let (p, q) := (ps[i + a]!, qs[j + b]!)
      out := ends out p.a p.b q.a q.b
    if let some p := ps[i']? then if let some q := qs[j']? then out := ends out p.a p.b q.a q.b
    (i, j) := (i' + 1, j' + 1)
  return out

/-- The tokens `new` of a file (`old` those it had) in the lines of `old`; `none` where that
cannot be. -/
def align (old new : Array Token) : Option (Array Token) := do
  let is ← tokens old new
  let mut out : Array Token := Array.mkEmpty new.size
  -- the last token the file had: where that was, where it is now; and whether new ones follow it
  let mut last : Option (Token × Token) := none
  let mut fresh := false
  for h : k in [0:new.size] do
    let t := new[k]
    unless t.pos.col < far && t.stop.col < far do none
    let had := (is[k]?.join.bind (old[·]?)).filter fun o => match last with
      | some (l, _) => if fresh then l.pos.line < o.pos.line else !Pos.lt o.pos l.pos
      | none => !fresh
    match had, last with
    | some o, _ =>
      out := out.push (put t o.pos o.stop)
      last := some (o, t)
      fresh := false
    | none, some (l, _) =>
      -- (a line that ends elsewhere is not another program: no place in a declaration is its)
      if t.tok == .newline && !fresh then out := out.push { t with pos := l.stop, stop := l.stop }
      else
      let was := (last.map (·.2)).getD t
      let at_ (p : Pos) : Pos := ⟨l.pos.line, far * (1 + (p.line - was.pos.line)) + p.col⟩
      out := out.push (put t (at_ t.pos) (at_ t.stop))
      fresh := true
    | none, none => none
  -- the order, and nothing in it twice
  let mut before : Option Pos := none
  for t in out do
    unless t.tok == .newline || t.tok == .eof do
      unless before.all (Pos.lt · t.pos) do none
      before := some t.pos
  pure out

end Align

namespace Moved

/-- The last entry of `xs` for which `p` holds, where it holds of a first part of them. -/
private def lastThat {α : Type} [Inhabited α] (xs : Array α) (p : α → Bool) : Option α := Id.run do
  let mut (lo, hi) := (0, xs.size)
  while lo < hi do
    let mid := (lo + hi) / 2
    if p xs[mid]! then lo := mid + 1 else hi := mid
  return if lo == 0 then none else xs[lo - 1]?

/-- Where the place `p` of the program as it is read is in its source. Not of a declaration of a
prelude, whose lines are its own. -/
def real (m : Moved) (p : Pos) : Pos :=
  if p.isNone then p else
  match lastThat m.files fun (f, _, _) => f.start ≤ p.line with
  | none => p
  | some (f, now, toks) =>
    if toks.isEmpty then { p with line := p.line - f.start + now } else
    match lastThat toks fun (q, _) => !Pos.lt p q with
    | some (q, r) => if q.line == p.line then ⟨r.line, r.col + (p.col - q.col)⟩ else ⟨r.line + (p.line - q.line), p.col⟩
    | none => { p with line := p.line - f.start + now }

/-- A message `L:C: ..`, with the places it cites (`at L:C`), at its real places. -/
def text (m : Moved) (msg : String) : String :=
  let place (s : String) : Option (Pos × String) := do
    let l := (s.takeWhile Char.isDigit).toString
    let rest := (s.drop l.length).toString
    unless rest.startsWith ":" do none
    let c := ((rest.drop 1).takeWhile Char.isDigit).toString
    pure (⟨← l.toNat?, ← c.toNat?⟩, (rest.drop (1 + c.length)).toString)
  let one (s : String) : String := match place s with
    | some (p, rest) => toString (m.real p) ++ rest
    | none => s
  match msg.splitOn "at " with
  | [] => msg
  | first :: rest => rest.foldl (fun acc part => acc ++ "at " ++ one part) (one first)

end Moved

end Clever.Pkg
