/-!
# Clever.Kernel.Script — the text after `proof by` (SPEC-v3 §9.3 K2)

A `proof by` text is a **Clever proof** unless it starts with `lean:`, which keeps the
export route (the rest is Lean tactic text, checked against the Lean model).

A Clever proof is a script: tactics separated by new lines or `;`. Each tactic works on
every open goal; a closing tactic (`bv`, `linear`, `ring`, `decide`, `rfl`, `exact`) must close all of them.
The tactics (`Clever/Proof/Tactic/Script.lean` runs them and builds the proof object that
Clever's kernel checks, `Clever/Kernel/Kernel.lean`):

* `bv`, `bv(timeout = N)` — certificate-checked bit-blasting (closes);
* `linear` — certificate-checked Farkas linear integer arithmetic over words (closes);
* `ring` — certificate-checked polynomial ring identities over `ℤ / 2^w ℤ` (closes);
* `modp` — certificate-checked modular/quotient-witness arithmetic (Euclidean quotients, masks,
  bit-slices, and bilinear cuts) over words (closes);
* `decide` — evaluation: a claim without variables is evaluated, one with at most 16 input
  bits is split into every value of every input (closes);
* `rfl` — `s == s` (closes);
* `ac_rfl` — an equation whose sides are equal up to associativity and commutativity of `&`,
  `|`, `^`, `+%`, `*%`, `&&`, `||` (and the order of `==`'s sides): no solver (closes);
* `tauto` — a propositional tautology over the claim's comparisons (De Morgan, contraposition,
  case analysis on `!`, `&&`, `||`, `==` of Booleans, `if`) (closes);
* `by_contra` — the goal `C` becomes `!(!C) || false`: assume `!C`, derive `false`;
* `exact L`, `exact L(e₁, ..)` — the goal is the law `L` (at those arguments) (closes);
* `use L(e₁, ..)` — law `L` at those arguments becomes a hypothesis: the goal `C` becomes
  `!L(e₁, ..) || C`;
* `rewrite L₁, L₂` (or `rw`) — each `L` is an equation `f(x̄) == g(x̄)`; every instance of
  its left side in the goal is replaced by its right side;
* `simp [L₁, ..]` — `rewrite` with the laws until nothing changes, then `rfl` or `decide`
  if they close the goal, else the built-in rules (`x ^ x == 0`, `x & 0 == 0`, `x | x == x`,
  `x +% 0 == x`, De Morgan, constant folding, .., `Clever/Kernel/Simp.lean`) followed by `rfl`,
  `ac_rfl` or `tauto` if they close it;
* `intro` — the goal must be an implication `!H || C` (it keeps `H` as a hypothesis of the
  closing tactic; laws are first-order, so there is nothing else to introduce);
* `cases e` — split on the Boolean expression `e`: goals `!e || C` and `e || C`;
* `induction x` — over the word parameter `x`: goals `C[x := 0]` and `!C || C[x := x +% 1]`.
  Over data also `induction x with L, ..` (mutual) and `induction decreasing e` (a measure);
* `grind` — congruence closure over the hypotheses' equations, the read-over-write laws of
  arrays and slices, index (dis)equalities over words by the certificate-checked solver, and
  splitting of `if`s (closes; `Clever/Proof/Tactic/Grind.lean`). Over words alone it is `bv`;
* `ext` — array extensionality: the goal `a == b` (two chains of writes over one array)
  becomes `a[z] == b[z]` at a new index `z` where the array can be read.

A law over data (enums, recursive functions: outside the word kernel's fragment) is proven by
the data kernel (`Clever/Kernel/Rec/`), whose tactics are `induction x` (structural, on an
enum parameter; `induction x generalizing y, z`; over a word; `induction x with L, ..` mutual;
`induction decreasing e` on a measure), `cases x` and `cases e`, `simp`, `simp [L, ..]`, `rfl`,
`decide`, `intro`, `exact`, `use`, `rewrite` (`Clever/Proof/Tactic/Rec.lean`).

Expressions `e` are Clever expressions over the law's parameters; `L` names a law of the
file (a law used as a lemma: SPEC-v3 §9.3), proven by the kernel or by Lean.
-/

namespace Clever.Kernel

inductive Tactic where
  | bv (timeout : Nat)
  | linear
  | nlinarith
  | ring
  | modp
  | decide
  | rfl
  | acRfl
  | tauto
  | byContra
  | exact (law : String) (args : Option (List String))
  | use (law : String) (args : List String)
  | rewrite (laws : List String)
  | simp (laws : List String)
  | intro
  | cases (e : String)
  | induction (x : String)
  | grind
  | ext
  deriving Repr, BEq, Inhabited

def Tactic.render : Tactic → String
  | .bv 60 => "bv"
  | .bv t => s!"bv(timeout = {t})"
  | .linear => "linear"
  | .nlinarith => "nlinarith"
  | .ring => "ring"
  | .modp => "modp"
  | .decide => "decide"
  | .rfl => "rfl"
  | .acRfl => "ac_rfl"
  | .tauto => "tauto"
  | .byContra => "by_contra"
  | .exact l none => s!"exact {l}"
  | .exact l (some as) => s!"exact {l}({", ".intercalate as})"
  | .use l as => s!"use {l}({", ".intercalate as})"
  | .rewrite ls => s!"rewrite {", ".intercalate ls}"
  | .simp ls => s!"simp [{", ".intercalate ls}]"
  | .intro => "intro"
  | .cases e => s!"cases {e}"
  | .induction x => s!"induction {x}"
  | .grind => "grind"
  | .ext => "ext"

/-- The laws a tactic names. -/
def Tactic.laws : Tactic → List String
  | .exact l _ | .use l _ => [l]
  | .rewrite ls | .simp ls => ls
  | _ => []

/-- `some text` (without the prefix) for a Lean proof. -/
def leanProofText? (txt : String) : Option String :=
  let t := txt.trimAsciiStart.toString
  if t.startsWith "lean:" then some (t.drop 5).toString else none

/-- Split at top-level occurrences of `sep` (not inside `()`, `[]`, `{}`). -/
def splitTop (s : String) (sep : Char) : List String := Id.run do
  let mut out : List String := []
  let mut cur : List Char := []
  let mut depth : Int := 0
  for c in s.toList do
    if c == '(' || c == '[' || c == '{' then depth := depth + 1
    if c == ')' || c == ']' || c == '}' then depth := depth - 1
    if c == sep && depth == 0 then
      out := out ++ [String.ofList cur.reverse]
      cur := []
    else cur := c :: cur
  return out ++ [String.ofList cur.reverse]

def isIdent (s : String) : Bool :=
  match s.toList with
  | c :: cs => (c.isAlpha || c == '_') && cs.all fun c => c.isAlphanum || c == '_' || c == '.'
  | [] => false

def trim (s : String) : String := s.trimAscii.toString

/-- `name` or `name(a, b)`. -/
def parseApp (s : String) : Except String (String × Option (List String)) := do
  let s := trim s
  match s.splitOn "(" with
  | [n] => if isIdent n then pure (n, none) else throw s!"expected a law name, got `{s}`"
  | n :: _ =>
    let n := trim n
    unless isIdent n && s.endsWith ")" do throw s!"expected `law(arguments)`, got `{s}`"
    let inner := ((s.drop (n.length + 1)).dropEnd 1).toString
    let args := (splitTop inner ',').map trim |>.filter (· != "")
    pure (n, some args)
  | [] => throw "empty"

def unknownTactic (txt : String) : String :=
  s!"unknown Clever proof `{txt}`: the Clever kernel knows `bv`, `bv(timeout = N)`, `linear`, \
  `nlinarith`, `ring`, `modp`, `decide`, `rfl`, `ac_rfl`, `tauto`, `by_contra`, `exact L`, `use L(..)`, `rewrite L, ..`, `simp [L, ..]`, `intro`, \
  `cases e`, `induction x`, `grind` and `ext`; a Lean proof starts with `lean:`"

/-- Parse one tactic. -/
def parseTactic (txt : String) : Except String Tactic := do
  let t := trim txt
  let nows := String.ofList (t.toList.filter (!·.isWhitespace))
  if nows == "bv" then return .bv 60
  if nows.startsWith "bv(timeout=" && nows.endsWith ")" then
    match ((nows.drop 11).dropEnd 1).toString.toNat? with
    | some n => if n > 0 then return .bv n
    | none => pure ()
    throw (unknownTactic t)
  if nows == "linear" then return .linear
  if nows == "nlinarith" then return .nlinarith
  if nows == "ring" then return .ring
  if nows == "modp" then return .modp
  if nows == "grind" then return .grind
  if nows == "ext" then return .ext
  if nows == "decide" then return .decide
  if nows == "rfl" then return .rfl
  if nows == "intro" then return .intro
  if nows == "ac_rfl" then return .acRfl
  if nows == "tauto" then return .tauto
  if nows == "by_contra" then return .byContra
  let (kw, rest) := match t.splitOn " " with
    | k :: r => (k, trim (" ".intercalate r))
    | [] => ("", "")
  match kw with
  | "exact" => let (l, as) ← parseApp rest; return .exact l as
  | "use" =>
    let (l, as) ← parseApp rest
    return .use l (as.getD [])
  | "rewrite" | "rw" =>
    let ls := (splitTop rest ',').map trim |>.filter (· != "")
    if ls.isEmpty || !ls.all isIdent then throw s!"`{kw}` takes law names: `{t}`"
    return .rewrite ls
  | "simp" =>
    let r := trim rest
    let inner := if r.startsWith "[" && r.endsWith "]" then ((r.drop 1).dropEnd 1).toString else r
    let ls := (splitTop inner ',').map trim |>.filter (· != "")
    if !ls.all isIdent then throw s!"`simp` takes law names: `{t}`"
    return .simp ls
  | "cases" => if rest.isEmpty then throw "`cases` needs a Boolean expression" else return .cases rest
  | "induction" =>
    -- `induction x`, or over data `induction x generalizing y, z`, `induction x with L, ..`
    -- (mutual: the laws `L` are the claims for the other enums) and `induction decreasing e`
    -- (on a word measure `e`, every parameter generalized)
    if rest.startsWith "decreasing " then
      let e := trim (rest.drop 11).toString
      if e.isEmpty then throw "`induction decreasing e` needs a measure" else
      return .induction ("decreasing " ++ e)
    let ws := (rest.replace "," " ").splitOn " " |>.filter (· != "")
    let usage := "`induction x`, `induction x generalizing y, z`, `induction x with L, ..` or `induction decreasing e`"
    match ws with
    | x :: more =>
      unless isIdent x do throw usage
      let (gen, more) := match more with
        | "generalizing" :: ys => (ys.takeWhile (· != "with"), ys.dropWhile (· != "with"))
        | m => ([], m)
      let withs ← match more with
        | [] => pure []
        | "with" :: ls => if ls.isEmpty then throw usage else pure ls
        | _ => throw usage
      unless gen.all isIdent && withs.all isIdent do throw usage
      if (more.headD "" == "generalizing") then throw usage
      let g := if gen.isEmpty then "" else " generalizing " ++ ", ".intercalate gen
      let w := if withs.isEmpty then "" else " with " ++ ", ".intercalate withs
      if g.isEmpty && w.isEmpty && rest.contains ' ' then throw usage
      return .induction (x ++ g ++ w)
    | _ => throw usage
  | _ => throw (unknownTactic t)

/-- Strip a `//` comment. -/
def stripComment (l : String) : String :=
  match l.splitOn "//" with
  | a :: _ => a
  | [] => l

/-- Parse a Clever proof script. -/
def parseScript (txt : String) : Except String (List Tactic) := do
  let lines := (txt.splitOn "\n").map stripComment
  let parts := lines.flatMap (splitTop · ';') |>.map trim |>.filter (· != "")
  if parts.isEmpty then throw (unknownTactic (trim txt))
  parts.mapM parseTactic

/-- How a law is proven: `none` (no proof), a Lean text, or a Clever script. -/
inductive ProofRoute where
  | none
  | lean (text : String)
  | clever (ts : List Tactic)

def route (proof : Option String) : Except String ProofRoute :=
  match proof with
  | none => pure .none
  | some txt =>
    if txt.toList.all (·.isWhitespace) then pure .none
    else match leanProofText? txt with
      | some l => pure (.lean l)
      | none => .clever <$> parseScript txt

/-- The laws a Clever script names (its lemmas). -/
def scriptLaws (ts : List Tactic) : List String := (ts.flatMap (·.laws)).eraseDups

end Clever.Kernel
