import Std.Data.HashMap
import Std.Data.HashSet
import Clever.Syntax.Parser
import Clever.Syntax.Parse.Packages
import Clever.Par

/-!
# Clever.Pkg.Resolve — packages, imports, visibility (SPEC-v3 §8.1, stage PK1)

Owner: `packages`. Pure: works on the **combined source** that `Pkg.Load` (IO) builds, so every
command keeps taking one source string (`Driver.frontend src`).

## The combined source

The entry file's text comes first, unchanged (its positions do not move). Every other file
of the build follows after a marker line, and a last marker describes the entry:

```
<entry file text>
// ---- clever file pkg=crypto deps=- path=lib/crypto/safegcd.clv ----
<text>
// ---- clever entry pkg=crypto deps=- mode=file path=lib/crypto/x25519.clv ----
```

`pkg` is the file's package, `deps` the packages that package lists in `[deps]` (`-` for
none), `mode` is `file` (a program rooted at the entry file) or `package` (`clever build`:
rooted at every file of the entry's package). Each file is lexed on its own and its tokens
are moved to their lines in the combined text, so an error position is a line of the
combined source; `relocate` turns it back into `path:line:col`.

## Names

Every top-level declaration of the program keeps one global name (its *gname*):

* declarations of the **entry file** keep their source name, so a program that is one file
  compiles exactly as before;
* a declaration of any other file is `pkg::name`, a `private` one `pkg::file::name`
  (`file` is the file's stem, and a dotted package `a.b` is written `a/b`, since the later
  passes read `.` in a name as `X.d` or `E.V`); `::` cannot occur in a source name, so no
  gname can clash with a source name;
* an `extern` keeps its source name everywhere: it is a link symbol, and so does a public
  declaration of package `std` (the standard library's names are the language's);
* an extension function or operator `fun R.m` is `<gname of R>$m`, so method lookup (which
  builds `R$m` from the receiver's type) finds it;
* in `package` mode the entry package's non-private declarations keep their source names.

A name written in file `F` of package `P` resolves, in this order, to: a local (parameter,
`val`, `var`, loop variable, type parameter, module member); a declaration of `F` (any
visibility: a `private` declaration shadows the package's); a public or `internal`
declaration of another file of `P`; an explicitly imported declaration; a public
declaration of a package imported with `.*` (visible from two such packages: an error where
used). A name that resolves to none of these is left as written (built-in types,
intrinsics, the `@hw` prelude, variant names), and Elab decides.

Visibility: public by default; `internal` is visible in the package only; `private` in the
file only. Within a package, a public or `internal` name is declared once (across all its
files); `private` names are per file.

## What a program contains

The program is the entry file's declarations (all files of the entry's package in
`package` mode) and every declaration they reach, transitively; an `impl` is kept when its
trait is, and its type is kept or built in, and an extension function or operator when its
receiver type is. Only the root files' `export`s are exports: another file's `export fun` is
an ordinary function of this program. A `law` of another file is not part of the program
and the `proof` of another file's `ensures` is dropped (the claim stays): proofs are checked
where they are written, when that file is built or proved (`clever prove`, `clever update
--review`); laws of dependencies are recorded in the lock (§8.4). `@limits` of another file
is ignored (limits are the entry's).
-/

namespace Clever.Pkg

open Clever (Pos)
open Clever.Syntax
open Clever.Syntax.Parse.Packages (Modifier Header Import)

/-- One file of a combined source. -/
structure Seg where
  path : String
  pkg : String
  deps : List String
  /-- Line of the combined source that is the file's line 1. -/
  start : Nat
  text : String
  isEntry : Bool := false
  /-- The package's content hash, when the loader recorded it (`hash=`; packages in a
  dependency conflict). -/
  hash : String := ""
  deriving Repr, Inhabited

/-- The package an isolated version `name__<hash8>` is a version of (`Load.collect`). -/
def pkgBase (pkg : String) : String :=
  match pkg.splitOn "__" with
  | [b, h] => if h.length == 8 && h.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) then b else pkg
  | _ => pkg

/-- The package an import of `q` names in a file whose `deps=` list is `deps`: `q` itself, or
the isolated version the list maps it to (`q=q__<hash8>`); `none` when `q` is not a dependency. -/
def depTarget (deps : List String) (q : String) : Option String :=
  deps.findSome? fun e =>
    if e == q then some q
    else match e.splitOn "=" with
      | [a, b] => if a == q then some b else none
      | _ => none

def markerPrefix : String := "// ---- clever "

/-- The marker line for a file. -/
def fileMarker (pkg : String) (deps : List String) (path : String) (hash : Option String := none) : String :=
  s!"{markerPrefix}file pkg={pkg} deps={if deps.isEmpty then "-" else ",".intercalate deps}{(hash.map (" hash=" ++ ·)).getD ""} path={path} ----"

def entryMarker (pkg : String) (deps : List String) (mode path : String) : String :=
  s!"{markerPrefix}entry pkg={if pkg.isEmpty then "-" else pkg} deps={if deps.isEmpty then "-" else ",".intercalate deps} mode={mode} path={path} ----"

/-- The error for `@native` outside the prelude and package `std` (SPEC-v1 §8.5). -/
def nativeReserved : String :=
  "`@native` is reserved for the compiler's prelude and the standard library (package `std`): its claim, that the alternative computes the reference, is assumed (SPEC-v1 §8.5)"

def isCombined (src : String) : Bool :=
  (src.splitOn ("\n" ++ markerPrefix ++ "entry ")).length > 1

private def field (l key : String) : String :=
  match (l.splitOn s!" {key}=").drop 1 |>.head? with
  | some r =>
    let v := if key == "path" then (r.dropEnd 5).toString else (r.splitOn " ").headD ""
    v
  | none => ""

private def listField (l key : String) : List String :=
  let v := field l key
  if v == "-" || v == "" then [] else v.splitOn ","

/-- The files of a combined source and the build mode (`file` or `package`). -/
def segments (src : String) : List Seg × String := Id.run do
  let lines := (src.splitOn "\n").toArray
  let mut segs : Array Seg := #[]
  let mut cur : Array String := #[]
  let mut curHdr : Option String := none
  let mut start := 1
  let mut entryText : Option (String × Nat) := none
  let mut mode := "file"
  for i in [0:lines.size] do
    let l := lines[i]!
    if l.startsWith markerPrefix then
      let text := "\n".intercalate cur.toList
      match curHdr with
      | none => entryText := some (text, start)
      | some h =>
        segs := segs.push { path := field h "path", pkg := field h "pkg", deps := listField h "deps",
                            start, text, hash := field h "hash" }
      if l.startsWith (markerPrefix ++ "entry ") then
        let (t, s) := entryText.getD ("", 1)
        let pkg := field l "pkg"
        mode := field l "mode"
        segs := #[{ path := field l "path", pkg := if pkg == "-" then "" else pkg,
                    deps := listField l "deps", start := s, text := t, isEntry := true }] ++ segs
        break
      curHdr := some l
      cur := #[]
      start := i + 2
    else cur := cur.push l
  return (segs.toList, mode)

/-- An error `line:col: msg` at a line of a combined source, as `path:line:col: msg` when
the line is in a file other than the entry (the entry's own positions are unchanged). -/
def relocate (src e : String) : String :=
  if !isCombined src then e else
  Diag.map (relocateOne src) e
where relocateOne (src e : String) : String :=
  match e.splitOn ":" with
  | l :: c :: _ =>
    match l.toNat?, c.toNat? with
    | some ln, some _ =>
      let (segs, _) := segments src
      let hit := segs.find? fun s =>
        !s.isEntry && s.start ≤ ln && ln < s.start + (s.text.splitOn "\n").length
      match hit with
      | some s => s!"{s.path}:{ln + 1 - s.start}:" ++ (e.drop (l.length + 1)).toString
      | none => e
    | _, _ => e
  | _ => e

/-! ## Global declarations -/

inductive Vis where
  | pub | internal | priv
  deriving Repr, BEq, Inhabited

def Vis.word : Vis → String
  | .pub => "public" | .internal => "internal" | .priv => "private"

structure GDecl where
  name : String
  gname : String
  pkg : String
  file : Nat
  vis : Vis
  transparent : Bool
  pos : Pos
  deriving Repr, Inhabited

/-- A parsed file. -/
structure PFile where
  seg : Seg
  idx : Nat
  hdr : Header
  decls : List Decl
  mods : List (Pos × Modifier)
  deriving Inhabited

def stem (path : String) : String :=
  let base := (path.splitOn "/").getLastD path
  if base.endsWith ".clvr" then (base.dropEnd 5).toString
  else if base.endsWith ".clv" then (base.dropEnd 4).toString
  else base

/-- Is this a declaration with a name of its own in the namespace (not an extension function
or operator `R$m`, not an `impl` or `@limits`)? -/
def namedDecl : Decl → Bool
  | .impl _ | .limits .. | .budget .. | .sandbox .. | .consensus .. => false
  | .func f => !f.name.contains '$'
  | _ => true

def isExternDecl : Decl → Bool
  | .func f => f.isExtern
  | _ => false

/-- What resolution needs: every named declaration, and per file its imports. -/
structure Tables where
  files : Array PFile
  decls : Array GDecl
  /-- Per file: explicitly imported names → declaration index. -/
  explicit : Array (List (String × Nat))
  /-- Per file: packages imported with `.*`. -/
  wild : Array (List String)
  /-- Name ↦ the indices in `decls` of the declarations of that name, ascending. Empty:
  `named` scans `decls`. -/
  byName : Std.HashMap String (Array Nat) := {}
  /-- The source names declared by the root package (`files[0]`'s), any visibility; built
  once by `tables` (`renameDecl` reads it for every declaration). -/
  rootNames : Std.HashSet String := {}
  deriving Inhabited

/-- The declarations named `n`, in `decls` order. -/
def Tables.named (t : Tables) (n : String) : Array GDecl :=
  if t.byName.isEmpty then t.decls.filter (·.name == n)
  else (t.byName.getD n #[]).filterMap (t.decls[·]?)

/-- Names written in a file that resolve to a declaration (see the module doc). -/
def Tables.lookup (t : Tables) (fi : Nat) (p : Pos) (n : String) : Except String (Option GDecl) := do
  let f := t.files[fi]!
  let pkg := f.seg.pkg
  let cands := t.named n
  -- the file itself
  if let some d := cands.find? (fun d => d.file == fi && d.name == n) then return some d
  -- the rest of the package
  let same := cands.filter fun d => d.pkg == pkg && d.file != fi && d.name == n
  if let some d := same.find? (·.vis != .priv) then return some d
  -- explicit imports
  if let some (_, i) := (t.explicit[fi]!).find? (·.1 == n) then return some t.decls[i]!
  -- wildcard imports
  let ws := t.wild[fi]!
  let hits := cands.filter fun d => ws.contains d.pkg && d.vis == .pub && d.name == n
  if hits.size > 1 then
    throw (p.errorAt s!"`{n}` is visible from two wildcard imports ({", ".intercalate (hits.toList.map (·.pkg))}); import it by name (`import {hits[0]!.pkg}.{n}`)")
  if let some d := hits[0]? then return some d
  -- helpful errors for a name that exists but is not visible here
  if let some d := same[0]? then
    throw (p.errorAt s!"`{n}` is private to {t.files[d.file]!.seg.path}")
  let hidden := cands.filter fun d => ws.contains d.pkg && d.vis != .pub && d.name == n
  if let some d := hidden[0]? then
    throw (p.errorAt s!"`{n}` is {d.vis.word} to {if d.vis == .priv then t.files[d.file]!.seg.path else "package `" ++ d.pkg ++ "`"}")
  return none

/-! ## Renaming -/

structure Env where
  t : Tables
  file : Nat
  locals : List String := []

def Env.bind (env : Env) (ns : List String) : Env := { env with locals := ns ++ env.locals }

/-- Global names referenced, for reachability. -/
abbrev R := StateT (Array String) (Except String)

def Env.name (env : Env) (p : Pos) (n : String) : R String := do
  if env.locals.contains n then return n
  match ← liftM (env.t.lookup env.file p n) with
  | some d => modify (·.push d.gname); return d.gname
  | none => return n
where liftM {α} (x : Except String α) : R α := fun s => do return (← x, s)

/-- `Y.d` in a type or a length: `Y` resolved. -/
def Env.dotted (env : Env) (p : Pos) (n : String) : R String := do
  match n.splitOn "." with
  | y :: rest@(_ :: _) => return ".".intercalate ((← env.name p y) :: rest)
  | _ => env.name p n

/-- A qualified variant name `E.V` / `Y.C`, or a plain name (a variant, `null`, a constant). -/
def Env.qual (env : Env) (p : Pos) (q : String) : R String := env.dotted p q

def Env.len (env : Env) : ArrayLen → R ArrayLen
  | .lit n => pure (.lit n)
  | .name p n => return .name p (← env.dotted p n)

partial def Env.ty (env : Env) : TypeExpr → R TypeExpr
  | .named p n => return .named p (← env.dotted p n)
  | .array p e l => return .array p (← env.ty e) (← env.len l)
  | .app p n as => return .app p (← env.dotted p n) (← as.mapM env.ty)
  | .intArg p v => pure (.intArg p v)
  | .tuple p ts => return .tuple p (← ts.mapM env.ty)
  | .optional p t => return .optional p (← env.ty t)
  | .fn p ps r o => return .fn p (← ps.mapM fun (m, t) => do pure (m, ← env.ty t)) (← env.ty r) o

mutual
partial def Env.expr (env : Env) : Expr → R Expr
  | .intLit p v s => pure (.intLit p v s)
  | .floatLit p m e b => pure (.floatLit p m e b)
  | .boolLit p b => pure (.boolLit p b)
  | .unitLit p => pure (.unitLit p)
  | .null p => pure (.null p)
  | .bytesLit p bs => pure (.bytesLit p bs)
  | .strLit p ts es => return .strLit p ts (← es.mapM env.expr)
  | .ident p n => return .ident p (← env.name p n)
  | .unary p op a => return .unary p op (← env.expr a)
  | .binary p op a b => return .binary p op (← env.expr a) (← env.expr b)
  | .call p f as => return .call p (← env.name p f) (← as.mapM env.arg)
  | .tyCall p f ts as => return .tyCall p (← env.name p f) (← ts.mapM env.ty) (← as.mapM env.arg)
  | .methodCall p r m as => do
    if m.startsWith "records<" && m.endsWith ">" then
      -- The parser stores the record type in the built-in method's name.
      let ty := ((m.drop 8).dropEnd 1).toString
      let resolved ← env.dotted p ty
      return .methodCall p (← env.expr r) s!"records<{resolved}>" (← as.mapM env.arg)
    -- a method call may name an extension function of a built-in type (`x.toStr()` on an
    -- F64, `s.trim()` on a String), which no type name in the text brings in
    modify (·.push ("$" ++ m))
    return .methodCall p (← env.expr r) m (← as.mapM env.arg)
  | .field p r n => return .field p (← env.expr r) n
  | .index p a i => return .index p (← env.expr a) (← env.expr i)
  | .ifE p c a b => return .ifE p (← env.expr c) (← env.expr a) (← b.mapM env.expr)
  | .whenE p arms e => do
    let arms' ← arms.mapM fun (.mk q c b) => return WhenArm.mk q (← env.expr c) (← env.expr b)
    return .whenE p arms' (← e.mapM env.expr)
  | .block p ss => return .block p (← env.stmts ss)
  | .arrayLit p es => return .arrayLit p (← es.mapM env.expr)
  | .arrayRepeat p e n => return .arrayRepeat p (← env.expr e) (← env.len n)
  | .tuple p es => return .tuple p (← es.mapM env.expr)
  | .tupleField p r k => return .tupleField p (← env.expr r) k
  | .vecCons p l n m as => return .vecCons p (← env.ty l) (← env.ty n) m (← as.mapM env.arg)
  | .bufCons p t m as => return .bufCons p (← env.ty t) m (← as.mapM env.arg)
  | .safeMember p r n as => return .safeMember p (← env.expr r) n (← as.mapM (·.mapM env.arg))
  | .elvis p a b => return .elvis p (← env.expr a) (← env.expr b)
  | .tryE p e => return .tryE p (← env.expr e)
  | .unwrap p e => return .unwrap p (← env.expr e)
  | .isE p e neg q => return .isE p (← env.expr e) neg (← env.qual p q)
  | .whenS p subj arms el => do
    let pat : WhenPat → R WhenPat
      | .name q n => return .name q (← env.qual q n)
      | .isV q n => return .isV q (← env.qual q n)
      | .lit e => return .lit (← env.expr e)
    let arms' ← arms.mapM fun (.mk q ps b) => return WhenSArm.mk q (← ps.mapM pat) (← env.expr b)
    return .whenS p (← env.expr subj) arms' (← el.mapM env.expr)
  | .parReduce p gpu grain idx srcs body => do
    let srcs' ← srcs.mapM fun (.mk q n s z ex el) => return ChunkSrc.mk q n (← env.expr s) (← env.expr z) ex el
    let inner := env.bind (idx :: srcs.map (·.name))
    return .parReduce p gpu (← grain.mapM env.expr) idx srcs' (← inner.expr body)
  | .lambda p ps body => do
    let inner := env.bind ((ps.map (·.map (·.2))).getD ["it"])
    return .lambda p ps (← inner.stmts body)

partial def Env.arg (env : Env) : Arg → R Arg
  | .mk p n v => return .mk p n (← env.expr v)

partial def Env.lv (env : Env) : LValue → R LValue
  | .var p n => return .var p (← env.name p n)
  | .index p b i => return .index p (← env.lv b) (← env.expr i)
  | .field p b n => return .field p (← env.lv b) n

partial def Env.stmts (env : Env) : List Stmt → R (List Stmt)
  | [] => pure []
  | s :: rest => do
    let (s', bound) ← env.stmt s
    return s' :: (← (env.bind bound).stmts rest)

partial def Env.stmt (env : Env) : Stmt → R (Stmt × List String)
  | .valDecl p n t e => return (.valDecl p n (← t.mapM env.ty) (← env.expr e), [n])
  | .varDecl p n t e => return (.varDecl p n (← t.mapM env.ty) (← env.expr e), [n])
  | .assign p lv op v => return (.assign p (← env.lv lv) op (← env.expr v), [])
  | .forRange p v t lo hi body =>
    return (.forRange p v (← t.mapM env.ty) (← env.expr lo) (← env.expr hi)
      (← (env.bind [v]).stmts body), [])
  | .lanesFor p fp v t lo hi body =>
    return (.lanesFor p fp v (← t.mapM env.ty) (← env.expr lo) (← env.expr hi)
      (← (env.bind [v]).stmts body), [])
  | .whileLoop p c m body =>
    return (.whileLoop p (← env.expr c) (← m.mapM env.expr) (← env.stmts body), [])
  | .forIn p vs src body =>
    return (.forIn p vs (← env.expr src) (← (env.bind vs).stmts body), [])
  | .brk p => pure (.brk p, [])
  | .ret p v => return (.ret p (← v.mapM env.expr), [])
  | .expr p e => return (.expr p (← env.expr e), [])
  | .valTuple p pats e => return (.valTuple p pats (← env.expr e), pats.filterMap id)
  | .forChunks p par idx srcs body => do
    let srcs' ← srcs.mapM fun (.mk q n s z ex el) => return ChunkSrc.mk q n (← env.expr s) (← env.expr z) ex el
    return (.forChunks p par idx srcs' (← (env.bind (idx :: srcs.map (·.name))).stmts body), [])
end

def Env.param (env : Env) (q : Param) : R Param := do return { q with ty := ← env.ty q.ty }

def Env.body (env : Env) : FunBody → R FunBody
  | .expr e => return .expr (← env.expr e)
  | .block p ss => return .block p (← env.stmts ss)
  | .none => pure .none

/-- A function; `name` is its new name. `keepProofs = false` drops `ensures` proofs, except
those whose text `keepEnsures` accepts. -/
def Env.func (env : Env) (f : FunDecl) (name : String) (keepProofs : Bool)
    (keepEnsures : String → Bool := fun _ => false) : R FunDecl := do
  let tenv := env.bind ("This" :: f.tparams.map (·.2))
  let inner := tenv.bind (f.params.map (·.name))
  let ens := inner.bind ["result", "old"]
  let params ← f.params.mapM tenv.param
  let ret ← f.ret.mapM tenv.ty
  let body ← inner.body f.body
  let requires ← f.requires.mapM fun (p, e) => return (p, ← inner.expr e)
  let ensures ← f.ensures.mapM fun e => do
    let claim ← ens.expr e.claim
    return { e with claim, proof := if keepProofs || e.proof.any keepEnsures then e.proof else none }
  let invEnv := inner.bind (match f.body with | .block _ ss => Syntax.stmtNames ss | _ => [])
  let loopInvs ← f.loopInvs.mapM fun (lp, li) => do
    let claim ← invEnv.expr li.claim
    return (lp, { li with claim, start := if keepProofs then li.start else none,
                          step := if keepProofs then li.step else none })
  let decreases ← f.decreases.mapM inner.expr
  let models ← f.models.mapM fun (p, g) => return (p, ← env.name p g)
  let native ← f.native.mapM fun (p, g) => return (p, ← env.name p g)
  let bounds ← f.bounds.mapM fun (tv, trs) => return (tv, ← trs.mapM (env.name f.pos))
  return { f with name, params, ret, body, requires, ensures, loopInvs, decreases, models, native, bounds }

/-- The new name of an extension function or operator `R$m`. -/
def Env.extName (env : Env) (p : Pos) (n : String) : R String := do
  match n.splitOn "$" with
  | [r, m] => return (← env.name p r) ++ "$" ++ m
  | _ => return n

/-! ## The program -/

structure Options where
  /-- `package` mode: every file of the entry's package is a root (`clever build`). -/
  wholePackage : Bool := false
  /-- Keep the laws of non-root files that mention a kept declaration (the lock's surface,
  §8.4); their proofs are dropped. -/
  depLaws : Bool := false

/-- The result of resolution. -/
structure Resolved where
  prog : Program
  /-- gname → package, for every declaration kept. -/
  owner : List (String × String)
  /-- gnames declared `transparent`. -/
  transparent : List String := []
  /-- The files of the build. -/
  segs : List Seg
  /-- The entry's package (`""` for a single file without a header). -/
  rootPkg : String
  /-- Source text of each kept law (gname → statement), for the lock and update review. -/
  lawText : List (String × String) := []
  /-- The tokens of every file (`parseFilesToks`): what lexing the combined source gives, up
  to newlines between files. -/
  toks : Array Token := #[]
  deriving Inhabited

private def lexFile (s : Seg) : Except String (Array Token) := do
  let toks ← Lexer.tokenize s.text |>.mapError fun e =>
    -- a lexer error is `line:col: msg` in the file: move it to the combined source
    match e.splitOn ":" with
    | l :: _ => match l.toNat? with
      | some n => s!"{n + s.start - 1}" ++ (e.drop l.length).toString
      | none => e
    | _ => e
  return toks.map (Parse.Packages.shiftTok (s.start - 1))

/-- Parse one file: header, modifiers, declarations, checked against the package the loader
put it in; also its tokens (moved to the combined source's lines). -/
def parseFile (s : Seg) (i : Nat) : Except String (PFile × Array Token) := do
  let toks ← lexFile s
  let (hdr, rest) ← Parse.Packages.splitHeader toks
  let (rest, mods) ← Parse.Packages.stripModifiers rest
  let prog ← Parser.parseTokens rest
  -- the header matches the package the loader put the file in
  match hdr.pkg, s.pkg with
  | some (p, n), pk =>
    if pk == "" then throw (p.errorAt s!"`package {n}` needs a clever.toml with `name = \"{n}\"` in this file's directory")
    if n != pkgBase pk then throw (p.errorAt s!"this file is in package `{pk}` (its directory's clever.toml), not `{n}`")
  | none, pk =>
    if pk != "" then throw ((Pos.mk s.start 1).errorAt s!"every file of package `{pk}` starts with `package {pk}`")
  -- every modifier belongs to a declaration
  for (p, m) in mods do
    unless prog.decls.any (·.pos == p) do
      throw (p.errorAt s!"`{m.toString}` applies to a top-level declaration")
  return ({ seg := s, idx := i, hdr, decls := prog.decls, mods }, toks)

/-- Parse every file (`parseFile`), each in its own task; the first error in file order is
the error, as if they were parsed one after the other. Also the tokens of every file, in file
order without their `eof`s, and one `eof` at the end: the tokens of the combined source
(`Driver.finishParse` reads its identifiers instead of lexing the combined text again). -/
def parseFilesToks (segs : List Seg) : Except String (Array PFile × Array Token) := do
  let tasks := segs.zipIdx.map fun (s, i) => Task.spawn fun _ => parseFile s i
  let mut out : Array PFile := #[]
  let mut all : Array Token := #[]
  let mut last : Pos := ⟨1, 1⟩
  for t in tasks do
    let (f, toks) ← t.get
    out := out.push f
    for tk in toks do
      if tk.tok == .eof then last := tk.pos else all := all.push tk
  return (out, all.push { tok := .eof, pos := last, stop := last })

/-- Parse every file: header, modifiers, declarations. -/
def parseFiles (segs : List Seg) : Except String (Array PFile) :=
  (·.1) <$> parseFilesToks segs

def modsOf (f : PFile) (d : Decl) : List Modifier :=
  f.mods.filterMap fun (p, m) => if p == d.pos then some m else none

/-- Is file `f` a root of the build? -/
def isRoot (opts : Options) (rootPkg : String) (f : PFile) : Bool :=
  f.seg.isEntry || (opts.wholePackage && f.seg.pkg == rootPkg)

/-- A package name inside a gname: `a.b` is written `a/b`, because the passes after
resolution read a `.` in a name as an instance member (`X.d`) or a variant (`E.V`). -/
def pkgPart (pkg : String) : String := pkg.replace "." "/"

def gnameOf (opts : Options) (rootPkg : String) (f : PFile) (d : Decl) (vis : Vis) : String :=
  if isExternDecl d then d.name
  -- the standard library's names are the language's (`Monoid` is what `par reduce` looks
  -- up, SPEC-v3 §5.4): package `std` keeps its public names
  else if f.seg.pkg == "std" && vis != .priv then d.name
  else if f.seg.isEntry && !opts.wholePackage then d.name
  else if opts.wholePackage && f.seg.pkg == rootPkg && vis != .priv then d.name
  else if vis == .priv then s!"{pkgPart f.seg.pkg}::{stem f.seg.path}::{d.name}"
  else s!"{pkgPart f.seg.pkg}::{d.name}"

/-- Build the tables: declarations with gnames, checked imports. -/
def tables (opts : Options) (files : Array PFile) : Except String Tables := do
  let rootPkg := files[0]!.seg.pkg
  let mut decls : Array GDecl := #[]
  for f in files do
    for d in f.decls do
      unless namedDecl d do
        if !(modsOf f d).isEmpty then
          throw (d.pos.errorAt "visibility modifiers apply to named declarations (not to `impl`, extension functions or operators)")
        continue
      let ms := modsOf f d
      let vis := if ms.contains .priv then Vis.priv else if ms.contains .internal then .internal else .pub
      if ms.contains .transparent then
        match d with
        | .func fd => if fd.isExtern then throw (d.pos.errorAt "`transparent` applies to functions with a body")
        | _ => throw (d.pos.errorAt "`transparent` applies to functions (`transparent fun`)")
      -- a public or internal name is declared once per package
      if vis != .priv then
        if let some o := decls.find? (fun o => o.pkg == f.seg.pkg && o.name == d.name && o.vis != .priv && o.file != f.idx) then
          throw (d.pos.errorAt s!"`{d.name}` is also declared in {files[o.file]!.seg.path} (package `{f.seg.pkg}`); a public or internal name is declared once per package (make one `private`)")
      decls := decls.push { name := d.name, gname := gnameOf opts rootPkg f d vis, pkg := f.seg.pkg,
                            file := f.idx, vis, transparent := ms.contains .transparent, pos := d.pos }
  -- imports
  let pkgs := (files.toList.map (·.seg.pkg)).eraseDups
  let mut explicit : Array (List (String × Nat)) := #[]
  let mut wild : Array (List String) := #[]
  for f in files do
    let mut ex : List (String × Nat) := []
    let mut wl : List String := []
    for im in f.hdr.imports do
      let q0 := ".".intercalate im.path
      if q0 == f.seg.pkg || q0 == pkgBase f.seg.pkg then
        throw (im.pos.errorAt s!"`{q0}` is this file's own package: its declarations need no import")
      -- an isolated version of the dependency (`Load.collect`) is imported by its own name
      let q := (depTarget f.seg.deps q0).getD q0
      unless (depTarget f.seg.deps q0).isSome do
        let longer := pkgs.filter fun k => k.startsWith (q ++ ".")
        let hint := if pkgs.contains q then s!"; add it to [deps] in the clever.toml of package `{f.seg.pkg}`"
          else if longer.isEmpty then "" else s!" (did you mean `import {longer[0]!}.*`?)"
        throw (im.pos.errorAt s!"`{q}` is not a dependency of {if f.seg.pkg.isEmpty then "this program" else "package `" ++ f.seg.pkg ++ "`"}{hint}")
      match im.names with
      | none => unless wl.contains q do wl := wl ++ [q]
      | some ns =>
        for (p, n) in ns do
          match decls.findIdx? (fun d => d.pkg == q && d.name == n && d.vis == .pub) with
          | some i =>
            if let some (_, j) := ex.find? (·.1 == n) then
              if j != i then throw (p.errorAt s!"`{n}` is imported twice, from `{decls[j]!.pkg}` and `{q}`")
            if decls.any (fun d => d.pkg == f.seg.pkg && d.name == n && (d.vis != .priv || d.file == f.idx)) then
              throw (p.errorAt s!"`{n}` is imported from `{q}` and also declared in package `{f.seg.pkg}`")
            ex := ex ++ [(n, i)]
          | none =>
            match decls.find? (fun d => d.pkg == q && d.name == n) with
            | some d => throw (p.errorAt s!"`{n}` is {d.vis.word} to {if d.vis == .priv then files[d.file]!.seg.path else "package `" ++ q ++ "`"}")
            | none => throw (p.errorAt s!"package `{q}` has no declaration `{n}`")
    explicit := explicit.push ex
    wild := wild.push wl
  let byName : Std.HashMap String (Array Nat) := decls.zipIdx.foldl
    (fun h (d, i) => h.insert d.name ((h.getD d.name #[]).push i)) {}
  let rootNames : Std.HashSet String := decls.foldl (fun acc g =>
    if g.pkg == rootPkg then acc.insert g.name else acc) {}
  return { files, decls, explicit, wild, byName, rootNames }

/-- One declaration of file `f` renamed, with the gnames it references. -/
def renameDecl (t : Tables) (opts : Options) (rootPkg : String) (f : PFile) (d : Decl) :
    Except String (Decl × List String) := do
  let env : Env := { t, file := f.idx }
  let root := isRoot opts rootPkg f
  let keepProofs := f.seg.isEntry && !opts.wholePackage
  -- another file of the entry's package: its declarations are renamed (`p::f`), so a proof
  -- text that names one of them would no longer check; an `ensures` proof that names none
  -- (`bv`, `linear`, ..) is kept, so `clever prove` of the entry proves it for this program
  -- and the build's `--use-proofs` can assume it at call sites (SPEC-v3 §8.9)
  let pkgNames : Std.HashSet String :=
    if !t.rootNames.isEmpty && t.files[0]?.any (·.seg.pkg == rootPkg) then t.rootNames
    else t.decls.foldl (fun acc g => if g.pkg == rootPkg then acc.insert g.name else acc) {}
  let keepEnsures (proof : String) : Bool :=
    !f.seg.isEntry && !opts.wholePackage && f.seg.pkg == rootPkg &&
      (proof.split (fun (c : Char) => !(c.isAlphanum || c == '_'))).all
        (fun w => !pkgNames.contains w.toString)
  -- the lock's surface (`depLaws`) records which laws have a proof where they are declared
  let derived : DerivedProofs :=
    { pkg := f.seg.pkg
      role := if keepProofs || opts.depLaws then .own
        else if (f.seg.pkg == rootPkg && !opts.wholePackage) || f.seg.pkg == "std" then .support
        else .foreign }
  let gn (n : String) : String :=
    match (t.named n).find? (fun g => g.file == f.idx && g.name == n) with
    | some g => g.gname
    | none => n
  let act : R Decl := match d with
    | .limits p h s => pure (.limits p h s)
    | .budget p c => pure (.budget p c)
    | .sandbox p c l => pure (.sandbox p c l)
    | .consensus p => pure (.consensus p)
    | .loopHints hs => pure (.loopHints hs)
    | .typeAlias p n t => return .typeAlias p (gn n) (← env.ty t)
    | .const c => return .const { c with name := gn c.name, ty := ← env.ty c.ty, value := ← env.expr c.value }
    | .data dd => do
      -- a private field is visible in the lines of this file only (SPEC-v3 §8.1)
      let lines := (f.seg.text.splitOn "\n").length
      let fields ← dd.fields.mapM fun fd => do
        let ty ← env.ty fd.ty
        let privLines := if fd.priv then some (f.seg.start, f.seg.start + lines) else none
        return { fd with ty, privLines }
      let capModel ← dd.capModel.mapM fun (p, m) => return (p, ← env.name p m)
      let capMembers ← dd.capMembers.mapM fun m => env.func m m.name keepProofs
      -- the members of an actor or locked class (SPEC-v3 §10.2, §10.12) read the state by
      -- name: resolved with the state fields as their first parameters, which are dropped
      let k := dd.fields.length
      let actorMembers ← dd.actorMembers.mapM fun m => do
        let st : List Param := dd.fields.map fun f => { pos := f.pos, name := f.name, mode := .refMut, ty := f.ty }
        let r ← env.func { m with params := st ++ m.params } m.name keepProofs
        return { r with params := r.params.drop k }
      return .data { dd with name := gn dd.name, fields, capModel, capMembers, actorMembers
                             derivedProofs := derived }
    | .enum e => do
      let variants ← e.variants.mapM fun v => do
        return { v with fields := ← v.fields.mapM fun fd => return { fd with ty := ← env.ty fd.ty } }
      let repr ← e.repr.mapM env.ty
      return .enum { e with name := gn e.name, repr, variants,
                            derivedProofs := derived }
    | .func fd => do
      -- `@native` (SPEC-v1 §8.5) is the standard library's
      if let some (np, _) := fd.native then
        unless f.seg.pkg == "std" do throw (np.errorAt nativeReserved)
      let name ← if fd.name.contains '$' then env.extName fd.pos fd.name else pure (gn fd.name)
      let fd' ← env.func fd name keepProofs keepEnsures
      return .func { fd' with isExport := fd.isExport && root }
    | .law l => do
      let inner := env.bind (l.params.map (·.name))
      return .law { l with name := gn l.name, params := ← l.params.mapM env.param,
                           claim := ← inner.expr l.claim,
                           -- the lock's surface (`depLaws`) records whether it has a proof;
                           -- such a build is never printed as a model
                           proof := if keepProofs || opts.depLaws then l.proof else none }
    | .module p n ps ds => do
      -- members shadow everything else inside the module (SPEC-v2 §3.1)
      let inner := env.bind (ps.map (·.name) ++ ds.map (·.name))
      let ps' ← ps.mapM env.param
      let ds' ← ds.mapM fun md => match md with
        | .const c => return Decl.const { c with ty := ← inner.ty c.ty, value := ← inner.expr c.value }
        | .data dd => do
          return .data { dd with fields := ← dd.fields.mapM fun fd => return { fd with ty := ← inner.ty fd.ty } }
        | .enum e => do
          let variants ← e.variants.mapM fun v => do
            return { v with fields := ← v.fields.mapM fun fd => return { fd with ty := ← inner.ty fd.ty } }
          return .enum { e with variants }
        | .func fd => return .func (← inner.func fd fd.name keepProofs)
        | .typeAlias tp tn t => return .typeAlias tp tn (← inner.ty t)
        | .law l => do
          let li := inner.bind (l.params.map (·.name))
          return .law { l with params := ← l.params.mapM inner.param, claim := ← li.expr l.claim,
                               proof := if keepProofs then l.proof else none }
        | other => pure other
      return .module p (gn n) ps' ds'
    | .inst i => do
      let m ← env.name i.modulePos i.module
      return .inst { i with name := gn i.name, module := m, args := ← i.args.mapM env.expr }
    | .trait tr => do
      let inner := env.bind ["This"]
      let methods ← tr.methods.mapM fun m => inner.func m m.name keepProofs
      return .trait { tr with name := gn tr.name, methods }
    | .impl im => do
      let trait ← env.name im.pos im.trait
      let head ← env.ty im.head
      let inner := env.bind ["This"]
      let methods ← im.methods.mapM fun m => inner.func m m.name keepProofs
      -- the proofs an impl gives for its trait's laws go like those of a `law`: another
      -- file's are dropped (its laws stay stated for this program, unproven), since the
      -- renamed and possibly sealed (SPEC-v3 §8.1) definitions they name do not unfold here
      let laws := if keepProofs || opts.depLaws then im.laws else []
      return .impl { im with trait, head, methods, laws }
  let (d', refs) ← act.run #[]
  return (d', refs.toList.eraseDups)

/-- The name a kept-ness test uses for a declaration (`impl` has none). -/
private def keyOf (d : Decl) : Option String :=
  match d with
  | .impl _ | .limits .. | .budget .. | .sandbox .. | .consensus .. => none
  | d => some d.name

/-- The receiver type's gname of an extension function or operator `G$m`. -/
private def recvOf (d : Decl) : Option String :=
  match d with
  | .func f => match f.name.splitOn "$" with
    | [r, _] => if r.isEmpty then none else some r
    | _ => none
  | _ => none

private def headName : TypeExpr → Option String
  | .named _ n => some n
  | .app _ n _ => some n
  | _ => none

/-- Two versions of one package in a build (an isolated `name__<hash8>`, `Load.collect`) may
coexist only while neither meets the other: no package that requested a version may expose
that version's types in its public API (a public function's parameter or result, a public
type's field). Otherwise the build fails, naming both content hashes, who requested each, the
exposed type and the `[override]` that unifies them. -/
def checkIsolation (files : Array PFile) (rootPkg : String) : Except String Unit := do
  -- every package name that has an isolated version
  let isolated := (files.toList.map (·.seg.pkg)).eraseDups.filter fun p => pkgBase p != p
  for iso in isolated do
    let base := pkgBase iso
    let versions := (files.toList.map (·.seg.pkg)).eraseDups.filter fun p => p == base || pkgBase p == base
    -- requesters of each version: packages whose `deps=` resolves `base` to it
    let reqs (v : String) : List String :=
      (files.toList.filter fun f => depTarget f.seg.deps base == some v).map (·.seg.pkg) |>.eraseDups
    let typesOf (v : String) : List String :=
      (files.toList.filter (·.seg.pkg == v)).flatMap fun f => f.decls.filterMap fun d =>
        match d with
        | .data dd => if (f.mods.any fun (p, m) => p == dd.pos && (m == .priv || m == .internal)) then none else some dd.name
        | _ => none
    let mut exposed : Option (String × String × String) := none
    for v in versions do
      let tys := typesOf v
      if tys.isEmpty then continue
      for r in reqs v do
        if r == rootPkg && r != "" then continue
        for f in files.toList.filter (·.seg.pkg == r) do
          for d in f.decls do
            let isPriv := f.mods.any fun (p, m) => p == d.pos && (m == .priv || m == .internal)
            if isPriv then continue
            let (dn, sig) := match d with
              | .func fd => (fd.name, reprStr fd.params ++ reprStr fd.ret)
              | .data dd => (dd.name, reprStr dd.fields)
              | _ => ("", "")
            if dn.isEmpty then continue
            if let some t := tys.find? (fun t => (sig.splitOn s!"\"{t}\"").length > 1) then
              if exposed.isNone then exposed := some (r, dn, t)
    if let some (r, dn, t) := exposed then
      let line (v : String) : String :=
        let h := ((files.toList.find? (·.seg.pkg == v)).map (·.seg.hash)).getD ""
        let dir := ((files.toList.find? (·.seg.pkg == v)).map fun f =>
          ((f.seg.path.splitOn "/").dropLast |> "/".intercalate)).getD ""
        let rs := reqs v
        s!"  {if h.isEmpty then "(hash)" else h} at {if dir.isEmpty then "." else dir}, required by {if rs.isEmpty then "-" else ", ".intercalate (rs.map fun x => "`" ++ (if x.isEmpty then "the program" else x) ++ "`")}"
      -- the override's path, relative to the root package's directory when both are
      -- written the same way (both relative to the working directory, or both absolute)
      let rootDir := ((files[0]?.map fun f => (f.seg.path.splitOn "/").dropLast).getD [])
      let relTo (target : String) : String := Id.run do
        let ts := target.splitOn "/"
        if rootDir.isEmpty then return target
        if (rootDir.headD "" == "") != (ts.headD "" == "") then return target
        let mut i := 0
        while i < rootDir.length && i < ts.length && rootDir[i]! == ts[i]! do i := i + 1
        let parts := List.replicate (rootDir.length - i) ".." ++ ts.drop i
        return if parts.isEmpty then "." else "/".intercalate parts
      let first := versions.headD base
      let fh := ((files.toList.find? (·.seg.pkg == first)).map (·.seg.hash)).getD ""
      let fdir := ((files.toList.find? (·.seg.pkg == first)).map fun f =>
          ((f.seg.path.splitOn "/").dropLast |> "/".intercalate)).getD "."
      let key := if base.contains '.' then "\"" ++ base ++ "\"" else base
      throw (s!"dependency conflict: package `{base}` is required at {versions.length} different content hashes:\n" ++
        "\n".intercalate (versions.map line) ++ "\n" ++
        s!"`{r}` exposes `{base}`'s type `{t}` in its public API (`{dn}`), so the versions cannot be isolated.\n" ++
        s!"Unify them with an override in the root clever.toml (paths relative to it):\n[override]\n{key} = {"{"} path = \"{relTo fdir}\", hash = \"{fh}\" }")

/-- Resolve a combined source into one program (see the module doc). -/
def resolve (src : String) (opts : Options := {}) : Except String Resolved := do
  let (segs, mode) := segments src
  let opts := if mode == "package" then { opts with wholePackage := true } else opts
  let (files, toks) ← parseFilesToks segs
  let rootPkg := files[0]!.seg.pkg
  checkIsolation files rootPkg
  let t ← tables opts files
  -- rename every declaration, remembering what it references
  -- the declarations to rename, then each renamed on its own in parallel tasks (in order;
  -- the first error in that order is the error)
  let mut todo : Array (Decl × PFile) := #[]
  for f in files do
    for d in f.decls do
      let root := isRoot opts rootPkg f
      if !root then
        match d with
        | .limits .. | .budget .. | .sandbox .. | .consensus .. => continue
        | .law _ => if !opts.depLaws then continue
        | _ => pure ()
      if root && opts.wholePackage then
        if let .law _ := d then continue
      todo := todo.push (d, f)
  let renamed ← Par.parMapE (fun (d, f) => renameDecl t opts rootPkg f d) todo (minChunk := 8)
  let all : Array (Decl × List String × PFile) :=
    (renamed.zip todo).map fun ((d', refs), (_, f)) => (d', refs, f)
  -- reachability from the root files (a worklist over names)
  let globals : Std.HashSet String := t.decls.foldl (fun s g => s.insert g.gname) {}
  let mut byName : Std.HashMap String (List Nat) := {}
  let mut byRecv : Std.HashMap String (List Nat) := {}
  -- extension functions of built-in receiver types, by `$m`: kept when a method call names `m`
  let mut byMeth : Std.HashMap String (List Nat) := {}
  let mut impls : List Nat := []
  let mut laws : List Nat := []
  for i in [0:all.size] do
    let (d, _, _) := all[i]!
    if let some n := keyOf d then byName := byName.insert n (i :: byName.getD n [])
    if let some r := recvOf d then
      byRecv := byRecv.insert r (i :: byRecv.getD r [])
      if !globals.contains r then
        let k := "$" ++ ((d.name.splitOn "$").getD 1 "")
        byMeth := byMeth.insert k (i :: byMeth.getD k [])
    if let .impl _ := d then impls := impls ++ [i]
    if let .law _ := d then laws := laws ++ [i]
  let mut kept : Array Bool := all.map fun (_, _, f) => isRoot opts rootPkg f
  let mut keptNames : Std.HashSet String := {}
  let mut work : List Nat := (List.range all.size).filter (kept[·]!)
  let mut more := true
  while more do
    while !work.isEmpty do
      let i := work.head!
      work := work.tail
      let (d, refs, _) := all[i]!
      if let some n := keyOf d then keptNames := keptNames.insert n
      let mut next : List Nat := []
      for r in refs do
        next := next ++ byName.getD r [] ++ byRecv.getD r [] ++ byMeth.getD r []
      if let some n := keyOf d then next := next ++ byRecv.getD n []
      for j in next do
        if !kept[j]! then
          match all[j]!.1 with
          | .law _ => pure ()
          | _ => kept := kept.set! j true; work := work ++ [j]
    -- an impl whose trait is kept and whose type is kept or built in
    more := false
    for j in impls do
      if kept[j]! then continue
      let .impl im := all[j]!.1 | continue
      -- a method call names neither the trait nor the impl: an impl comes with its type,
      -- or, for a built-in type, with any kept declaration of its package
      let pkgKept := (List.range all.size).any fun k => kept[k]! && all[k]!.2.2.seg.pkg == all[j]!.2.2.seg.pkg
      let want := match headName im.head with
        | some h => if globals.contains h then keptNames.contains h else pkgKept
        | none => pkgKept
      if want then
        kept := kept.set! j true; work := work ++ [j]; more := true
    -- with `depLaws`: a law that mentions a kept declaration
    if opts.depLaws then
      for j in laws do
        if kept[j]! then continue
        if all[j]!.2.1.any keptNames.contains then
          kept := kept.set! j true; work := work ++ [j]; more := true
  let out := (all.zip kept).toList.filterMap fun ((d, _, _), k) => if k then some d else none
  let owner := (all.zip kept).toList.filterMap fun ((d, _, f), k) =>
    if k then (match d with
      | .impl _ | .limits .. | .budget .. | .sandbox .. | .consensus .. => none
      | d => some (d.name, f.seg.pkg)) else none
  let transparent := t.decls.toList.filterMap fun g => if g.transparent then some g.gname else none
  -- the statement text of every kept law, from its source lines
  let lines := (src.splitOn "\n").toArray
  let lawText := out.filterMap fun d => match d with
    | .law l =>
      let stop := if l.proof.isSome then l.proofPos.line else l.pos.line + 1
      let body := (List.range (stop - l.pos.line)).map fun k => (lines[l.pos.line - 1 + k]?.getD "")
      let txt := (" ".intercalate (body.map (·.trimAscii.toString))).trimAscii.toString
      let txt := ((txt.splitOn " proof by").headD txt).trimAscii.toString
      some (l.name, txt)
    | _ => none
  return { prog := ⟨out⟩, owner, transparent, segs, rootPkg, lawText, toks }

end Clever.Pkg
