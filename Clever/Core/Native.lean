import Clever.Core.Core
import Clever.Core.Walk
import Clever.Core.Caps
import Clever.Core.Recursion
import Clever.Core.ParOutline
import Clever.Core.Moves

/-!
# Clever.Core.Native — native alternatives (`@native(g)`, SPEC-v1 §8.5)

`@native(g) fun f(..): T { reference }` keeps `f`'s body as the reference and names `g`, an
ordinary function of the program with `f`'s signature. The interpreter, the Lean model, the
kernel, the JS target and both wasm routes run the reference: for them the attribute means
nothing. The optimized C build (`clever c`, `--exe`, the host of `clever metal`) calls `g`
wherever the program calls `f` (`apply`, from `Driver.buildFlow` / `buildMetal`), so `g` can
be written for what only that target runs well (vectors). The wasm routes keep the
reference because a module whose source holds no `Vec` is promised to be wasm MVP plus
multi-value (SPEC-v1 §7.4): calling a vector alternative there would make every program
that checks UTF-8 a SIMD module.

"`g` computes what `f` computes" is **assumed**: it is a law of the library that states
`g(x) == f(x)`, tested by `clever test` (the interpreter runs both bodies there) and by
every differential test (the interpreter, wasm and JS run `f`, C runs `g`), and listed by
`clever trust` (`Trust.Report`). Nothing proves it.

`check` (in `Driver.checkAstWith`, after `Effects.run`) makes the pair well formed. The
attribute is accepted only in the compiler's prelude and in package `std`
(`Driver.finishParse`, `Pkg.resolve`).

Owner: `utf8-native`.
-/

namespace Clever.Core.Native

/-- The pairs `(reference, alternative)` of a program, in source order. -/
def pairs (p : Program) : List (String × String) :=
  p.funcs.filterMap fun f => f.native.map (f.name, ·)

/-- The functions `f` calls: in its body and in its `requires` clauses (both run). -/
def callees (f : Func) : List String :=
  (((f.body.map Recursion.callsOf).getD []) ++ f.requires.flatMap (Recursion.callsOf ·.clause)).map (·.1)

/-- `Program.findFunc?` through a map: the first function of each name. -/
def funcIndex (p : Program) : Std.HashMap String Func :=
  p.funcs.foldl (fun h f => if h.contains f.name then h else h.insert f.name f) {}

/-- Can `src` reach `dst` through calls (zero or more)? `ix` is `funcIndex p`. -/
def reachesIx (ix : Std.HashMap String Func) (src dst : String) : Bool := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut work := [src]
  while !work.isEmpty do
    let n := work.head!
    work := work.tail
    if n == dst then return true
    if seen.contains n then continue
    seen := seen.insert n
    if let some f := ix.get? n then work := callees f ++ work
  return false

/-- Can `src` reach `dst` through calls (zero or more)? -/
def reaches (p : Program) (src dst : String) : Bool := reachesIx (funcIndex p) src dst

/-- Every `@native(g) fun f` of the program is a well-formed pair:

* `g` is a function of the program, not `f` itself, and a plain one: not `extern`,
  `export`, `partial`, `suspend`, `kernel`, generic, an intrinsic or itself `@native`, with
  no `requires` (the call sites of `f` check `f`'s contract, which is empty too: Elab);
* the two have the same parameters (mode, type, secrecy labels) and result;
* `g` has no effect `f` lacks: it is logic like `f`, and it has a trap site only if `f` has
  one, so "no trap" claims about callers of `f` stay claims about the native build;
* `f` is not recursive and `g` does not reach `f`: the rewrite turns every call of `f`,
  also the ones under `g`, into a call of `g`, and so it adds no cycle to the call graph
  (`Recursion.check` ran before it). -/
def check (p : Program) : Except String Unit := do
  -- nothing to check (and no index to build) without a pair
  unless p.funcs.any (·.native.isSome) do return
  let ix := funcIndex p
  for f in p.funcs do
    let some g := f.native | continue
    let err (m : String) : Except String Unit :=
      throw (f.pos.errorAt s!"`@native({g}) fun {f.name}`: {m} (SPEC-v1 §8.5)")
    if g == f.name then err "a function cannot be its own alternative"
    let some gf := ix.get? g
      | err s!"the alternative `{g}` is not a function of this program"
    if gf.isExtern || gf.isExport || gf.isPartial || gf.isSuspend || gf.isKernel || gf.hw.isSome ||
        gf.native.isSome || !gf.tparams.isEmpty || gf.instOf.isSome || !gf.requires.isEmpty then
      err s!"the alternative `{g}` must be a plain `fun` (no `export`, `extern`, `partial`, `suspend`, `kernel`, `@hw`, `@native`, type parameters or `requires`)"
    let sig (h : Func) := (h.params.map fun q => (q.mode, q.ty, q.labels), h.ret, h.retLabels)
    if sig f != sig gf then
      let show_ (h : Func) :=
        "(" ++ ", ".intercalate (h.params.map fun q => q.mode.toString ++ toString q.ty) ++ s!"): {h.ret}"
      err s!"signature mismatch: `{f.name}` is {show_ f} and `{g}` is {show_ gf}"
    if gf.eff.partial || gf.eff.suspend then
      err s!"the alternative `{g}` must be logic (it is partial or suspends)"
    if gf.eff.abort && !f.eff.abort then
      err s!"the alternative `{g}` can trap and `{f.name}` cannot"
    if !f.recGroup.isEmpty then err "the reference is recursive"
    if reachesIx ix g f.name then
      err s!"the alternative `{g}` calls `{f.name}` (directly or through its callees): on a native target that call would be a call of `{g}`"
  -- Multi-pair mutual recursion & `par` restrictions after `apply` (SPEC-v1 §8.5)
  let ps := pairs p
  unless ps.isEmpty do
    let callee : String → String := fun n => (ps.lookup n).getD n
    let p' : Program := { p with funcs := p.funcs.map (Caps.substFunc id callee id id) }
    let names := p'.funcs.map (·.name)
    -- (`findFunc?`, the first function of a name, and its callees through a map)
    let succIx : Std.HashMap String (List String) := p'.funcs.foldl (fun h f =>
      if h.contains f.name then h else h.insert f.name (callees f)) {}
    let succ (n : String) : List String := succIx.getD n []
    for comp in Recursion.sccs names succ do
      let isCycle := match comp with
        | [x] => (succ x).contains x
        | _ => true
      if !isCycle then continue
      -- every member is in a recursive group of `p` that holds the whole component. The
      -- groups are the components of `Recursion.check` (each member of one gets that same
      -- list, `recGroup = []` outside them), so they are disjoint and a function is in its
      -- own: it is enough that the first member's group holds `comp` and that every
      -- member's group is a nonempty one with the same first function. (Asking every
      -- member's group about every member is cubic in the component, and one component can
      -- be the whole program.)
      let alreadyJustified := match comp with
        | [] => true
        | n0 :: _ => match ix.get? n0 with
          | none => false
          | some (f0 : Func) =>
            let g0 : Std.HashSet String := f0.recGroup.foldl (·.insert ·) {}
            comp.all fun n => g0.contains n &&
              ((ix.get? n).map fun (f : Func) => f.recGroup.head? == f0.recGroup.head? && !f.recGroup.isEmpty).getD false
      unless alreadyJustified do
        let pos : Pos := (comp.findSome? fun n => (ix.get? n).map (fun (f : Func) => f.pos)).getD {}
        throw (pos.errorAt s!"`@native`: native alternatives introduce a recursive cycle ({" → ".intercalate (comp.map fun n => s!"`{n}`")}) (SPEC-v1 §8.5)")
    -- If the program has parallel regions (`par for` / `par(..)`), verify that substituting
    -- `@native` alternatives still satisfies `ParOutline` (no forbidden externs) and `Moves`
    -- (no heap allocation / atomic / unsafe work in `par` bodies).
    let hasPar := p'.funcs.any fun f =>
      (f.body.map fun b => (ParOutline.evE b).any (· matches .par)).getD false
    if hasPar then
      let p'Out ← ParOutline.run p'
      let heap := Moves.heapFuncs p'Out
      let parBad (callees : List String) (direct : Option String) : Option String :=
        direct.orElse fun _ => (callees.find? heap.contains).map fun c => s!"a call of `{c}`"
      let parErr (pos : Pos) (what : String) : Except String Unit :=
        throw (pos.errorAt s!"`@native`: par for bodies may not allocate (after `@native` substitution: {what}; SPEC-v1 §8.5, SPEC-v3 §2.3)")
      for f in p'Out.funcs do
        if ParOutline.isParName f.name then
          if let some b := f.body then
            if let some what := parBad b.callees (Moves.heapWhatE p'Out.datas b) then parErr f.pos what
        if let some b := f.body then
          let loops := Core.foldExpr (fun acc e => match e with
            | .block _ ss _ => acc ++ ss.filterMap fun
              | .forChunks q par _ _ body => if par.isPar then some (q, body) else none
              | _ => none
            | _ => acc) [] b
          for (q, body) in loops do
            let cs := body.flatMap fun s => Core.foldStmt (fun acc e => acc ++ e.callees) [] s
            let direct := if body.any (Moves.heapWorkS (RecordEnv.isHeapTy p'Out.datas)) then
              some ((body.findSome? (Moves.heapWhatS p'Out.datas)).getD "a heap value") else none
            if let some what := parBad cs direct then parErr q what

/-- The program the optimized C build compiles: every call of a function with an alternative is
a call of the alternative. The reference keeps its body (it is no longer called, unless
the host calls it). A program with no `@native` function is unchanged. -/
def apply (p : Program) : Program :=
  let ps := pairs p
  if ps.isEmpty then p else
  let callee : String → String := fun n => (ps.lookup n).getD n
  { p with funcs := p.funcs.map (Caps.substFunc id callee id id) }

end Clever.Core.Native
