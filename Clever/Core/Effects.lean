import Std.Data.HashMap
import Clever.Core.Core
import Clever.Core.Walk
import Clever.Core.ParOutline

/-!
# Clever.Core.Effects — effect inference and the fragment rule (SPEC-v3 §4.2, §4.3)

Runs on elaborated Core, after `Elab` and before every other pass (`Driver.frontend`).

* **Inference.** For every function the set `Eff = {partial, suspend, abort}` is computed
  bottom-up over the call graph, all functions of a strongly connected component together
  (a least fixpoint, so recursion, once `poly` admits it, needs nothing new): `abort` if a
  trap site remains in the function's Core (a checked operation, checked cast or index, a
  checked slice operation, a `while` measure check, the count check of a multi-source chunk
  loop, a `requires` clause) or a callee has `abort`; externs always have `abort`;
  `partial` from the declaration (`partial fun`) and from callees; `suspend` from the
  declaration (`suspend fun`, a task body, a scheduler operation, SPEC-v3 §10.2) and from
  callees.
* **The fragment rule.** Logic never calls program: a function not declared `partial`, every
  `requires` / `ensures` clause and every law is logic, and a call from logic to a function
  whose set has `partial` is an error at the call. The declared form bounds the inferred
  one, so for a logic function the rule is exactly "`partial` is not inferred".

`clever check --effects F.clv` prints the inferred sets (`render`), each with the custom
capabilities the function uses, directly or through what it calls (`Program.capUses`,
recorded by `Core.Caps.run`): `{abort, cap:Eraser}`.

Owner: `effects`.
-/

namespace Clever.Core.Effects

/-- What one piece of Core code contributes: whether a trap site remains in it, whether it
directly uses `Atomic`/`Locked` shared state, and its direct calls with the position of each. -/
structure Local where
  traps : Bool := false
  shared : Bool := false
  parallel : Bool := false
  calls : List (String × Pos) := []
  deriving Inhabited

mutual
partial def sumE (s : Local) : Expr → Local
  | .lit .. | .boolLit .. | .unit _ | .var .. | .const .. | .unreachable _ => s
  | .unary _ _ a | .field _ a _ _ _ | .arrayRepeat _ a _ => sumE s a
  | .binary _ _ op l r =>
    let s := sumE (sumE s l) r
    if op.canTrap then { s with traps := true } else s
  | .cast _ k a =>
    let s := sumE s a
    if k == .checked then { s with traps := true } else s
  | .intrinsic _ _ as | .record _ _ as | .arrayLit _ as | .prim _ _ as | .tuple _ as =>
    as.foldl sumE s
  | .call _ p callee args =>
    let s := args.foldl sumA s
    { s with calls := s.calls ++ [(callee, p)],
             shared := s.shared || callee.startsWith "clv$locked$" }
  | .index _ _ a i checked =>
    let s := sumE (sumE s a) i
    if checked then { s with traps := true } else s
  | .ite _ c t e => sumE (sumE (sumE s c) t) e
  | .block _ ss r => sumE (ss.foldl sumS s) r
  | .ofPlace _ p => sumP s p
  | .sliceOp _ _ op ps as checked =>
    let s := as.foldl sumE (ps.foldl sumP s)
    { s with traps := s.traps || checked, shared := s.shared || op.isAtomic }
  | .construct _ _ as => as.foldl sumE s
  | .cases _ sc arms d =>
    let s := arms.foldl (fun s (a : CaseArm) => match a with | .mk _ b => sumE s b) (sumE s sc)
    (d.map (sumE s)).getD s
  | .variantField _ e _ _ => sumE s e
  | .unwrapFail _ _ => { s with traps := true }

partial def sumA (s : Local) : CallArg → Local
  | .val e | .refTemp e => sumE s e
  | .ref p | .refMut p => sumP s p

partial def sumP (s : Local) : Place → Local
  | .var .. | .const .. => s
  | .index _ _ b i checked =>
    let s := sumE (sumP s b) i
    if checked then { s with traps := true } else s
  | .field _ b _ _ _ => sumP s b
  | .variantField _ b _ _ => sumP s b
  | .sub _ _ b o n checked | .records _ _ b o n checked =>
    let s := sumE (sumE (sumP s b) o) n
    if checked then { s with traps := true } else s

partial def sumS (s : Local) : Stmt → Local
  | .let _ _ _ _ e | .ret _ e | .expr _ e | .letTuple _ _ e => sumE s e
  | .assign _ p v => sumE (sumP s p) v
  | .forRange _ _ _ lo hi body => body.foldl sumS (sumE (sumE s lo) hi)
  | .forChunks _ par _ srcs body =>
    let s := srcs.foldl (fun s c => sumP s c.src) { s with parallel := s.parallel || par.isPar }
    body.foldl sumS (if srcs.length > 1 then { s with traps := true } else s)
  | .while _ c m body =>
    let s := sumE s c
    let s := match m with
      | some m => { sumE s m with traps := true }
      | none => s
    body.foldl sumS s
  | .brk _ => s
end

/-- The function's own contribution: its body, its `requires` clauses (checked at entry) and,
for a recursive function, the measure check of its recursive calls; `ensures` clauses have
no run-time effect. -/
def localOf (f : Func) : Local :=
  let s := (f.body.map (sumE {})).getD {}
  let s := f.requires.foldl (fun s r => sumE s r.clause) s
  -- a recursive call is guarded by the measure check (`recMeasure`, SPEC-v3 §3.7)
  { s with traps := s.traps || f.isExtern || !f.requires.isEmpty || !f.decreases.isEmpty }

/-- The effects of `f` itself, `l` being its `localOf`. -/
def ownEff (f : Func) (l : Local) : Eff :=
  { «partial» := f.isPartial, suspend := f.isSuspend, abort := l.traps }

/-- Does `f` itself touch shared state, `l` being its `localOf`? -/
def ownShared (f : Func) (l : Local) : Bool := l.shared || f.name.startsWith "clv$locked$"

/-- The inferred effect set of every function, by name: the least fixpoint of the rules
above (iterating to a fixpoint handles strongly connected components together). -/
def inferFrom (locals : Array (String × Func × Local)) : List (String × Eff) := Id.run do
  -- the same rounds as a list of `(name, effect)` read with `lookup` (the first entry of a
  -- name), each computed from the previous round only; kept as an array and a map of first
  -- entries
  let firstIx (xs : Array (String × Eff)) : Std.HashMap String Eff :=
    xs.foldl (fun h (n, e) => if h.contains n then h else h.insert n e) {}
  let mut cur : Array (String × Eff) := locals.map fun (n, f, l) =>
    (n, ownEff f l)
  let mut changed := true
  let mut fuel := locals.size + 1
  while changed && fuel > 0 do
    changed := false
    fuel := fuel - 1
    let ix := firstIx cur
    let mut next : Array (String × Eff) := Array.mkEmpty locals.size
    for (n, _, l) in locals do
      let base := (ix.get? n).getD {}
      let e := l.calls.foldl (fun (e : Eff) (c, _) => match ix.get? c with
        | some ce => e.join ce
        | none => e) base
      if e != base then changed := true
      next := next.push (n, e)
    cur := next
  return cur.toList

/-- `inferFrom` of the functions of `p`. -/
def infer (p : Program) : List (String × Eff) :=
  inferFrom (p.funcs.map fun f => (f.name, f, localOf f)).toArray

/-- `msg` at `p` in the usual `line:col: message` form. -/
private def errAt (p : Pos) (msg : String) : String := p.errorAt msg

/-- The fragment rule over a logic context (`what` names it in the message). -/
private def checkLogicCalls (eff : String → Option Eff) (what : String) (calls : List (String × Pos)) :
    Except String Unit := do
  for (c, p) in calls do
    if ((eff c).map (·.partial)).getD false then
      throw (errAt p s!"{what} is logic and cannot call partial fun {c}")
    if ((eff c).map (·.suspend)).getD false then
      throw (errAt p s!"{what} is logic and cannot call suspend fun {c} (only a suspend fun can, SPEC-v3 §10.2)")

/-- A `partial fun` is in the program fragment but cannot suspend (SPEC-v3 §10.2). -/
private def checkPartialCalls (eff : String → Option Eff) (f : String) (calls : List (String × Pos)) :
    Except String Unit := do
  for (c, p) in calls do
    if ((eff c).map (·.suspend)).getD false then
      throw (errAt p s!"partial fun {f} cannot call suspend fun {c}: only a suspend fun can (SPEC-v3 §10.2)")

/-- Which functions use `Atomic` or `Locked` shared state, directly or transitively. -/
def inferSharedFrom (locals : Array (String × Func × Local)) : List (String × Bool) := Id.run do
  -- rounds as in `infer`: an array and a map of first entries
  let firstIx (xs : Array (String × Bool)) : Std.HashMap String Bool :=
    xs.foldl (fun h (n, b) => if h.contains n then h else h.insert n b) {}
  let mut cur : Array (String × Bool) := locals.map fun (n, f, l) => (n, ownShared f l)
  let mut changed := true
  let mut fuel := locals.size + 1
  while changed && fuel > 0 do
    changed := false
    fuel := fuel - 1
    let ix := firstIx cur
    let mut next : Array (String × Bool) := Array.mkEmpty locals.size
    for (n, _, l) in locals do
      let base := (ix.get? n).getD false
      let sh := l.calls.foldl (fun b (c, _) => b || (ix.get? c).getD false) base
      if sh != base then changed := true
      next := next.push (n, sh)
    cur := next
  return cur.toList

/-- `inferSharedFrom` of the functions of `p`. -/
def inferShared (p : Program) : List (String × Bool) :=
  inferSharedFrom (p.funcs.map fun f => (f.name, f, localOf f)).toArray

/-- Contracts, laws, loop invariants and constants may not use `Atomic` or `Locked` shared
state, directly or through callees (SPEC-v3 §10.12). -/
private def checkNoShared (shared : String → Option Bool) (what : String) (p : Pos) (l : Local) :
    Except String Unit := do
  if l.shared then
    throw (errAt p s!"{what} cannot use `Atomic` or `Locked` shared state (SPEC-v3 §10.12)")
  for (c, cp) in l.calls do
    if (shared c).getD false then
      throw (errAt cp s!"{what} cannot call `{c}`, which uses `Atomic` or `Locked` shared state (SPEC-v3 §10.12)")

/-- Traverse the entire worker closure, including recursive SCCs and runtime
contracts. No worker failure may abandon a lock or a foreign activation. -/
def checkWorker (p : Program) : Except String Unit := do
  unless (p.findFunc? "domainWorker").any (·.params.any (·.ty == .record "DomainAt")) do return
  let mut seeds := p.reach ["domainWorker"]
  for n in seeds do
    if let some f := p.findFunc? n then
      if let some g := f.native then
        for m in p.reach [g] do
          if !seeds.contains m then seeds := seeds ++ [m]
  for n in seeds do
    let some f := p.findFunc? n | throw s!"domainWorker: unverified call to `{n}`"
    let forbidden : Ty → Bool := fun
      | .record r => r.startsWith "Locked$" || r == "NativeAddonAt" || r == "NativeModuleAt"
      | _ => false
    let localInfo := localOf f
    if f.isSuspend || f.usesUnsafe || f.hw.isSome || localInfo.parallel ||
        n.startsWith "clv$locked$" || localInfo.calls.any (·.1.startsWith "clv$locked$") ||
        f.params.any (forbidden ·.ty) || forbidden f.ret ||
        f.codeExprs.any (foldExpr (fun bad e => bad || forbidden e.ty) false) ||
        (f.isExtern && !(f.origin == .ioPrelude && n.startsWith "clever_domain_worker_")) then
      throw (f.pos.errorAt s!"domainWorker reaches `{n}`: suspend, par, Locked, unsafe, NativeAddon and foreign calls are forbidden")

/-- Infer every function's effects, store them in `Func.eff`, and check the fragment rule. -/
def run (p : Program) : Except String Program := do
  checkWorker p
  let locals := (p.funcs.map fun f => (f.name, f, localOf f)).toArray
  -- `lookup` (the first entry of a name) through maps
  let effIx : Std.HashMap String Eff :=
    (inferFrom locals).foldl (fun h (n, e) => if h.contains n then h else h.insert n e) {}
  let sharedIx : Std.HashMap String Bool :=
    (inferSharedFrom locals).foldl (fun h (n, b) => if h.contains n then h else h.insert n b) {}
  let eff := effIx.get?
  let shared := sharedIx.get?
  for f in p.funcs do
    -- the body of a logic function
    unless f.isPartial || f.isSuspend do
      let l := (f.body.map (sumE {})).getD {}
      checkLogicCalls eff s!"fun {f.name}" l.calls
    if f.isPartial then
      checkPartialCalls eff f.name ((f.body.map (sumE {})).getD {}).calls
    -- contracts and loop invariants are logic, also on a `partial fun`
    for r in f.requires do
      let l := sumE {} r.clause
      checkLogicCalls eff s!"the `requires` clause of {f.name}" l.calls
      checkNoShared shared s!"the `requires` clause of {f.name}" r.pos l
    for e in f.ensures do
      let l := sumE {} e.claim
      checkLogicCalls eff s!"the `ensures` clause of {f.name}" l.calls
      checkNoShared shared s!"the `ensures` clause of {f.name}" e.pos l
    for li in f.loopInvs do
      let l := sumE {} li.claim
      checkLogicCalls eff s!"the `invariant` clause in {f.name}" l.calls
      checkNoShared shared s!"the `invariant` clause in {f.name}" li.pos l
  for l in p.laws do
    let lc := sumE {} l.claim
    checkLogicCalls eff s!"law {l.name}" lc.calls
    checkNoShared shared s!"law {l.name}" l.pos lc
  for (n, f) in p.ctFuncs do
    let l := (f.body.map (sumE {})).getD {}
    checkLogicCalls eff s!"the initializer of const {n}" l.calls
    checkNoShared shared s!"the initializer of const {n}" f.pos l
  pure { p with funcs := p.funcs.map fun f => { f with eff := (eff f.name).getD f.eff } }

/-- The custom capabilities function `n` uses, sorted. A `par for` body outlined after
`Caps.run` has those of the function it was written in. -/
def capsOf (p : Program) (n : String) : List String :=
  let owner := if ParOutline.isParName n then (n.splitOn ParOutline.parMark).headD n else n
  ((p.capUses.find? (·.func == owner)).map (·.all)).getD []

/-- `clever check --effects`: one line per function, `name: {partial, abort, cap:C}`. -/
def render (p : Program) : String :=
  String.join (p.funcs.map fun f =>
    let kw := if f.isPartial then "partial fun" else if f.isSuspend && !f.isExtern then "suspend fun"
      else if f.isExtern then "extern fun" else "fun"
    s!"{kw} {f.name}: {f.eff.render (capsOf p f.name)}\n")

end Clever.Core.Effects
