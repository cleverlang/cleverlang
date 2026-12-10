import Clever.Core.Core
import Std.Data.HashMap

/-!
# Clever.Core.ParOutline — `par for` checking and outlining (SPEC-v1 §10.2, §10.4)

Owner: Safety/Parallel. `Driver.frontend` runs `run` after `Secrecy.check` and before the
ownership checker. For every `par for` it

1. checks the rules of §10.2 on the body: the roots of the sources are not named; nothing
   declared outside the body is assigned, borrowed as `&mut` or written through; no
   `return`; and, transitively through every function the body calls, no `extern` call.
   A nested `par for` or parallel `let` is allowed (SPEC-v3 §10.4, nested fork-join): it
   is outlined in turn, with the same checks on its own body;
2. moves the body into a function `f$$parK(i, chunks.., captures..)`. A capture is a
   variable the body reads: a scalar or `Vec` is passed by value, anything in memory as a
   `&` borrow. The outlined function is ordinary Core, so the ownership checker, the Lean
   model and every backend handle it unchanged;
3. leaves a loop whose body is exactly that call:

   * `par for (i, c1 in X1.chunksExact(N1), ..)` stays a `Stmt.forChunks` with the `par`
     flag;
   * `par for (i, c in X.chunks(n))` becomes plain Core, in the order §10.3 gives:

         val c$len = X.len                 // X with its checks
         val c$n   = n
         val c$cnt = c$len / c$n + (c$len % c$n != 0).toU64()     // n == 0: division by zero
         for (i in 0 until c$cnt) { f$$parK(i, X.sub(i * c$n, min(c$n, c$len - i * c$n)), ..) }

     The `sub` is unchecked: `i < c$cnt` gives `i * c$n < c$len`, and the length is the
     minimum of what is left.

The **meaning** of the result is the sequential loop that is written there, on every
target. That its body is a call of a function named `..$$par..` (`isParBody`; `$` cannot
occur in a source name) is the licence for Lower to run the iterations through
`Inst.par`. The licence rests on the checks of step 1 and on the ownership checker, which
are tested, not proven (SPEC-v1 §10.6).

Between Elab and this pass, a `ChunkBind` with `n = 0` stands for the run-time chunk of
`X.chunks(n)`: its variable is a `&mut Slice<T>` (`&` for a read-only zipped source) and
its source is the place `X.sub(0, n)`, which carries `n`. No `n = 0` bind survives this
pass. Several such binds zip their chunks (SPEC-v3 §10.9): every source gets its length,
size and count in order, the counts must agree (`[0][cnt != cnt0]` traps `index out of
bounds` otherwise), and the loop runs over the first count.

A body outlined from a recursive function joins its recursive group and carries its
measure with one extra component (`run`, SPEC-v3 §10.9), so a recursive call inside a
component traps `recMeasure` exactly where the sequential call does.
-/

namespace Clever.Core.ParOutline

open Clever (Pos)

/-- What ends the enclosing function's name in the name of an outlined `par for` body. Lower
runs a loop over such a call in parallel without further checks, so no name of the source may
contain it: a method's name is `Head$m` with one `$` (a method `parse` or `par0` is not an
outlined body), and `$` is no part of an identifier. -/
def parMark : String := "$$par"

/-- Is `n` the name of an outlined `par for` body? -/
def isParName (n : String) : Bool := (n.splitOn parMark).length > 1

/-- The index variable of a parallel `let` written in unsafe code starts with this
(`Elab.parLetLoop`): its components are threads of unsafe code (SPEC-v3 §11.4, "Threads of
unsafe code"), outlined by `outlineParLet` without the checks of §10.4. -/
def unsafeIdx : String := "par$u"

/-- What follows `parMark` in the name of the outlined body of an unsafe parallel `let`
(`f$$parU3`): `Moves` does not check it for heap work, and the C backend makes the heap
allocator thread-safe for a module that has one. -/
def unsafeMark : String := parMark ++ "U"

/-- Is `n` the name of the outlined body of an unsafe parallel `let`? -/
def isUnsafeParName (n : String) : Bool := (n.splitOn unsafeMark).length > 1

/-- Is this loop body the call a `par for` was outlined to? -/
def isParBody : List Stmt → Bool
  | [.expr _ (.call _ _ callee _)] => isParName callee
  | _ => false

def displayName (n : String) : String := (n.splitOn "'").headD n

/-! ## What a body does -/

inductive Ev where
  /-- A variable occurrence, with the type and mode recorded on it. -/
  | use (name : String) (ty : Ty) (mode : BorrowMode)
  | bind (name : String)
  /-- An assignment to, `&mut` borrow of, or slice write through a place with this root. -/
  | write (root : String)
  | ret
  | par
  | call (callee : String)

mutual
partial def evE : Expr → List Ev
  | .var t n m => [.use n t m]
  | .unary _ _ a | .cast _ _ a | .arrayRepeat _ a _ | .field _ a .. => evE a
  | .binary _ _ _ a b | .index _ _ a b _ => evE a ++ evE b
  | .intrinsic _ _ as | .record _ _ as | .arrayLit _ as | .prim _ _ as | .tuple _ as =>
    as.flatMap evE
  | .call _ _ f args => .call f :: args.flatMap evA
  | .ite _ c a b => evE c ++ evE a ++ evE b
  | .block _ ss r => evS ss ++ evE r
  | .ofPlace _ p => evP p
  | .sliceOp _ _ op ps as _ =>
    (op.written ps).map (fun p => Ev.write p.root) ++
    ps.flatMap evP ++ as.flatMap evE
  | .construct _ _ as => as.flatMap evE
  | .cases _ s arms d => evE s ++ arms.flatMap (evE ·.body) ++ (d.map evE).getD []
  | .variantField _ x _ _ => evE x
  | _ => []

partial def evP : Place → List Ev
  | .var t n m => [.use n t m]
  | .const .. => []
  | .index _ _ b i _ => evP b ++ evE i
  | .field _ b .. => evP b
  | .variantField _ b _ _ => evP b
  | .sub _ _ b o n _ => evP b ++ evE o ++ evE n
  | .records _ _ b o n _ => evP b ++ evE o ++ evE n

partial def evA : CallArg → List Ev
  | .val e | .refTemp e => evE e
  | .ref p => evP p
  | .refMut p => .write p.root :: evP p

partial def evS (ss : List Stmt) : List Ev := ss.flatMap fun
  | .let _ n _ _ e => evE e ++ [.bind n]
  | .letTuple _ ns e => evE e ++ ns.filterMap fun (n?, _) => n?.map Ev.bind
  | .assign _ p v => .write p.root :: evP p ++ evE v
  | .forRange _ v _ lo hi body => evE lo ++ evE hi ++ [.bind v] ++ evS body
  | .ret _ v => .ret :: evE v
  | .expr _ e => evE e
  | .forChunks _ par idx srcs body =>
    (if par.isPar then [Ev.par] else []) ++ srcs.flatMap (fun c => evP c.src) ++
    [.bind idx] ++ srcs.map (fun c => Ev.bind c.name) ++ evS body
  | .while _ c m body => evE c ++ (m.map evE).getD [] ++ evS body
  | .brk _ => []
end

mutual
/-- No call and no statement block, so no effect: evaluating the expression again gives
the same value (or the same trap, which then already happened the first time). -/
partial def pureE : Expr → Bool
  | .lit .. | .boolLit .. | .unit .. | .var .. | .const .. => true
  | .unary _ _ a | .cast _ _ a | .field _ a .. => pureE a
  | .binary _ _ _ a b | .index _ _ a b _ => pureE a && pureE b
  | .ofPlace _ p => pureP p
  | _ => false

partial def pureP : Place → Bool
  | .var .. | .const .. => true
  | .index _ _ b i _ => pureP b && pureE i
  | .field _ b .. => pureP b
  | .variantField _ b _ _ => pureP b
  | .sub _ _ b o n _ => pureP b && pureE o && pureE n
  | .records _ _ b o n _ => pureP b && pureE o && pureE n
end

/-! ## The pass -/

/-- What the transitive rules need to know about a function of the original program. -/
structure FInfo where
  isExtern : Bool
  /-- `pure extern fun` (SPEC-v3 §4.5): allowed in a parallel `let` (§10.4). -/
  isPure   : Bool := false
  hasPar   : Bool
  callees  : List String

structure Ctx where
  info  : Std.HashMap String FInfo
  fname : String := ""
  /-- The by-value parameters the enclosing function's `decreases` measure reads: every
  body outlined from a recursive function receives them, so that it can carry the measure
  (`run`). -/
  measureVars : List (String × Ty) := []
  /-- How many outlined bodies enclose the code being rewritten. -/
  depth : Nat := 0
  /-- The type parameters and bounds of the enclosing function: a generic definition's
  outlined bodies are generic in them too (`runGenerics`). -/
  tparams : List String := []
  bounds : List (String × List String) := []

structure St where
  next  : Nat := 0
  funcs : Array Func := #[]
  /-- Mode rewrite for the body being outlined (a captured variable becomes a `&`
  parameter). Empty outside `outline`. -/
  modes : Std.HashMap String BorrowMode := {}
  /-- The nesting depth (1 = directly in the function) of each of `funcs`. -/
  depths : Array Nat := #[]
  /-- The instance names the calls of generic outlined bodies use (`Program.instances`). -/
  insts : Array (String × String × List Ty) := #[]

abbrev M := ReaderT Ctx (StateT St (Except String))

instance {α : Type} : Inhabited (M α) := ⟨throw "ParOutline: internal error"⟩

def fail {α : Type} (p : Pos) (msg : String) : M α := do
  throw (p.errorAt s!"{msg} (in `{(← read).fname}`)")

def reMode (n : String) (m : BorrowMode) : M BorrowMode := do
  pure (((← get).modes[n]?).getD m)

/-- Functions reachable from `roots` through calls, each with the callee it was first
reached from (for the message). -/
partial def reachable (info : Std.HashMap String FInfo) (roots : List String) :
    List (String × String) :=
  go (roots.map fun r => (r, "")) []
where
  go (todo : List (String × String)) (seen : List (String × String)) : List (String × String) :=
    match todo with
    | [] => seen.reverse
    | (f, via) :: rest =>
      if seen.any (·.1 == f) then go rest seen
      else
        let cs := ((info[f]?).map (·.callees)).getD []
        go (rest ++ cs.map fun c => (c, f)) ((f, via) :: seen)

mutual
partial def rwE (e : Expr) : M Expr := do
  match e with
  | .var t n m => pure (.var t n (← reMode n m))
  | .unary t o a => pure (.unary t o (← rwE a))
  | .binary t p o a b => pure (.binary t p o (← rwE a) (← rwE b))
  | .cast t k a => pure (.cast t k (← rwE a))
  | .intrinsic t o as => pure (.intrinsic t o (← as.mapM rwE))
  | .call t p f as => pure (.call t p f (← as.mapM rwA))
  | .field t a r n i => pure (.field t (← rwE a) r n i)
  | .index t p a i c => pure (.index t p (← rwE a) (← rwE i) c)
  | .record t n fs => pure (.record t n (← fs.mapM rwE))
  | .arrayLit t es => pure (.arrayLit t (← es.mapM rwE))
  | .arrayRepeat t x n => pure (.arrayRepeat t (← rwE x) n)
  | .ite t c a b => pure (.ite t (← rwE c) (← rwE a) (← rwE b))
  | .block t ss r => do
    let ss' ← rwS ss
    pure (.block t ss' (← rwE r))
  | .prim t p as => pure (.prim t p (← as.mapM rwE))
  | .tuple t es => pure (.tuple t (← es.mapM rwE))
  | .ofPlace t p => pure (.ofPlace t (← rwP p))
  | .sliceOp t p o ps as c => pure (.sliceOp t p o (← ps.mapM rwP) (← as.mapM rwE) c)
  | .construct t v as => pure (.construct t v (← as.mapM rwE))
  | .cases t s arms d =>
    pure (.cases t (← rwE s) (← arms.mapM fun a => do pure (CaseArm.mk a.variants (← rwE a.body)))
      (← d.mapM rwE))
  | .variantField t x v k => pure (.variantField t (← rwE x) v k)
  | e => pure e

partial def rwP (p : Place) : M Place := do
  match p with
  | .var t n m => pure (.var t n (← reMode n m))
  | .const .. => pure p
  | .index t pos b i c => pure (.index t pos (← rwP b) (← rwE i) c)
  | .field t b r n i => pure (.field t (← rwP b) r n i)
  | .variantField t b v k => pure (.variantField t (← rwP b) v k)
  | .sub t pos b o n c => pure (.sub t pos (← rwP b) (← rwE o) (← rwE n) c)
  | .records t pos b o n c => pure (.records t pos (← rwP b) (← rwE o) (← rwE n) c)

partial def rwA (a : CallArg) : M CallArg := do
  match a with
  | .val e => pure (.val (← rwE e))
  | .refTemp e => pure (.refTemp (← rwE e))
  | .ref p => pure (.ref (← rwP p))
  | .refMut p => pure (.refMut (← rwP p))

partial def rwS (ss : List Stmt) : M (List Stmt) := do
  let mut out : List Stmt := []
  for s in ss do
    match s with
    | .let p n t m e => out := out ++ [.let p n t m (← rwE e)]
    | .letTuple p ns e => out := out ++ [.letTuple p ns (← rwE e)]
    | .assign p pl v => out := out ++ [.assign p (← rwP pl) (← rwE v)]
    | .forRange p v w lo hi body =>
      out := out ++ [.forRange p v w (← rwE lo) (← rwE hi) (← rwS body)]
    | .ret p v => out := out ++ [.ret p (← rwE v)]
    | .expr p e => out := out ++ [.expr p (← rwE e)]
    | .forChunks p par idx srcs body =>
      if par == .cpu then out := out ++ (← outline p idx srcs body)
      else
        -- a sequential chunk loop, or a `par(gpu) for`, which keeps its mode for Lower and
        -- `Flow.GpuKernel` (§10.5) and may not contain a `par for`
        if par == .gpu && (evS body).any (· matches .par) then
          fail p "nested `par for`: a `par(gpu) for` body may not contain a `par for` or another `par(gpu) for`"
        if par == .gpu then
          -- SPEC-v3 §5.3: memory from outside (slices, arrays, records) may be read, never
          -- written: the only `&mut` a kernel sees is its own chunks. Assignments to outside
          -- scalars are reported by `Flow.GpuKernel` (§10.5).
          let evs := evS body
          let bound := idx :: srcs.map (·.name) ++ evs.filterMap fun | .bind n => some n | _ => none
          for c in srcs do
            let r := c.src.root
            if evs.any fun | .use n .. => n == r | _ => false then
              fail p s!"par(gpu): `{displayName r}` is a source of this loop and may not be named in its body; use its chunk variable"
          for e in evs do
            if let .write r := e then
              if bound.contains r then continue
              let mem := evs.any fun
                | .use n t _ => n == r && (t.isAggregate || t.isSlice || t.isHeap)
                | _ => false
              let borrowed := evs.any fun
                | .use n t m => n == r && m != .own && !t.isAggregate && !t.isSlice
                | _ => false
              if mem || borrowed then
                fail p s!"par(gpu): the body writes `{displayName r}`, which is declared outside the loop; memory from outside is read-only in a kernel (SPEC-v3 §5.3: the only `&mut` a kernel sees is its own chunks)"
        let srcs' ← srcs.mapM fun c => do
          pure (ChunkBind.mk c.name (← rwP c.src) c.elem c.n c.mode)
        out := out ++ [.forChunks p par idx srcs' (← rwS body)]
    | .while p c m body => out := out ++ [.while p (← rwE c) (← m.mapM rwE) (← rwS body)]
    | .brk p => out := out ++ [.brk p]
  pure out

/-- The arms of a parallel `let` as `Elab.parLetLoop` builds them: `(result, component)`. -/
partial def parLetArms : Expr → Option (List (String × Expr))
  | .block _ [.assign _ (.index _ _ (.var _ r _) _ _) e] _ => some [(r, e)]
  | .ite _ _ (.block _ [.assign _ (.index _ _ (.var _ r _) _ _) e] _) rest =>
    (parLetArms rest).map ((r, e) :: ·)
  | _ => none

/-- A parallel `let` (SPEC-v3 §10.4): Elab leaves `par for` without sources whose body
writes component `k` into result `k` when the index is `k`. Each component may read what
is declared outside it and may not write it, return, contain a `par for` or call a
non-`pure` extern; it becomes `f$$parK(k, &mut r1, .., &mut rn, captures..)` run for
`k = 0 .. n-1`, which Lower runs through `Inst.par` like a `par for`. -/
partial def outlineParLet (p : Pos) (idx : String) (body : List Stmt) : M (List Stmt) := do
  let c ← read
  let some arms := (match body with
      | [.expr _ e] => parLetArms e
      | _ => none)
    | fail p "internal: malformed parallel `let`"
  -- unsafe code (SPEC-v3 §11.4, "Threads of unsafe code"): the components may write what is
  -- declared outside (such a variable is lent `&mut` to the outlined body), use
  -- capabilities and call any function; the program answers for the absence of races
  let uns := idx.startsWith unsafeIdx
  let results := arms.map (·.1)
  let mut caps : List (String × Ty × BorrowMode) := []
  let mut roots : List String := []
  let mut written : List String := []
  for (_, e) in arms do
    let evs := evE e
    if evs.any (· matches .ret) then
      fail p "`return` inside a component of `par(..)`"
    let bound := evs.filterMap fun | .bind n => some n | _ => none
    for ev in evs do
      match ev with
      | .write r =>
        unless bound.contains r do
          if uns then
            unless written.contains r do written := written ++ [r]
          else
            fail p s!"`{displayName r}` is declared outside this `par(..)`: a component may read it, but not assign it, write through it or borrow it as `&mut` (SPEC-v3 §10.4)"
      | .use n t m =>
        unless bound.contains n || caps.any (·.1 == n) || results.contains n do
          caps := caps ++ [(n, t, m)]
      | .call f => roots := roots ++ [f]
      | _ => pure ()
  for (g, via) in if uns then [] else reachable c.info roots.eraseDups do
    let how := if via.isEmpty then "" else s!" (reached through `{via}`)"
    match c.info[g]? with
    | some i =>
      if i.isExtern && !i.isPure then
        fail p s!"call of the extern function `{g}` in a component of `par(..)`{how}: only `pure extern` functions may run in parallel (SPEC-v3 §10.4)"
    | none => pure ()
  for (n, t) in c.measureVars do
    unless caps.any (·.1 == n) do caps := caps ++ [(n, t, BorrowMode.own)]
  let mut params : List Param := [{ pos := p, name := idx, ty := .u64 }]
  let mut args : List CallArg := [.val (.var .u64 idx .own)]
  for (r, e) in arms do
    let ct := Ty.array e.ty 1
    params := params ++ [{ pos := p, name := r, ty := ct, mode := .refMut }]
    args := args ++ [.refMut (.var ct r .own)]
  let mut modes : Std.HashMap String BorrowMode := {}
  for (r, _) in arms do modes := modes.insert r .refMut
  for (n, t, m) in caps do
    if written.contains n then
      -- unsafe code: a variable some component writes is lent `&mut`
      params := params ++ [{ pos := p, name := n, ty := t, mode := .refMut }]
      args := args ++ [.refMut (.var t n m)]
      modes := modes.insert n .refMut
    else if m == .own && !t.isAggregate && !t.isSlice && !t.isHeap then
      params := params ++ [{ pos := p, name := n, ty := t }]
      args := args ++ [.val (.var t n .own)]
    else
      params := params ++ [{ pos := p, name := n, ty := t, mode := .ref }]
      args := args ++ [.ref (.var t n m)]
      modes := modes.insert n .ref
  -- the arguments live in the enclosing body: inside an outlined body (nesting) its
  -- captures are borrows there
  args ← args.mapM rwA
  let name ← emitOutlined p params body modes (mark := if uns then unsafeMark else parMark)
  let u := Ty.u64
  pure [.forRange p idx .w64 (.lit u 0) (.lit u arms.length)
    [.expr p (.call .unit p name args)]]

/-- Check §10.2 on one `par for` and outline its body. -/
partial def outline (p : Pos) (idx : String) (srcs : List ChunkBind) (body : List Stmt) :
    M (List Stmt) := do
  if srcs.isEmpty then return ← outlineParLet p idx body
  let c ← read
  let evs := evS body
  if evs.any (· matches .ret) then
    fail p "`return` inside a `par for` body"
  match srcs.head? with
  | some s =>
    unless s.mode == .refMut do
      fail p s!"the first source of a `par for` must be writable (a `var` or a `&mut` parameter)"
  | none => fail p "`par for` without a source"
  let bound := idx :: srcs.map (·.name) ++ evs.filterMap fun | .bind n => some n | _ => none
  for s in srcs do
    let r := s.src.root
    if evs.any fun | .use n .. => n == r | _ => false then
      fail p s!"`{displayName r}` is a source of this `par for` and may not be named in its body; use the chunk variable `{displayName s.name}`"
  for e in evs do
    if let .write r := e then
      unless bound.contains r do
        fail p s!"`{displayName r}` is declared outside the `par for` body: the body may read it, but not assign it, write through it or borrow it as `&mut`"
  -- transitive rules: the body and everything it calls
  let roots := (evs.filterMap fun | .call f => some f | _ => none).eraseDups
  for (g, via) in reachable c.info roots do
    let how := if via.isEmpty then "" else s!" (reached through `{via}`)"
    match c.info[g]? with
    | some i =>
      if i.isExtern then
        fail p s!"call of the extern function `{g}` in a `par for` body{how}: a host function would see concurrent calls in any order"
    | none => pure ()
  -- captures: every variable the body reads that it does not bind
  let mut caps : List (String × Ty × BorrowMode) := []
  for e in evs do
    if let .use n t m := e then
      unless bound.contains n || caps.any (·.1 == n) do caps := caps ++ [(n, t, m)]
  for (n, t) in c.measureVars do
    unless caps.any (·.1 == n) do caps := caps ++ [(n, t, BorrowMode.own)]
  let mut params : List Param := [{ pos := p, name := idx, ty := .u64 }]
  let mut args : List CallArg := [.val (.var .u64 idx .own)]
  for s in srcs do
    let t : Ty := if s.n == 0 then .slice s.elem else .array s.elem s.n
    params := params ++ [{ pos := p, name := s.name, ty := t, mode := s.mode }]
    unless s.n == 0 do
      let pl := Place.var t s.name s.mode
      args := args ++ [if s.mode == .refMut then .refMut pl else .ref pl]
  let mut modes : Std.HashMap String BorrowMode := {}
  let mut capArgs : List CallArg := []
  for (n, t, m) in caps do
    -- a heap value (SPEC-v3 §2.3) is lent like memory, never moved into the body
    if m == .own && !t.isAggregate && !t.isSlice && !t.isHeap then
      params := params ++ [{ pos := p, name := n, ty := t }]
      capArgs := capArgs ++ [.val (.var t n .own)]
    else
      params := params ++ [{ pos := p, name := n, ty := t, mode := .ref }]
      capArgs := capArgs ++ [.ref (.var t n m)]
      modes := modes.insert n .ref
  -- what stays in the enclosing body is rewritten for it (captures of an outer outlined
  -- body are borrows there)
  capArgs ← capArgs.mapM rwA
  let srcs ← srcs.mapM fun c => do pure (ChunkBind.mk c.name (← rwP c.src) c.elem c.n c.mode)
  let name ← emitOutlined p params body modes
  if srcs.all (·.n == 0) then
    -- `X1.chunks(n1), ..`: the sequential loop of §10.3 in plain Core
    let u := Ty.u64
    let v (n : String) : Expr := .var u n .own
    let mut pre : List Stmt := []
    let mut chunkArgs : List CallArg := []
    let mut first : Option String := none
    for s in srcs do
      let .sub _ sp x _ size _ := s.src | fail p "internal: malformed `chunks(n)` source"
      unless pureP x do
        fail sp "the source of `chunks(n)` is evaluated for every chunk: it may not contain a call; bind the offsets to `val`s first"
      let cname := s.name
      let lenN := cname ++ "$len"
      let nN := cname ++ "$n"
      let cntN := cname ++ "$cnt"
      let quot := Expr.binary u p .udivChecked (v lenN) (v nN)
      let odd := Expr.binary .bool p .ne (.binary u p .uremNZ (v lenN) (v nN)) (.lit u 0)
      let cnt := Expr.binary u p .addWrap quot (.cast u .boolToUInt odd)
      pre := pre ++ [.let p lenN u false (.sliceOp u sp .len [x] [] false),
                     .let p nN u false size,
                     .let p cntN u false cnt]
      match first with
      | none => first := some cntN
      | some c0 =>
        -- the counts must agree (as for `chunksExact`): `[0][cnt != cnt0]` traps
        -- `index out of bounds` exactly when they do not
        let ne := Expr.cast u .boolToUInt (.binary .bool p .ne (v cntN) (v c0))
        let a1 := Ty.array u 1
        pre := pre ++ [.let p (cntN ++ "$ok") u false (.index u p (.arrayLit a1 [.lit u 0]) ne true)]
      let off := Expr.binary u p .mulWrap (v idx) (v nN)
      let left := Expr.binary u p .subWrap (v lenN) off
      let len := Expr.ite u (.binary .bool p .ult left (v nN)) left (v nN)
      let chunk := Place.sub (.slice s.elem) sp x off len false
      chunkArgs := chunkArgs ++ [if s.mode == .refMut then .refMut chunk else .ref chunk]
    let some cnt0 := first | fail p "`par for` without a source"
    let call := Expr.call .unit p name (.val (v idx) :: chunkArgs ++ capArgs)
    pure (pre ++ [.forRange p idx .w64 (.lit u 0) (v cnt0) [.expr p call]])
  else
    if srcs.any (·.n == 0) then fail p "`chunks(n)` takes the only source of a `par for`"
    pure [.forChunks p .cpu idx srcs [.expr p (.call .unit p name (args ++ capArgs))]]

/-- Add the outlined body `f$$parK(params) = body` (with `modes` for its captured
variables) and return the name its call uses. The body is rewritten in turn, so a `par for`
or a parallel `let` inside it is outlined too (nested fork-join, SPEC-v3 §10.4); the
enclosing body's modes are restored afterwards. In a generic definition the body is generic
in the same type parameters and is called as the instance `f$$parK<T, ..>` at them, so the
model names its type arguments (a body may use one only in static calls, `V.lit(..)`). -/
partial def emitOutlined (p : Pos) (params : List Param) (body : List Stmt)
    (modes : Std.HashMap String BorrowMode) (mark : String := parMark) : M String := do
  let c ← read
  let k := (← get).next
  let name := s!"{c.fname}{mark}{k}"
  let outer := (← get).modes
  modify fun s => { s with next := k + 1, modes }
  let body' ← withReader ({ · with depth := c.depth + 1 }) (rwS body)
  modify fun s => { s with modes := outer }
  let f : Func := { pos := p, name, params, ret := .unit
                    body := some (.block .unit body' (.unit .unit))
                    tparams := c.tparams, bounds := c.bounds }
  modify fun s => { s with funcs := s.funcs.push f, depths := s.depths.push (c.depth + 1) }
  if c.tparams.isEmpty then return name
  let inst := s!"{name}<{", ".intercalate c.tparams}>"
  modify fun s => { s with insts := s.insts.push (inst, name, c.tparams.map Ty.tvar) }
  pure inst
end

/-- What every function says about itself: the facts of the transitive rules. -/
def infoOf (all : List (Func × List Ev)) : Std.HashMap String FInfo :=
  all.foldl (fun m (f, evs) =>
    m.insert f.name { isExtern := f.isExtern, isPure := f.isPure
                      hasPar := evs.any (· matches .par)
                      callees := (evs.filterMap fun | .call g => some g | _ => none).eraseDups }) {}

/-- The events of every function's body. -/
def withEvents (fs : List Func) : List (Func × List Ev) :=
  fs.map fun f => (f, match f.body with
    | some b => evE b
    | none => [])

/-- Outline every `par for` body of `fs`, checking §10.2: the functions with their outlined
bodies, and the instance names the calls of generic bodies use (`emitOutlined`). -/
def outlineFuncs (info : Std.HashMap String FInfo) (fs : List (Func × List Ev)) :
    Except String (List Func × Array (String × String × List Ty)) := do
  let mut funcs : Array Func := #[]
  let mut insts : Array (String × String × List Ty) := #[]
  -- outlined bodies of recursive functions, with their nesting depth: `(group, owner, f, d)`
  let mut recOut : List (List String × Func × Func × Nat) := []
  for (f, evs) in fs do
    match f.body with
    | some b =>
      if evs.any (· matches .par) then
        if (fs.any fun (g, _) => isParName g.name) then
          throw s!"ParOutline: a function name contains `{parMark}`"
        let measureVars := if f.recGroup.isEmpty then [] else
          (f.decreases.flatMap fun m => (evE m).filterMap fun
            | .use n t _ => if f.params.any (·.name == n) then some (n, t) else none
            | _ => none).eraseDups
        let (b', st) ← ((rwE b).run { info, fname := f.name, measureVars
                                      tparams := f.tparams, bounds := f.bounds }).run {}
        insts := insts ++ st.insts
        if f.recGroup.isEmpty || f.decreases.isEmpty then
          -- the outlined bodies first: a callee before its caller
          funcs := funcs ++ st.funcs
        else
          recOut := recOut ++ (st.funcs.zip st.depths).toList.map fun (g, d) => (f.recGroup, f, g, d)
        funcs := funcs.push { f with body := some b' }
      else funcs := funcs.push f
    | none => funcs := funcs.push f
  if recOut.isEmpty then return (funcs.toList, insts)
  -- SPEC-v3 §3.7 with nesting (§10.4): a body outlined from a member of a recursive group
  -- joins the group. Every member's measure gets one more component, `top` for the
  -- functions written in the source and `top - d` for a body at nesting depth `d`, over
  -- the same parameters (the outlined body receives them): a call into a deeper body
  -- keeps the written components and lowers the last, and a call back into a member
  -- compares the written components exactly as the direct call did (on equality the last
  -- component is `top`, not below `top - d`, so both trap).
  let top : Nat := 2 ^ 32
  let u := Ty.u64
  let extra (g : List String) : List String :=
    (recOut.filter (·.1 == g)).map (·.2.2.1.name)
  let written := funcs.toList.map fun f =>
    if f.recGroup.isEmpty || f.decreases.isEmpty || extra f.recGroup == [] then f
    else { f with recGroup := f.recGroup ++ extra f.recGroup
                  decreases := f.decreases ++ [.lit u top] }
  -- an outlined body carries its function's written measure
  let outlined := recOut.map fun (g, o, h, d) =>
    { h with recGroup := g ++ extra g
             decreases := o.decreases ++ [.lit u (top - d)] }
  -- callees before callers is not needed inside a recursive group; keep them first
  pure (outlined ++ written, insts)

/-- Check §10.2 and outline every `par for` body into a function. A program without
`par for` comes back unchanged. -/
def run (p : Program) : Except String Program := do
  let all := withEvents p.funcs
  unless all.any fun (_, evs) => evs.any (· matches .par) do return p
  let (funcs, _) ← outlineFuncs (infoOf all) all
  pure { p with funcs }

/-- `run` for the generic definitions (SPEC-v3 §3.8), which only the Lean model reads: each
`par for` body of a generic function is outlined like its instances' bodies are, into a
generic `f$$parK`, so the generic is the same program as each instance, and a `chunks(n)`
source becomes the sequential loop of §10.3 here too (a generic body kept the `n = 0` bind
of Elab). The outlined body `f<U64>$$parK` of an instance is the instance of `f$$parK` at the
same type arguments, with a `.mono` theorem of its own. The checks of §10.2 ran on the
instances. `p` is the result of `run`. -/
def runGenerics (p : Program) : Except String Program := do
  -- it ran already (`Driver.frontendModel`, then `LeanModel.modelParts`)
  if p.generics.any (isParName ·.name) then return p
  let gens := withEvents p.generics
  unless gens.any fun (_, evs) => evs.any (· matches .par) do return p
  let (generics, insts) ← outlineFuncs (infoOf (withEvents p.funcs ++ gens)) gens
  -- a generic nothing calls has no instance; a body of a non-generic function is no instance
  let instOf : Std.HashMap String (String × List Ty) :=
    p.funcs.foldl (fun m f => match f.instOf with
      | some i => m.insert f.name i
      | none => m) {}
  let names : Std.HashSet String := generics.foldl (fun s f => s.insert f.name) {}
  let funcs := p.funcs.map fun f =>
    match f.name.splitOn parMark with
    | [owner, k] => match instOf[owner]? with
      | some (g, args) => if names.contains s!"{g}{parMark}{k}"
          then { f with instOf := some (s!"{g}{parMark}{k}", args) } else f
      | none => f
    | _ => f
  pure { p with funcs, generics, instances := p.instances ++ insts.toList }

end Clever.Core.ParOutline

namespace Clever.Core.ParOutline

mutual
/-- The sequential reading of a parallel `let` (SPEC-v3 §10.4): its components in order,
which is its meaning. The Lean model is built from it (`Driver.frontendModel`, before
`run` outlines the `par for` bodies), so a recursive function that forks on its subterms
stays structurally recursive there. -/
partial def seqE : Expr → Expr
  | .unary t o a => .unary t o (seqE a)
  | .binary t p o l r => .binary t p o (seqE l) (seqE r)
  | .cast t k a => .cast t k (seqE a)
  | .intrinsic t o as => .intrinsic t o (as.map seqE)
  | .call t p c args => .call t p c (args.map seqA)
  | .field t a r n i => .field t (seqE a) r n i
  | .index t p a i c => .index t p (seqE a) (seqE i) c
  | .record t n fs => .record t n (fs.map seqE)
  | .arrayLit t es => .arrayLit t (es.map seqE)
  | .arrayRepeat t e n => .arrayRepeat t (seqE e) n
  | .ite t c a b => .ite t (seqE c) (seqE a) (seqE b)
  | .block t ss r => .block t (seqSs ss) (seqE r)
  | .prim t p as => .prim t p (as.map seqE)
  | .tuple t es => .tuple t (es.map seqE)
  | .ofPlace t p => .ofPlace t (seqP p)
  | .sliceOp t p o ps as c => .sliceOp t p o (ps.map seqP) (as.map seqE) c
  | .construct t v as => .construct t v (as.map seqE)
  | .cases t s arms d => .cases t (seqE s) (arms.map fun a => .mk a.variants (seqE a.body)) (d.map seqE)
  | .variantField t e v f => .variantField t (seqE e) v f
  | e => e

partial def seqA : CallArg → CallArg
  | .val e => .val (seqE e)
  | .refTemp e => .refTemp (seqE e)
  | .ref p => .ref (seqP p)
  | .refMut p => .refMut (seqP p)

partial def seqP : Place → Place
  | .index t p b i c => .index t p (seqP b) (seqE i) c
  | .field t b r n i => .field t (seqP b) r n i
  | .variantField t b v f => .variantField t (seqP b) v f
  | .sub t p b o n c => .sub t p (seqP b) (seqE o) (seqE n) c
  | .records t p b o n c => .records t p (seqP b) (seqE o) (seqE n) c
  | p => p

partial def seqSs (ss : List Stmt) : List Stmt := ss.flatMap seqS

partial def seqS : Stmt → List Stmt
  | .let p n t m e => [.let p n t m (seqE e)]
  | .letTuple p ns e => [.letTuple p ns (seqE e)]
  | .assign p pl v => [.assign p (seqP pl) (seqE v)]
  | .ret p e => [.ret p (seqE e)]
  | .expr p e => [.expr p (seqE e)]
  | .brk p => [.brk p]
  | .forRange p v w lo hi body => [.forRange p v w (seqE lo) (seqE hi) (seqSs body)]
  | .while p c m body => [.while p (seqE c) (m.map seqE) (seqSs body)]
  | .forChunks p mode idx srcs body =>
    match mode, srcs, body with
    | .cpu, [], [.expr q e] =>
      match parLetArms e with
      | some arms => arms.map fun (r, a) =>
          .expr q (seqE (.block .unit [.assign q (.index a.ty q (.var (.array a.ty 1) r .own)
            (.lit .u64 0) false) a] (.unit .unit)))
      | none => [.forChunks p mode idx srcs (seqSs body)]
    | _, _, _ => [.forChunks p mode idx (srcs.map fun | .mk n s e k m => .mk n (seqP s) e k m) (seqSs body)]
end

/-- `seqE` over every function body, the generic definitions' too. -/
def sequential (p : Program) : Program :=
  { p with funcs := p.funcs.map fun f => { f with body := f.body.map seqE }
           generics := p.generics.map fun f => { f with body := f.body.map seqE } }

end Clever.Core.ParOutline
