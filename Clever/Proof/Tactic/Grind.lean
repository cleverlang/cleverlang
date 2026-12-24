import Clever.Proof.Tactic.Rec

/-!
# Clever.Proof.Tactic.Grind — `grind` and `ext` for laws over data (untrusted)

`grind` closes a goal of the data kernel by **congruence closure** over the equations among
its hypotheses, the **read-over-write** laws of arrays and slices, **index (dis)equalities
over words** (from the hypotheses, by the certificate-checked solver: `i < j` gives `i != j`,
`(h +% 1) % 8 != h` under `h < 8`, ..), and **case splits** on the index comparisons nothing
decides (and on the `if`s of the claim, through `simp`'s splitting). It emits a proof object
of the data kernel (`Clever/Kernel/Rec/Check.lean`), which the kernel checks; nothing here is
trusted.

The e-graph is a proof forest (Nieuwenhuis–Oliveras): every merge adds one edge, justified by
a kernel proof of an equation (a hypothesis, an instance of a built-in array law `Proof.arr`,
or the solver's certificate for two words) or by congruence. An explanation of `a == b` is the
path between them, turned into kernel steps: transitivity and symmetry are `rw` with the
equation's left side (`transP`, `symmP`), congruence is `rw` of one argument at a time
(`congrP`). The claim is then rewritten to class representatives and closed by reflexivity,
by a hypothesis, or by the solver over words.

`ext` turns `a == b` (two chains of writes over one array) into `a[z] == b[z]` at a new index
`z` where the array can be read (`Proof.ext`).
-/

namespace Clever.Proof.Tactic.Grind

open Clever.Kernel.Rec
open Clever.Proof.Tactic.Rec

/-! ## The array functions of the signature -/

/-- `$get{d}`, `$set{d}`, `$len{d}` for each list datatype `d`, kept when the kernel will accept
them (`ArrH.ok`: the bodies are the translation's). -/
def arrHs (cx : Cx) : List ArrH := Id.run do
  let mut out : List ArrH := []
  for (nm, g) in cx.fnNames.zipIdx do
    if !nm.startsWith "$get" then continue
    let some d := (nm.drop 4).toString.toNat? | continue
    let some s := cx.fnNames.idxOf? s!"$set{d}" | continue
    let some l := cx.fnNames.idxOf? s!"$len{d}" | continue
    let some fn := cx.S.fns[g]? | continue
    let h : ArrH := { d, E := fn.ret, g, s, l }
    if h.ok cx.S then out := out ++ [h]
  return out

def asGet (hs : List ArrH) : Tm → Option (ArrH × Tm × Tm)
  | .call f (.op2 .pair a i) => (hs.find? (·.g == f)).map fun h => (h, a, i)
  | _ => none

def asSet (hs : List ArrH) : Tm → Option (ArrH × Tm × Tm × Tm)
  | .call f (.op2 .pair a (.op2 .pair i v)) => (hs.find? (·.s == f)).map fun h => (h, a, i, v)
  | _ => none

def asLen (hs : List ArrH) : Tm → Option (ArrH × Tm)
  | .call f a => (hs.find? (·.l == f)).map fun h => (h, a)
  | _ => none

private def unpair : Tm → Option (Tm × Tm)
  | .op2 .pair a b => some (a, b)
  | .lit (.pair a b) => some (.lit a, .lit b)
  | _ => none

/-- Match a comparison helper only when the checker recognizes its body. -/
def asRange (cx : Cx) (hs : List ArrH) (t : Tm) : Option (ArrH × Nat × Tm × Tm × Tm × Tm) := do
  let .call f arg := t | none
  let (a, rest) ← unpair arg
  let (b, span) ← unpair rest
  let (off, len) ← unpair span
  let n ← cx.fnNames[f]?
  let suffix ← n.dropPrefix? "$rangeEq"
  let d ← suffix.toString.toNat?
  let h ← hs.find? (·.d == d)
  if Frame.ok cx.S f then some (h, f, a, b, off, len) else none

def rangeFns (cx : Cx) : List Nat :=
  cx.fnNames.zipIdx.filterMap fun (n, f) =>
    if n.startsWith "$rangeEq" && Frame.ok cx.S f then some f else none

/-! ## Derived rules: symmetry, transitivity, congruence (each a kernel `rw`) -/

/-- `b == a` from a proof `p` of `a == b` (that `a` evaluates comes from `p` itself). -/
def symmP (g : G) (a b : Tm) (p : Proof) : Proof :=
  let y := freshFor [a, b] g
  .rw true (Tm.eq (.var y) a) y a b p (.defSub (Tm.eq (.var y) b) y p)

/-- `a == c` from `a == b` and `b == c`. -/
def transP (g : G) (a b c : Tm) (p₁ p₂ : Proof) : Proof :=
  let y := freshFor [a, b, c] g
  .rw false (Tm.eq (.var y) c) y a b p₁ p₂

/-- The operands of a term (the arguments of its head). -/
def kids : Tm → List Tm
  | .op1 _ a | .call _ a => [a]
  | .op2 _ a b => [a, b]
  | .ite c a b => [c, a, b]
  | _ => []

/-- `t` with operand `k` replaced by `x`. -/
def withKid (t : Tm) (k : Nat) (x : Tm) : Tm :=
  match t, k with
  | .op1 o _, 0 => .op1 o x
  | .call f _, 0 => .call f x
  | .op2 o _ b, 0 => .op2 o x b
  | .op2 o a _, 1 => .op2 o a x
  | .ite _ a b, 0 => .ite x a b
  | .ite c _ b, 1 => .ite c x b
  | .ite c a _, 2 => .ite c a x
  | t, _ => t

/-- The head of a term: its operands erased. Two terms with the same shape are congruent when
their operands are equal. -/
def shape (t : Tm) : Tm :=
  (List.range (kids t).length).foldl (fun acc k => withKid acc k (.lit .unit)) t

/-- `t == t'` (same head) from `t == t` and, for each operand that differs, a proof that the
operands are equal: the right side's operands are rewritten one at a time. -/
def congrP (g : G) (t t' : Tm) (pdef : Proof) (ps : List (Option Proof)) : Proof := Id.run do
  let y := freshFor [t, t'] g
  -- cur: the right side so far (operands of `t`, then of `t'` from the left)
  let mut steps : List (Tm × Tm × Tm × Proof) := []   -- (P, old, new, peq)
  let mut cur := t
  for (op, k) in ps.zipIdx do
    match op with
    | none => pure ()
    | some peq =>
      let old := ((kids cur)[k]?).getD (.lit .unit)
      let new := ((kids t')[k]?).getD (.lit .unit)
      let P := Tm.eq t (withKid cur k (.var y))
      steps := steps ++ [(P, old, new, peq)]
      cur := withKid cur k new
  -- innermost: `t == t`; each step rewrites one operand of the right side to `t'`'s
  return steps.foldl (fun acc (P, old, new, peq) => Proof.rw true P y old new peq acc) pdef

/-! ## The e-graph -/

inductive Just where
  /-- `p` proves `terms[i] == terms[j]` for the edge `i → j` -/
  | fwd (p : Proof)
  /-- `p` proves `terms[j] == terms[i]` -/
  | bwd (p : Proof)
  | congr
  deriving Inhabited

def Just.flip : Just → Just
  | .fwd p => .bwd p
  | .bwd p => .fwd p
  | .congr => .congr

structure EG where
  terms : Array Tm := #[]
  /-- the proof forest -/
  par : Array (Option (Nat × Just)) := #[]
  /-- union-find over the classes -/
  uf : Array Nat := #[]
  deriving Inhabited

namespace EG

def find? (e : EG) (t : Tm) : Option Nat := e.terms.findIdx? (· == t)

partial def add (e : EG) (t : Tm) : EG × Nat :=
  match e.find? t with
  | some i => (e, i)
  | none =>
    let e := (kids t).foldl (fun e k => (e.add k).1) e
    let i := e.terms.size
    ({ terms := e.terms.push t, par := e.par.push none, uf := e.uf.push i }, i)

partial def root (e : EG) (i : Nat) : Nat :=
  let j := e.uf[i]!
  if j == i then i else e.root j

def same (e : EG) (i j : Nat) : Bool := e.root i == e.root j

/-- The forest edges from `i` up to its tree's root. -/
partial def pathUp (e : EG) (i : Nat) (acc : List (Nat × Nat × Just) := []) : List (Nat × Nat × Just) :=
  match e.par[i]! with
  | none => acc.reverse
  | some (j, just) => e.pathUp j ((i, j, just) :: acc)

/-- Make `i` the root of its proof tree (reverse the edges on its path). -/
def reroot (e : EG) (i : Nat) : EG := Id.run do
  let path := e.pathUp i
  let mut par := e.par
  for (a, b, just) in path do
    par := par.set! b (some (a, just.flip))
  par := par.set! i none
  return { e with par }

/-- Merge the classes of `i` and `j`, justified by `just` (an edge `i → j`). -/
def union (e : EG) (i j : Nat) (just : Just) : EG × Bool :=
  if e.same i j then (e, false) else
  let e := e.reroot i
  let ri := e.root i
  let rj := e.root j
  ({ e with par := e.par.set! i (some (j, just)), uf := e.uf.set! ri rj }, true)

/-- One round of congruence: merge every two terms of one shape whose operands are equal. -/
def congrRound (e : EG) : EG × Bool := Id.run do
  let mut e := e
  let mut changed := false
  let n := e.terms.size
  for i in [0:n] do
    let ti := e.terms[i]!
    let ki := kids ti
    if ki.isEmpty then continue
    for j in [i+1:n] do
      if e.same i j then continue
      let tj := e.terms[j]!
      if shape ti != shape tj then continue
      let kj := kids tj
      let ok := (ki.zip kj).all fun (a, b) =>
        match e.find? a, e.find? b with
        | some x, some y => e.same x y
        | _, _ => false
      if ok then
        let (e', c) := e.union i j .congr
        e := e'
        changed := changed || c
  return (e, changed)

partial def closeCongr (e : EG) (fuel : Nat := 50) : EG :=
  if fuel == 0 then e else
  let (e', c) := e.congrRound
  if c then e'.closeCongr (fuel - 1) else e'

/-- The smallest member of a class, with ties resolved consistently for all members. -/
def rep (e : EG) (i : Nat) : Tm := Id.run do
  let r := e.root i
  let mut best := e.terms[r]!
  for j in [0:e.terms.size] do
    if e.root j == r then
      let t := e.terms[j]!
      if t.size < best.size then best := t
  return best

end EG

/-! ## The engine -/

structure St where
  cx : Cx
  hs : List ArrH
  g : G
  /-- proofs that terms evaluate, found so far -/
  defs : List (Tm × Proof) := []

abbrev GM := StateT St EM

/-- `bvClose`, remembered per goal. -/
def bvMemo (cx : Cx) (g : G) : EM (Option Proof) := do
  let some r := cx.memo | bvClose cx g
  let key := reprStr (g.tys, g.hyps, g.claim)
  if let some ans := (← r.get)[key]? then return ans
  let ans ← bvClose cx g
  r.modify (·.insert key ans)
  return ans

def solver (claim : Tm) : GM (Option Proof) := do
  let s ← get
  if let some i := s.g.hyps.idxOf? claim then return some (.hyp i)
  bvMemo s.cx { s.g with claim }

private def normalizeProof (c raw : Tm) (p : Proof) : Option Proof :=
  if c == raw then some p else if c.norm == raw.norm then some (.norm raw p) else none

private def frameHyp (g : G) (c : Tm) : Option Proof :=
  if let some i := g.hyps.idxOf? c then some (.hyp i)
  else g.hyps.zipIdx.findSome? fun (h, i) => normalizeProof c h (.hyp i)

private def frameScalar (c : Tm) : GM (Option Proof) := do
  let st ← get
  if let some p := frameHyp st.g c then return some p
  let c' := c.norm
  if c' == .tt then return normalizeProof c c' (.eval 0)
  let p ← boundClose st.cx { st.g with claim := c }
  if p.isSome then return p
  if c' != c then
    return (← boundClose st.cx { st.g with claim := c' }).bind (normalizeProof c c')
  return none

/-- Learn equality of a demanded read from a range fact in the context. -/
def rangeRead (h : ArrH) (a i : Tm) : GM (Option (Tm × Proof)) := do
  let s ← get
  for (hyp, k) in s.g.hyps.zipIdx do
    let some (h', f, x, y, off, len) := asRange s.cx s.hs hyp | continue
    if h' != h || (a != x && a != y) then continue
    let some pi := defP s.cx s.g i | return none
    let some p0 := normalizeProof (Frame.eq f x y off len) hyp (.hyp k) | continue
    let some pl ← frameScalar (Frame.lower i off) | continue
    let some pu ← frameScalar (Frame.upper i off len) | continue
    let some ps := [x, y, off, len].mapM (defP s.cx s.g ·) | continue
    let p := Proof.frame h f .read [x, y, off, len, i] (ps ++ [pi]) [p0, pl, pu]
    if a == x then return some (h.get y i, p)
    return some (h.get x i, symmP s.g (h.get x i) (h.get y i) p)
  return none

mutual
/-- A proof that `t` evaluates. -/
partial def defG (t : Tm) (depth : Nat := 4) : GM (Option Proof) := do
  let s ← get
  if let some (_, p) := s.defs.find? (·.1 == t) then return some p
  if let some p := defP s.cx s.g t then return some p
  if depth == 0 then return none
  let found ← (do
    -- `a[i]`: in bounds
    if let some (h, a, i) := asGet s.hs t then
      if let some (other, p) ← rangeRead h a i then
        let y := freshFor [t, other] s.g
        return some (.defSub (.eq (.var y) other) y p)
      let some pb ← boundP h a i (depth - 1) | return none
      let some pa ← defG a (depth - 1) | return none
      let some pi ← defG i (depth - 1) | return none
      return some (Proof.arr h .inb [a, i] [pa, pi] [pb])
    -- `set(a, i, v)`: `a[i]` evaluates
    if let some (h, a, i, v) := asSet s.hs t then
      let some pg ← defG (h.get a i) (depth - 1) | return none
      let some pa ← defG a (depth - 1) | return none
      let some pi ← defG i (depth - 1) | return none
      let some pv ← defG v (depth - 1) | return none
      return some (Proof.arr h .setDef [a, i, v] [pa, pi, pv] [pg])
    return none : GM (Option Proof))
  if let some p := found then
    modify fun s => { s with defs := (t, p) :: s.defs }
  return found

/-- A proof of `i < len(a)`: the solver, through the writes of a chain (`setLen`). -/
partial def boundP (h : ArrH) (a i : Tm) (depth : Nat) : GM (Option Proof) := do
  if let some p ← solver (h.inBounds a i) then return some p
  if depth == 0 then return none
  let some (h', a0, j, v) := asSet [h] a | return none
  let some pl ← lenSetP h' a0 j v (depth - 1) | return none
  let some pb ← boundP h a0 i (depth - 1) | return none
  let s ← get
  let y := freshFor [a, i] s.g
  let P := Tm.op2 (.cmp .ult) i (.var y)
  return some (.rw false P y (h.len a) (h.len a0) pl pb)

/-- `len(set(a, i, v)) == len(a)`. -/
partial def lenSetP (h : ArrH) (a i v : Tm) (depth : Nat) : GM (Option Proof) := do
  let some pg ← defG (h.get a i) depth | return none
  let some pa ← defG a depth | return none
  let some pi ← defG i depth | return none
  let some pv ← defG v depth | return none
  return some (.arr h .setLen [a, i, v] [pa, pi, pv] [pg])
end

/-- The e-graph and the facts found so far. -/
structure Eng where
  e : EG := {}
  /-- index comparisons nothing decided: split candidates -/
  undecided : List (Tm × Tm) := []
  /-- read-over-write instances already added -/
  done : List Tm := []

def addTerm (en : Eng) (t : Tm) : Eng × Nat := let (e, i) := en.e.add t; ({ en with e }, i)

def addEq (en : Eng) (a b : Tm) (p : Proof) : Eng × Bool :=
  let (en, i) := addTerm en a
  let (en, j) := addTerm en b
  let (e, c) := en.e.union i j (.fwd p)
  ({ en with e }, c)

mutual
/-- The proof of `terms[i] == terms[j]` for one edge. -/
partial def edgeP (en : Eng) (i j : Nat) (just : Just) : GM (Option Proof) := do
  let ti := en.e.terms[i]!
  let tj := en.e.terms[j]!
  let s ← get
  match just with
  | .fwd p => return some p
  | .bwd p => return some (symmP s.g tj ti p)
  | .congr =>
    let ks := (kids ti).zip (kids tj)
    let mut ps : List (Option Proof) := []
    for (a, b) in ks do
      if a == b then ps := ps ++ [none] else
      let some ia := en.e.find? a | return none
      let some ib := en.e.find? b | return none
      let some p ← explain en ia ib | return none
      ps := ps ++ [some p]
    if let some pd ← defG ti then return some (congrP s.g ti tj pd ps)
    -- the other way round: `tj == ti`, then symmetry
    let some pd ← defG tj | return none
    let mut qs : List (Option Proof) := []
    for ((a, b), op) in ks.zip ps do
      match op with
      | none => qs := qs ++ [none]
      | some p => qs := qs ++ [some (symmP s.g a b p)]
    return some (symmP s.g tj ti (congrP s.g tj ti pd qs))

/-- A proof of `terms[a] == terms[b]` (same class). -/
partial def explain (en : Eng) (a b : Nat) : GM (Option Proof) := do
  let ta := en.e.terms[a]!
  let tb := en.e.terms[b]!
  if a == b then return ← defG ta
  let pa := en.e.pathUp a
  let pb := en.e.pathUp b
  let ancA := a :: pa.map (·.2.1)
  let ancB := b :: pb.map (·.2.1)
  let some lca := ancB.find? (ancA.contains ·) | return none
  let s ← get
  -- `ta == lca` along a's path
  let chain (path : List (Nat × Nat × Just)) (start : Nat) : GM (Option Proof) := do
    let mut acc : Option Proof := none
    let mut cur := start
    for (i, j, just) in path do
      if i == lca then break
      let some p ← edgeP en i j just | return none
      acc := some (match acc with
        | none => p
        | some q => transP s.g en.e.terms[start]! en.e.terms[i]! en.e.terms[j]! q p)
      cur := j
    return acc
  let pA ← chain pa a
  let pB ← chain pb b
  let tl := en.e.terms[lca]!
  match pA, pB with
  | none, none => defG ta
  | some p, none => return some p
  | none, some q => return some (symmP s.g tb tl q)
  | some p, some q => return some (transP s.g ta tl tb p (symmP s.g tb tl q))
end

/-- Typed well: `wt` of the term is `T`. -/
def wtIs (t : Tm) (T : Ty) : GM Bool := do
  let s ← get
  return wt s.cx.S s.g.tys t == some T

/-- Prove a range fact through the write chain, using the previous loop
invariant as the base when there is one. -/
partial def rangeClose (h : ArrH) (f : Nat) (a b off len : Tm) (depth : Nat) :
    GM (Option Proof) := do
  let st ← get
  let c := Frame.eq f a b off len
  if let some p := frameHyp st.g c then return some p
  if depth == 0 then return none
  let useRule (r : Frame.Rule) (xs : List Tm) (ps : List Proof) : GM (Option Proof) := do
    let ds ← xs.mapM fun x => defG x 8
    return ((ds.mapM id).map fun pds => .frame h f r xs pds ps)
  if let some p0 := frameHyp st.g (Frame.eq f b a off len) then
    if let some p ← useRule .symm [a, b, off, len] [p0] then return some p
  if a == b then
    if let some p ← frameScalar (Frame.fits off len (h.len a)) then
      if let some p ← useRule .refl [a, off, len] [p] then return some p
  if let some p ← frameScalar (Tm.eq len (Arr.u64 0)) then
    if let some p ← useRule .empty [a, b, off, len] [p] then return some p
  if let some (_, base, w, v) := asSet [h] a then
    if let some pn ← frameScalar ((Frame.lower w off).band (Frame.upper w off len)).bnot then
      if let some pw ← defG (h.get base w) 8 then
        if let some pb ← rangeClose h f base b off len (depth - 1) then
          if let some p ← useRule .write [base, b, off, len, w, v] [pb, pw, pn] then return some p
  if (asSet [h] b).isSome && (asSet [h] a).isNone then
    if let some p ← rangeClose h f b a off len (depth - 1) then
      return ← useRule .symm [a, b, off, len] [p]
  return none

private def closeRange (c : Tm) : GM (Option Proof) := do
  let st ← get
  let some (h, f, a, b, off, len) := asRange st.cx st.hs c | return none
  let p ← rangeClose h f a b off len (a.size + b.size + 1)
  return p.bind (normalizeProof c (Frame.eq f a b off len))

/-- One round of the array theory: instantiate read-over-write and the length of a write where
they apply, and ask the solver about index pairs the e-graph does not decide. -/
partial def arrRound (en : Eng) : GM (Eng × Bool) := do
  let s ← get
  let mut en := en
  let mut changed := false
  for t in en.e.terms.toList do
    if en.done.contains t then continue
    if let some (h, a, i) := asGet s.hs t then
      if let some (other, p) ← rangeRead h a i then
        let (en', added) := addEq en t other p
        en := en'
        changed := changed || added
    -- `set(a, i, v)[j]`
    if let some (h, x, j) := asGet s.hs t then
      let some (h', a, i, v) := asSet [h] x | continue
      unless h'.g == h.g do continue
      unless (← wtIs a (.data h.d)) && (← wtIs i (.bv 64)) && (← wtIs v h.E) && (← wtIs j (.bv 64)) do
        continue
      let (en1, ii) := addTerm en i
      let (en1, ij) := addTerm en1 j
      en := en1
      let mut eqIdx := en.e.same ii ij
      if !eqIdx then
        -- words: the solver, from the hypotheses
        if let some p ← solver (Tm.eq i j) then
          let (en2, c) := addEq en i j p
          en := { en2 with e := en2.e.closeCongr }
          changed := changed || c
          eqIdx := true
      if eqIdx then
        let some pg ← defG (h.get a i) | continue
        let some pa ← defG a | continue
        let some pi ← defG i | continue
        let some pv ← defG v | continue
        let lhs := h.get (h.set a i v) i
        let (en2, _) := addEq en lhs v (.arr h .rowSame [a, i, v] [pa, pi, pv] [pg])
        en := { en2 with done := t :: en2.done }
        changed := true
      else
        let ne := wordNe i j
        if let some pne ← solver ne then
          let some pgi ← defG (h.get a i) | continue
          let some pgj ← defG (h.get a j) | continue
          let some pa ← defG a | continue
          let some pi ← defG i | continue
          let some pj ← defG j | continue
          let some pv ← defG v | continue
          let (en2, _) := addEq en t (h.get a j)
            (.arr h .rowOther [a, i, j, v] [pa, pi, pj, pv] [pgi, pgj, pne])
          en := { en2 with done := t :: en2.done }
          changed := true
        else if !en.undecided.contains (i, j) then
          en := { en with undecided := en.undecided ++ [(i, j)] }
    -- `len(set(a, i, v))`
    if let some (h, x) := asLen s.hs t then
      let some (_, a, i, v) := asSet [h] x | continue
      let some pl ← lenSetP h a i v 3 | continue
      let (en2, _) := addEq en t (h.len a) pl
      en := { en2 with done := t :: en2.done }
      changed := true
  return (en, changed)

/-- The e-graph of the goal: its terms, its hypotheses' equations, closed under congruence and
the array theory. -/
partial def build : GM Eng := do
  let s ← get
  let mut en : Eng := {}
  for t in s.g.claim :: s.g.hyps do
    for u in subterms t do
      en := (addTerm en u).1
  for (hyp, k) in s.g.hyps.zipIdx do
    match hyp with
    | .op2 .eq a b => en := (addEq en a b (.hyp k)).1
    | .op2 (.cmp .eq) a b =>
      if let some p ← solver (Tm.eq a b) then en := (addEq en a b p).1
    | _ => pure ()
  en := { en with e := en.e.closeCongr }
  for _ in [0:8] do
    let (en', c) ← arrRound en
    en := { en' with e := en'.e.closeCongr }
    if !c then break
  return en

/-- The claim with each subterm replaced by its class representative (largest first), and a
function that turns a proof of the new claim into one of the old. -/
partial def toReps (en : Eng) : GM (Tm × (Proof → Proof)) := do
  let s ← get
  let mut c := s.g.claim
  let mut wraps : List (Proof → Proof) := []
  for _ in [0:32] do
    let cands := (subterms c).filter fun u =>
      match en.e.find? u with
      | some i => en.e.rep i != u
      | none => false
    let some u := (cands.toArray.qsort (fun a b => a.size > b.size)).toList.head? | break
    let some i := en.e.find? u | break
    let r := en.e.rep i
    let some j := en.e.find? r | break
    let some peq ← explain en i j | break
    let y := freshFor [c, r] s.g
    let P := replaceT u (.var y) c
    wraps := wraps ++ [fun pb => Proof.rw false P y u r peq pb]
    c := P.subst1 y r
  return (c, fun p => wraps.foldr (fun w acc => w acc) p)

/-- Close a claim (over the representatives) by reflexivity, a hypothesis or the solver; the
array reads it contains are first shown to evaluate (as hypotheses), for the solver. -/
partial def closeClaim (c : Tm) : GM (Option Proof) := do
  let s ← get
  if c == .tt then return some (.eval 0)
  if let some i := s.g.hyps.idxOf? c then return some (.hyp i)
  if let .op2 .eq a b := c then
    if a == b then if let some p ← defG a then return some p
  -- the calls of the claim (array reads, lengths) evaluate: hypotheses `t == t`
  let mut g := { s.g with claim := c }
  let mut cuts : List (Tm × Proof) := []
  for u in subterms c do
    if let .call .. := u then
      if (defP s.cx g u).isNone then
        if let some p ← defG u then
          cuts := cuts ++ [(Tm.defined u, p)]
          g := { g with hyps := g.hyps ++ [Tm.defined u] }
  let some p ← bvMemo s.cx g | return none
  return some (cuts.foldr (fun (h, ph) acc => Proof.cut h ph acc) p)

/-- `grind` on the current goal, splitting on undecided index comparisons up to `depth`. -/
partial def grindGoal (depth : Nat) : GM Proof := do
  -- an equation of two chains of writes over one array: extensionality first
  if let some p ← extStep depth then return p
  let st ← get
  if let some p ← closeRange st.g.claim then return p
  let en ← build
  let s ← get
  -- contradictory hypotheses: `!(a == b)` with `a`, `b` in one class
  for (hyp, k) in s.g.hyps.zipIdx do
    if let .op1 .bnot e := hyp then
      if let some (a, b) := eqSides e then
        if let (some ia, some ib) := (en.e.find? a, en.e.find? b) then
          if en.e.same ia ib then
            let saved ← get
            set { saved with g := { saved.g with claim := e } }
            let (c', wrap) ← toReps en
            let pe? ← closeClaim c'
            set saved
            if let some pe := pe? then
              let n := s.g.hyps.length
              let y := freshFor [e] s.g
              return .cut e (wrap pe)
                (.absurd (.norm (Tm.bnot .tt) (.rwBool true true (Tm.bnot (.var y)) y e (.hyp n) (.hyp k))))
  let (c', wrap) ← toReps en
  if c' != s.g.claim then
    if let some p ← closeRange c' then return wrap p
  if let some p ← closeClaim c' then return wrap p
  -- split on an index comparison nothing decided
  if depth > 0 then
    for (i, j) in en.undecided do
      let b := Tm.op2 (.cmp .eq) i j
      if s.g.hyps.contains b || s.g.hyps.contains b.bnot then continue
      let some pd ← liftM (boolPE s.cx s.g b) | continue
      let saved ← get
      set { saved with g := { saved.g with hyps := saved.g.hyps ++ [b] }, defs := [] }
      let pt ← grindGoal (depth - 1)
      set { saved with g := { saved.g with hyps := saved.g.hyps ++ [b.bnot] }, defs := [] }
      let pf ← grindGoal (depth - 1)
      set saved
      return .cases b pd pt pf
  throw s!"grind: no congruence, array law or index split closes the goal\n{s.g.show s.cx}"
where
  liftM {α} (x : EM α) : GM α := StateT.lift x
  /-- `ext` when the claim is `a == b` for writes over one array, then `grind` at the index. -/
  extStep (depth : Nat) : GM (Option Proof) := do
    let s ← get
    let .op2 .eq a b := s.g.claim | return none
    if a == b then return none
    let some (.data d) := wt s.cx.S s.g.tys a | return none
    let some h := s.hs.find? (·.d == d) | return none
    if setBase h.s a != setBase h.s b then return none
    let some pa ← defG a 6 | return none
    let some pb ← defG b 6 | return none
    let n := s.g.tys.length
    let saved ← get
    let g0 := saved.g
    let g' : G := { g0 with tys := g0.tys ++ [Ty.bv 64], names := g0.names ++ ["z"] }
    let g' : G := { g' with hyps := g0.hyps ++ [extElemHyp h a n], claim := extElemClaim h a b n }
    set { saved with g := g', defs := [] }
    let pel ← grindGoal (depth + 2)
    set saved
    return some (.ext h pa pb pel)

/-- The engine on a goal (`none` when it does not close it). -/
def grindClose (cx : Cx) (g : G) : EM (Option Proof) := do
  let hs := arrHs cx
  try
    let p ← (grindGoal 3).run' { cx, hs, g }
    return some p
  catch _ => return none

/-- The array reads, writes and lengths of the claim that the array laws show evaluate but
`defP` does not see (largest first): with them as hypotheses, `simp` treats them as values. -/
def newDefs (cx : Cx) (g : G) : EM (List (Tm × Proof)) := do
  let hs := arrHs cx
  let cands := (subterms g.claim).filter fun u =>
    (asGet hs u).isSome || (asSet hs u).isSome || (asLen hs u).isSome
  let cands := (cands.eraseDups.toArray.qsort (fun a b => a.size > b.size)).toList
  let mut out : List (Tm × Proof) := []
  let mut st : St := { cx, hs, g }
  for u in cands do
    if (defP cx g u).isSome then continue
    let (p?, st') ← (defG u 6).run st
    st := st'
    if let some p := p? then out := out ++ [(u, p)]
  return out

/-- A claim `simp` has taken apart: no `if`, no sequencing pair left, and no call but of the
array functions and of recursive functions (the others `simp` unfolds first). -/
partial def ready (cx : Cx) (c : Tm) : Bool :=
  let hs := arrHs cx
  let rs := rangeFns cx
  (iteConds c).isEmpty && (subterms c).all fun u => match u with
    | .op1 .fst (.op2 .pair ..) | .op1 .snd (.op2 .pair ..) => false
    | .call f _ => hs.any (fun h => h.g == f || h.s == f || h.l == f) || rs.contains f || cx.recFns.contains f
    | _ => true

mutual
/-- `simp` in `grind` mode: the array functions opaque, the hook below at every goal. -/
partial def grindSimp (cx : Cx) (final : G → EM (Option Proof)) (g : G) : EM Proof := do
  let arrFns := rangeFns cx ++ (arrHs cx).flatMap (fun h => [h.g, h.s, h.l])
  let cx' := { cx with keepOpaque := cx.keepOpaque ++ arrFns, closeHook := grindStep cx final }
  -- the automatic lemmas about the array functions: the kernel's array laws replace them
  let arrLemma (n : String) : Bool :=
    (n.startsWith "$get" || n.startsWith "$set") && (n.splitOn ".inbounds").length > 1
  -- (kept in place, as `true`: the kernel numbers the lemmas)
  let lemmas := g.lemmas.map fun (n, L) =>
    if arrLemma n then (n, ({ tys := [], claim := .tt } : Law)) else (n, L)
  simp cx' [] { g with lemmas }

/-- At a goal of `simp` in `grind` mode: first the definedness facts of the array calls (then
`simp` again), then the closing step `final` on a claim without `if`s. -/
partial def grindStep (cx : Cx) (final : G → EM (Option Proof)) (g : G) : EM (Option Proof) := do
  if let some r := cx.grindSteps then
    let n ← r.modifyGet fun n => (n, n + 1)
    if n ≥ cx.grindLimit then
      throw s!"grind: no proof within {cx.grindLimit} goals\n{g.show cx}"
  if let some (u, p) := (← newDefs cx g).head? then
    let g' := { g with hyps := g.hyps ++ [Tm.defined u] }
    return some (.cut (Tm.defined u) p (← grindSimp cx final g'))
  if !ready cx g.claim then return none
  if (asRange cx (arrHs cx) g.claim).isSome then
    if let some p ← final g then return some p
  -- `!!e` among the hypotheses: `e` (by cases on `e`: when false, `!!e` is `false`)
  for (hyp, k) in g.hyps.zipIdx do
    if let .op1 .bnot (.op1 .bnot e) := hyp then
      if g.hyps.contains e then continue
      let some pd ← boolPE cx g e | continue
      let n := g.hyps.length
      let y := freshFor [hyp] g
      let pe : Proof := .cases e pd (.hyp n)
        (.absurd (.norm (Tm.bnot .tt) (.rwBool true true (Tm.bnot (.var y)) y e.bnot (.hyp n) (.hyp k))))
      return some (.cut e pe (← grindSimp cx final { g with hyps := g.hyps ++ [e] }))
  -- a known condition inside a hypothesis (under a `!`, where `simp` does not look): its value
  for (hyp, k) in g.hyps.zipIdx do
    for c in iteConds hyp do
      if isLit c then continue
      let known : Option (Bool × Nat) := match g.hyps.idxOf? c with
        | some j => some (true, j)
        | none => (g.hyps.idxOf? c.bnot).map (false, ·)
      let some (val, j) := known | continue
      let y := freshFor [hyp] g
      let P := replaceT c (.var y) hyp
      let raw := P.subst1 y (.lit (.bool val))
      let t := raw.norm
      if t.norm != t || g.hyps.contains t || t == .tt then continue
      return some (.cut t (.norm raw (.rwBool true val P y c (.hyp j) (.hyp k)))
        (← grindSimp cx final { g with hyps := g.hyps ++ [t] }))
  -- a hypothesis built of `if`s (a negated disjunction, `!(!a || !b)`): split on a condition
  -- nothing decides, so that `simp` reduces the hypothesis to its parts
  for hyp in g.hyps do
    for b in iteConds hyp do
      if isLit b || g.hyps.contains b || g.hyps.contains b.bnot then continue
      if b.bnot.norm != b.bnot && g.hyps.contains b.bnot.norm then continue
      let some pd ← boolPE cx g b | continue
      let pt ← grindSimp cx final { g with hyps := g.hyps ++ [b] }
      let pf ← grindSimp cx final { g with hyps := g.hyps ++ [b.bnot] }
      return some (.cases b pd pt pf)
  final g
end

/-- `grind`: `simp`'s splitting and normalization, with the array functions kept opaque and the
engine above as its closing step. -/
def grind (cx : Cx) (g : G) : EM Proof := do
  let cx ← if cx.memo.isSome then pure cx else do
    let r ← IO.mkRef ({} : Std.HashMap String (Option Proof))
    pure { cx with memo := some r, grindSteps := some (← IO.mkRef 0) }
  if let some p ← grindClose cx g then return p
  try grindSimp cx (grindClose cx) g
  catch e => throw s!"grind: {e}"

/-- Plain `simp` also tries checked framing when the goal or its context
mentions a range. Ordinary array goals keep their existing search. -/
def frameStep (cx : Cx) (g : G) : EM (Option Proof) := do
  let fs := rangeFns cx
  if fs.isEmpty || !ready cx g.claim then return none
  let hs := arrHs cx
  let isFrame (t : Tm) := (asRange cx hs t).isSome
  if !isFrame g.claim && !(g.hyps.any isFrame &&
      (subterms g.claim).any (fun t => (asGet hs t).isSome)) then return none
  grindClose cx g

/-! ## `ext` -/

/-- `ext`: `a == b` for two chains of writes over one array becomes `a[z] == b[z]`. -/
def extAt (cx : Cx) (g : G) (k : G → EM Proof) : EM Proof := do
  let hs := arrHs cx
  let some (a, b) := (match g.claim with
    | .op2 .eq a b => some (a, b)
    | _ => none) | throw s!"ext: the goal is not an equation of arrays\n{g.show cx}"
  let some (.data d) := wt cx.S g.tys a | throw "ext: the sides are not arrays"
  let some h := hs.find? (·.d == d) | throw "ext: no array functions for this element type"
  if setBase h.s a != setBase h.s b then
    throw "ext: the two sides are not writes over the same array"
  let st : St := { cx, hs, g }
  let (pa?, st) ← (defG a 6).run st
  let (pb?, _) ← (defG b 6).run st
  let some pa := pa? | throw s!"ext: cannot show that the left side evaluates\n{g.show cx}"
  let some pb := pb? | throw s!"ext: cannot show that the right side evaluates\n{g.show cx}"
  let n := g.tys.length
  let g' : G := { g with
    tys := g.tys ++ [.bv 64], names := g.names ++ ["z"],
    hyps := g.hyps ++ [extElemHyp h a n], claim := extElemClaim h a b n }
  return .ext h pa pb (← k g')

/-- `ext`, then the rest of the script (`grind` when nothing follows). The claim is first split
by `simp` in `grind` mode (implications, conjunctions, `if`s, sequencing) down to the equation
of arrays. -/
def ext (cx : Cx) (g : G) (k : G → EM Proof) : EM Proof := do
  let cx ← if cx.memo.isSome then pure cx else do
    let r ← IO.mkRef ({} : Std.HashMap String (Option Proof))
    pure { cx with memo := some r, grindSteps := some (← IO.mkRef 0) }
  let isArrEq (g : G) : Bool := match g.claim with
    | .op2 .eq a _ => match wt cx.S g.tys a with
      | some (.data d) => (arrHs cx).any (·.d == d)
      | _ => false
    | _ => false
  if isArrEq g then return ← extAt cx g k
  let final (g : G) : EM (Option Proof) := do
    if !isArrEq g then return none
    try return some (← extAt cx g k) catch _ => return none
  try grindSimp cx final g
  catch e => throw s!"ext: {e}"

end Clever.Proof.Tactic.Grind
