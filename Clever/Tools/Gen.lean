import Clever.Core.Walk

/-!
# Clever.Tools.Gen — inputs for the law tools (SPEC-v1 §11.1)

`clever test`, `clever spec-mutate` and `clever equiv` all run code on the same kind of
inputs:

1. **Edge values.** For an integer of width `w`: `0, 1, 2, 2^w-1, 2^w-2, 2^(w-1),
   2^(w-1) ± 1`, plus `c-1, c, c+1` for every integer literal and scalar constant `c` of the
   file that fits. First every combination of edge values across the parameters, capped at
   256 (sampled beyond that).
2. **Random values** from a seeded xorshift generator: each integer is an edge value with
   probability 1/4, a value below 16 with probability 1/8, and uniform otherwise. Arrays and
   records are filled per element; a slice gets a length in 0..64.

Everything is a pure function of the seed, so a reported seed reproduces a run exactly.
Counterexamples are shrunk per scalar: 0 first, then halving; slices are also shortened.

Owner: tooling.
-/

namespace Clever.Tools

open Clever.Core (Ty Value Width RecordEnv)

/-- xorshift64* (Vigna). The state is never zero. -/
structure Rng where
  s : UInt64
  deriving Inhabited

namespace Rng

/-- A generator for `seed` (one splitmix64 step, so that small seeds differ in every bit). -/
def ofSeed (seed : Nat) : Rng :=
  let z : UInt64 := seed.toUInt64 + 0x9E3779B97F4A7C15
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  let z := z ^^^ (z >>> 31)
  ⟨if z == 0 then 0x9E3779B97F4A7C15 else z⟩

def next (r : Rng) : UInt64 × Rng :=
  let x := r.s
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  let x := x ^^^ (x <<< 17)
  (x * 0x2545F4914F6CDD1D, ⟨x⟩)

end Rng

abbrev GenM := StateM Rng

def rand64 : GenM Nat := do
  let (x, r) := (← get).next
  set r
  pure x.toNat

/-- A value below `n` (`n > 0`); the modulo bias is irrelevant here. -/
def randBelow (n : Nat) : GenM Nat := do
  pure ((← rand64) % (if n == 0 then 1 else n))

/-- A uniform value of `bits` bits. -/
def randBits (bits : Nat) : GenM Nat := do
  let mut acc := 0
  for _ in [0:(bits + 63) / 64] do
    acc := (acc <<< 64) + (← rand64)
  pure (acc % (1 <<< bits))

/-- What the generator knows about a program: its record layouts and its edge values. -/
structure GenEnv where
  env  : RecordEnv
  /-- Interesting numbers of the file (`Program.interestingNats`), capped. -/
  nats : List Nat
  /-- Generate `Map<K, V>` and `Set<K>` (SPEC-v3 §7.2): as their entries (`mapEntries`), which
  only `clever test` turns into maps (`Harness.materialize`, by the program's own `set`), so
  the other tools, which see the erased `Bytes`, leave it off. -/
  maps : Bool := false

def GenEnv.ofProgram (p : Core.Program) : GenEnv :=
  { env := p.recordEnv, nats := p.interestingNats.take 96 }

/-- Edge values of width `w`, the most telling first. -/
def GenEnv.edges (g : GenEnv) (w : Width) : Array Nat :=
  let m := w.modulus
  let base := [0, 1, m - 1, 2, m - 2, m / 2, m / 2 - 1, m / 2 + 1]
  let lits := g.nats.flatMap fun c => (if c > 0 then [c - 1] else []) ++ [c, c + 1]
  ((base ++ lits).filter (· < m)).eraseDups.toArray

/-- Float edge values (SPEC-v3 §5.7): ±0, ±1, ±∞, a NaN, the extreme normals and subnormals. -/
def floatEdges (w : Width) : Array Nat :=
  if w == .w32 then
    #[0, 0x80000000, 0x3f800000, 0xbf800000, 0x7f800000, 0xff800000, 0x7fc00000, 0x7f7fffff,
      0x00800000, 0x007fffff, 1, 0x80000001]
  else
    #[0, 0x8000000000000000, 0x3ff0000000000000, 0xbff0000000000000, 0x7ff0000000000000,
      0xfff0000000000000, 0x7ff8000000000000, 0x7fefffffffffffff, 0x0010000000000000,
      0x000fffffffffffff, 1, 0x8000000000000001]

/-- The variant name of a generated map or set: `.variant (std$Map [K, V]) mapEntries [keys, values]`
(a set: `[keys]`), its keys distinct; `Harness.materialize` inserts them in order. -/
def mapEntries : String := "map$entries"

/-- Can a map or set key of this type be generated (`Elab.mapTy`'s keys)? -/
def mapKeyOk : Ty → Bool
  | .bool | .uint .w8 | .uint .w16 | .uint .w32 | .uint .w64 | .buf (.uint .w8) | .str => true
  | _ => false

/-- Can a map value of this type be generated (one a map holds inline, `MapGen.sizeOf?`)? -/
def mapValueOk : Ty → Bool
  | .bool | .uint .w8 | .uint .w16 | .uint .w32 | .uint .w64 => true
  | _ => false

/-- Does a value of the type hold heap values (a buffer, a string, a map)? -/
partial def GenEnv.holdsHeap (g : GenEnv) (seen : List String) : Ty → Bool
  | .buf _ | .str | .adt "std$Map" _ | .adt "std$Set" _ => true
  | .array e _ | .slice e => g.holdsHeap seen e
  | .record r => !seen.contains r &&
      (((g.env.find? r).map (·.fields.any (g.holdsHeap (r :: seen) ·.ty))).getD false)
  | t@(.adt n _) => !seen.contains n && match g.env.enumDef? t with
    | some d => d.variants.any (·.fields.any (g.holdsHeap (n :: seen) ·.ty))
    | none => false
  | _ => false

/-- Can the tools make a value of this type? (`Vec` and tuples never are parameters.) A sum
type (SPEC-v3 §1: an enum, `Option`, `Result`) can when every variant's fields can; a
recursive one is generated with a depth bound (`randomD`). -/
partial def GenEnv.canGenIn (g : GenEnv) (seen : List String) : Ty → Bool
  | .bool | .uint _ | .sint _ | .float _ _ | .unit => true
  | .array e _ | .slice e => g.canGenIn seen e
  -- a map or set (SPEC-v3 §7.2): its entries, when `maps` is on
  -- (only a parameter's own, or in an array or buffer: a record holding a map cannot be passed
  -- by the host yet; values: the scalars a map holds inline, not a wide map's, SPEC-v3 §2.13)
  | .adt "std$Map" [k, v] => g.maps && seen.isEmpty && mapKeyOk k && mapValueOk v
  | .adt "std$Set" [k] => g.maps && seen.isEmpty && mapKeyOk k
  | .record r => match g.env.find? r with
    | some d => !seen.contains r && d.fields.all (g.canGenIn (r :: seen) ·.ty)
    | none => false
  -- a recursive enum (SPEC-v3 §1.7 D4) is generated with a size bound: its recursive
  -- occurrences are fine when some variant has no boxed field (a recursive enum has one)
  | t@(.adt n _) => match g.env.enumDef? t with
    | some d => seen.contains n ||
        d.variants.all fun v => v.fields.all (g.canGenIn (n :: seen) ·.ty)
    | none => false
  | .vec .. | .tuple _ | .tvar _ => false
  -- a buffer of scalars and a string (SPEC-v3 §2.2): generated like a slice (not of elements
  -- holding heap values: the host cannot pass one of those yet, `Interp.encodeH`)
  | .buf e => g.canGenIn seen e && !g.holdsHeap [] e
  | .str => true
  | .rawPtr => false

def GenEnv.canGen (g : GenEnv) (t : Ty) : Bool := g.canGenIn [] t

/-- The UTF-8 encoding of the scalar value `c`. -/
def utf8Of (c : Nat) : Array Nat :=
  if c < 0x80 then #[c]
  else if c < 0x800 then #[0xC0 + c / 64, 0x80 + c % 64]
  else if c < 0x10000 then #[0xE0 + c / 4096, 0x80 + c / 64 % 64, 0x80 + c % 64]
  else #[0xF0 + c / 262144, 0x80 + c / 4096 % 64, 0x80 + c / 64 % 64, 0x80 + c % 64]

/-- A random value of type `t`, at most `depth` nested values of a sum type deep: at depth 0
an enum takes a variant without a boxed field (SPEC-v3 §1.7 D4), so a recursive enum ends. -/
partial def GenEnv.randomD (g : GenEnv) (depth : Nat) : Ty → GenM Value
  | .bool => do pure (.bool ((← randBelow 2) == 1))
  | .uint w => do
    let k ← randBelow 8
    if k < 2 then
      let es := g.edges w
      pure (.uint w es[(← randBelow es.size)]!)
    else if k == 2 then pure (.uint w ((← randBelow 16) % w.modulus))
    else pure (.uint w (← randBits w.bits))
  | .sint w => do
    -- the same bit patterns: the edges include MIN, MIN+1, -2, -1, 0, 1, 2, MAX
    match ← g.randomD depth (.uint w) with
    | .uint _ n => pure (.sint w n)
    | v => pure v
  | .float w _ => do
    -- the special values half of the time, else any bit pattern
    let es := floatEdges w
    if (← randBelow 2) == 0 then pure (.float w es[(← randBelow es.size)]!)
    else pure (.float w (← randBits w.bits))
  | .unit => pure .unit
  | .array e n => do
    let mut xs := #[]
    for _ in [0:n] do xs := xs.push (← g.randomD depth e)
    pure (.array e xs.toList)
  | .slice e => do
    let n ← randBelow 65
    let mut xs := #[]
    for _ in [0:n] do xs := xs.push (← g.randomD depth e)
    pure (.slice e xs.toList)
  | .record r => do
    let fs := ((g.env.find? r).map (·.fields)).getD []
    let mut xs := #[]
    for f in fs do xs := xs.push (← g.randomD depth f.ty)
    pure (.record r xs.toList)
  | t@(.adt "std$Map" [k, v]) => do
    let ks ← randomKeys depth k
    let mut vs := #[]
    for _ in ks do vs := vs.push (← g.randomD depth v)
    pure (.variant t mapEntries [.buf k ks, .buf v vs.toList])
  | t@(.adt "std$Set" [k]) => do
    pure (.variant t mapEntries [.buf k (← randomKeys depth k)])
  | t@(.adt ..) => do
    match g.env.enumDef? t with
    | some d =>
      if d.variants.isEmpty then return .unit
      let flat := d.variants.filter fun v => !v.fields.any (·.boxed)
      let vs := if depth == 0 && !flat.isEmpty then flat else d.variants
      let v := vs[(← randBelow vs.length)]!
      let mut xs := #[]
      for f in v.fields do xs := xs.push (← g.randomD (depth - 1) f.ty)
      pure (.variant t v.name xs.toList)
    | none => pure .unit
  | .vec .. | .tuple _ | .tvar _ => pure .unit
  | .buf e => do
    -- short most of the time: a length in 0..16, and 0..64 one time in four
    let n ← if (← randBelow 4) == 0 then randBelow 65 else randBelow 17
    let mut xs := #[]
    for _ in [0:n] do xs := xs.push (← g.randomD depth e)
    pure (.buf e xs.toList)
  | .str => do
    -- valid UTF-8: ASCII mostly, and one- to four-byte scalar values
    let n ← randBelow 17
    let mut bs : Array Nat := #[]
    for _ in [0:n] do
      let k ← randBelow 8
      let c ← if k < 5 then randBelow 128
        else if k == 5 then do pure (0x80 + (← randBelow 0x780))
        else if k == 6 then do
          let c := 0x800 + (← randBelow 0xF800)
          pure (if c >= 0xD800 && c < 0xE000 then 0xE000 else c)
        else do pure (0x10000 + (← randBelow 0x100000))
      bs := bs ++ utf8Of c
    pure (.str bs.toList)
  | .rawPtr => pure (.uint .w64 0)
where
  /-- Distinct keys of a map or set: 0..16 drawn, one time in four 0..80 (beyond the 32 keys
  of a node, so the tree has internal nodes), repeats dropped. -/
  randomKeys (depth : Nat) (k : Ty) : GenM (List Value) := do
    let n ← if (← randBelow 4) == 0 then randBelow 81 else randBelow 17
    let mut ks : Array Value := #[]
    for _ in [0:n] do
      let x ← g.randomD depth k
      unless ks.contains x do ks := ks.push x
    pure ks.toList

/-- Does a value of type `t` hold a recursive enum (a variant with a boxed field)? -/
partial def GenEnv.holdsBoxed (g : GenEnv) (seen : List String) : Ty → Bool
  | .array e _ | .slice e | .buf e => g.holdsBoxed seen e
  | .record r => !seen.contains r &&
      (((g.env.find? r).map (·.fields.any (g.holdsBoxed (r :: seen) ·.ty))).getD false)
  | t@(.adt n _) => !seen.contains n && match g.env.enumDef? t with
    | some d => d.variants.any fun v =>
        v.fields.any fun f => f.boxed || g.holdsBoxed (n :: seen) f.ty
    | none => false
  | _ => false

/-- A random value of type `t` (a recursive enum at most 0..6 deep). The depth is drawn only
for a type holding a recursive enum, so every other type's values are what they were. -/
def GenEnv.random (g : GenEnv) (t : Ty) : GenM Value := do
  if g.holdsBoxed [] t then g.randomD (← randBelow 7) t else g.randomD 0 t

/-- `edgeCands` with a depth bound on nested sum types (a recursive enum's boxed fields at
depth 0 are left out: such a variant is not a candidate there). -/
partial def GenEnv.edgeCandsD (g : GenEnv) (depth : Nat) : Ty → Array Value
  | .bool => #[.bool false, .bool true]
  | .uint w => (g.edges w).map (.uint w ·)
  | .sint w => (g.edges w).map (.sint w ·)
  | .float w _ => (floatEdges w).map (.float w ·)
  | .unit => #[.unit]
  | .array e n => ((g.edgeCandsD depth e).extract 0 3).map fun v => .array e (List.replicate n v)
  | .slice e =>
    let cs := (g.edgeCandsD depth e).extract 0 3
    #[.slice e []] ++ cs.map (fun v => .slice e [v]) ++ cs.map (fun v => .slice e (List.replicate 64 v))
  | .record r =>
    let fs := ((g.env.find? r).map (·.fields)).getD []
    let cs := fs.map fun f => g.edgeCandsD depth f.ty
    (Array.range 3).map fun i => .record r (cs.map fun c => c[i % (max c.size 1)]!)
  -- a map or set: empty, one entry, and the first distinct edge keys (with the first value)
  | t@(.adt "std$Map" [k, v]) =>
    let ks := ((g.edgeCandsD depth k).toList.eraseDups).take 4
    match (g.edgeCandsD depth v)[0]? with
    | some x =>
      #[.variant t mapEntries [.buf k [], .buf v []],
        .variant t mapEntries [.buf k (ks.take 1), .buf v ((ks.take 1).map fun _ => x)],
        .variant t mapEntries [.buf k ks, .buf v (ks.map fun _ => x)]]
    | none => #[]
  | t@(.adt "std$Set" [k]) =>
    let ks := ((g.edgeCandsD depth k).toList.eraseDups).take 4
    #[.variant t mapEntries [.buf k []], .variant t mapEntries [.buf k (ks.take 1)],
      .variant t mapEntries [.buf k ks]]
  -- a sum type: each variant once, its fields at their first edge candidate
  | t@(.adt ..) => match g.env.enumDef? t with
    | some d => d.variants.toArray.filterMap fun v =>
        if depth == 0 && v.fields.any (·.boxed) then none else
        let cs := v.fields.map fun f => (g.edgeCandsD (depth - 1) f.ty)[0]?
        if cs.all (·.isSome) then some (.variant t v.name (cs.filterMap id)) else none
    | none => #[]
  -- a buffer: empty, one element, and 64 of them, at the elements' first edges
  | .buf e =>
    let cs := (g.edgeCandsD depth e).extract 0 3
    #[.buf e []] ++ cs.map (fun v => .buf e [v]) ++ cs.map (fun v => .buf e (List.replicate 64 v))
  | .str => #[.str [], .str [0x61], .str [0xE2, 0x82, 0xAC], .str [0xF0, 0x9F, 0x98, 0x80]]
  | .vec .. | .tuple _ | .tvar _ | .rawPtr => #[]

/-- Edge candidates of type `t`: every edge value of a scalar; for an aggregate the three
uniform fills `0`, `1`, `max`; for a slice also the empty one. -/
def GenEnv.edgeCands (g : GenEnv) (t : Ty) : Array Value := g.edgeCandsD 2 t

/-- The edge phase: every combination of candidates when there are at most `cap`, else `cap`
sampled combinations. -/
def GenEnv.edgeInputs (g : GenEnv) (tys : List Ty) (cap : Nat := 256) : GenM (List (List Value)) := do
  let cands := tys.map g.edgeCands
  if cands.any (·.isEmpty) then return []
  let total := cands.foldl (fun n c => n * c.size) 1
  if total ≤ cap then
    -- mixed-radix enumeration, the first parameter varying slowest
    pure <| (List.range total).map fun k =>
      (cands.foldr (fun c (acc : List Value × Nat) =>
        (c[acc.2 % c.size]! :: acc.1, acc.2 / c.size)) ([], k)).1
  else
    let mut out := #[]
    for _ in [0:cap] do
      let mut row := #[]
      for c in cands do row := row.push c[(← randBelow c.size)]!
      out := out.push row.toList
    pure out.toList

/-- All inputs of a run: the edge phase, then `n` random inputs. -/
def GenEnv.inputs (g : GenEnv) (tys : List Ty) (n : Nat) (seed : Nat) : List (List Value) :=
  (do
    let edge ← g.edgeInputs tys
    let mut out := edge.toArray
    for _ in [0:n] do
      let mut row := #[]
      for t in tys do row := row.push (← g.random t)
      out := out.push row.toList
    pure out.toList : GenM _).run' (Rng.ofSeed seed)

/-! ## Shrinking -/

/-- The scalars of a value, in order. -/
partial def leaves : Value → List Nat
  | .bool b => [if b then 1 else 0]
  | .uint _ n | .sint _ n | .float _ n => [n]
  | .unit => []
  | .array _ xs | .slice _ xs | .tuple xs | .record _ xs | .variant _ _ xs | .buf _ xs => xs.flatMap leaves
  | .str _ => []

/-- Replace the scalars of a value, in order; returns the unused rest. -/
partial def rebuild : Value → List Nat → Value × List Nat
  | .bool b, ns => (.bool (ns.headD (if b then 1 else 0) != 0), ns.drop 1)
  | .uint w n, ns => (.uint w (ns.headD n), ns.drop 1)
  | .sint w n, ns => (.sint w (ns.headD n), ns.drop 1)
  | .float w n, ns => (.float w (ns.headD n), ns.drop 1)
  | .unit, ns => (.unit, ns)
  | .array e xs, ns => let (ys, r) := go xs ns; (.array e ys, r)
  | .slice e xs, ns => let (ys, r) := go xs ns; (.slice e ys, r)
  | .buf e xs, ns => let (ys, r) := go xs ns; (.buf e ys, r)
  | v@(.str _), ns => (v, ns)
  | .tuple xs, ns => let (ys, r) := go xs ns; (.tuple ys, r)
  | .record n xs, ns => let (ys, r) := go xs ns; (.record n ys, r)
  | .variant t v xs, ns => let (ys, r) := go xs ns; (.variant t v ys, r)
where
  go : List Value → List Nat → List Value × List Nat
    | [], ns => ([], ns)
    | x :: xs, ns =>
      let (y, r) := rebuild x ns
      let (ys, r) := go xs r
      (y :: ys, r)

private def setLeaves (args : List Value) (ns : List Nat) : List Value :=
  (args.foldl (fun (acc : List Value × List Nat) a =>
    let (v, r) := rebuild a acc.2
    (acc.1 ++ [v], r)) ([], ns)).1

/-- Shorten the slices and buffers among `args` while `bad` still holds: empty first, then halving. -/
private partial def shrinkSlices (bad : List Value → Bool) (args : List Value) : List Value :=
  (List.range args.length).foldl (fun args i =>
    -- the elements, a value with only the first `k`, and whether to step down one at a time
    -- after halving (a map's entries: a counterexample of the fewest entries)
    let parts? : Option (List Value × (Nat → Value) × Bool) := match args[i]! with
      | .buf e xs => some (xs, fun k => .buf e (xs.take k), false)
      | .slice e xs => some (xs, fun k => .slice e (xs.take k), false)
      -- a map or set: fewer entries
      | .variant t v (.buf ek ks :: rest) =>
        if v != mapEntries then none else
        some (ks, (fun k => .variant t v (.buf ek (ks.take k) :: rest.map fun
          | .buf e xs => .buf e (xs.take k)
          | x => x)), true)
      | _ => none
    match parts? with
    | some (xs, mk, step) =>
      let withLen (k : Nat) := args.set i (mk k)
      let rec go (k : Nat) (fuel : Nat) : Nat :=
        if fuel == 0 || k == 0 then k
        else if bad (withLen (k / 2)) then go (k / 2) (fuel - 1) else k
      let rec down (k : Nat) (fuel : Nat) : Nat :=
        if fuel == 0 || k == 0 then k
        else if bad (withLen (k - 1)) then down (k - 1) (fuel - 1) else k
      if xs.isEmpty then args
      else if bad (withLen 0) then withLen 0
      else
        let k := go xs.length 8
        withLen (if step then down k 64 else k)
    | none => args) args

/-- A generated map or set (`mapEntries`) with each key once, at its last value. -/
def dedupMap : Value → Value
  | .variant t v (.buf ek ks :: rest) =>
    if v != mapEntries then .variant t v (.buf ek ks :: rest) else
    let n := ks.length
    let keep := (List.range n).filter fun i => !(((ks.drop (i + 1)).contains ks[i]!))
    .variant t v (.buf ek (keep.map (ks[·]!)) :: rest.map fun
      | .buf e xs => .buf e (keep.filterMap (xs[·]?))
      | x => x)
  | x => x

/-- Shrink a failing input (SPEC-v1 §11.1): per scalar, 0 first, then halving, as long as
`bad` still holds. Bounded, and the result always satisfies `bad` if the input does. -/
partial def shrink (bad : List Value → Bool) (args : List Value) : List Value := Id.run do
  let mut args := shrinkSlices bad args
  for _ in [0:3] do
    let before := args
    let mut ns := (args.flatMap leaves).toArray
    -- very long inputs (big arrays) are shrunk only in their first scalars
    for i in [0:min ns.size 96] do
      if ns[i]! == 0 then continue
      let try0 := setLeaves args (ns.set! i 0).toList
      if bad try0 then
        ns := ns.set! i 0
        args := try0
      else
        let mut v := ns[i]!
        for _ in [0:130] do
          if v == 0 then break
          let cand := setLeaves args (ns.set! i (v / 2)).toList
          if bad cand then
            v := v / 2
            ns := ns.set! i v
            args := cand
          else break
    if args == before then break
  -- a map whose keys shrank onto each other: each key once (the last value, as `set` keeps
  -- it), then fewer entries again
  let d := args.map dedupMap
  if d != args && bad d then args := shrinkSlices bad d
  return args

end Clever.Tools
