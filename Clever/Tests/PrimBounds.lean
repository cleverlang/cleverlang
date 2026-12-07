import Clever.Prim

/-!
# `Prim.resultMax` against the reference semantics

The optimizer's intervals, the linear engine's atom axioms and the translation validator
all take `Prim.resultMax` as true of every result (a primitive's result is otherwise only
bounded by its type). This file checks it against `Prim.eval` on the inputs where the bound
is reached and around them: `ctz` / `clz` on 0, every power of two and its neighbours at
every width; `compressLanes` on every 16-bit mask with upper bits set or clear; `laneMask`
on every vector shape with all lanes set, none, and each lane alone. Run by tests/run.sh
(`lake env lean Clever/Tests/PrimBounds.lean`); a failing `#guard` fails the section.
-/

open Clever

namespace PrimBoundsTest

/-- Is every result of `p` on `args` within `p.resultMax`? -/
def within (p : Prim) (args : List PVal) : Bool :=
  (p.eval args).zipIdx.all fun (r, k) => match p.resultMax k, r with
    | some m, .bv _ n => n ≤ m
    | some _, _ => false
    | none, _ => true

def widths : List Flow.W := [.w8, .w16, .w32, .w64]

def samples (w : Flow.W) : List Nat :=
  [0, w.mask] ++ (List.range w.bits).flatMap fun i => [2 ^ i, 2 ^ i - 1, 2 ^ i + 1].map (· % w.modulus)

#guard widths.all fun w => (samples w).all fun x =>
  within (.scalar (.ctz w)) [.bv w x] && within (.scalar (.clz w)) [.bv w x]
-- the bound is reached: ctz 0 and clz 0 are the width
#guard widths.all fun w =>
  ScalarPrim.eval (.ctz w) [.bv w 0] == [.bv w w.bits] && (Prim.scalar (.ctz w)).resultMax 0 == some w.bits

def vec16 : PVal := .vec .w8 ((Array.range 16).map (· + 1))

#guard (List.range 65536).all fun m =>
  within (.vec (.compress 16)) [vec16, .bv .w64 m] &&
  within (.vec (.compress 16)) [vec16, .bv .w64 (m + 0xFFFF_0000)]
#guard ((VecPrim.eval (.compress 16) [vec16, .bv .w64 0xFFFF])[1]?).isEqSome (.bv .w64 16)

#guard ([(.w16, 8), (.w32, 4)] : List (Flow.W × Nat)).all fun (l, n) =>
  let p := Prim.vec (.compressWide l n)
  let v := PVal.vec l (Array.range n)
  p.resultMax 1 == some n && (List.range (2 ^ n)).all fun m =>
    within p [v, .bv .w64 (m + 0xFFFF_0000)]

def shapes : List (Flow.W × Nat) :=
  [(.w8, 16), (.w8, 32), (.w8, 48), (.w8, 64), (.w16, 8), (.w16, 16), (.w16, 32), (.w32, 4),
   (.w32, 8), (.w32, 16), (.w64, 2), (.w64, 4), (.w64, 8)]

#guard shapes.all fun (l, n) =>
  let all := PVal.vec l (Array.replicate n l.mask)
  let none := PVal.vec l (Array.replicate n 0)
  within (.vec (.reduce .mask l n)) [all] && within (.vec (.reduce .mask l n)) [none] &&
  (List.range n).all fun i =>
    within (.vec (.reduce .mask l n)) [.vec l ((Array.replicate n 0).set! i l.mask)]
-- the bound is reached: every lane set
#guard shapes.all fun (l, n) =>
  VecPrim.eval (.reduce .mask l n) [.vec l (Array.replicate n l.mask)] == [.bv .w64 (2 ^ n - 1)]

end PrimBoundsTest
