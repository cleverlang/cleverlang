import Clever.Kernel.Rec.Sound

open Clever.Kernel.Rec
open Clever.Kernel.Rec.Arr (u64)

private def handles : ArrH := { d := 0, E := .bv 8, g := 0, s := 1, l := 2 }
private def sig : Sig := {
  datas := [[.unit, .pair (.bv 8) (.data 0)]]
  fns := [
    ⟨.pair (.data 0) (.bv 64), .bv 8, Arr.getBody 0 (.bv 8)⟩,
    ⟨.pair (.data 0) (.pair (.bv 64) (.bv 8)), .data 0, Arr.setBody 1 0⟩,
    ⟨.data 0, .bv 64, Arr.lenBody 2⟩,
    ⟨.pair (.data 0) (.pair (.data 0) (.pair (.bv 64) (.bv 64))), .bool, Frame.body 3⟩
  ]
}

private def a : Tm := .var 0
private def v : Tm := .bvLit 8 0
private def tys : List Ty := [.data 0]
private def hs (w : Tm) : List Tm :=
  [Frame.eq 3 a a (u64 2) (u64 2), (handles.get a w).defined]
private def claim (w : Tm) : Tm :=
  Frame.eq 3 (handles.set a w v) a (u64 2) (u64 2)
private def frame (w : Tm) : Proof :=
  .frame handles 3 .write [a, a, u64 2, u64 2, w, v]
    (List.replicate 6 .simpleDef) [.hyp 0, .hyp 1, .eval 1]

#guard sig.ok
#guard check sig [] tys (hs (u64 1)) (claim (u64 1)) (frame (u64 1))
#guard !(check sig [] tys (hs (u64 2)) (claim (u64 2)) (frame (u64 2)))

-- A function with the right type and a different body cannot impersonate the predicate.
private def impostor : Sig :=
  { sig with fns := sig.fns.modify 3 fun fn => { fn with body := .tt } }

#guard impostor.ok
#guard !(check impostor [] tys (hs (u64 1)) (claim (u64 1)) (frame (u64 1)))

example : ¬ rangeEq ([97, 98, 99, 100].set 2 0) [97, 98, 99, 100] 2 2 := by
  intro h
  obtain ⟨x, hx, hy⟩ := h 2 (by simp [inRange])
  simp at hx hy
  omega

example : disjointRanges 0 2 2 2 ∧ disjointRanges 2 2 0 2 ∧ ¬ disjointRanges 0 2 0 2 := by
  simp [disjointRanges]
