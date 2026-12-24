import Clever.Kernel.Rec.FromCoreSound.Calls

/-!
# Soundness of sequence operations, tuple bindings, indexed assignments, and unrolled `for`

Extends `Clever/Kernel/Rec/FromCoreSound/Calls.lean` with:
- Behavioral correctness of the 7 sequence helpers (`$len`, `$get`, `$set`, `$app`, `$take`,
  `$drop`, `$rep`) over list encodings (`listLit d (encs K xs)`), proved by induction on the list
  or counter using `Unf.unf` and `HelpersOK`.
- `listElem_ok` / `listElem_tyok` and `idx64_ok`.
- Direct-translation soundness for:
  - `Expr.arrayLit`, `Expr.arrayRepeat`, `Expr.index`;
  - `Expr.sliceOp`: `.bufShare`, `.len`, `.bufNew`, `.bufWithCap`, `.bufLit`, `.bufOfSlice`,
    `.bufZeros`, `.bufPush`, `.bufAppend`, `.bufTruncate`, `.bufResize`, `.bufResizeUninit`,
    `.bufSwap` (both 0-arg `makeUnique` and 2-arg `swap`), `.copyFrom`, `.fill`;
  - `Stmt.letTuple`, `Stmt.assign (.index (.var ..) ..)` (matching the fixed evaluation order:
    evaluate place + bounds-check trap BEFORE RHS), and literal-bound unrolled `Stmt.forRange`.
-/

namespace Clever.Kernel.Rec.FromCoreSound

open Clever.Core
open Clever.Kernel.CoreSem (R)
open Clever.Kernel.Rec
open Clever.Kernel.Rec.FromCore
open Clever.Kernel.Rec.CoreSem (DV VEnv Out)

variable {C : Nat → Val → Res} [NoMore C] {Tot : Nat → Bool} {sf : St} {G : String → Bool}

/-! ## List encodings and `eraseTyT` -/

theorem encs_eq_map (K : List CTy) : ∀ xs : List DV, encs K xs = xs.map (enc K)
  | [] => rfl
  | x :: xs => congrArg (enc K x :: ·) (encs_eq_map K xs)

theorem encs_append (K : List CTy) (xs ys : List DV) :
    encs K (xs ++ ys) = encs K xs ++ encs K ys := by
  simp [encs_eq_map]

theorem encs_take (K : List CTy) (n : Nat) (xs : List DV) :
    encs K (xs.take n) = (encs K xs).take n := by
  simp [encs_eq_map, List.map_take]

theorem encs_drop (K : List CTy) (n : Nat) (xs : List DV) :
    encs K (xs.drop n) = (encs K xs).drop n := by
  simp [encs_eq_map, List.map_drop]

theorem encs_replicate (K : List CTy) (n : Nat) (v : DV) :
    encs K (List.replicate n v) = List.replicate n (enc K v) := by
  simp [encs_eq_map, List.map_replicate]

theorem encs_set (K : List CTy) (xs : List DV) (i : Nat) (v : DV) :
    encs K (xs.set i v) = (encs K xs).set i (enc K v) := by
  simp [encs_eq_map, List.map_set]

theorem encs_getElem? (K : List CTy) (xs : List DV) (i : Nat) :
    (encs K xs)[i]? = xs[i]?.map (enc K) := by
  simp [encs_eq_map]

mutual
theorem eraseTyT_idem : ∀ t : CTy, eraseTyT (eraseTyT t) = eraseTyT t
  | .str => by simp [eraseTyT, Ty.u8]
  | .array e n => by simp [eraseTyT, eraseTyT_idem e]
  | .slice e => by simp [eraseTyT, eraseTyT_idem e]
  | .buf e => by simp [eraseTyT, eraseTyT_idem e]
  | .tuple ts => by simp [eraseTyT, eraseTyTs_idem ts]
  | .adt n as => by
    by_cases hset : n = "std$Set"
    · subst hset; simp [eraseTyT, Ty.u8]
    · by_cases hmap : n = "std$Map"
      · subst hmap
        cases as with
        | cons k rest =>
          cases rest with
          | cons v rest2 =>
            cases rest2 with
            | nil =>
              simp only [eraseTyT]
              split <;> simp [eraseTyT, Ty.u8]
            | cons a as2 =>
              simp only [eraseTyT, List.map_cons, Ty.adt.injEq, true_and]
              simp [eraseTyT_idem k, eraseTyT_idem v, eraseTyT_idem a, eraseTyTs_idem as2]
          | nil => simp [eraseTyT, eraseTyT_idem k]
        | nil => simp [eraseTyT]
      · cases as with
        | nil => simp [eraseTyT]
        | cons a rest =>
          have h1 : eraseTyT (.adt n (a :: rest)) = .adt n ((a :: rest).map eraseTyT) := by
            cases rest with
            | nil => simp [eraseTyT, hset]
            | cons b rest2 =>
              cases rest2 with
              | nil => simp [eraseTyT, hmap, hset]
              | cons _ _ => simp [eraseTyT, hset]
          have h2 : eraseTyT (.adt n ((a :: rest).map eraseTyT)) =
              .adt n (((a :: rest).map eraseTyT).map eraseTyT) := by
            cases rest with
            | nil => simp [eraseTyT, hset]
            | cons b rest2 =>
              cases rest2 with
              | nil => simp [eraseTyT, hmap, hset]
              | cons _ _ => simp [eraseTyT, hset]
          rw [h1, h2]
          exact congrArg (Ty.adt n) (eraseTyTs_idem (a :: rest))
  | .bool | .uint _ | .sint _ | .float _ _ | .unit | .record _ | .tvar _ | .rawPtr | .vec _ _ => by
    simp [eraseTyT]
theorem eraseTyTs_idem : ∀ ts : List CTy, (ts.map eraseTyT).map eraseTyT = ts.map eraseTyT
  | [] => rfl
  | t :: ts => by simp [eraseTyT_idem t, eraseTyTs_idem ts]
end

theorem hasTy_eraseTyT (p : Program) (t : CTy) (v : DV) :
    CoreSem.hasTy p (eraseTyT t) v = CoreSem.hasTy p t v := by
  cases v <;> simp [CoreSem.hasTy, eraseTyT_idem]

/-! ## Sequence helpers (`helperFn`, `$len`, `$get`, `$set`, `$app`, `$take`, `$drop`, `$rep`) -/

/-- A step that changes only the functions of the signature (a sequence helper made). -/
def FnsOnly (s s' : St) : Prop :=
  s'.env = s.env ∧ s'.eff = s.eff ∧ s'.datas = s.datas ∧ FP s s' ∧ s'.userFns = s.userFns

theorem FnsOnly.step {s s' : St} (h : FnsOnly s s') : Step s s' :=
  ⟨DExt.of_eq h.2.2.1, ⟨[], by simp [h.2.1]⟩, h.2.2.2.1⟩

theorem FnsOnly.nc {s s' : St} (h : FnsOnly s s') (hn : NC Tot s) : NC Tot s' :=
  ⟨by rw [h.1]; exact fun p hp => cb_mono h.2.2.2.1.size _ (hn.1 p hp),
   by rw [h.2.1]; exact fun t ht => cb_mono h.2.2.2.1.size _ (hn.2.1 t ht),
   by rw [h.2.1]; exact hn.2.2.1,
   h.2.2.2.1.hw hn.2.2.2⟩

theorem FnsOnly.gs {p : Program} {s s' : St} (h : FnsOnly s s') : GS C Tot sf p s s' :=
  GS.of_eq h.2.2.2.2

theorem helperFn_spec {name : String} {arg ret : RTy} {body : Nat → Tm} {s s' : St} {i : Nat}
    (h : helperFn name arg ret body s = .ok (i, s')) :
    FnsOnly s s' ∧ (name, i) ∈ s'.helpers ∧ (∀ {T : Nat → Bool}, NC T s → i < s'.fns.size) := by
  unfold helperFn at h
  obtain ⟨st, s1, h1, h2⟩ := bind_ok h
  obtain ⟨ha, hb⟩ := get_ok h1
  subst ha hb
  cases hf : List.lookup name s1.helpers with
  | some j =>
    simp only [hf] at h2
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    have hmem := mem_of_lookup hf
    exact ⟨⟨rfl, rfl, rfl, FP.refl _, rfl⟩, hmem, fun hn => hn.2.2.2 _ hmem⟩
  | none =>
    simp only [hf] at h2
    obtain ⟨st2, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨rfl, rfl⟩ := get_ok h3
    obtain ⟨_, s3, h5, h6⟩ := bind_ok h4
    have := modify_ok h5; subst this
    obtain ⟨rfl, rfl⟩ := pure_ok h6
    refine ⟨⟨rfl, rfl, rfl, ⟨by simp, fun k hk => ?_, fun _ _ h => h, ⟨[_], rfl, by simp⟩,
      fun _ _ h => .inl h, fun _ h => .inl h, rfl, fun _ _ h => .inl h⟩, rfl⟩,
      List.mem_cons_self, fun _ => by simp⟩
    simp [Array.getElem?_push, Nat.ne_of_lt hk]

theorem helper_in_sf {O : List Nat} {s : St} {nm : String} {i : Nat}
    (hmem : (nm, i) ∈ s.helpers) (hext : Ext sf O s) : (nm, i) ∈ sf.helpers := by
  obtain ⟨l, hl, -⟩ := hext.helpers
  rw [hl]; exact List.mem_append_right l hmem

theorem helper_tot_false {O : List Nat} {s : St} {nm : String} {i : Nat} {fn : Fn}
    (hnt : totalHelper nm = false) (hfn : sf.fns[i]? = some (nm, fn)) (hi : i < s.fns.size)
    (hT : TP Tot s) (hext : Ext sf O s) : Tot i = false := by
  rw [← hT i hi]
  have hhd := hext.head i hi
  rw [hfn] at hhd
  cases hs : s.fns[i]? with
  | none => simp [hs] at hhd
  | some e =>
    simp only [hs, Option.map_some, Option.some.injEq, FromCoreSound.hd, Prod.mk.injEq] at hhd
    simp [totalIn, totalFn, hs, ← hhd.1, hnt]

/-! ### Exact behavioral semantics of the 7 sequence helpers -/

private theorem bv64_add_one (n : Nat) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 1 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

private theorem bv64_sub_one {k : Nat} (hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (k + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64)]
  omega

private theorem bv64_eq_zero_iff {k : Nat} (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 k == BitVec.ofNat 64 0) = decide (k = 0) := by
  cases k with
  | zero => rfl
  | succ k' =>
    have hne : BitVec.ofNat 64 (k' + 1) ≠ BitVec.ofNat 64 0 := fun h => by
      have := bv_ofNat_inj hk (by omega) h; omega
    simp [hne]

theorem totalHelper_get (d : Nat) : totalHelper s!"$get{d}" = false := by
  simp [totalHelper, toString, String.toList_append]

theorem totalHelper_set (d : Nat) : totalHelper s!"$set{d}" = false := by
  simp [totalHelper, toString, String.toList_append]

private theorem listLit_cons (d : Nat) (x : Val) (xs : List Val) :
    listLit d (x :: xs) = .tag d 1 (.pair x (listLit d xs)) := rfl

private theorem nat_beq_10 : (1 == 0) = false := rfl

theorem lenFn_eval [Unf C sf] {d i : Nat} (hhok : HelpersOK sf)
    (hmem : (s!"$len{d}", i) ∈ sf.helpers) :
    ∀ xs : List Val, C i (listLit d xs) = .ok (.bv 64 (BitVec.ofNat 64 xs.length)) := by
  obtain ⟨fn, hfn, hbody⟩ := (hhok _ _ hmem).1 d rfl
  intro xs
  induction xs with
  | nil =>
    rw [Unf.unf (C := C) (sf := sf), hfn]; dsimp only; rw [hbody]; rfl
  | cons x xs ih =>
    rw [Unf.unf (C := C) (sf := sf), hfn]; dsimp only; rw [hbody, listLit_cons]
    simp only [denWith, isNilTm, tailTm, v0, u64, Tm.bvLit, Op1.eval, Op2.eval,
      Res.bind, Res.ofOption, Res.sel, nat_beq_10, ite_true]
    rw [ih]
    simp only [Res.bind, Op2.eval, Clever.Kernel.BOp.eval, Res.ofOption, List.length_cons,
      bv64_add_one, dite_true]

theorem getFn_eval [Unf C sf] {d i : Nat} (hhok : HelpersOK sf)
    (hmem : (s!"$get{d}", i) ∈ sf.helpers) :
    ∀ (xs : List Val) (k : Nat), k < 2 ^ 64 →
      C i (.pair (listLit d xs) (.bv 64 (BitVec.ofNat 64 k))) =
      match xs[k]? with
      | some x => .ok x
      | none => .trap := by
  obtain ⟨fn, E, hfn, hbody⟩ := (hhok _ _ hmem).2.1 d rfl
  intro xs
  induction xs with
  | nil =>
    intro k _
    rw [Unf.unf (C := C) (sf := sf), hfn]; dsimp only; rw [hbody]; rfl
  | cons x xs ih =>
    intro k hk
    rw [Unf.unf (C := C) (sf := sf), hfn]; dsimp only; rw [hbody, listLit_cons]
    cases k with
    | zero =>
      simp [denWith, isNilTm, headTm, v0, u64, Tm.bvLit, Tm.eq, Op1.eval, Op2.eval,
        Res.bind, Res.ofOption, Res.sel]
    | succ k' =>
      have hne : (Val.bv 64 (BitVec.ofNat 64 (k' + 1)) == Val.bv 64 (BitVec.ofNat 64 0)) = false := by
        have h1 : BitVec.ofNat 64 (k' + 1) ≠ BitVec.ofNat 64 0 := fun h => by
          have := bv_ofNat_inj hk (by omega) h; omega
        simp [h1]
      simp only [denWith, isNilTm, headTm, tailTm, pairTm, v0, u64,
        Tm.bvLit, Tm.eq, Op1.eval, Op2.eval, Clever.Kernel.BOp.eval, Res.bind, Res.ofOption,
        Res.sel, hne, nat_beq_10, ite_true, dite_true, bv64_sub_one hk]
      exact ih k' (by omega)

theorem setFn_eval [Unf C sf] {d i : Nat} (hhok : HelpersOK sf)
    (hmem : (s!"$set{d}", i) ∈ sf.helpers) :
    ∀ (xs : List Val) (k : Nat) (v : Val), k < 2 ^ 64 →
      C i (.pair (listLit d xs) (.pair (.bv 64 (BitVec.ofNat 64 k)) v)) =
      if k < xs.length then .ok (listLit d (xs.set k v)) else .trap := by
  obtain ⟨fn, hfn, hbody⟩ := (hhok _ _ hmem).2.2.1 d rfl
  intro xs
  induction xs with
  | nil =>
    intro k v _
    rw [Unf.unf (C := C) (sf := sf), hfn]; dsimp only; rw [hbody]; rfl
  | cons x xs ih =>
    intro k v hk
    rw [Unf.unf (C := C) (sf := sf), hfn]; dsimp only; rw [hbody, listLit_cons]
    cases k with
    | zero =>
      simp [listLit_cons, denWith, isNilTm, consTm, tailTm, v0, u64, Tm.bvLit, Tm.eq, Op1.eval,
        Op2.eval, Res.bind, Res.ofOption, Res.sel]
    | succ k' =>
      have hne : (Val.bv 64 (BitVec.ofNat 64 (k' + 1)) == Val.bv 64 (BitVec.ofNat 64 0)) = false := by
        have h1 : BitVec.ofNat 64 (k' + 1) ≠ BitVec.ofNat 64 0 := fun h => by
          have := bv_ofNat_inj hk (by omega) h; omega
        simp [h1]
      simp only [denWith, isNilTm, consTm, headTm, tailTm, pairTm, v0,
        u64, Tm.bvLit, Tm.eq, Op1.eval, Op2.eval, Clever.Kernel.BOp.eval, Res.bind, Res.ofOption,
        Res.sel, hne, nat_beq_10, ite_true, dite_true, bv64_sub_one hk]
      rw [ih k' v (by omega)]
      by_cases hlt : k' < xs.length
      · simp [hlt, List.set_cons_succ, listLit_cons, Res.bind, Op2.eval, Op1.eval, Res.ofOption]
      · have hlt' : ¬ (k' + 1 < (x :: xs).length) := by simp; omega
        simp [hlt, hlt', Res.bind]

theorem appFn_eval [Unf C sf] {d i : Nat} (hhok : HelpersOK sf)
    (hmem : (s!"$app{d}", i) ∈ sf.helpers) :
    ∀ (xs ys : List Val), C i (.pair (listLit d xs) (listLit d ys)) = .ok (listLit d (xs ++ ys)) := by
  obtain ⟨fn, hfn, hbody⟩ := (hhok _ _ hmem).2.2.2.1 d rfl
  intro xs ys
  induction xs with
  | nil =>
    rw [Unf.unf (C := C) (sf := sf), hfn]; dsimp only; rw [hbody]; rfl
  | cons x xs ih =>
    rw [Unf.unf (C := C) (sf := sf), hfn]; dsimp only; rw [hbody, listLit_cons]
    simp only [denWith, isNilTm, consTm, headTm, tailTm, pairTm, v0,
      Op1.eval, Op2.eval, Res.bind, Res.ofOption, Res.sel, nat_beq_10, ite_true]
    rw [ih]; rfl

theorem takeFn_eval [Unf C sf] {d i : Nat} (hhok : HelpersOK sf)
    (hmem : (s!"$take{d}", i) ∈ sf.helpers) :
    ∀ (xs : List Val) (k : Nat), k < 2 ^ 64 →
      C i (.pair (listLit d xs) (.bv 64 (BitVec.ofNat 64 k))) = .ok (listLit d (xs.take k)) := by
  obtain ⟨fn, hfn, hbody⟩ := (hhok _ _ hmem).2.2.2.2.1 d rfl
  intro xs
  induction xs with
  | nil =>
    intro k _
    rw [Unf.unf (C := C) (sf := sf), hfn]; dsimp only; rw [hbody]
    simp [listLit, denWith, isNilTm, nilTm, v0, Op1.eval, Res.bind, Res.ofOption, Res.sel]
  | cons x xs ih =>
    intro k hk
    rw [Unf.unf (C := C) (sf := sf), hfn]; dsimp only; rw [hbody, listLit_cons]
    cases k with
    | zero =>
      simp [listLit, denWith, isNilTm, nilTm, v0, u64, Tm.bvLit, Tm.eq, Op1.eval, Op2.eval,
        Res.bind, Res.ofOption, Res.sel]
    | succ k' =>
      have hne : (Val.bv 64 (BitVec.ofNat 64 (k' + 1)) == Val.bv 64 (BitVec.ofNat 64 0)) = false := by
        have h1 : BitVec.ofNat 64 (k' + 1) ≠ BitVec.ofNat 64 0 := fun h => by
          have := bv_ofNat_inj hk (by omega) h; omega
        simp [h1]
      simp only [denWith, isNilTm, nilTm, consTm, headTm, tailTm, pairTm,
        v0, u64, Tm.bvLit, Tm.eq, Op1.eval, Op2.eval, Clever.Kernel.BOp.eval, Res.bind, Res.ofOption,
        Res.sel, hne, nat_beq_10, ite_true, dite_true, bv64_sub_one hk]
      rw [ih k' (by omega)]; rfl

theorem dropFn_eval [Unf C sf] {d i : Nat} (hhok : HelpersOK sf)
    (hmem : (s!"$drop{d}", i) ∈ sf.helpers) :
    ∀ (xs : List Val) (k : Nat), k < 2 ^ 64 →
      C i (.pair (listLit d xs) (.bv 64 (BitVec.ofNat 64 k))) = .ok (listLit d (xs.drop k)) := by
  obtain ⟨fn, hfn, hbody⟩ := (hhok _ _ hmem).2.2.2.2.2.1 d rfl
  intro xs
  induction xs with
  | nil =>
    intro k hk
    rw [Unf.unf (C := C) (sf := sf), hfn]; dsimp only; rw [hbody]
    cases k with
    | zero =>
      simp [listLit, denWith, v0, u64, Tm.bvLit, Tm.eq, Op1.eval, Op2.eval, Res.bind, Res.ofOption,
        Res.sel]
    | succ k' =>
      have hne : (Val.bv 64 (BitVec.ofNat 64 (k' + 1)) == Val.bv 64 (BitVec.ofNat 64 0)) = false := by
        have h1 : BitVec.ofNat 64 (k' + 1) ≠ BitVec.ofNat 64 0 := fun h => by
          have := bv_ofNat_inj hk (by omega) h; omega
        simp [h1]
      simp [listLit, denWith, isNilTm, nilTm, v0, u64, Tm.bvLit, Tm.eq, Op1.eval, Op2.eval,
        Res.bind, Res.ofOption, Res.sel, hne]
  | cons x xs ih =>
    intro k hk
    rw [Unf.unf (C := C) (sf := sf), hfn]; dsimp only; rw [hbody, listLit_cons]
    cases k with
    | zero =>
      simp [listLit_cons, denWith, v0, u64, Tm.bvLit, Tm.eq, Op1.eval, Op2.eval, Res.bind,
        Res.ofOption, Res.sel]
    | succ k' =>
      have hne : (Val.bv 64 (BitVec.ofNat 64 (k' + 1)) == Val.bv 64 (BitVec.ofNat 64 0)) = false := by
        have h1 : BitVec.ofNat 64 (k' + 1) ≠ BitVec.ofNat 64 0 := fun h => by
          have := bv_ofNat_inj hk (by omega) h; omega
        simp [h1]
      simp only [denWith, isNilTm, nilTm, tailTm, pairTm, v0, u64,
        Tm.bvLit, Tm.eq, Op1.eval, Op2.eval, Clever.Kernel.BOp.eval, Res.bind, Res.ofOption,
        Res.sel, hne, nat_beq_10, ite_true, dite_true, bv64_sub_one hk]
      exact ih k' (by omega)

theorem repFn_eval [Unf C sf] {d i : Nat} (hhok : HelpersOK sf)
    (hmem : (s!"$rep{d}", i) ∈ sf.helpers) :
    ∀ (k : Nat) (v : Val), k < 2 ^ 64 →
      C i (.pair (.bv 64 (BitVec.ofNat 64 k)) v) = .ok (listLit d (List.replicate k v)) := by
  obtain ⟨fn, hfn, hbody⟩ := (hhok _ _ hmem).2.2.2.2.2.2 d rfl
  intro k v
  induction k with
  | zero =>
    intro _
    rw [Unf.unf (C := C) (sf := sf), hfn]; dsimp only; rw [hbody]; rfl
  | succ k' ih =>
    intro hk
    rw [Unf.unf (C := C) (sf := sf), hfn]; dsimp only; rw [hbody]
    have hne : (Val.bv 64 (BitVec.ofNat 64 (k' + 1)) == Val.bv 64 (BitVec.ofNat 64 0)) = false := by
      have h1 : BitVec.ofNat 64 (k' + 1) ≠ BitVec.ofNat 64 0 := fun h => by
        have := bv_ofNat_inj hk (by omega) h; omega
      simp [h1]
    simp only [denWith, nilTm, consTm, pairTm, v0, u64, Tm.bvLit, Tm.eq, Op1.eval, Op2.eval,
      Clever.Kernel.BOp.eval, Res.bind, Res.ofOption, Res.sel, hne, dite_true, bv64_sub_one hk]
    rw [ih (by omega)]; rfl

/-! ## `listElem` and `idx64` -/

theorem listElem_ok {T : RTy} {s s' : St} {d : Nat} {E : RTy}
    (h : listElem T s = .ok ((d, E), s')) :
    s' = s ∧ T = .data d ∧
      ∃ e, s.datas[d]? = some (Clever.Core.Ty.buf e, [.unit, .pair E (.data d)]) := by
  unfold listElem at h
  cases T with
  | data d0 =>
    simp only at h
    obtain ⟨st, s1, h1, h2⟩ := bind_ok h
    obtain ⟨hst, hs1⟩ := get_ok h1
    subst hst hs1
    cases hd : s1.datas[d0]? with
    | none => simp [hd] at h2; exact absurd h2 throw_ne
    | some entry =>
      simp only [hd] at h2
      rcases entry with ⟨k, ctors⟩
      cases k with
      | buf e =>
        cases ctors with
        | cons c0 rest =>
          cases c0 with
          | unit =>
            cases rest with
            | cons c1 rest2 =>
              cases c1 with
              | pair E' T' =>
                cases T' with
                | data d' =>
                  cases rest2 with
                  | nil =>
                    simp only at h2
                    split at h2
                    · rename_i heq
                      have hdd : d' = d0 := by simpa using heq
                      subst hdd
                      obtain ⟨hp, rfl⟩ := pure_ok h2
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
                      exact ⟨rfl, rfl, e, hd⟩
                    · exact absurd h2 throw_ne
                  | cons _ _ => exact absurd h2 throw_ne
                | _ => exact absurd h2 throw_ne
              | _ => exact absurd h2 throw_ne
            | nil => exact absurd h2 throw_ne
          | _ => exact absurd h2 throw_ne
        | nil => exact absurd h2 throw_ne
      | _ => exact absurd h2 throw_ne
  | _ => exact absurd h throw_ne

theorem listElem_tyok {p : Program} {K : List CTy} {O : List Nat} {s : St}
    {T E : RTy} {d : Nat} {ety : CTy} {xs : List DV}
    (hle : listElem T s = .ok ((d, E), s)) (hty : TyOK K T (.seq ety xs))
    (hK : KPre s K) (hext : Ext sf O s) (hdok : DatasOK p K sf) :
    d = dIdx K (.buf ety) ∧ ∀ v, CoreSem.hasTy p ety v = true → TyOK K E v := by
  obtain ⟨-, rfl, e, hdat⟩ := listElem_ok hle
  obtain ⟨d0, hdeq, hfind⟩ := hty
  cases hdeq
  have hd_eq : d = dIdx K (.buf ety) := by
    simp only [dIdx, eraseTyT, hfind]; rfl
  refine ⟨hd_eq, ?_⟩
  have hlt : d < s.datas.size := (Array.getElem?_eq_some_iff.1 hdat).1
  have hK_d : K[d]? = some (Clever.Core.Ty.buf e) := by
    obtain ⟨l, hl⟩ := hK
    rw [hl, List.getElem?_append_left (by simp [keys, hlt])]
    simp [keys, Array.getElem?_toList, hdat]
  have hfind_spec := List.findIdx?_eq_some_iff_getElem.1 hfind
  obtain ⟨hdlt, hpred, -⟩ := hfind_spec
  rw [List.getElem?_eq_getElem hdlt] at hK_d
  have hkeq : K[d] = Clever.Core.Ty.buf e := Option.some.inj hK_d
  rw [hkeq] at hpred
  have he_eq : Clever.Core.Ty.buf e = Clever.Core.Ty.buf (eraseTyT ety) := (tyEq_iff _ _).1 hpred
  cases he_eq
  have hsf_dat : sf.datas[d]? =
      some (Clever.Core.Ty.buf (eraseTyT ety), [.unit, .pair E (.data d)]) := by
    rw [hext.dsame d hlt, hdat]
  intro v hv
  exact hdok d (eraseTyT ety) E hsf_dat v (by rw [hasTy_eraseTyT]; exact hv)

private theorem idx64_bv {iv : TT} {w : Nat} (hty : iv.ty = .bv w) :
    idx64 iv = if w = 64 then pure iv.tm
      else if w < 64 then pure (.op1 (.cast 64) iv.tm)
      else pure (.assert (.bv 64) (.op2 (.cmp .ult) iv.tm (.bvLit w (2 ^ 64))) (.op1 (.cast 64) iv.tm)) := by
  unfold idx64; rw [hty]
  split
  · rename_i heq
    have hw : w = 64 := Ty.bv.inj heq
    simp [hw]
  · rename_i w' hne heq
    have hw : w = w' := Ty.bv.inj heq
    subst hw
    have h64 : w ≠ 64 := fun h => hne (by rw [h])
    simp [h64]
  · rename_i hnot
    exact absurd rfl (hnot w)

theorem idx64_ok {iv : TT} {s s' : St} {tm : Tm} (h : idx64 iv s = .ok (tm, s')) :
    s' = s ∧
    (∀ N, cbelow N iv.tm = true → cbelow N tm = true) ∧
    (∀ A, ev C A iv.tm = .trap ∧ mayFail0 Tot iv.tm = true →
      ev C A tm = .trap ∧ mayFail0 Tot tm = true) ∧
    (∀ K A dv, Rel C K A dv iv →
      match CoreSem.idxToNat dv with
      | .ok k => ev C A tm = .ok (.bv 64 (BitVec.ofNat 64 k)) ∧ k < 2 ^ 64
      | .trap => ev C A tm = .trap ∧ mayFail0 Tot tm = true
      | .err => True) := by
  cases hty : iv.ty with
  | bv w =>
    rw [idx64_bv hty] at h
    by_cases h64 : w = 64
    · subst h64
      simp only [ite_true] at h
      obtain ⟨rfl, rfl⟩ := pure_ok h
      refine ⟨rfl, fun _ hc => hc, fun _ ht => ht, fun K A dv hrel => ?_⟩
      cases dv with
      | word wd n =>
        obtain ⟨hev, htyw, hn⟩ := hrel
        rw [hty] at htyw
        have hbits : wd.bits = 64 := (Ty.bv.inj htyw).symm
        have hle : wd.bits ≤ 64 := by omega
        simp only [CoreSem.idxToNat, hle, ite_true]
        refine ⟨?_, by rw [hbits] at hn; exact hn⟩
        simp only [enc] at hev
        cases wd <;> simp only [Width.bits] at hbits <;> try omega
        exact hev
      | _ => simp [CoreSem.idxToNat]
    · simp only [h64, ite_false] at h
      by_cases hlt64 : w < 64
      · simp only [hlt64, ite_true] at h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        refine ⟨rfl, fun _ hc => by simpa [cbelow] using hc,
          fun A ⟨ht, hm⟩ => ⟨ev_op1_trap ht, by simpa [mayFail0, mayFailT] using hm⟩,
          fun K A dv hrel => ?_⟩
        cases dv with
        | word wd n =>
          obtain ⟨hev, htyw, hn⟩ := hrel
          rw [hty] at htyw
          have hbits : wd.bits = w := (Ty.bv.inj htyw).symm
          have hle : wd.bits ≤ 64 := by omega
          simp only [CoreSem.idxToNat, hle, ite_true]
          refine ⟨?_, Nat.lt_trans hn (Nat.pow_lt_pow_right (by omega) (by omega))⟩
          simp only [ev, denWith] at hev ⊢
          rw [hev]
          simp only [Res.bind, Op1.eval, enc, Res.ofOption, Res.ok.injEq, Val.bv.injEq, heq_eq_eq,
            true_and]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt hn,
            Nat.mod_eq_of_lt (Nat.lt_trans hn (Nat.pow_lt_pow_right (by omega) (by omega)))]
        | _ => simp [CoreSem.idxToNat]
      · simp only [hlt64, ite_false] at h
        have hgt64 : 64 < w := by omega
        obtain ⟨rfl, rfl⟩ := pure_ok h
        refine ⟨rfl, fun _ hc => by simp [cbelow, Tm.assert, Tm.bvLit, hc],
          fun A ⟨ht, _⟩ => ⟨by simp only [ev, denWith, Tm.assert, Tm.bvLit] at ht ⊢; rw [ht]; rfl,
            mayFail0_assert _ _ _⟩,
          fun K A dv hrel => ?_⟩
        cases dv with
        | word wd n =>
          obtain ⟨hev, htyw, hn⟩ := hrel
          rw [hty] at htyw
          have hbits : wd.bits = w := (Ty.bv.inj htyw).symm
          have hnotle : ¬ (wd.bits ≤ 64) := by omega
          simp only [CoreSem.idxToNat, hnotle, ite_false]
          have hpow : 2 ^ 64 < 2 ^ wd.bits := Nat.pow_lt_pow_right (by omega) (by omega)
          have hult : (BitVec.ofNat wd.bits n).ult (BitVec.ofNat wd.bits (2 ^ 64)) = decide (n < 2 ^ 64) := by
            simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
              Nat.mod_eq_of_lt hpow]
          by_cases hn64 : n < 2 ^ 64
          · simp only [hn64, ite_true]
            refine ⟨?_, trivial⟩
            simp only [ev, denWith, Tm.assert, Tm.bvLit] at hev ⊢
            rw [hev]
            have hbv : (BitVec.ofNat wd.bits n).ult (BitVec.ofNat wd.bits (2 ^ 64)) = true := by
              rw [hult]; exact decide_eq_true hn64
            rw [← hbits]
            simp only [Res.bind, Op2.eval, Clever.Kernel.COp.eval, enc, dite_true, hbv,
              Res.ofOption, Res.sel, Op1.eval, Res.ok.injEq, Val.bv.injEq, heq_eq_eq, true_and]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
              Nat.mod_eq_of_lt hn64]
          · simp only [hn64, ite_false]
            refine ⟨?_, mayFail0_assert _ _ _⟩
            simp only [ev, denWith, Tm.assert, Tm.bvLit] at hev ⊢
            rw [hev]
            have hbv : (BitVec.ofNat wd.bits n).ult (BitVec.ofNat wd.bits (2 ^ 64)) = false := by
              rw [hult]; exact decide_eq_false hn64
            rw [← hbits]
            simp only [Res.bind, Op2.eval, Clever.Kernel.COp.eval, enc, dite_true, hbv,
              Res.ofOption, Res.sel]
        | _ => simp [CoreSem.idxToNat]
  | _ => unfold idx64 at h; simp only [hty] at h; exact absurd h throw_ne

/-! ## Helpers for `consTm` / `foldr` and `assignPlace` on locals -/

theorem foldr_cons_cb (d N : Nat) : ∀ vs : List TT,
    (∀ v ∈ vs, cbelow N v.tm = true) →
    cbelow N (vs.foldr (fun v acc => consTm d v.tm acc) (nilTm d)) = true
  | [], _ => rfl
  | v :: vs, h => by
    simp only [List.foldr_cons, consTm, cbelow, Bool.and_eq_true]
    exact ⟨h v List.mem_cons_self, foldr_cons_cb d N vs (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

theorem foldr_cons_ok {K : List CTy} {A : Env} {d : Nat} : ∀ {xs : List DV} {vs : List TT},
    Forall2 (Rel C K A) xs vs →
    ev C A (vs.foldr (fun v acc => consTm d v.tm acc) (nilTm d)) = .ok (listLit d (encs K xs))
  | [], [], _ => rfl
  | x :: xs, v :: vs, ⟨hx, hrest⟩ => by
    rw [List.foldr_cons]
    have h1 := hx.1
    have h2 := foldr_cons_ok (d := d) hrest
    simp only [consTm, ev, denWith] at h1 h2 ⊢
    rw [h1, h2]
    rfl

theorem foldr_cons_trap {A : Env} {d : Nat} : ∀ {vs : List TT} {v : TT},
    v ∈ vs → ev C A v.tm = .trap → mayFail0 Tot v.tm = true →
    ev C A (vs.foldr (fun v acc => consTm d v.tm acc) (nilTm d)) = .trap ∧
      mayFail0 Tot (vs.foldr (fun v acc => consTm d v.tm acc) (nilTm d)) = true
  | [], _, hv, _, _ => by cases hv
  | w :: ws, v, hv, ht, hm => by
    simp only [List.mem_cons] at hv
    rw [List.foldr_cons]
    rcases hv with rfl | hv
    · refine ⟨?_, by simp [consTm, mayFail0, mayFailT, hm]⟩
      simp only [consTm, ev, denWith] at ht ⊢; rw [ht]; rfl
    · obtain ⟨ih1, ih2⟩ := foldr_cons_trap (d := d) hv ht hm
      refine ⟨?_, by simp [consTm, mayFail0, mayFailT]; right; exact ih2⟩
      simp only [consTm, ev, denWith] at ih1 ⊢
      cases h1 : denWith C A w.tm with
      | more => exact absurd h1 (ev_ne_more A w.tm)
      | trap => rfl
      | ok _ => rw [ih1]; rfl

theorem assignPlace_var_ok {n : Nat} {cx : Ctx} {ty : CTy} {x : String} {u : BorrowMode} {v : TT}
    {s s' : St} {uu : PUnit} (h : assignPlace n cx (.var ty x u) v s = .ok (uu, s')) :
    ∃ s1, record v.tm s = .ok ((), s1) ∧ bindVar x v s1 = .ok ((), s') := by
  cases n with
  | zero => exact absurd h tooDeep_ne
  | succ n =>
    cases uu
    simp only [assignPlace] at h
    obtain ⟨u1, s1, h1, h2⟩ := bind_ok h
    cases u1
    exact ⟨s1, h1, h2⟩

theorem assignPlace_var_step {n : Nat} {cx : Ctx} {ty : CTy} {x : String} {u : BorrowMode} {v : TT}
    {s s' : St} {uu : PUnit} (h : assignPlace n cx (.var ty x u) v s = .ok (uu, s')) :
    Step s s' ∧ GS C Tot sf cx.prog s s' ∧
    (TP Tot s → NC Tot s → cbelow s.fns.size v.tm = true → NC Tot s') := by
  obtain ⟨s1, h1, h2⟩ := assignPlace_var_ok h
  have st1 := record_step h1
  have st2 := bindVar_step h2
  refine ⟨st1.trans st2, GS.trans st1 st2 (record_gs h1) (bindVar_gs h2), fun hT hn hv => ?_⟩
  exact bindVar_nc h2 (record_nc h1 hT hn hv) (by rw [(record_fns h1).1]; exact hv)

/-! ## `Expr.arrayLit`, `Expr.arrayRepeat`, `Expr.index` -/

theorem pe_arrayLit {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} {t : CTy} {es : List Expr}
    (hes : fragEs G es = true) :
    PE1 C Tot sf G (n + 1) cx (.arrayLit t es) := by
  intro hP s s' r h
  simp only [expr, Bool.false_eq_true, ite_false] at h
  obtain ⟨T, s1, h1, h2⟩ := bind_ok h
  obtain ⟨de, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨d, E⟩ := de
  obtain ⟨hs2, hT, e, hdat⟩ := listElem_ok h3; subst s2
  obtain ⟨vs, s3, h5, h6⟩ := bind_ok h4
  obtain ⟨rfl, hs3⟩ := pure_ok h6; subst s'
  have q1 := tyOf_q' h1
  obtain ⟨st2, nc2, gs2, out2⟩ := pe_list ih hP es hes s1 s3 vs h5
  refine ⟨q1.step.trans st2, fun hT' hn => ?_, GS.trans q1.step st2 q1.gs gs2,
    fun K A m ρ O hN hG hρ hok => ?_⟩
  · obtain ⟨n2, hvs⟩ := nc2 hT' (q1.nc hn)
    exact ⟨n2, foldr_cons_cb d _ vs hvs⟩
  · cases m with
    | zero => trivial
    | succ m =>
      simp only [CoreSem.eval]
      have o2 := out2 K A m ρ O (q1.nc hN) (hG.dn.r q1.step) (by rw [q1.1]; exact hρ) (by rw [q1.2.1]; exact hok)
      cases he : CoreSem.evals m cx.prog ρ es with
      | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
      | trap =>
        rw [he] at o2
        simp only [Clever.Kernel.CoreSem.trap_bind]
        rcases o2 with o2 | ⟨v, hv, ht, hm⟩
        · exact .inl o2
        · exact .inr (foldr_cons_trap hv ht hm)
      | ok res =>
        obtain ⟨dvs, ρ1⟩ := res
        rw [he] at o2
        obtain ⟨hok1, hrel, henv⟩ := o2
        simp only [Clever.Kernel.CoreSem.ok_bind]
        cases het : eraseTyT t with
        | array ety k =>
          simp only [CoreSem.typed]
          split
          · rename_i hty
            have htyT : TyOK K T (.seq ety dvs) := tyOf_tyok' (KPre.of_step st2 hG.q.kpre) hty h1
            obtain ⟨hd_eq, -⟩ := listElem_tyok h3 htyT (KPre.of_step st2 hG.q.kpre)
              (hG.q.ext.of_fp st2.dext st2.fns) hG.dok
            refine ⟨hok1, ⟨?_, htyT⟩, henv⟩
            rw [foldr_cons_ok hrel, hd_eq]; rfl
          · trivial
        | _ => trivial

theorem pe_arrayRepeat [Unf C sf] {n : Nat} (ih : All C Tot sf G n) {cx : Ctx}
    {t : CTy} {e : Expr} {k : Nat} (hef : fragE G e = true) :
    PE1 C Tot sf G (n + 1) cx (.arrayRepeat t e k) := by
  intro hP s s' r h
  simp only [expr, Bool.false_eq_true, ite_false] at h
  obtain ⟨T, s1, h1, h2⟩ := bind_ok h
  obtain ⟨de, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨d, E⟩ := de
  obtain ⟨hs2, hT, _, _⟩ := listElem_ok h3; subst s2
  obtain ⟨v, s3, h5, h6⟩ := bind_ok h4
  obtain ⟨fi, s4, h7, h8⟩ := bind_ok h6
  obtain ⟨rfl, rfl⟩ := pure_ok h8
  have q1 := tyOf_q' h1
  obtain ⟨st2, nc2, gs2, out2⟩ := ih.e cx e hef hP s1 s3 v h5
  obtain ⟨hf3, hmem3, hlt3⟩ := helperFn_spec h7
  have st3 := hf3.step
  refine ⟨q1.step.trans (st2.trans st3), fun hT' hn => ?_,
    GS.trans q1.step (st2.trans st3) q1.gs (GS.trans st2 st3 gs2 hf3.gs),
    fun K A m ρ O hN hG hρ hok => ?_⟩
  · obtain ⟨n2, hv2⟩ := nc2 (TP.of_step st3 hT') (q1.nc hn)
    refine ⟨hf3.nc n2, ?_⟩
    simp [cbelow, pairTm, u64, Tm.bvLit, hlt3 n2, cb_mono st3.fns.size _ hv2]
  · cases m with
    | zero => trivial
    | succ m =>
      simp only [CoreSem.eval]
      have o2 := out2 K A m ρ O (q1.nc hN) ((hG.dn.r q1.step).l st3) (by rw [q1.1]; exact hρ)
        (by rw [q1.2.1]; exact hok)
      cases he : CoreSem.eval m cx.prog ρ e with
      | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
      | trap =>
        rw [he] at o2
        simp only [Clever.Kernel.CoreSem.trap_bind]
        rcases o2 with o2 | ⟨ht, hm⟩
        · exact .inl (allOk_false_step st3 o2)
        · refine .inr ⟨?_, by simp [mayFail0, mayFailT, pairTm, u64, Tm.bvLit, hm]⟩
          simp only [ev, denWith, pairTm, u64, Tm.bvLit] at ht ⊢
          rw [ht]; rfl
      | ok res =>
        obtain ⟨dv, ρ1⟩ := res
        rw [he] at o2
        obtain ⟨hok1, hrel, henv⟩ := o2
        simp only [Clever.Kernel.CoreSem.ok_bind]
        cases het : eraseTyT t with
        | array ety len =>
          by_cases hk64 : k < 2 ^ 64
          · simp only [hk64, ite_true, CoreSem.typed]
            by_cases hty : CoreSem.hasTy cx.prog t (.seq ety (List.replicate k dv)) = true
            · simp only [hty, ite_true, OutE]
              have htyT : TyOK K T (.seq ety (List.replicate k dv)) :=
                tyOf_tyok' (KPre.of_step (st2.trans st3) hG.q.kpre) hty h1
              obtain ⟨hd_eq, -⟩ := listElem_tyok h3 htyT (KPre.of_step (st2.trans st3) hG.q.kpre)
                (hG.q.ext.of_fp (st2.trans st3).dext (st2.trans st3).fns) hG.dok
              have hrep := repFn_eval (C := C) (sf := sf) (d := d) (i := fi) hG.hok
                (helper_in_sf hmem3 hG.q.ext) k (enc K dv) hk64
              refine ⟨by rw [hf3.2.1]; exact hok1, ⟨?_, htyT⟩, by rw [hf3.1]; exact henv⟩
              have hr := hrel.1
              simp only [ev, denWith, pairTm, u64, Tm.bvLit] at hr ⊢
              rw [hr]
              simp only [Res.bind, Op2.eval, Res.ofOption]
              rw [hrep, enc, ← hd_eq, encs_replicate]
            · simp [hty, OutE]
          · simp [hk64, OutE]
        | _ => trivial

theorem pe_index [Unf C sf] {n : Nat} (ih : All C Tot sf G n) {cx : Ctx}
    {t : CTy} {pos : Pos} {arr idx : Expr} {chk : Bool}
    (ha : fragE G arr = true) (hi : fragE G idx = true) :
    PE1 C Tot sf G (n + 1) cx (.index t pos arr idx chk) := by
  intro hP s s' r h
  simp only [expr, Bool.false_eq_true, ite_false] at h
  obtain ⟨a, s1, h1, h2⟩ := bind_ok h
  obtain ⟨iv, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨de, s2a, h5, h6⟩ := bind_ok h4
  obtain ⟨d, E⟩ := de
  obtain ⟨hs2a, haT, _, _⟩ := listElem_ok h5; subst s2a
  obtain ⟨_, s3, h7, h8⟩ := bind_ok h6
  obtain ⟨gi, s4, h9, h10⟩ := bind_ok h8
  obtain ⟨itm, s4a, h11, h12⟩ := bind_ok h10
  obtain ⟨hs4a, hitm_cb, hitm_trap, hitm_eval⟩ := idx64_ok (C := C) (Tot := Tot) h11; subst s4a
  obtain ⟨rfl, rfl⟩ := pure_ok h12
  obtain ⟨st1, nc1, gs1, out1⟩ := ih.e cx arr ha hP s s1 a h1
  obtain ⟨st2, nc2, gs2, out2⟩ := ih.e cx idx hi hP s1 s2 iv h3
  have q3 := tyOf_q' h7
  obtain ⟨hf4, hmem4, hlt4⟩ := helperFn_spec h9
  have st4 := hf4.step
  have st34 := q3.step.trans st4
  have st234 := st2.trans st34
  refine ⟨st1.trans st234, fun hT hn => ?_,
    GS.trans st1 st234 gs1 (GS.trans st2 st34 gs2 (GS.trans q3.step st4 q3.gs hf4.gs)),
    fun K A m ρ O hN hG hρ hok => ?_⟩
  · obtain ⟨n1, ha1⟩ := nc1 (TP.of_step st234 hT) hn
    obtain ⟨n2, hi2⟩ := nc2 (TP.of_step st34 hT) n1
    have n3 := q3.nc n2
    refine ⟨hf4.nc n3, ?_⟩
    simp only [cbelow, pairTm, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hlt4 n3, cb_mono st234.fns.size _ ha1,
      hitm_cb _ (cb_mono st34.fns.size _ hi2)⟩
  · cases m with
    | zero => trivial
    | succ m =>
      have hsf_mem := helper_in_sf hmem4 hG.q.ext
      obtain ⟨fn, _, hfn, -⟩ := (hG.hok _ _ hsf_mem).2.1 d rfl
      obtain ⟨n1, -⟩ := nc1 (TP.of_step st234 hG.q.tp) hN
      obtain ⟨n2, -⟩ := nc2 (TP.of_step st34 hG.q.tp) n1
      have htot : Tot gi = false :=
        helper_tot_false (totalHelper_get d) hfn (hlt4 (q3.nc n2)) hG.q.tp hG.q.ext
      have hmf_get : mayFail0 Tot (.call gi (pairTm a.tm itm)) = true := by
        simp [mayFail0, mayFailT, htot]
      simp only [CoreSem.eval]
      have o1 := out1 K A m ρ O hN (hG.dn.l st234) hρ hok
      cases he1 : CoreSem.eval m cx.prog ρ arr with
      | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
      | trap =>
        rw [he1] at o1
        simp only [Clever.Kernel.CoreSem.trap_bind]
        rcases o1 with o1 | ⟨ht, _⟩
        · exact .inl (allOk_false_step st234 o1)
        · exact .inr ⟨by simp only [ev, denWith, pairTm] at ht ⊢; rw [ht]; rfl, hmf_get⟩
      | ok res1 =>
        obtain ⟨av, ρ1⟩ := res1
        rw [he1] at o1
        obtain ⟨hok1, hrel1, henv1⟩ := o1
        simp only [Clever.Kernel.CoreSem.ok_bind]
        have o2 := out2 K A m ρ1 O n1 ((hG.dn.r st1).l st34) henv1 hok1
        cases he2 : CoreSem.eval m cx.prog ρ1 idx with
        | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
        | trap =>
          rw [he2] at o2
          simp only [Clever.Kernel.CoreSem.trap_bind]
          rcases o2 with o2 | ⟨ht, hm⟩
          · exact .inl (allOk_false_step st34 o2)
          · obtain ⟨hit, _⟩ := hitm_trap A ⟨ht, hm⟩
            refine .inr ⟨?_, hmf_get⟩
            have hr1 := hrel1.1
            simp only [ev, denWith, pairTm] at hr1 hit ⊢
            rw [hr1, hit]; rfl
        | ok res2 =>
          obtain ⟨iv_dv, ρ2⟩ := res2
          rw [he2] at o2
          obtain ⟨hok2, hrel2, henv2⟩ := o2
          simp only [Clever.Kernel.CoreSem.ok_bind]
          cases av with
          | seq ety xs =>
            have hidx := hitm_eval K A iv_dv hrel2
            cases hk : CoreSem.idxToNat iv_dv with
            | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
            | trap =>
              rw [hk] at hidx
              simp only [Clever.Kernel.CoreSem.trap_bind]
              refine .inr ⟨?_, hmf_get⟩
              have hr1 := hrel1.1; have hi1 := hidx.1
              simp only [ev, denWith, pairTm] at hr1 hi1 ⊢
              rw [hr1, hi1]; rfl
            | ok k =>
              rw [hk] at hidx
              obtain ⟨hitm_ok, hk64⟩ := hidx
              simp only [Clever.Kernel.CoreSem.ok_bind]
              obtain ⟨hd_eq, hE_tyok⟩ := listElem_tyok h5 hrel1.2
                (KPre.of_step st34 hG.q.kpre) (hG.q.ext.of_fp st34.dext st34.fns) hG.dok
              have hget := getFn_eval (C := C) (sf := sf) (d := d) (i := gi) hG.hok hsf_mem
                (encs K xs) k hk64
              have hcall_eq : ev C A (.call gi (pairTm a.tm itm)) =
                  match (encs K xs)[k]? with | some x => .ok x | none => .trap := by
                have hr1 := hrel1.1
                simp only [ev, denWith, pairTm] at hr1 hitm_ok ⊢
                rw [hr1, hitm_ok]
                simp only [Res.bind, Op2.eval, Res.ofOption, enc, ← hd_eq]
                exact hget
              rw [encs_getElem?] at hcall_eq
              cases hxk : xs[k]? with
              | none =>
                rw [hxk] at hcall_eq
                exact .inr ⟨hcall_eq, hmf_get⟩
              | some x =>
                rw [hxk] at hcall_eq
                simp only [Option.map_some] at hcall_eq
                by_cases htx : (CoreSem.hasTy cx.prog ety x && CoreSem.hasTy cx.prog t x) = true
                · simp only [htx, ite_true, pure, OutE]
                  simp only [Bool.and_eq_true] at htx
                  exact ⟨by rw [hf4.2.1, q3.2.1]; exact hok2,
                    ⟨hcall_eq, hE_tyok x htx.1⟩,
                    by rw [hf4.1, q3.1]; exact henv2⟩
                · simp [htx, OutE]
          | _ => trivial

/-! ## `Expr.sliceOp` (all sequence operations) -/

theorem ev_listLit_bytes (d : Nat) (bs : List Nat) :
    listLit d (bs.map fun b => Val.bv 8 (BitVec.ofNat 8 b)) =
      listLit d (bs.map fun b => Val.bv 8 (BitVec.ofNat 8 (b % 256))) := by
  congr 1
  apply List.map_congr_left
  intro b _
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_mod]

private theorem ule64_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  simp [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem sub64_eq {a b : Nat} (ha : a < 2 ^ 64) (hba : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega

private theorem eraseTyT_buf_idem {t e : CTy} (h : eraseTyT t = .buf e) : eraseTyT e = e := by
  have hi := eraseTyT_idem t
  rw [h] at hi
  simp only [eraseTyT] at hi
  exact Clever.Core.Ty.buf.inj hi

private theorem listT_ok {p : Program} {t : CTy} {s s' : St} {T E : RTy} {d : Nat}
    (h : (do let T ← tyOf p t; let (d, E) ← listElem T; pure (T, d, E)) s = .ok ((T, d, E), s')) :
    tyOf p t s = .ok (T, s') ∧ listElem T s' = .ok ((d, E), s') := by
  obtain ⟨T0, s1, h1, h2⟩ := bind_ok h
  obtain ⟨⟨d0, E0⟩, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨hp, hs2⟩ := pure_ok h4
  obtain ⟨rfl, hp'⟩ := Prod.mk.inj hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp'
  obtain ⟨hs2_eq, _, _, _⟩ := listElem_ok h3
  subst hs2 hs2_eq
  exact ⟨h1, h3⟩

theorem pe_sliceOp [Unf C sf] {n : Nat} (ih : ∀ k ≤ n, All C Tot sf G k) {cx : Ctx}
    {t : CTy} {pos : Pos} {op : SliceOp} {pls : List Place} {args : List Expr} {chk : Bool}
    (hf : fragSliceOp G op pls args = true) :
    PE1 C Tot sf G (n + 1) cx (.sliceOp t pos op pls args chk) := by
  by_cases hsh : op = .bufShare
  · subst hsh
    cases pls with
    | nil => simp [fragSliceOp] at hf
    | cons pl pls =>
      cases pls with
      | cons _ _ => simp [fragSliceOp] at hf
      | nil =>
        cases args with
        | cons _ _ => simp [fragSliceOp] at hf
        | nil =>
          simp only [fragSliceOp] at hf
          exact pe_bufShare hf
  · intro hP s s' r h
    have hex : expr (n + 1) cx (.sliceOp t pos op pls args chk) s =
        sliceOpE n cx t op pls args chk s := by
      cases op <;> first | exact absurd rfl hsh | rfl
    rw [hex] at h
    cases n with
    | zero =>
      unfold sliceOpE at h; exact absurd h tooDeep_ne
    | succ n =>
      unfold sliceOpE at h
      dsimp only at h
      cases hfind : (args.flatMap exprWrites).find? (pls.flatMap fun pl => readLocals (.ofPlace t pl)).contains with
      | some _ =>
        simp only [hfind] at h
        obtain ⟨_, _, hr, _⟩ := bind_ok h
        exact absurd hr refuse_ne
      | none =>
        simp only [hfind] at h
        cases op with
        | bufShare => exact absurd rfl hsh
        | rangeEq | rangesDisjoint => simp [fragSliceOp] at hf
        | len =>
          cases pls with
          | nil => simp [fragSliceOp] at hf
          | cons pl pls =>
            cases pls with
            | cons _ _ => simp [fragSliceOp] at hf
            | nil =>
              cases args with
              | cons _ _ => simp [fragSliceOp] at hf
              | nil =>
                simp only [fragSliceOp] at hf
                obtain ⟨b, s1, h1, h2⟩ := bind_ok h
                obtain ⟨de, s1a, h3, h4⟩ := bind_ok h2
                obtain ⟨d, E⟩ := de
                obtain ⟨hs1a, hbT, _, _⟩ := listElem_ok h3; subst s1a
                obtain ⟨ltm, s2, h5, h6⟩ := bind_ok h4
                simp only [lenTm] at h5
                obtain ⟨li, s2a, h5a, h5b⟩ := bind_ok h5
                obtain ⟨rfl, hs2a⟩ := pure_ok h5b; subst s2a
                obtain ⟨rfl, hs2⟩ := pure_ok h6; subst s'
                obtain ⟨q1, hnc1, out1⟩ := place_ok (C := C) n cx pl hf s s1 b h1
                obtain ⟨hf2, hmem2, hlt2⟩ := helperFn_spec h5a
                have st2 := hf2.step
                refine ⟨q1.step.trans st2, fun _ hn => ?_,
                  GS.trans q1.step st2 q1.gs hf2.gs, fun K A m ρ O hN hG hρ hok => ?_⟩
                · have n1 := q1.nc hn
                  refine ⟨hf2.nc n1, ?_⟩
                  simp [cbelow, hlt2 n1, cb_mono st2.fns.size _ (by rw [q1.size]; exact hnc1 _ hn.1)]
                · cases m with
                  | zero => trivial
                  | succ m =>
                    simp only [CoreSem.eval]
                    cases hr : CoreSem.readPlace cx.prog ρ pl with
                    | err => trivial
                    | trap => exact absurd hr (readPlace_ne_trap _ _ _)
                    | ok v =>
                      have hrel := out1 K A ρ v (KPre.of_step st2 hG.q.kpre) hρ hr
                      simp only [Clever.Kernel.CoreSem.ok_bind]
                      cases v with
                      | seq ety xs =>
                        by_cases hlen64 : xs.length < 2 ^ 64
                        · simp only [hlen64, ite_true, pure, Clever.Kernel.CoreSem.pure_ok, OutE]
                          obtain ⟨hd_eq, -⟩ := listElem_tyok h3 hrel.2
                            (KPre.of_step st2 hG.q.kpre) (hG.q.ext.of_fp st2.dext st2.fns) hG.dok
                          have hlen := lenFn_eval (C := C) (sf := sf) (d := d) (i := li) hG.hok
                            (helper_in_sf hmem2 hG.q.ext) (encs K xs)
                          have hrb := hrel.1
                          refine ⟨by rw [hf2.2.1, q1.2.1]; exact hok, ⟨?_, rfl, hlen64⟩,
                            by rw [hf2.1, q1.1]; exact hρ⟩
                          simp only [ev, denWith] at hrb ⊢
                          rw [hrb]
                          simp only [Res.bind, enc, ← hd_eq]
                          rw [hlen, encs_length]; rfl
                        · simp [hlen64, OutE]
                      | _ => trivial
        | bufNew =>
          cases pls with
          | cons _ _ => simp [fragSliceOp] at hf
          | nil =>
            cases args with
            | cons _ _ => simp [fragSliceOp] at hf
            | nil =>
              obtain ⟨⟨T, d, E⟩, s1, hlt, h4⟩ := bind_ok h
              obtain ⟨h1, h3⟩ := listT_ok hlt
              obtain ⟨rfl, hs1⟩ := pure_ok h4; subst s'
              have q1 := tyOf_q' h1
              refine ⟨q1.step, leaf_nc q1 (fun _ => rfl), q1.gs, fun K A m ρ O _ hG hρ hok => ?_⟩
              cases m with
              | zero => trivial
              | succ m =>
                simp only [CoreSem.eval]
                cases het : eraseTyT t with
                | buf ety =>
                  have hty : CoreSem.hasTy cx.prog t (.seq ety []) = true := by
                    simp [CoreSem.hasTy, het, eraseTyT_buf_idem het, tyEq_refl, CoreSem.hasTyAll]
                  have htyT := tyOf_tyok' hG.q.kpre hty h1
                  obtain ⟨hd_eq, -⟩ := listElem_tyok h3 htyT hG.q.kpre hG.q.ext hG.dok
                  refine ⟨by rw [q1.2.1]; exact hok, ⟨?_, htyT⟩, by rw [q1.1]; exact hρ⟩
                  simp [ev, denWith, nilTm, Op1.eval, Res.bind, Res.ofOption, enc, ← hd_eq, listLit, encs]
                | _ => trivial
        | bufWithCap =>
          cases pls with
          | cons _ _ => simp [fragSliceOp] at hf
          | nil =>
            cases args with
            | nil => simp [fragSliceOp] at hf
            | cons ne args =>
              cases args with
              | cons _ _ => simp [fragSliceOp] at hf
              | nil =>
                simp only [fragSliceOp] at hf
                obtain ⟨x, s1, h1, h2⟩ := bind_ok h
                obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
                obtain ⟨⟨T, d, E⟩, s3, hlt, h8⟩ := bind_ok h4
                obtain ⟨h5, h7⟩ := listT_ok hlt
                obtain ⟨rfl, hs3⟩ := pure_ok h8; subst s'
                obtain ⟨st1, nc1, gs1, out1⟩ := (ih n (by omega)).e cx ne hf hP s s1 x h1
                have st2 := record_step h3
                have q3 := tyOf_q' h5
                have st23 := st2.trans q3.step
                refine ⟨st1.trans st23, fun hT' hn => ?_,
                  GS.trans st1 st23 gs1 (GS.trans st2 q3.step (record_gs h3) q3.gs),
                  fun K A m ρ O hN hG hρ hok => ?_⟩
                · have t1 := TP.of_step st23 hT'
                  obtain ⟨n1, hx1⟩ := nc1 t1 hn
                  exact ⟨q3.nc (record_nc h3 t1 n1 hx1), rfl⟩
                · cases m with
                  | zero => trivial
                  | succ m =>
                    simp only [CoreSem.eval]
                    have t1 := TP.of_step st23 hG.q.tp
                    obtain ⟨n1, hx1⟩ := nc1 t1 hN
                    have o1 := out1 K A m ρ O hN (hG.dn.l st23) hρ hok
                    cases he : CoreSem.eval m cx.prog ρ ne with
                    | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
                    | trap =>
                      rw [he] at o1
                      simp only [Clever.Kernel.CoreSem.trap_bind]
                      refine .inl ?_
                      rw [q3.2.1, allOk_record h3 t1 hx1]
                      rcases o1 with o1 | ⟨ht, hm⟩
                      · rw [o1]; rfl
                      · rw [hm, okR_ev.2 ht]; simp
                    | ok res =>
                      obtain ⟨nv, ρ1⟩ := res
                      rw [he] at o1
                      obtain ⟨hok1, hrel1, henv1⟩ := o1
                      simp only [Clever.Kernel.CoreSem.ok_bind]
                      cases het : eraseTyT t with
                      | buf ety =>
                        have hty : CoreSem.hasTy cx.prog t (.seq ety []) = true := by
                          simp [CoreSem.hasTy, het, eraseTyT_buf_idem het, tyEq_refl, CoreSem.hasTyAll]
                        have htyT := tyOf_tyok' hG.q.kpre hty h5
                        obtain ⟨hd_eq, -⟩ := listElem_tyok h7 htyT hG.q.kpre hG.q.ext hG.dok
                        refine ⟨by rw [q3.2.1, allOk_record h3 t1 hx1, hok1, okR_ok hrel1.1]; rfl,
                          ⟨by simp [ev, denWith, nilTm, Op1.eval, Res.bind, Res.ofOption, enc, ← hd_eq,
                            listLit, encs], htyT⟩,
                          by rw [q3.1, (record_fns h3).2.2.2.1]; exact henv1⟩
                      | _ => trivial
        | bufLit bytes =>
          cases pls with
          | cons _ _ => simp [fragSliceOp] at hf
          | nil =>
            cases args with
            | cons _ _ => simp [fragSliceOp] at hf
            | nil =>
              obtain ⟨⟨T, d, E⟩, s1, hlt, h4⟩ := bind_ok h
              obtain ⟨h1, h3⟩ := listT_ok hlt
              obtain ⟨rfl, hs1⟩ := pure_ok h4; subst s'
              have q1 := tyOf_q' h1
              refine ⟨q1.step, leaf_nc q1 (fun _ => rfl), q1.gs, fun K A m ρ O _ hG hρ hok => ?_⟩
              cases m with
              | zero => trivial
              | succ m =>
                simp only [CoreSem.eval]
                cases het : eraseTyT t with
                | buf ety =>
                  cases ety with
                  | uint w =>
                    cases w with
                    | w8 =>
                      have hty : CoreSem.hasTy cx.prog t
                          (.seq (.uint .w8) (bytes.map fun b => .word .w8 (b % 256))) = true := by
                        have hall : ∀ bs : List Nat, CoreSem.hasTyAll cx.prog (.uint .w8)
                            (bs.map fun b => .word .w8 (b % 256)) = true := by
                          intro bs
                          induction bs with
                          | nil => rfl
                          | cons b bs ihb =>
                            simp only [List.map_cons, CoreSem.hasTyAll, Bool.and_eq_true]
                            exact ⟨by
                              have hlt : b % 256 < 2 ^ 8 := Nat.mod_lt b (by decide : 0 < 256)
                              simp [CoreSem.hasTy, eraseTyT, Width.bits, hlt], ihb⟩
                        simp [CoreSem.hasTy, het, eraseTyT, tyEq, hall bytes]
                      have htyT := tyOf_tyok' hG.q.kpre hty h1
                      obtain ⟨hd_eq, -⟩ := listElem_tyok h3 htyT hG.q.kpre hG.q.ext hG.dok
                      refine ⟨by rw [q1.2.1]; exact hok, ⟨?_, htyT⟩, by rw [q1.1]; exact hρ⟩
                      simp only [ev, denWith, enc, encs_eq_map, List.map_map, Function.comp_def, Width.bits]
                      change Res.ok (listLit d _) = Res.ok (listLit (dIdx K (.buf (.uint .w8))) _)
                      rw [hd_eq]
                      congr 1
                      exact ev_listLit_bytes _ bytes
                    | _ => trivial
                  | _ => trivial
                | _ => trivial
        | bufOfSlice =>
          cases pls with
          | nil => simp [fragSliceOp] at hf
          | cons pl pls =>
            cases pls with
            | cons _ _ => simp [fragSliceOp] at hf
            | nil =>
              cases args with
              | cons _ _ => simp [fragSliceOp] at hf
              | nil =>
                simp only [fragSliceOp] at hf
                obtain ⟨b, s1, h1, h2⟩ := bind_ok h
                obtain ⟨⟨T, d, E⟩, s2, hlt, h6⟩ := bind_ok h2
                obtain ⟨h3, h5⟩ := listT_ok hlt
                obtain ⟨rfl, hs2⟩ := pure_ok h6; subst s'
                obtain ⟨q1, hnc1, out1⟩ := place_ok (C := C) n cx pl hf s s1 b h1
                have q2 := tyOf_q' h3
                refine ⟨q1.step.trans q2.step,
                  fun _ hn => ⟨q2.nc (q1.nc hn), by rw [q2.size, q1.size]; exact hnc1 _ hn.1⟩,
                  GS.trans q1.step q2.step q1.gs q2.gs, fun K A m ρ O _ hG hρ hok => ?_⟩
                cases m with
                | zero => trivial
                | succ m =>
                  simp only [CoreSem.eval]
                  cases hr : CoreSem.readPlace cx.prog ρ pl with
                  | err => trivial
                  | trap => exact absurd hr (readPlace_ne_trap _ _ _)
                  | ok v =>
                    have hrel := out1 K A ρ v (KPre.of_step q2.step hG.q.kpre) hρ hr
                    simp only [Clever.Kernel.CoreSem.ok_bind]
                    cases v with
                    | seq e0 xs =>
                      cases het : eraseTyT t with
                      | buf ety =>
                        by_cases heq0 : tyEq (eraseTyT e0) ety = true
                        · simp only [heq0, ite_true, CoreSem.typed]
                          have he0 : eraseTyT e0 = ety := (tyEq_iff _ _).1 heq0
                          by_cases hty : CoreSem.hasTy cx.prog t (.seq ety xs) = true
                          · simp only [hty, ite_true, OutE]
                            have htyT := tyOf_tyok' hG.q.kpre hty h3
                            refine ⟨by rw [q2.2.1, q1.2.1]; exact hok, ⟨?_, htyT⟩,
                              by rw [q2.1, q1.1]; exact hρ⟩
                            have hd_eq : dIdx K (.buf ety) = dIdx K (.buf e0) := by
                              simp only [dIdx, eraseTyT, he0, eraseTyT_buf_idem het]
                            rw [hrel.1]; simp only [enc, hd_eq]
                          · simp [hty, OutE]
                        · simp [heq0, OutE]
                      | _ => trivial
                    | _ => trivial
        | bufZeros =>
          cases pls with
          | cons _ _ => simp [fragSliceOp] at hf
          | nil =>
            cases args with
            | nil => simp [fragSliceOp] at hf
            | cons ne args =>
              cases args with
              | cons _ _ => simp [fragSliceOp] at hf
              | nil =>
                simp only [fragSliceOp] at hf
                obtain ⟨x, s1, h1, h2⟩ := bind_ok h
                obtain ⟨⟨T, d, E⟩, s2, hlt, h6⟩ := bind_ok h2
                obtain ⟨h3, h5⟩ := listT_ok hlt
                dsimp only at h6
                have hz_bind : ∃ z,
                    ((∃ w, E = .bv w ∧ z = Tm.bvLit w 0) ∨ (E = .bool ∧ z = Tm.ff)) ∧
                    (do let fi ← repFn d E; let ntm ← idx64 x; pure (TT.mk (.call fi (pairTm ntm z)) T)) s2 =
                      .ok (r, s') := by
                  cases E with
                  | bv w =>
                    refine ⟨Tm.bvLit w 0, .inl ⟨w, rfl, rfl⟩, h6⟩
                  | bool =>
                    refine ⟨Tm.ff, .inr ⟨rfl, rfl⟩, h6⟩
                  | _ =>
                    obtain ⟨_, _, hr, _⟩ := bind_ok h6
                    exact absurd hr refuse_ne
                obtain ⟨z, hz_cases, h8⟩ := hz_bind
                obtain ⟨fi, s3, h9, h10⟩ := bind_ok h8
                obtain ⟨ntm, s3a, h11, h12⟩ := bind_ok h10
                obtain ⟨hs3a, hntm_cb, hntm_trap, hntm_eval⟩ := idx64_ok (C := C) (Tot := Tot) h11; subst s3a
                obtain ⟨rfl, hs3⟩ := pure_ok h12; subst s'
                have hz_cb : ∀ N, cbelow N z = true := fun N => by
                  rcases hz_cases with ⟨w, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
                obtain ⟨st1, nc1, gs1, out1⟩ := (ih n (by omega)).e cx ne hf hP s s1 x h1
                have q2 := tyOf_q' h3
                obtain ⟨hf3, hmem3, hlt3⟩ := helperFn_spec h9
                have st3 := hf3.step
                have st23 := q2.step.trans st3
                refine ⟨st1.trans st23, fun hT' hn => ?_,
                  GS.trans st1 st23 gs1 (GS.trans q2.step st3 q2.gs hf3.gs),
                  fun K A m ρ O hN hG hρ hok => ?_⟩
                · obtain ⟨n1, hx1⟩ := nc1 (TP.of_step st23 hT') hn
                  have n2 := q2.nc n1
                  refine ⟨hf3.nc n2, ?_⟩
                  simp [cbelow, pairTm, hlt3 n2, hntm_cb _ (cb_mono st23.fns.size _ hx1), hz_cb]
                · cases m with
                  | zero => trivial
                  | succ m =>
                    simp only [CoreSem.eval]
                    have o1 := out1 K A m ρ O hN (hG.dn.l st23) hρ hok
                    cases he : CoreSem.eval m cx.prog ρ ne with
                    | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
                    | trap =>
                      rw [he] at o1
                      simp only [Clever.Kernel.CoreSem.trap_bind]
                      rcases o1 with o1 | ⟨ht, hm⟩
                      · exact .inl (allOk_false_step st23 o1)
                      · obtain ⟨hnt, hnm⟩ := hntm_trap A ⟨ht, hm⟩
                        refine .inr ⟨?_, by simp [mayFail0, mayFailT, pairTm, hnm]⟩
                        simp only [ev, denWith, pairTm] at hnt ⊢; rw [hnt]; rfl
                    | ok res =>
                      obtain ⟨nv, ρ1⟩ := res
                      rw [he] at o1
                      obtain ⟨hok1, hrel1, henv1⟩ := o1
                      simp only [Clever.Kernel.CoreSem.ok_bind]
                      have hidx := hntm_eval K A nv hrel1
                      cases hk : CoreSem.idxToNat nv with
                      | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
                      | trap =>
                        rw [hk] at hidx
                        simp only [Clever.Kernel.CoreSem.trap_bind]
                        refine .inr ⟨?_, by simp [mayFail0, mayFailT, pairTm, hidx.2]⟩
                        simp only [ev, denWith, pairTm] at hidx ⊢; rw [hidx.1]; rfl
                      | ok k =>
                        rw [hk] at hidx
                        obtain ⟨hntm_ok, hk64⟩ := hidx
                        simp only [Clever.Kernel.CoreSem.ok_bind]
                        cases het : eraseTyT t with
                        | buf ety =>
                          cases hzv : CoreSem.zeroOfTy ety with
                          | none => simp [het, hzv, OutE]
                          | some zv =>
                            simp only [het, hzv, pure, OutE]
                            have hzv_ty : CoreSem.hasTy cx.prog ety zv = true := by
                              cases ety <;> simp [CoreSem.zeroOfTy] at hzv
                              case bool => subst hzv; simp [CoreSem.hasTy, eraseTyT]
                              case uint w => subst hzv; simp [CoreSem.hasTy, eraseTyT, Nat.two_pow_pos]
                              case sint w => subst hzv; simp [CoreSem.hasTy, eraseTyT, Nat.two_pow_pos]
                            have hty_seq : CoreSem.hasTy cx.prog t (.seq ety (List.replicate k zv)) = true := by
                              have hall : ∀ k0 : Nat, CoreSem.hasTyAll cx.prog ety (List.replicate k0 zv) = true := by
                                intro k0
                                induction k0 with
                                | zero => rfl
                                | succ k' ihk =>
                                  simp only [List.replicate_succ, CoreSem.hasTyAll, hzv_ty, Bool.true_and]
                                  exact ihk
                              simp only [CoreSem.hasTy, het, eraseTyT_buf_idem het, tyEq_refl, Bool.true_and]
                              exact hall k
                            have htyT := tyOf_tyok' (KPre.of_step st3 hG.q.kpre) hty_seq h3
                            obtain ⟨hd_eq, hE_tyok⟩ := listElem_tyok h5 htyT
                              (KPre.of_step st3 hG.q.kpre) (hG.q.ext.of_fp st3.dext st3.fns) hG.dok
                            have hE_zv : TyOK K E zv := hE_tyok zv hzv_ty
                            have hz_ev : ev C A z = .ok (enc K zv) := by
                              cases ety <;> simp [CoreSem.zeroOfTy] at hzv <;> subst hzv
                              case bool =>
                                have : E = .bool := hE_zv
                                rcases hz_cases with ⟨_, h1, _⟩ | ⟨_, rfl⟩
                                · rw [this] at h1; cases h1
                                · rfl
                              case uint w =>
                                have : E = .bv w.bits := hE_zv.1
                                rcases hz_cases with ⟨w', h1, rfl⟩ | ⟨h1, _⟩
                                · rw [this] at h1; cases h1; rfl
                                · rw [this] at h1; cases h1
                              case sint w =>
                                have : E = .bv w.bits := hE_zv.1
                                rcases hz_cases with ⟨w', h1, rfl⟩ | ⟨h1, _⟩
                                · rw [this] at h1; cases h1; rfl
                                · rw [this] at h1; cases h1
                            have hrep := repFn_eval (C := C) (sf := sf) (d := d) (i := fi) hG.hok
                              (helper_in_sf hmem3 hG.q.ext) k (enc K zv) hk64
                            refine ⟨by rw [hf3.2.1, q2.2.1]; exact hok1, ⟨?_, htyT⟩,
                              by rw [hf3.1, q2.1]; exact henv1⟩
                            simp only [ev, denWith, pairTm] at hntm_ok hz_ev ⊢
                            rw [hntm_ok, hz_ev]
                            simp only [Res.bind, Op2.eval, Res.ofOption]
                            rw [hrep, enc, ← hd_eq, encs_replicate]
                        | _ => trivial
        | bufPush =>
          cases pls with
          | nil => simp [fragSliceOp] at hf
          | cons pl pls =>
            cases pls with
            | cons _ _ => simp [fragSliceOp] at hf
            | nil =>
              cases pl with
              | var vpos x vu =>
                cases args with
                | nil => simp [fragSliceOp] at hf
                | cons ve args =>
                  cases args with
                  | cons _ _ => simp [fragSliceOp] at hf
                  | nil =>
                    simp only [fragSliceOp] at hf
                    obtain ⟨b, s1, h1, h2⟩ := bind_ok h
                    obtain ⟨xv, s2, h3, h4⟩ := bind_ok h2
                    obtain ⟨de, s2a, h5, h6⟩ := bind_ok h4
                    obtain ⟨d, E⟩ := de
                    obtain ⟨hs2a, hbT, _, _⟩ := listElem_ok h5; subst s2a
                    obtain ⟨atm, s3, h7, h8⟩ := bind_ok h6
                    simp only [appTm] at h7
                    obtain ⟨ai, s3a, h7a, h7b⟩ := bind_ok h7
                    obtain ⟨rfl, hs3a⟩ := pure_ok h7b; subst s3
                    obtain ⟨_, s4, h9, h10⟩ := bind_ok h8
                    obtain ⟨rfl, hs4⟩ := pure_ok h10; subst s'
                    obtain ⟨q1, hnc1, out1⟩ := place_ok (C := C) n cx (.var vpos x vu) rfl s s1 b h1
                    obtain ⟨st2, nc2, gs2, out2⟩ := (ih n (by omega)).e cx ve hf hP s1 s2 xv h3
                    obtain ⟨hf3, hmem3, hlt3⟩ := helperFn_spec h7a
                    have st3 := hf3.step
                    obtain ⟨s3r, hrec, hbv⟩ := assignPlace_var_ok h9
                    obtain ⟨st4, gs4, hnc4⟩ := assignPlace_var_step (C := C) (Tot := Tot) (sf := sf) h9
                    have st34 := st3.trans st4
                    have st234 := st2.trans st34
                    refine ⟨q1.step.trans st234, fun hT' hn => ?_,
                      GS.trans q1.step st234 q1.gs (GS.trans st2 st34 gs2 (GS.trans st3 st4 hf3.gs gs4)),
                      fun K A m ρ O hN hG hρ hok => ?_⟩
                    · obtain ⟨n2, hx2⟩ := nc2 (TP.of_step st34 hT') (q1.nc hn)
                      have n3 := hf3.nc n2
                      have hcb_app : cbelow s3a.fns.size
                          (.call ai (pairTm b.tm (consTm d xv.tm (nilTm d)))) = true := by
                        simp [cbelow, pairTm, consTm, nilTm, hlt3 n2,
                          cb_mono (st2.trans st3).fns.size _ (by rw [q1.size]; exact hnc1 _ hn.1),
                          cb_mono st3.fns.size _ hx2]
                      exact ⟨hnc4 (TP.of_step st4 hT') n3 hcb_app, rfl⟩
                    · cases m with
                      | zero => trivial
                      | succ m =>
                        simp only [CoreSem.eval]
                        cases hlu : ρ.lookup x with
                        | none => trivial
                        | some bv =>
                          cases bv with
                          | seq ety xs =>
                            have hrel_b := out1 K A ρ (.seq ety xs) (KPre.of_step st234 hG.q.kpre) hρ
                              (by simp [CoreSem.readPlace, hlu])
                            have hrb := hrel_b.1
                            obtain ⟨hd_eq, -⟩ := listElem_tyok h5 hrel_b.2
                              (KPre.of_step st34 hG.q.kpre) (hG.q.ext.of_fp st34.dext st34.fns) hG.dok
                            have t3 := TP.of_step st4 hG.q.tp
                            obtain ⟨n2, hx2⟩ := nc2 (TP.of_step st34 hG.q.tp) (q1.nc hN)
                            have hcb_app : cbelow s3a.fns.size
                                (.call ai (pairTm b.tm (consTm d xv.tm (nilTm d)))) = true := by
                              simp [cbelow, pairTm, consTm, nilTm, hlt3 n2,
                                cb_mono (st2.trans st3).fns.size _ (by rw [q1.size]; exact hnc1 _ hN.1),
                                cb_mono st3.fns.size _ hx2]
                            have o2 := out2 K A m ρ O (q1.nc hN) ((hG.dn.r q1.step).l st34)
                              (by rw [q1.1]; exact hρ) (by rw [q1.2.1]; exact hok)
                            cases he : CoreSem.eval m cx.prog ρ ve with
                            | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
                            | trap =>
                              rw [he] at o2
                              simp only [Clever.Kernel.CoreSem.trap_bind]
                              refine .inl ?_
                              rcases o2 with o2 | ⟨ht, hm⟩
                              · exact allOk_false_step st34 o2
                              · have htrap_app : ev C A (.call ai (pairTm b.tm (consTm d xv.tm (nilTm d)))) = .trap := by
                                  simp only [ev, denWith, pairTm, consTm, nilTm] at hrb ht ⊢
                                  rw [hrb, ht]; rfl
                                have hmf_app : mayFail0 Tot (.call ai (pairTm b.tm (consTm d xv.tm (nilTm d)))) = true := by
                                  simp [mayFail0, mayFailT, pairTm, consTm, nilTm, hm]
                                rw [(bindVar_ok hbv), allOk_record hrec t3 hcb_app, hmf_app, okR_ev.2 htrap_app]
                                simp
                            | ok res =>
                              obtain ⟨val, ρ1⟩ := res
                              rw [he] at o2
                              obtain ⟨hok2, hrel2, henv2⟩ := o2
                              have hr2 := hrel2.1
                              simp only [Clever.Kernel.CoreSem.ok_bind]
                              by_cases hval_ty : CoreSem.hasTy cx.prog ety val = true
                              · simp only [hval_ty, ite_true, pure, OutE]
                                have happ := appFn_eval (C := C) (sf := sf) (d := d) (i := ai) hG.hok
                                  (helper_in_sf hmem3 (hG.q.ext.of_fp st4.dext st4.fns))
                                  (encs K xs) [enc K val]
                                have hev_app : ev C A (.call ai (pairTm b.tm (consTm d xv.tm (nilTm d)))) =
                                    .ok (enc K (.seq ety (xs ++ [val]))) := by
                                  simp only [ev, denWith, pairTm, consTm, nilTm] at hrb hr2 ⊢
                                  rw [hrb, hr2]
                                  simp only [Res.bind, Op2.eval, Op1.eval, Res.ofOption, enc, ← hd_eq]
                                  rw [show Val.tag d 1 ((enc K val).pair (Val.tag d 0 Val.unit)) =
                                      listLit d [enc K val] from rfl, happ, encs_append]; rfl
                                have hok4 : allOk C A s4.eff.toList = true := by
                                  rw [bindVar_ok hbv, allOk_record hrec t3 hcb_app, hf3.2.1, hok2,
                                    okR_ok hev_app]; rfl
                                refine ⟨hok4, ⟨rfl, trivial⟩, ?_⟩
                                rw [bindVar_ok hbv, (record_fns hrec).2.2.2.1, hf3.1]
                                exact henv2.set ⟨hev_app, hrel_b.2⟩
                              · simp [hval_ty, OutE]
                          | _ => trivial
              | _ => simp [fragSliceOp] at hf
        | bufAppend =>
          cases pls with
          | nil => simp [fragSliceOp] at hf
          | cons pl1 pls =>
            cases pl1 with
            | var vpos x vu =>
              cases pls with
              | nil => simp [fragSliceOp] at hf
              | cons pl2 pls =>
                cases pls with
                | cons _ _ => simp [fragSliceOp] at hf
                | nil =>
                  cases args with
                  | cons _ _ => simp [fragSliceOp] at hf
                  | nil =>
                    simp only [fragSliceOp] at hf
                    obtain ⟨b, s1, h1, h2⟩ := bind_ok h
                    obtain ⟨c, s2, h3, h4⟩ := bind_ok h2
                    obtain ⟨de, s2a, h5, h6⟩ := bind_ok h4
                    obtain ⟨d, E⟩ := de
                    obtain ⟨hs2a, hbT, _, _⟩ := listElem_ok h5; subst s2a
                    obtain ⟨atm, s3, h7, h8⟩ := bind_ok h6
                    simp only [appTm] at h7
                    obtain ⟨ai, s3a, h7a, h7b⟩ := bind_ok h7
                    obtain ⟨rfl, hs3a⟩ := pure_ok h7b; subst s3
                    obtain ⟨_, s4, h9, h10⟩ := bind_ok h8
                    obtain ⟨rfl, hs4⟩ := pure_ok h10; subst s'
                    obtain ⟨q1, hnc1, out1⟩ := place_ok (C := C) n cx (.var vpos x vu) rfl s s1 b h1
                    obtain ⟨q2, hnc2, out2⟩ := place_ok (C := C) n cx pl2 hf s1 s2 c h3
                    obtain ⟨hf3, hmem3, hlt3⟩ := helperFn_spec h7a
                    have st3 := hf3.step
                    obtain ⟨s3r, hrec, hbv⟩ := assignPlace_var_ok h9
                    obtain ⟨st4, gs4, hnc4⟩ := assignPlace_var_step (C := C) (Tot := Tot) (sf := sf) h9
                    have st34 := st3.trans st4
                    have st234 := q2.step.trans st34
                    refine ⟨q1.step.trans st234, fun hT' hn => ?_,
                      GS.trans q1.step st234 q1.gs (GS.trans q2.step st34 q2.gs (GS.trans st3 st4 hf3.gs gs4)),
                      fun K A m ρ O hN hG hρ hok => ?_⟩
                    · have n2 := q2.nc (q1.nc hn)
                      have n3 := hf3.nc n2
                      have hcb_app : cbelow s3a.fns.size (.call ai (pairTm b.tm c.tm)) = true := by
                        simp only [cbelow, pairTm, Bool.and_eq_true, decide_eq_true_eq]
                        exact ⟨hlt3 n2,
                          cb_mono (q2.step.trans st3).fns.size _ (by rw [q1.size]; exact hnc1 _ hn.1),
                          cb_mono st3.fns.size _ (by rw [q2.size]; exact hnc2 _ (q1.nc hn).1)⟩
                      exact ⟨hnc4 (TP.of_step st4 hT') n3 hcb_app, rfl⟩
                    · cases m with
                      | zero => trivial
                      | succ m =>
                        simp only [CoreSem.eval]
                        cases hlu : ρ.lookup x with
                        | none => trivial
                        | some bv =>
                          cases bv with
                          | seq ety xs =>
                            cases hr2 : CoreSem.readPlace cx.prog ρ pl2 with
                            | err => trivial
                            | trap => exact absurd hr2 (readPlace_ne_trap _ _ _)
                            | ok v2 =>
                              simp only [Clever.Kernel.CoreSem.ok_bind]
                              cases v2 with
                              | seq ety2 ys =>
                                by_cases hcond : (tyEq (eraseTyT ety2) (eraseTyT ety) && CoreSem.hasTyAll cx.prog ety ys) = true
                                · simp only [hcond, ite_true, pure, OutE]
                                  simp only [Bool.and_eq_true] at hcond
                                  have he2 : eraseTyT ety2 = eraseTyT ety := (tyEq_iff _ _).1 hcond.1
                                  have hrel_b := out1 K A ρ (.seq ety xs) (KPre.of_step st234 hG.q.kpre) hρ
                                    (by simp [CoreSem.readPlace, hlu])
                                  have hrel_c := out2 K A ρ (.seq ety2 ys) (KPre.of_step st34 hG.q.kpre)
                                    (by rw [q1.1]; exact hρ) hr2
                                  have hrb := hrel_b.1; have hrc := hrel_c.1
                                  obtain ⟨hd_eq, -⟩ := listElem_tyok h5 hrel_b.2
                                    (KPre.of_step st34 hG.q.kpre) (hG.q.ext.of_fp st34.dext st34.fns) hG.dok
                                  have hd2_eq : dIdx K (.buf ety2) = d := by
                                    rw [hd_eq]; simp only [dIdx, eraseTyT, he2]
                                  have happ := appFn_eval (C := C) (sf := sf) (d := d) (i := ai) hG.hok
                                    (helper_in_sf hmem3 (hG.q.ext.of_fp st4.dext st4.fns))
                                    (encs K xs) (encs K ys)
                                  have hev_app : ev C A (.call ai (pairTm b.tm c.tm)) =
                                      .ok (enc K (.seq ety (xs ++ ys))) := by
                                    simp only [ev, denWith, pairTm] at hrb hrc ⊢
                                    rw [hrb, hrc]
                                    simp only [Res.bind, Op2.eval, Res.ofOption, enc, ← hd_eq, hd2_eq]
                                    rw [happ, encs_append]
                                  have t3 := TP.of_step st4 hG.q.tp
                                  have n2 := q2.nc (q1.nc hN)
                                  have hcb_app : cbelow s3a.fns.size (.call ai (pairTm b.tm c.tm)) = true := by
                                    simp only [cbelow, pairTm, Bool.and_eq_true, decide_eq_true_eq]
                                    exact ⟨hlt3 n2,
                                      cb_mono (q2.step.trans st3).fns.size _ (by rw [q1.size]; exact hnc1 _ hN.1),
                                      cb_mono st3.fns.size _ (by rw [q2.size]; exact hnc2 _ (q1.nc hN).1)⟩
                                  have hok4 : allOk C A s4.eff.toList = true := by
                                    rw [bindVar_ok hbv, allOk_record hrec t3 hcb_app, hf3.2.1, q2.2.1,
                                      q1.2.1, hok, okR_ok hev_app]; rfl
                                  refine ⟨hok4, ⟨rfl, trivial⟩, ?_⟩
                                  rw [bindVar_ok hbv, (record_fns hrec).2.2.2.1, hf3.1, q2.1, q1.1]
                                  exact hρ.set ⟨hev_app, hrel_b.2⟩
                                · simp [hcond, OutE]
                              | _ => trivial
                          | _ => trivial
            | _ => simp [fragSliceOp] at hf
        | bufTruncate =>
          cases pls with
          | nil => simp [fragSliceOp] at hf
          | cons pl pls =>
            cases pls with
            | cons _ _ => simp [fragSliceOp] at hf
            | nil =>
              cases pl with
              | var vpos x vu =>
                cases args with
                | nil => simp [fragSliceOp] at hf
                | cons ne args =>
                  cases args with
                  | cons _ _ => simp [fragSliceOp] at hf
                  | nil =>
                    simp only [fragSliceOp] at hf
                    obtain ⟨b, s1, h1, h2⟩ := bind_ok h
                    obtain ⟨xv, s2, h3, h4⟩ := bind_ok h2
                    obtain ⟨de, s2a, h5, h6⟩ := bind_ok h4
                    obtain ⟨d, E⟩ := de
                    obtain ⟨hs2a, hbT, _, _⟩ := listElem_ok h5; subst s2a
                    obtain ⟨ti, s3, h7, h8⟩ := bind_ok h6
                    obtain ⟨ntm, s3a, h9, h10⟩ := bind_ok h8
                    obtain ⟨hs3a, hntm_cb, hntm_trap, hntm_eval⟩ := idx64_ok (C := C) (Tot := Tot) h9; subst s3a
                    obtain ⟨_, s4, h11, h12⟩ := bind_ok h10
                    obtain ⟨rfl, hs4⟩ := pure_ok h12; subst s'
                    obtain ⟨q1, hnc1, out1⟩ := place_ok (C := C) n cx (.var vpos x vu) rfl s s1 b h1
                    obtain ⟨st2, nc2, gs2, out2⟩ := (ih n (by omega)).e cx ne hf hP s1 s2 xv h3
                    obtain ⟨hf3, hmem3, hlt3⟩ := helperFn_spec h7
                    have st3 := hf3.step
                    obtain ⟨s3r, hrec, hbv⟩ := assignPlace_var_ok h11
                    obtain ⟨st4, gs4, hnc4⟩ := assignPlace_var_step (C := C) (Tot := Tot) (sf := sf) h11
                    have st34 := st3.trans st4
                    have st234 := st2.trans st34
                    refine ⟨q1.step.trans st234, fun hT' hn => ?_,
                      GS.trans q1.step st234 q1.gs (GS.trans st2 st34 gs2 (GS.trans st3 st4 hf3.gs gs4)),
                      fun K A m ρ O hN hG hρ hok => ?_⟩
                    · obtain ⟨n2, hx2⟩ := nc2 (TP.of_step st34 hT') (q1.nc hn)
                      have n3 := hf3.nc n2
                      have hcb_tk : cbelow s3.fns.size (.call ti (pairTm b.tm ntm)) = true := by
                        simp only [cbelow, pairTm, Bool.and_eq_true, decide_eq_true_eq]
                        exact ⟨hlt3 n2,
                          cb_mono (st2.trans st3).fns.size _ (by rw [q1.size]; exact hnc1 _ hn.1),
                          hntm_cb _ (cb_mono st3.fns.size _ hx2)⟩
                      exact ⟨hnc4 (TP.of_step st4 hT') n3 hcb_tk, rfl⟩
                    · cases m with
                      | zero => trivial
                      | succ m =>
                        simp only [CoreSem.eval]
                        cases hlu : ρ.lookup x with
                        | none => trivial
                        | some bv =>
                          cases bv with
                          | seq ety xs =>
                            have hrel_b := out1 K A ρ (.seq ety xs) (KPre.of_step st234 hG.q.kpre) hρ
                              (by simp [CoreSem.readPlace, hlu])
                            have hrb := hrel_b.1
                            obtain ⟨hd_eq, -⟩ := listElem_tyok h5 hrel_b.2
                              (KPre.of_step st34 hG.q.kpre) (hG.q.ext.of_fp st34.dext st34.fns) hG.dok
                            have t3 := TP.of_step st4 hG.q.tp
                            obtain ⟨n2, hx2⟩ := nc2 (TP.of_step st34 hG.q.tp) (q1.nc hN)
                            have hcb_tk : cbelow s3.fns.size (.call ti (pairTm b.tm ntm)) = true := by
                              simp only [cbelow, pairTm, Bool.and_eq_true, decide_eq_true_eq]
                              exact ⟨hlt3 n2,
                                cb_mono (st2.trans st3).fns.size _ (by rw [q1.size]; exact hnc1 _ hN.1),
                                hntm_cb _ (cb_mono st3.fns.size _ hx2)⟩
                            have o2 := out2 K A m ρ O (q1.nc hN) ((hG.dn.r q1.step).l st34)
                              (by rw [q1.1]; exact hρ) (by rw [q1.2.1]; exact hok)
                            cases he : CoreSem.eval m cx.prog ρ ne with
                            | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
                            | trap =>
                              rw [he] at o2
                              simp only [Clever.Kernel.CoreSem.trap_bind]
                              refine .inl ?_
                              rcases o2 with o2 | ⟨ht, hm⟩
                              · exact allOk_false_step st34 o2
                              · obtain ⟨hnt, hnm⟩ := hntm_trap A ⟨ht, hm⟩
                                have htrap_tk : ev C A (.call ti (pairTm b.tm ntm)) = .trap := by
                                  simp only [ev, denWith, pairTm] at hrb hnt ⊢; rw [hrb, hnt]; rfl
                                have hmf_tk : mayFail0 Tot (.call ti (pairTm b.tm ntm)) = true := by
                                  simp [mayFail0, mayFailT, pairTm, hnm]
                                rw [bindVar_ok hbv, allOk_record hrec t3 hcb_tk, hmf_tk, okR_ev.2 htrap_tk]
                                simp
                            | ok res =>
                              obtain ⟨nv, ρ1⟩ := res
                              rw [he] at o2
                              obtain ⟨hok2, hrel2, henv2⟩ := o2
                              simp only [Clever.Kernel.CoreSem.ok_bind]
                              have hidx := hntm_eval K A nv hrel2
                              cases hk : CoreSem.idxToNat nv with
                              | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
                              | trap =>
                                rw [hk] at hidx
                                simp only [Clever.Kernel.CoreSem.trap_bind]
                                refine .inl ?_
                                have htrap_tk : ev C A (.call ti (pairTm b.tm ntm)) = .trap := by
                                  have hi1 := hidx.1
                                  simp only [ev, denWith, pairTm] at hrb hi1 ⊢; rw [hrb, hi1]; rfl
                                have hmf_tk : mayFail0 Tot (.call ti (pairTm b.tm ntm)) = true := by
                                  simp [mayFail0, mayFailT, pairTm, hidx.2]
                                rw [bindVar_ok hbv, allOk_record hrec t3 hcb_tk, hmf_tk, okR_ev.2 htrap_tk]
                                simp
                              | ok k =>
                                rw [hk] at hidx
                                obtain ⟨hntm_ok, hk64⟩ := hidx
                                simp only [Clever.Kernel.CoreSem.ok_bind]
                                have htake := takeFn_eval (C := C) (sf := sf) (d := d) (i := ti) hG.hok
                                  (helper_in_sf hmem3 (hG.q.ext.of_fp st4.dext st4.fns))
                                  (encs K xs) k hk64
                                have hev_tk : ev C A (.call ti (pairTm b.tm ntm)) =
                                    .ok (enc K (.seq ety (xs.take k))) := by
                                  simp only [ev, denWith, pairTm] at hrb hntm_ok ⊢
                                  rw [hrb, hntm_ok]
                                  simp only [Res.bind, Op2.eval, Res.ofOption, enc, ← hd_eq]
                                  rw [htake, encs_take]
                                have hok4 : allOk C A s4.eff.toList = true := by
                                  rw [bindVar_ok hbv, allOk_record hrec t3 hcb_tk, hf3.2.1, hok2,
                                    okR_ok hev_tk]; rfl
                                refine ⟨hok4, ⟨rfl, trivial⟩, ?_⟩
                                rw [bindVar_ok hbv, (record_fns hrec).2.2.2.1, hf3.1]
                                exact henv2.set ⟨hev_tk, hrel_b.2⟩
                          | _ => trivial
              | _ => simp [fragSliceOp] at hf
        | bufResize | bufResizeUninit =>
          cases pls with
          | nil => simp [fragSliceOp] at hf
          | cons pl pls =>
            cases pls with
            | cons _ _ => simp [fragSliceOp] at hf
            | nil =>
              cases pl with
              | var vpos x vu =>
                cases args with
                | nil => simp [fragSliceOp] at hf
                | cons ne args =>
                  cases args with
                  | nil => simp [fragSliceOp] at hf
                  | cons fe args =>
                    cases args with
                    | cons _ _ => simp [fragSliceOp] at hf
                    | nil =>
                      simp only [fragSliceOp, Bool.and_eq_true] at hf
                      obtain ⟨b, s1, h1, h2⟩ := bind_ok h
                      obtain ⟨xv, s2, h3, h4⟩ := bind_ok h2
                      obtain ⟨fv, s3, h5, h6⟩ := bind_ok h4
                      obtain ⟨_, s4, h7, h8⟩ := bind_ok h6
                      obtain ⟨de, s4a, h9, h10⟩ := bind_ok h8
                      obtain ⟨d, E⟩ := de
                      obtain ⟨hs4a, hbT, _, _⟩ := listElem_ok h9; subst s4a
                      obtain ⟨nn, s4b, h11, h12⟩ := bind_ok h10
                      obtain ⟨hs4b, hnn_cb, hnn_trap, hnn_eval⟩ := idx64_ok (C := C) (Tot := Tot) h11; subst s4b
                      obtain ⟨ltm, s5, h13, h14⟩ := bind_ok h12
                      simp only [lenTm] at h13
                      obtain ⟨li, s5a, h13a, h13b⟩ := bind_ok h13
                      obtain ⟨rfl, hs5a⟩ := pure_ok h13b; subst s5a
                      obtain ⟨ri, s6, h15, h16⟩ := bind_ok h14
                      obtain ⟨grow, s7, h17, h18⟩ := bind_ok h16
                      simp only [appTm] at h17
                      obtain ⟨ai, s7a, h17a, h17b⟩ := bind_ok h17
                      obtain ⟨rfl, hs7a⟩ := pure_ok h17b; subst s7a
                      obtain ⟨ti, s8, h19, h20⟩ := bind_ok h18
                      obtain ⟨_, s9, h21, h22⟩ := bind_ok h20
                      obtain ⟨rfl, hs9⟩ := pure_ok h22; subst s'
                      obtain ⟨q1, hnc1, out1⟩ := place_ok (C := C) n cx (.var vpos x vu) rfl s s1 b h1
                      obtain ⟨st2, nc2, gs2, out2⟩ := (ih n (by omega)).e cx ne hf.1 hP s1 s2 xv h3
                      obtain ⟨st3, nc3, gs3, out3⟩ := (ih n (by omega)).e cx fe hf.2 hP s2 s3 fv h5
                      have st4 := record_step h7
                      obtain ⟨hf5, hmem5, hlt5⟩ := helperFn_spec h13a
                      obtain ⟨hf6, hmem6, hlt6⟩ := helperFn_spec h15
                      obtain ⟨hf7, hmem7, hlt7⟩ := helperFn_spec h17a
                      obtain ⟨hf8, hmem8, hlt8⟩ := helperFn_spec h19
                      have st5 := hf5.step; have st6 := hf6.step; have st7 := hf7.step; have st8 := hf8.step
                      obtain ⟨s8r, hrec9, hbv9⟩ := assignPlace_var_ok h21
                      obtain ⟨st9, gs9, hnc9⟩ := assignPlace_var_step (C := C) (Tot := Tot) (sf := sf) h21
                      have st58 := st5.trans (st6.trans (st7.trans st8))
                      have st49 := st4.trans (st58.trans st9)
                      have st39 := st3.trans st49
                      have st29 := st2.trans st39
                      let resTm : Tm := .ite (.op2 (.cmp .ule) nn (.call li b.tm))
                        (.call ti (pairTm b.tm nn))
                        (.call ai (pairTm b.tm (.call ri (pairTm (.op2 (.bin .sub) nn (.call li b.tm)) fv.tm))))
                      have hcb_res : ∀ hn1 : NC Tot s, TP Tot s9 →
                          NC Tot s8 ∧ cbelow s8.fns.size resTm = true := by
                        intro hn1 hT'
                        obtain ⟨n2, hx2⟩ := nc2 (TP.of_step st39 hT') (q1.nc hn1)
                        obtain ⟨n3, hf3⟩ := nc3 (TP.of_step st49 hT') n2
                        have n4 := record_nc h7 (TP.of_step st49 hT') n3 hf3
                        have n5 := hf5.nc n4; have n6 := hf6.nc n5; have n7 := hf7.nc n6; have n8 := hf8.nc n7
                        have hb8 : cbelow s8.fns.size b.tm = true :=
                          cb_mono (st2.trans (st3.trans (st4.trans st58))).fns.size _
                            (by rw [q1.size]; exact hnc1 _ hn1.1)
                        have hnn8 : cbelow s8.fns.size nn = true :=
                          hnn_cb _ (cb_mono (st3.trans (st4.trans st58)).fns.size _ hx2)
                        have hfv8 : cbelow s8.fns.size fv.tm = true :=
                          cb_mono (st4.trans st58).fns.size _ hf3
                        have hli8 : li < s8.fns.size := Nat.lt_of_lt_of_le (hlt5 n4) (st6.trans (st7.trans st8)).fns.size
                        have hri8 : ri < s8.fns.size := Nat.lt_of_lt_of_le (hlt6 n5) (st7.trans st8).fns.size
                        have hai8 : ai < s8.fns.size := Nat.lt_of_lt_of_le (hlt7 n6) st8.fns.size
                        have hti8 : ti < s8.fns.size := hlt8 n7
                        refine ⟨n8, ?_⟩
                        simp [resTm, cbelow, pairTm, hb8, hnn8, hfv8, hli8, hri8, hai8, hti8]
                      refine ⟨q1.step.trans st29, fun hT' hn => ?_,
                        GS.trans q1.step st29 q1.gs (GS.trans st2 st39 gs2
                          (GS.trans st3 st49 gs3 (GS.trans st4 (st58.trans st9) (record_gs h7)
                            (GS.trans st5 (st6.trans (st7.trans (st8.trans st9))) hf5.gs
                              (GS.trans st6 (st7.trans (st8.trans st9)) hf6.gs
                                (GS.trans st7 (st8.trans st9) hf7.gs
                                  (GS.trans st8 st9 hf8.gs gs9))))))),
                        fun K A m ρ O hN hG hρ hok => ?_⟩
                      · obtain ⟨n8, hcb8⟩ := hcb_res hn hT'
                        exact ⟨hnc9 (TP.of_step st9 hT') n8 hcb8, rfl⟩
                      · cases m with
                        | zero => trivial
                        | succ m =>
                          simp only [CoreSem.eval]
                          cases hlu : ρ.lookup x with
                          | none => trivial
                          | some bv =>
                            cases bv with
                            | seq ety xs =>
                              have hrel_b := out1 K A ρ (.seq ety xs) (KPre.of_step st29 hG.q.kpre) hρ
                                (by simp [CoreSem.readPlace, hlu])
                              obtain ⟨hd_eq, -⟩ := listElem_tyok h9 hrel_b.2
                                (KPre.of_step (st58.trans st9) hG.q.kpre)
                                (hG.q.ext.of_fp (st58.trans st9).dext (st58.trans st9).fns) hG.dok
                              obtain ⟨n2, hx2⟩ := nc2 (TP.of_step st39 hG.q.tp) (q1.nc hN)
                              obtain ⟨n3, hf3⟩ := nc3 (TP.of_step st49 hG.q.tp) n2
                              obtain ⟨n8, hcb8⟩ := hcb_res hN hG.q.tp
                              have t8 := TP.of_step st9 hG.q.tp
                              have t3 := TP.of_step st49 hG.q.tp
                              have o2 := out2 K A m ρ O (q1.nc hN) ((hG.dn.r q1.step).l st39)
                                (by rw [q1.1]; exact hρ) (by rw [q1.2.1]; exact hok)
                              cases he1 : CoreSem.eval m cx.prog ρ ne with
                              | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
                              | trap =>
                                rw [he1] at o2
                                simp only [Clever.Kernel.CoreSem.trap_bind]
                                refine .inl ?_
                                rcases o2 with o2 | ⟨ht, hm⟩
                                · exact allOk_false_step st39 o2
                                · obtain ⟨hnt, hnm⟩ := hnn_trap A ⟨ht, hm⟩
                                  have htr : ev C A resTm = .trap := by
                                    simp only [resTm, ev, denWith] at hnt ⊢; rw [hnt]; rfl
                                  have hmf : mayFail0 Tot resTm = true := by
                                    simp [resTm, mayFail0, mayFailT, hnm]
                                  rw [bindVar_ok hbv9, allOk_record hrec9 t8 hcb8, hmf, okR_ev.2 htr]
                                  simp
                              | ok res1 =>
                                obtain ⟨nv, ρ1⟩ := res1
                                rw [he1] at o2
                                obtain ⟨hok2, hrel2, henv2⟩ := o2
                                simp only [Clever.Kernel.CoreSem.ok_bind]
                                have o3 := out3 K A m ρ1 O n2 ((hG.dn.r (q1.step.trans st2)).l st49) henv2 hok2
                                cases he2 : CoreSem.eval m cx.prog ρ1 fe with
                                | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
                                | trap =>
                                  rw [he2] at o3
                                  simp only [Clever.Kernel.CoreSem.trap_bind]
                                  refine .inl ?_
                                  rcases o3 with o3 | ⟨ht, hm⟩
                                  · exact allOk_false_step st49 o3
                                  · have hok4 : allOk C A s4.eff.toList = false := by
                                      rw [allOk_record h7 t3 hf3, hm, okR_ev.2 ht]; simp
                                    exact allOk_false_step (st58.trans st9) hok4
                                | ok res2 =>
                                  obtain ⟨fv_dv, ρ2⟩ := res2
                                  rw [he2] at o3
                                  obtain ⟨hok3, hrel3, henv3⟩ := o3
                                  simp only [Clever.Kernel.CoreSem.ok_bind]
                                  have hok4 : allOk C A s4.eff.toList = true := by
                                    rw [allOk_record h7 t3 hf3, hok3, okR_ok hrel3.1]; rfl
                                  have hidx := hnn_eval K A nv hrel2
                                  cases hk : CoreSem.idxToNat nv with
                                  | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
                                  | trap =>
                                    rw [hk] at hidx
                                    simp only [Clever.Kernel.CoreSem.trap_bind]
                                    refine .inl ?_
                                    have htr : ev C A resTm = .trap := by
                                      simp only [resTm, ev, denWith] at hidx ⊢; rw [hidx.1]; rfl
                                    have hmf : mayFail0 Tot resTm = true := by
                                      simp [resTm, mayFail0, mayFailT, hidx.2]
                                    rw [bindVar_ok hbv9, allOk_record hrec9 t8 hcb8, hmf, okR_ev.2 htr]
                                    simp
                                  | ok k =>
                                    rw [hk] at hidx
                                    obtain ⟨hnn_ok, hk64⟩ := hidx
                                    simp only [Clever.Kernel.CoreSem.ok_bind]
                                    split
                                    · rename_i hcond
                                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                                      obtain ⟨hlen64, hfv_ty⟩ := hcond
                                      have hlen := lenFn_eval (C := C) (sf := sf) (d := d) (i := li) hG.hok
                                        (helper_in_sf hmem5 (hG.q.ext.of_fp (st6.trans (st7.trans (st8.trans st9))).dext
                                          (st6.trans (st7.trans (st8.trans st9))).fns)) (encs K xs)
                                      have htake := takeFn_eval (C := C) (sf := sf) (d := d) (i := ti) hG.hok
                                        (helper_in_sf hmem8 (hG.q.ext.of_fp st9.dext st9.fns)) (encs K xs) k hk64
                                      have hrep := repFn_eval (C := C) (sf := sf) (d := d) (i := ri) hG.hok
                                        (helper_in_sf hmem6 (hG.q.ext.of_fp (st7.trans (st8.trans st9)).dext
                                          (st7.trans (st8.trans st9)).fns)) (k - xs.length) (enc K fv_dv) (by omega)
                                      have happ := appFn_eval (C := C) (sf := sf) (d := d) (i := ai) hG.hok
                                        (helper_in_sf hmem7 (hG.q.ext.of_fp (st8.trans st9).dext (st8.trans st9).fns))
                                        (encs K xs) (List.replicate (k - xs.length) (enc K fv_dv))
                                      have hrb := hrel_b.1; have hr3 := hrel3.1
                                      have hev_len : ev C A (.call li b.tm) = .ok (.bv 64 (BitVec.ofNat 64 xs.length)) := by
                                        simp only [ev, denWith] at hrb ⊢
                                        rw [hrb]; simp only [Res.bind, enc, ← hd_eq]; rw [hlen, encs_length]
                                      have hev_res : ev C A resTm =
                                          .ok (enc K (.seq ety (if k ≤ xs.length then xs.take k
                                            else xs ++ List.replicate (k - xs.length) fv_dv))) := by
                                        simp only [resTm, ev, denWith, pairTm] at hrb hr3 hnn_ok hev_len ⊢
                                        rw [hnn_ok, hev_len]
                                        simp only [Res.bind, Op2.eval, Clever.Kernel.COp.eval, ule64_eq hk64 hlen64,
                                          dite_true, Res.ofOption, Res.sel]
                                        by_cases hle : k ≤ xs.length
                                        · simp only [hle, decide_true, ite_true]
                                          rw [hrb]
                                          simp only [Res.bind, Op2.eval, Res.ofOption, enc, ← hd_eq]
                                          rw [htake, encs_take]
                                        · simp only [hle, decide_false, ite_false]
                                          have hsub := sub64_eq hk64 (by omega : xs.length ≤ k)
                                          rw [hrb, hr3]
                                          simp only [Res.bind, Op2.eval, Clever.Kernel.BOp.eval, hsub,
                                            dite_true, Res.ofOption, enc, ← hd_eq]
                                          rw [hrep]
                                          simp only [Res.bind, Op2.eval, Res.ofOption]
                                          rw [happ, encs_append, encs_replicate]
                                      have hok9 : allOk C A s9.eff.toList = true := by
                                        rw [bindVar_ok hbv9, allOk_record hrec9 t8 hcb8,
                                          hf8.2.1, hf7.2.1, hf6.2.1, hf5.2.1, hok4, okR_ok hev_res]; rfl
                                      refine ⟨hok9, ⟨rfl, trivial⟩, ?_⟩
                                      rw [bindVar_ok hbv9, (record_fns hrec9).2.2.2.1,
                                        hf8.1, hf7.1, hf6.1, hf5.1, (record_fns h7).2.2.2.1]
                                      exact henv3.set ⟨hev_res, hrel_b.2⟩
                                    · trivial
                            | _ => trivial
              | _ => simp [fragSliceOp] at hf
        | bufSwap =>
          cases pls with
          | nil => simp [fragSliceOp] at hf
          | cons pl pls =>
            cases pls with
            | cons _ _ => simp [fragSliceOp] at hf
            | nil =>
              cases args with
              | nil =>
                -- 0-arg `makeUnique`: reads place and records its traps
                simp only [fragSliceOp] at hf
                obtain ⟨b, s1, h1, h2⟩ := bind_ok h
                obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
                obtain ⟨rfl, rfl⟩ := pure_ok h4
                obtain ⟨q1, hnc1, out1⟩ := place_ok (C := C) n cx pl hf s s1 b h1
                have st2 := record_step h3
                refine ⟨q1.step.trans st2, fun hT' hn => ?_,
                  GS.trans q1.step st2 q1.gs (record_gs h3), fun K A m ρ O hN hG hρ hok => ?_⟩
                · exact ⟨record_nc h3 (TP.of_step st2 hT') (q1.nc hn) (by rw [q1.size]; exact hnc1 _ hn.1), rfl⟩
                · cases m with
                  | zero => trivial
                  | succ m =>
                    simp only [CoreSem.eval]
                    cases hr : CoreSem.readPlace cx.prog ρ pl with
                    | err => trivial
                    | trap => exact absurd hr (readPlace_ne_trap _ _ _)
                    | ok v =>
                      have hrel := out1 K A ρ v (KPre.of_step st2 hG.q.kpre) hρ hr
                      have t1 := TP.of_step st2 hG.q.tp
                      have hb1 : cbelow s1.fns.size b.tm = true := by rw [q1.size]; exact hnc1 _ hN.1
                      exact ⟨by rw [allOk_record h3 t1 hb1, q1.2.1, hok, okR_ok hrel.1]; rfl,
                        ⟨rfl, trivial⟩, by rw [(record_fns h3).2.2.2.1, q1.1]; exact hρ⟩
              | cons ie args =>
                cases args with
                | nil => simp [fragSliceOp] at hf
                | cons je args =>
                  cases args with
                  | cons _ _ => simp [fragSliceOp] at hf
                  | nil =>
                    cases pl with
                    | var vpos x vu =>
                      simp only [fragSliceOp, Bool.and_eq_true] at hf
                      obtain ⟨b, s1, h1, h2⟩ := bind_ok h
                      obtain ⟨iv, s2, h3, h4⟩ := bind_ok h2
                      obtain ⟨jv, s3, h5, h6⟩ := bind_ok h4
                      obtain ⟨de, s3a, h7, h8⟩ := bind_ok h6
                      obtain ⟨d, E⟩ := de
                      obtain ⟨hs3a, hbT, _, _⟩ := listElem_ok h7; subst s3a
                      obtain ⟨ii, s3b, h9, h10⟩ := bind_ok h8
                      obtain ⟨hs3b, hii_cb, hii_trap, hii_eval⟩ := idx64_ok (C := C) (Tot := Tot) h9; subst s3b
                      obtain ⟨jj, s3c, h11, h12⟩ := bind_ok h10
                      obtain ⟨hs3c, hjj_cb, hjj_trap, hjj_eval⟩ := idx64_ok (C := C) (Tot := Tot) h11; subst s3c
                      obtain ⟨gi1, s4, h13, h14⟩ := bind_ok h12
                      obtain ⟨gi2, s5, h15, h16⟩ := bind_ok h14
                      obtain ⟨si1, s6, h17, h18⟩ := bind_ok h16
                      obtain ⟨si2, s7, h19, h20⟩ := bind_ok h18
                      obtain ⟨_, s8, h21, h22⟩ := bind_ok h20
                      obtain ⟨rfl, hs8⟩ := pure_ok h22; subst s'
                      obtain ⟨q1, hnc1, out1⟩ := place_ok (C := C) n cx (.var vpos x vu) rfl s s1 b h1
                      obtain ⟨st2, nc2, gs2, out2⟩ := (ih n (by omega)).e cx ie hf.1 hP s1 s2 iv h3
                      obtain ⟨st3, nc3, gs3, out3⟩ := (ih n (by omega)).e cx je hf.2 hP s2 s3 jv h5
                      obtain ⟨hf4, hmem4, hlt4⟩ := helperFn_spec h13
                      obtain ⟨hf5, hmem5, hlt5⟩ := helperFn_spec h15
                      obtain ⟨hf6, hmem6, hlt6⟩ := helperFn_spec h17
                      obtain ⟨hf7, hmem7, hlt7⟩ := helperFn_spec h19
                      have st4 := hf4.step; have st5 := hf5.step; have st6 := hf6.step; have st7 := hf7.step
                      obtain ⟨s7r, hrec8, hbv8⟩ := assignPlace_var_ok h21
                      obtain ⟨st8, gs8, hnc8⟩ := assignPlace_var_step (C := C) (Tot := Tot) (sf := sf) h21
                      have st47 := st4.trans (st5.trans (st6.trans st7))
                      have st48 := st47.trans st8
                      have st38 := st3.trans st48
                      have st28 := st2.trans st38
                      let tx : Tm := .call gi1 (pairTm b.tm ii)
                      let ty : Tm := .call gi2 (pairTm b.tm jj)
                      let set1 : Tm := .call si1 (pairTm b.tm (pairTm ii ty))
                      let set2 : Tm := .call si2 (pairTm set1 (pairTm jj tx))
                      have hcb_res : ∀ hn1 : NC Tot s, TP Tot s8 →
                          NC Tot s7 ∧ cbelow s7.fns.size set2 = true := by
                        intro hn1 hT'
                        obtain ⟨n2, hx2⟩ := nc2 (TP.of_step st38 hT') (q1.nc hn1)
                        obtain ⟨n3, hx3⟩ := nc3 (TP.of_step st48 hT') n2
                        have n4 := hf4.nc n3; have n5 := hf5.nc n4; have n6 := hf6.nc n5; have n7 := hf7.nc n6
                        have hb7 : cbelow s7.fns.size b.tm = true :=
                          cb_mono (st2.trans (st3.trans st47)).fns.size _ (by rw [q1.size]; exact hnc1 _ hn1.1)
                        have hii7 : cbelow s7.fns.size ii = true :=
                          hii_cb _ (cb_mono (st3.trans st47).fns.size _ hx2)
                        have hjj7 : cbelow s7.fns.size jj = true :=
                          hjj_cb _ (cb_mono st47.fns.size _ hx3)
                        have hg1 : gi1 < s7.fns.size := Nat.lt_of_lt_of_le (hlt4 n3) (st5.trans (st6.trans st7)).fns.size
                        have hg2 : gi2 < s7.fns.size := Nat.lt_of_lt_of_le (hlt5 n4) (st6.trans st7).fns.size
                        have hs1 : si1 < s7.fns.size := Nat.lt_of_lt_of_le (hlt6 n5) st7.fns.size
                        have hs2 : si2 < s7.fns.size := hlt7 n6
                        refine ⟨n7, ?_⟩
                        simp only [set2, set1, tx, ty, cbelow, pairTm, Bool.and_eq_true, decide_eq_true_eq]
                        exact ⟨hs2, ⟨hs1, hb7, hii7, hg2, hb7, hjj7⟩, hjj7, hg1, hb7, hii7⟩
                      refine ⟨q1.step.trans st28, fun hT' hn => ?_,
                        GS.trans q1.step st28 q1.gs (GS.trans st2 st38 gs2
                          (GS.trans st3 st48 gs3 (GS.trans st4 (st5.trans (st6.trans (st7.trans st8))) hf4.gs
                            (GS.trans st5 (st6.trans (st7.trans st8)) hf5.gs
                              (GS.trans st6 (st7.trans st8) hf6.gs (GS.trans st7 st8 hf7.gs gs8)))))),
                        fun K A m ρ O hN hG hρ hok => ?_⟩
                      · obtain ⟨n7, hcb7⟩ := hcb_res hn hT'
                        exact ⟨hnc8 (TP.of_step st8 hT') n7 hcb7, rfl⟩
                      · cases m with
                        | zero => trivial
                        | succ m =>
                          simp only [CoreSem.eval]
                          cases hlu : ρ.lookup x with
                          | none => trivial
                          | some bv =>
                            cases bv with
                            | seq ety xs =>
                              have hrel_b := out1 K A ρ (.seq ety xs) (KPre.of_step st28 hG.q.kpre) hρ
                                (by simp [CoreSem.readPlace, hlu])
                              have hrb := hrel_b.1
                              obtain ⟨hd_eq, -⟩ := listElem_tyok h7 hrel_b.2
                                (KPre.of_step st48 hG.q.kpre) (hG.q.ext.of_fp st48.dext st48.fns) hG.dok
                              obtain ⟨n2, hx2⟩ := nc2 (TP.of_step st38 hG.q.tp) (q1.nc hN)
                              obtain ⟨n3, hx3⟩ := nc3 (TP.of_step st48 hG.q.tp) n2
                              obtain ⟨n7, hcb7⟩ := hcb_res hN hG.q.tp
                              have t7 := TP.of_step st8 hG.q.tp
                              have hmem_si2 := helper_in_sf hmem7 (hG.q.ext.of_fp st8.dext st8.fns)
                              obtain ⟨fn_si2, hfn_si2, -⟩ := (hG.hok _ _ hmem_si2).2.2.1 d rfl
                              have htot_si2 : Tot si2 = false :=
                                helper_tot_false (totalHelper_set d) hfn_si2 (hlt7 (hf6.nc (hf5.nc (hf4.nc n3))))
                                  t7 (hG.q.ext.of_fp st8.dext st8.fns)
                              have hmf_set2 : mayFail0 Tot set2 = true := by
                                simp [set2, mayFail0, mayFailT, htot_si2]
                              have o2 := out2 K A m ρ O (q1.nc hN) ((hG.dn.r q1.step).l st38)
                                (by rw [q1.1]; exact hρ) (by rw [q1.2.1]; exact hok)
                              cases he1 : CoreSem.eval m cx.prog ρ ie with
                              | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
                              | trap =>
                                rw [he1] at o2
                                simp only [Clever.Kernel.CoreSem.trap_bind]
                                refine .inl ?_
                                rcases o2 with o2 | ⟨ht, hm⟩
                                · exact allOk_false_step st38 o2
                                · obtain ⟨hit, _⟩ := hii_trap A ⟨ht, hm⟩
                                  have htr : ev C A set2 = .trap := by
                                    simp only [set2, set1, ev, denWith, pairTm] at hrb hit ⊢
                                    rw [hrb, hit]; rfl
                                  rw [bindVar_ok hbv8, allOk_record hrec8 t7 hcb7, hmf_set2, okR_ev.2 htr]; simp
                              | ok res1 =>
                                obtain ⟨iv_dv, ρ1⟩ := res1
                                rw [he1] at o2
                                obtain ⟨hok2, hrel2, henv2⟩ := o2
                                simp only [Clever.Kernel.CoreSem.ok_bind]
                                have o3 := out3 K A m ρ1 O n2 ((hG.dn.r (q1.step.trans st2)).l st48) henv2 hok2
                                cases he2 : CoreSem.eval m cx.prog ρ1 je with
                                | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
                                | trap =>
                                  rw [he2] at o3
                                  simp only [Clever.Kernel.CoreSem.trap_bind]
                                  refine .inl ?_
                                  rcases o3 with o3 | ⟨ht, hm⟩
                                  · exact allOk_false_step st48 o3
                                  · obtain ⟨hjt, _⟩ := hjj_trap A ⟨ht, hm⟩
                                    have htr : ev C A set2 = .trap := by
                                      simp only [set2, set1, ty, ev, denWith, pairTm] at hrb hjt ⊢
                                      rw [hrb]
                                      cases hii_ev : denWith C A ii with
                                      | more => exact absurd hii_ev (ev_ne_more A ii)
                                      | trap => rfl
                                      | ok _ => rw [hjt]; rfl
                                    rw [bindVar_ok hbv8, allOk_record hrec8 t7 hcb7, hmf_set2, okR_ev.2 htr]; simp
                                | ok res2 =>
                                  obtain ⟨jv_dv, ρ2⟩ := res2
                                  rw [he2] at o3
                                  obtain ⟨hok3, hrel3, henv3⟩ := o3
                                  simp only [Clever.Kernel.CoreSem.ok_bind]
                                  have hi_eval := hii_eval K A iv_dv hrel2
                                  cases hki : CoreSem.idxToNat iv_dv with
                                  | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
                                  | trap =>
                                    rw [hki] at hi_eval
                                    simp only [Clever.Kernel.CoreSem.trap_bind]
                                    refine .inl ?_
                                    have htr : ev C A set2 = .trap := by
                                      have hi1 := hi_eval.1
                                      simp only [set2, set1, ev, denWith, pairTm] at hrb hi1 ⊢
                                      rw [hrb, hi1]; rfl
                                    rw [bindVar_ok hbv8, allOk_record hrec8 t7 hcb7, hmf_set2, okR_ev.2 htr]; simp
                                  | ok ki =>
                                    rw [hki] at hi_eval
                                    obtain ⟨hii_ok, hki64⟩ := hi_eval
                                    simp only [Clever.Kernel.CoreSem.ok_bind]
                                    have hj_eval := hjj_eval K A jv_dv hrel3
                                    cases hkj : CoreSem.idxToNat jv_dv with
                                    | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
                                    | trap =>
                                      rw [hkj] at hj_eval
                                      simp only [Clever.Kernel.CoreSem.trap_bind]
                                      refine .inl ?_
                                      have htr : ev C A set2 = .trap := by
                                        have hj1 := hj_eval.1
                                        simp only [set2, set1, ty, ev, denWith, pairTm] at hrb hii_ok hj1 ⊢
                                        rw [hrb, hii_ok, hj1]; rfl
                                      rw [bindVar_ok hbv8, allOk_record hrec8 t7 hcb7, hmf_set2, okR_ev.2 htr]; simp
                                    | ok kj =>
                                      rw [hkj] at hj_eval
                                      obtain ⟨hjj_ok, hkj64⟩ := hj_eval
                                      simp only [Clever.Kernel.CoreSem.ok_bind]
                                      have hget1 := getFn_eval (C := C) (sf := sf) (d := d) (i := gi1) hG.hok
                                        (helper_in_sf hmem4 (hG.q.ext.of_fp (st5.trans (st6.trans (st7.trans st8))).dext
                                          (st5.trans (st6.trans (st7.trans st8))).fns)) (encs K xs) ki hki64
                                      have hget2 := getFn_eval (C := C) (sf := sf) (d := d) (i := gi2) hG.hok
                                        (helper_in_sf hmem5 (hG.q.ext.of_fp (st6.trans (st7.trans st8)).dext
                                          (st6.trans (st7.trans st8)).fns)) (encs K xs) kj hkj64
                                      have hset1 := setFn_eval (C := C) (sf := sf) (d := d) (i := si1) hG.hok
                                        (helper_in_sf hmem6 (hG.q.ext.of_fp (st7.trans st8).dext (st7.trans st8).fns))
                                      have hset2 := setFn_eval (C := C) (sf := sf) (d := d) (i := si2) hG.hok
                                        hmem_si2
                                      rw [encs_getElem?] at hget1 hget2
                                      cases hxi : xs[ki]? with
                                      | none =>
                                        have hki_ge : ¬ (ki < (encs K xs).length) := by
                                          rw [encs_length]; exact fun hlt => by simp [List.getElem?_eq_getElem hlt] at hxi
                                        refine .inl ?_
                                        have htr : ev C A set2 = .trap := by
                                          simp only [set2, set1, ty, ev, denWith, pairTm] at hrb hii_ok hjj_ok ⊢
                                          rw [hrb, hii_ok, hjj_ok]
                                          simp only [Res.bind, Op2.eval, Res.ofOption, enc, ← hd_eq]
                                          rw [hget2]
                                          cases hxj : xs[kj]? with
                                          | none => rfl
                                          | some vy =>
                                            simp only [Option.map_some, Res.bind, Op2.eval, Res.ofOption]
                                            rw [hset1 (encs K xs) ki (enc K vy) hki64, if_neg hki_ge]
                                        rw [bindVar_ok hbv8, allOk_record hrec8 t7 hcb7, hmf_set2, okR_ev.2 htr]; simp
                                      | some vx =>
                                        cases hxj : xs[kj]? with
                                        | none =>
                                          refine .inl ?_
                                          have htr : ev C A set2 = .trap := by
                                            simp only [set2, set1, ty, ev, denWith, pairTm] at hrb hii_ok hjj_ok ⊢
                                            rw [hrb, hii_ok, hjj_ok]
                                            simp only [Res.bind, Op2.eval, Res.ofOption, enc, ← hd_eq]
                                            rw [hget2, hxj]; rfl
                                          rw [bindVar_ok hbv8, allOk_record hrec8 t7 hcb7, hmf_set2, okR_ev.2 htr]; simp
                                        | some vy =>
                                          have hki_lt : ki < (encs K xs).length := by
                                            rw [encs_length]; exact (List.getElem?_eq_some_iff.1 hxi).1
                                          have hkj_lt : kj < ((encs K xs).set ki (enc K vy)).length := by
                                            rw [List.length_set, encs_length]; exact (List.getElem?_eq_some_iff.1 hxj).1
                                          have hev_set2 : ev C A set2 =
                                              .ok (enc K (.seq ety ((xs.set ki vy).set kj vx))) := by
                                            simp only [set2, set1, tx, ty, ev, denWith, pairTm] at hrb hii_ok hjj_ok ⊢
                                            rw [hrb, hii_ok, hjj_ok]
                                            simp only [Res.bind, Op2.eval, Res.ofOption, enc, ← hd_eq]
                                            rw [hget2, hxj, Option.map_some]
                                            simp only [Res.bind, Op2.eval, Res.ofOption]
                                            rw [hset1 (encs K xs) ki (enc K vy) hki64, if_pos hki_lt]
                                            simp only [Res.bind, Op2.eval, Res.ofOption]
                                            rw [hget1, hxi, Option.map_some]
                                            simp only [Res.bind, Op2.eval, Res.ofOption]
                                            rw [hset2 ((encs K xs).set ki (enc K vy)) kj (enc K vx) hkj64,
                                              if_pos hkj_lt, encs_set, encs_set]
                                          have hok8 : allOk C A s8.eff.toList = true := by
                                            rw [bindVar_ok hbv8, allOk_record hrec8 t7 hcb7,
                                              hf7.2.1, hf6.2.1, hf5.2.1, hf4.2.1, hok3, okR_ok hev_set2]; rfl
                                          refine ⟨hok8, ⟨rfl, trivial⟩, ?_⟩
                                          rw [bindVar_ok hbv8, (record_fns hrec8).2.2.2.1,
                                            hf7.1, hf6.1, hf5.1, hf4.1]
                                          exact henv3.set ⟨hev_set2, hrel_b.2⟩
                            | _ => trivial
                    | _ => simp [fragSliceOp] at hf
        | copyFrom =>
          cases pls with
          | nil => simp [fragSliceOp] at hf
          | cons pl1 pls =>
            cases pl1 with
            | var vpos x vu =>
              cases pls with
              | nil => simp [fragSliceOp] at hf
              | cons pl2 pls =>
                cases pls with
                | cons _ _ => simp [fragSliceOp] at hf
                | nil =>
                  cases args with
                  | cons _ _ => simp [fragSliceOp] at hf
                  | nil =>
                    simp only [fragSliceOp] at hf
                    obtain ⟨a, s1, h1, h2⟩ := bind_ok h
                    obtain ⟨b, s2, h3, h4⟩ := bind_ok h2
                    obtain ⟨de, s2a, h5, h6⟩ := bind_ok h4
                    obtain ⟨d, E⟩ := de
                    obtain ⟨hs2a, haT, _, _⟩ := listElem_ok h5; subst s2a
                    obtain ⟨la, s3, h7, h8⟩ := bind_ok h6
                    simp only [lenTm] at h7
                    obtain ⟨li1, s3a, h7a, h7b⟩ := bind_ok h7
                    obtain ⟨rfl, hs3a⟩ := pure_ok h7b; subst s3
                    obtain ⟨lb, s4, h9, h10⟩ := bind_ok h8
                    simp only [lenTm] at h9
                    obtain ⟨li2, s4a, h9a, h9b⟩ := bind_ok h9
                    obtain ⟨rfl, hs4a⟩ := pure_ok h9b; subst s4
                    obtain ⟨_, s5, h11, h12⟩ := bind_ok h10
                    obtain ⟨rfl, hs5⟩ := pure_ok h12; subst s'
                    obtain ⟨q1, hnc1, out1⟩ := place_ok (C := C) n cx (.var vpos x vu) rfl s s1 a h1
                    obtain ⟨q2, hnc2, out2⟩ := place_ok (C := C) n cx pl2 hf s1 s2 b h3
                    obtain ⟨hf3, hmem3, hlt3⟩ := helperFn_spec h7a
                    obtain ⟨hf4, hmem4, hlt4⟩ := helperFn_spec h9a
                    have st3 := hf3.step; have st4 := hf4.step
                    obtain ⟨s4r, hrec5, hbv5⟩ := assignPlace_var_ok h11
                    obtain ⟨st5, gs5, hnc5⟩ := assignPlace_var_step (C := C) (Tot := Tot) (sf := sf) h11
                    have st35 := st3.trans (st4.trans st5)
                    have st25 := q2.step.trans st35
                    let resTm : Tm := .assert a.ty (.eq (.call li1 a.tm) (.call li2 b.tm)) b.tm
                    refine ⟨q1.step.trans st25, fun hT' hn => ?_,
                      GS.trans q1.step st25 q1.gs (GS.trans q2.step st35 q2.gs
                        (GS.trans st3 (st4.trans st5) hf3.gs (GS.trans st4 st5 hf4.gs gs5))),
                      fun K A m ρ O hN hG hρ hok => ?_⟩
                    · have n2 := q2.nc (q1.nc hn)
                      have n3 := hf3.nc n2; have n4 := hf4.nc n3
                      have hcb : cbelow s4a.fns.size resTm = true := by
                        simp [resTm, cbelow, Tm.assert, Tm.eq, Nat.lt_of_lt_of_le (hlt3 n2) st4.fns.size,
                          cb_mono (q2.step.trans (st3.trans st4)).fns.size _ (by rw [q1.size]; exact hnc1 _ hn.1),
                          hlt4 n3, cb_mono (st3.trans st4).fns.size _ (by rw [q2.size]; exact hnc2 _ (q1.nc hn).1)]
                      exact ⟨hnc5 (TP.of_step st5 hT') n4 hcb, rfl⟩
                    · cases m with
                      | zero => trivial
                      | succ m =>
                        simp only [CoreSem.eval]
                        cases hlu : ρ.lookup x with
                        | none => trivial
                        | some av =>
                          cases av with
                          | seq ety xs =>
                            cases hr2 : CoreSem.readPlace cx.prog ρ pl2 with
                            | err => trivial
                            | trap => exact absurd hr2 (readPlace_ne_trap _ _ _)
                            | ok bv =>
                              simp only [Clever.Kernel.CoreSem.ok_bind]
                              cases bv with
                              | seq ety2 ys =>
                                by_cases hcond : ((tyEq (eraseTyT ety2) (eraseTyT ety) && decide (xs.length < 2 ^ 64)) &&
                                    decide (ys.length < 2 ^ 64)) = true
                                · simp only [hcond, ite_true]
                                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                                  obtain ⟨⟨he2_eq, hxs64⟩, hys64⟩ := hcond
                                  have he2 : eraseTyT ety2 = eraseTyT ety := (tyEq_iff _ _).1 he2_eq
                                  have hrel_a := out1 K A ρ (.seq ety xs) (KPre.of_step st25 hG.q.kpre) hρ
                                    (by simp [CoreSem.readPlace, hlu])
                                  have hrel_b := out2 K A ρ (.seq ety2 ys) (KPre.of_step st35 hG.q.kpre)
                                    (by rw [q1.1]; exact hρ) hr2
                                  have hra := hrel_a.1; have hrb := hrel_b.1
                                  obtain ⟨hd_eq, -⟩ := listElem_tyok h5 hrel_a.2
                                    (KPre.of_step st35 hG.q.kpre) (hG.q.ext.of_fp st35.dext st35.fns) hG.dok
                                  have hd2_eq : dIdx K (.buf ety2) = d := by
                                    rw [hd_eq]; simp only [dIdx, eraseTyT, he2]
                                  have hlen1 := lenFn_eval (C := C) (sf := sf) (d := d) (i := li1) hG.hok
                                    (helper_in_sf hmem3 (hG.q.ext.of_fp (st4.trans st5).dext (st4.trans st5).fns))
                                    (encs K xs)
                                  have hlen2 := lenFn_eval (C := C) (sf := sf) (d := d) (i := li2) hG.hok
                                    (helper_in_sf hmem4 (hG.q.ext.of_fp st5.dext st5.fns))
                                    (encs K ys)
                                  have t4 := TP.of_step st5 hG.q.tp
                                  have n2 := q2.nc (q1.nc hN); have n3 := hf3.nc n2
                                  have hcb : cbelow s4a.fns.size resTm = true := by
                                    simp [resTm, cbelow, Tm.assert, Tm.eq, Nat.lt_of_lt_of_le (hlt3 n2) st4.fns.size,
                                      cb_mono (q2.step.trans (st3.trans st4)).fns.size _ (by rw [q1.size]; exact hnc1 _ hN.1),
                                      hlt4 n3, cb_mono (st3.trans st4).fns.size _ (by rw [q2.size]; exact hnc2 _ (q1.nc hN).1)]
                                  have hcmp : (Val.bv 64 (BitVec.ofNat 64 xs.length) ==
                                      Val.bv 64 (BitVec.ofNat 64 ys.length)) = (xs.length == ys.length) := by
                                    by_cases heql : xs.length = ys.length
                                    · simp [heql]
                                    · have hne : BitVec.ofNat 64 xs.length ≠ BitVec.ofNat 64 ys.length :=
                                        fun h => heql (bv_ofNat_inj hxs64 hys64 h)
                                      have h1 : (xs.length == ys.length) = false := beq_false_of_ne heql
                                      have h2 : (Val.bv 64 (BitVec.ofNat 64 xs.length) ==
                                          Val.bv 64 (BitVec.ofNat 64 ys.length)) = false := by
                                        apply beq_false_of_ne; intro h; exact hne (eq_of_heq (Val.bv.inj h).2)
                                      rw [h1, h2]
                                  have hev_res : ev C A resTm =
                                      if xs.length == ys.length then .ok (enc K (.seq ety ys)) else .trap := by
                                    simp only [resTm, ev, denWith, Tm.assert, Tm.eq] at hra hrb ⊢
                                    rw [hra, hrb]
                                    simp only [Res.bind, enc, ← hd_eq, hd2_eq]
                                    rw [hlen1, hlen2, encs_length, encs_length]
                                    simp only [Res.bind, Op2.eval, hcmp, Res.ofOption, Res.sel]
                                    cases xs.length == ys.length <;> rfl
                                  by_cases hleq : (xs.length == ys.length) = true
                                  · simp only [hleq, ite_true] at hev_res ⊢
                                    by_cases hyall : CoreSem.hasTyAll cx.prog ety ys = true
                                    · simp only [hyall, ite_true, pure, Clever.Kernel.CoreSem.pure_ok, OutE]
                                      have hok5 : allOk C A s5.eff.toList = true := by
                                        rw [bindVar_ok hbv5, allOk_record hrec5 t4 hcb, hf4.2.1, hf3.2.1,
                                          q2.2.1, q1.2.1, hok, okR_ok hev_res]; rfl
                                      refine ⟨hok5, ⟨rfl, trivial⟩, ?_⟩
                                      rw [bindVar_ok hbv5, (record_fns hrec5).2.2.2.1, hf4.1, hf3.1, q2.1, q1.1]
                                      exact hρ.set ⟨hev_res, hrel_a.2⟩
                                    · simp [hyall, OutE]
                                  · have hfls : (xs.length == ys.length) = false := Bool.eq_false_iff.2 hleq
                                    simp only [hfls, Bool.false_eq_true, ite_false] at hev_res ⊢
                                    simp only [OutE]
                                    refine .inl ?_
                                    rw [bindVar_ok hbv5, allOk_record hrec5 t4 hcb,
                                      mayFail0_assert, okR_ev.2 hev_res]; simp
                                · simp [hcond, OutE]
                              | _ => trivial
                          | _ => trivial
            | _ => simp [fragSliceOp] at hf
        | fill =>
          cases pls with
          | nil => simp [fragSliceOp] at hf
          | cons pl pls =>
            cases pls with
            | cons _ _ => simp [fragSliceOp] at hf
            | nil =>
              cases pl with
              | var vpos x vu =>
                cases args with
                | nil => simp [fragSliceOp] at hf
                | cons fe args =>
                  cases args with
                  | cons _ _ => simp [fragSliceOp] at hf
                  | nil =>
                    simp only [fragSliceOp] at hf
                    obtain ⟨a, s1, h1, h2⟩ := bind_ok h
                    obtain ⟨xv, s2, h3, h4⟩ := bind_ok h2
                    obtain ⟨de, s2a, h5, h6⟩ := bind_ok h4
                    obtain ⟨d, E⟩ := de
                    obtain ⟨hs2a, haT, _, _⟩ := listElem_ok h5; subst s2a
                    obtain ⟨ri, s3, h7, h8⟩ := bind_ok h6
                    obtain ⟨ltm, s4, h9, h10⟩ := bind_ok h8
                    simp only [lenTm] at h9
                    obtain ⟨li, s4a, h9a, h9b⟩ := bind_ok h9
                    obtain ⟨rfl, hs4a⟩ := pure_ok h9b; subst s4
                    obtain ⟨_, s5, h11, h12⟩ := bind_ok h10
                    obtain ⟨rfl, hs5⟩ := pure_ok h12; subst s'
                    obtain ⟨q1, hnc1, out1⟩ := place_ok (C := C) n cx (.var vpos x vu) rfl s s1 a h1
                    obtain ⟨st2, nc2, gs2, out2⟩ := (ih n (by omega)).e cx fe hf hP s1 s2 xv h3
                    obtain ⟨hf3, hmem3, hlt3⟩ := helperFn_spec h7
                    obtain ⟨hf4, hmem4, hlt4⟩ := helperFn_spec h9a
                    have st3 := hf3.step; have st4 := hf4.step
                    obtain ⟨s4r, hrec5, hbv5⟩ := assignPlace_var_ok h11
                    obtain ⟨st5, gs5, hnc5⟩ := assignPlace_var_step (C := C) (Tot := Tot) (sf := sf) h11
                    have st35 := st3.trans (st4.trans st5)
                    have st25 := st2.trans st35
                    let resTm : Tm := .call ri (pairTm (.call li a.tm) xv.tm)
                    refine ⟨q1.step.trans st25, fun hT' hn => ?_,
                      GS.trans q1.step st25 q1.gs (GS.trans st2 st35 gs2
                        (GS.trans st3 (st4.trans st5) hf3.gs (GS.trans st4 st5 hf4.gs gs5))),
                      fun K A m ρ O hN hG hρ hok => ?_⟩
                    · obtain ⟨n2, hx2⟩ := nc2 (TP.of_step st35 hT') (q1.nc hn)
                      have n3 := hf3.nc n2; have n4 := hf4.nc n3
                      have hcb : cbelow s4a.fns.size resTm = true := by
                        simp only [resTm, cbelow, pairTm, Bool.and_eq_true, decide_eq_true_eq]
                        exact ⟨Nat.lt_of_lt_of_le (hlt3 n2) st4.fns.size,
                          ⟨hlt4 n3, cb_mono (st2.trans (st3.trans st4)).fns.size _ (by rw [q1.size]; exact hnc1 _ hn.1)⟩,
                          cb_mono (st3.trans st4).fns.size _ hx2⟩
                      exact ⟨hnc5 (TP.of_step st5 hT') n4 hcb, rfl⟩
                    · cases m with
                      | zero => trivial
                      | succ m =>
                        simp only [CoreSem.eval]
                        cases hlu : ρ.lookup x with
                        | none => trivial
                        | some av =>
                          cases av with
                          | seq ety xs =>
                            have hrel_a := out1 K A ρ (.seq ety xs) (KPre.of_step st25 hG.q.kpre) hρ
                              (by simp [CoreSem.readPlace, hlu])
                            obtain ⟨hd_eq, -⟩ := listElem_tyok h5 hrel_a.2
                              (KPre.of_step st35 hG.q.kpre) (hG.q.ext.of_fp st35.dext st35.fns) hG.dok
                            obtain ⟨n2, hx2⟩ := nc2 (TP.of_step st35 hG.q.tp) (q1.nc hN)
                            have n3 := hf3.nc n2
                            have t4 := TP.of_step st5 hG.q.tp
                            have hcb : cbelow s4a.fns.size resTm = true := by
                              simp only [resTm, cbelow, pairTm, Bool.and_eq_true, decide_eq_true_eq]
                              exact ⟨Nat.lt_of_lt_of_le (hlt3 n2) st4.fns.size,
                                ⟨hlt4 n3, cb_mono (st2.trans (st3.trans st4)).fns.size _ (by rw [q1.size]; exact hnc1 _ hN.1)⟩,
                                cb_mono (st3.trans st4).fns.size _ hx2⟩
                            have hlen := lenFn_eval (C := C) (sf := sf) (d := d) (i := li) hG.hok
                              (helper_in_sf hmem4 (hG.q.ext.of_fp st5.dext st5.fns)) (encs K xs)
                            have hev_len : ev C A (.call li a.tm) = .ok (.bv 64 (BitVec.ofNat 64 xs.length)) := by
                              have hra := hrel_a.1
                              simp only [ev, denWith] at hra ⊢
                              rw [hra]; simp only [Res.bind, enc, ← hd_eq]; rw [hlen, encs_length]
                            have o2 := out2 K A m ρ O (q1.nc hN) ((hG.dn.r q1.step).l st35)
                              (by rw [q1.1]; exact hρ) (by rw [q1.2.1]; exact hok)
                            cases he : CoreSem.eval m cx.prog ρ fe with
                            | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
                            | trap =>
                              rw [he] at o2
                              simp only [Clever.Kernel.CoreSem.trap_bind]
                              refine .inl ?_
                              rcases o2 with o2 | ⟨ht, hm⟩
                              · exact allOk_false_step st35 o2
                              · have htr : ev C A resTm = .trap := by
                                  simp only [resTm, ev, denWith, pairTm] at hev_len ht ⊢
                                  rw [hev_len, ht]; rfl
                                have hmf : mayFail0 Tot resTm = true := by
                                  simp [resTm, mayFail0, mayFailT, pairTm, hm]
                                rw [bindVar_ok hbv5, allOk_record hrec5 t4 hcb, hmf, okR_ev.2 htr]; simp
                            | ok res =>
                              obtain ⟨fv_dv, ρ1⟩ := res
                              rw [he] at o2
                              obtain ⟨hok2, hrel2, henv2⟩ := o2
                              have hr2 := hrel2.1
                              simp only [Clever.Kernel.CoreSem.ok_bind]
                              by_cases hcond : (decide (xs.length < 2 ^ 64) && CoreSem.hasTy cx.prog ety fv_dv) = true
                              · simp only [hcond, ite_true, pure, OutE]
                                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                                have hrep := repFn_eval (C := C) (sf := sf) (d := d) (i := ri) hG.hok
                                  (helper_in_sf hmem3 (hG.q.ext.of_fp (st4.trans st5).dext (st4.trans st5).fns))
                                  xs.length (enc K fv_dv) hcond.1
                                have hev_res : ev C A resTm =
                                    .ok (enc K (.seq ety (List.replicate xs.length fv_dv))) := by
                                  simp only [resTm, ev, denWith, pairTm] at hev_len hr2 ⊢
                                  rw [hev_len, hr2]
                                  simp only [Res.bind, Op2.eval, Res.ofOption, enc, ← hd_eq]
                                  rw [hrep, encs_replicate]
                                have hok5 : allOk C A s5.eff.toList = true := by
                                  rw [bindVar_ok hbv5, allOk_record hrec5 t4 hcb, hf4.2.1, hf3.2.1,
                                    hok2, okR_ok hev_res]; rfl
                                refine ⟨hok5, ⟨rfl, trivial⟩, ?_⟩
                                rw [bindVar_ok hbv5, (record_fns hrec5).2.2.2.1, hf4.1, hf3.1]
                                exact henv2.set ⟨hev_res, hrel_a.2⟩
                              · simp [hcond, OutE]
                          | _ => trivial
              | _ => simp [fragSliceOp] at hf
        | _ => simp [fragSliceOp] at hf

/-! ## `Stmt.letTuple`, `Stmt.assign (.index (.var ..) ..)`, and unrolled `Stmt.forRange` -/

theorem ps_letTuple {n : Nat} (ih : All C Tot sf G n) {cx : Ctx}
    {pos : Pos} {names : List (Option String × CTy)} {init : Expr}
    (hf : fragE G init = true) :
    PS1 C Tot sf G (n + 1) cx (.letTuple pos names init) := by
  intro hP s s' u h
  cases u
  unfold stmt at h; dsimp only at h
  obtain ⟨v, s1, h1, h2⟩ := bind_ok h
  obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨st1, nc1, gs1, out1⟩ := ih.e cx init hf hP s s1 v h1
  have st2 := record_step h3
  obtain ⟨u4, s3, h4a, h4b⟩ := bind_ok h4
  cases u4
  obtain ⟨_, hs3⟩ := pure_ok h4b; subst s3
  have hts_eq : stmt.tys v.ty (names.length - 1) = tupleTys v.ty (names.length - 1) := by
    generalize names.length - 1 = k; generalize v.ty = T
    induction k generalizing T with
    | zero => simp [stmt.tys, tupleTys]
    | succ k ihk => cases T <;> simp [stmt.tys, tupleTys, ihk]
  have h4' : (forIn (names.zipIdx 0) PUnit.unit fun (x : (Option String × CTy) × Nat) (_ : PUnit) => do
      if let some nm := x.1.1 then bindVar nm ⟨proj names.length x.2 v.tm, (tupleTys v.ty (names.length - 1)).getD x.2 .unit⟩
      pure (ForInStep.yield PUnit.unit)) s2 = .ok (PUnit.unit, s') := by
    rw [← hts_eq]
    have hfun : (fun (x : (Option String × CTy) × Nat) (_ : PUnit) => do
        if let some nm := x.1.1 then bindVar nm ⟨proj names.length x.2 v.tm, (stmt.tys v.ty (names.length - 1)).getD x.2 .unit⟩
        pure (ForInStep.yield PUnit.unit)) =
        (fun (x : (Option String × CTy) × Nat) (_ : PUnit) =>
          match x with
          | ((nm, _), i) => do
            if let some x_1 := nm then
              bindVar x_1 ⟨proj names.length i v.tm, (stmt.tys v.ty (names.length - 1)).getD i .unit⟩
            pure (ForInStep.yield PUnit.unit)) := by
      funext ⟨⟨nm, _⟩, i⟩ _
      cases nm <;> rfl
    rw [hfun]
    exact h4a
  obtain ⟨st3, gs3, heff3, hfns3, _, hnc3, hout3⟩ :=
    bindTuple_forIn (C := C) (Tot := Tot) (sf := sf) (cx := cx) (K := []) (A := fun _ => .unit)
      (k := names.length) (v := v) (ts := tupleTys v.ty (names.length - 1)) names 0 s2 s' h4'
  have st23 := st2.trans st3
  refine ⟨st1.trans st23, fun hT hn => ?_,
    GS.trans st1 st23 gs1 (GS.trans st2 st3 (record_gs h3) gs3),
    fun K A m ρ O hN hG hρ hok => ?_⟩
  · have t1 := TP.of_step st23 hT
    obtain ⟨n1, hv1⟩ := nc1 t1 hn
    exact hnc3 (record_nc h3 t1 n1 hv1) (by rw [(record_fns h3).1]; exact hv1)
  · cases m with
    | zero => trivial
    | succ m =>
      simp only [CoreSem.exec]
      have t1 := TP.of_step st23 hG.q.tp
      obtain ⟨n1, hv1⟩ := nc1 t1 hN
      have o1 := out1 K A m ρ O hN (hG.dn.l st23) hρ hok
      cases he : CoreSem.eval m cx.prog ρ init with
      | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
      | trap =>
        rw [he] at o1
        simp only [Clever.Kernel.CoreSem.trap_bind, OutS]
        rw [heff3, allOk_record h3 t1 hv1]
        rcases o1 with o1 | ⟨ht, hm⟩
        · rw [o1]; rfl
        · rw [hm, okR_ev.2 ht]; simp
      | ok res =>
        obtain ⟨dv, ρ1⟩ := res
        rw [he] at o1
        obtain ⟨hok1, hrel1, henv1⟩ := o1
        simp only [Clever.Kernel.CoreSem.ok_bind]
        cases dv with
        | tup vs =>
          by_cases hlen : vs.length = names.length
          · simp only [hlen, ite_true, pure, Clever.Kernel.CoreSem.pure_ok, OutS]
            have hok2 : allOk C A s2.eff.toList = true := by
              rw [allOk_record h3 t1 hv1, hok1, okR_ok hrel1.1]; rfl
            refine ⟨by rw [heff3]; exact hok2, ?_⟩
            have hρ2 : EnvRel C K A ρ1 s2.env := by rw [(record_fns h3).2.2.2.1]; exact henv1
            exact (bindTuple_forIn (C := C) (Tot := Tot) (sf := sf) (cx := cx) (K := K) (A := A)
              (k := names.length) (v := v) (ts := tupleTys v.ty (names.length - 1)) names 0 s2 s' h4').2.2.2.2.2.2
              ρ1 vs vs hrel1.1 hlen hlen
              (fun i x hx => ⟨by simpa using hx, by
                have := tupleTys_tyok vs v.ty i x hrel1.2 hx
                simpa [hlen] using this⟩) hρ2
          · simp [hlen, OutS]
        | _ => trivial

theorem ps_assign_index [Unf C sf] {n : Nat} (ih : ∀ k ≤ n, All C Tot sf G k) {cx : Ctx}
    {pos ppos : Pos} {t aty : CTy} {x : String} {u : BorrowMode} {idx value : Expr} {chk : Bool}
    (hi : fragE G idx = true) (hv : fragE G value = true) :
    PS1 C Tot sf G (n + 1) cx (.assign pos (.index t ppos (.var aty x u) idx chk) value) := by
  intro hP s s' uu h
  cases uu
  cases n with
  | zero =>
    unfold stmt at h; dsimp only at h
    obtain ⟨_, _, h1, _⟩ := bind_ok h
    simp [evalMutPlace] at h1
    exact absurd h1 tooDeep_ne
  | succ n =>
    unfold stmt at h; dsimp only at h
    obtain ⟨mp, s2, hmp, hrest⟩ := bind_ok h
    obtain ⟨cur, pp, idxs⟩ := mp
    simp only [evalMutPlace] at hmp
    obtain ⟨mp0, s0, hmp0, hmp1⟩ := bind_ok hmp
    obtain ⟨b, bp, idxs0⟩ := mp0
    cases n with
    | zero => simp [evalMutPlace] at hmp0; exact absurd hmp0 tooDeep_ne
    | succ n =>
      simp only [evalMutPlace] at hmp0
      obtain ⟨b0, s0a, hlu, hbp⟩ := bind_ok hmp0
      obtain ⟨hpair0, hs0⟩ := pure_ok hbp
      subst s0
      obtain ⟨hb_eq, hpair0'⟩ := Prod.mk.inj hpair0
      obtain ⟨hbp_eq, hidxs0_eq⟩ := Prod.mk.inj hpair0'
      subst b bp idxs0
      have hs0a : s0a = s ∧ s.env.lookup x = some b0 := by
        unfold lookupVar at hlu
        obtain ⟨st, s_tmp, hg, hlu'⟩ := bind_ok hlu
        obtain ⟨hst, hs_tmp⟩ := get_ok hg; subst st s_tmp
        cases hl : s.env.lookup x with
        | none => simp [hl] at hlu'; exact absurd hlu' throw_ne
        | some v0 =>
          simp only [hl] at hlu'
          obtain ⟨hb0, hs0a_eq⟩ := pure_ok hlu'
          exact ⟨hs0a_eq, by rw [← hb0]⟩
      obtain ⟨hs0a_eq, hlu_x⟩ := hs0a; subst s0a
      obtain ⟨iv, s1, hiv, hmp2⟩ := bind_ok hmp1
      obtain ⟨de, s1a, hle1, hmp3⟩ := bind_ok hmp2
      obtain ⟨d1, E1⟩ := de
      obtain ⟨hs1a, hb0T, _, _⟩ := listElem_ok hle1; subst s1a
      obtain ⟨ii, s1b, hii, hmp4⟩ := bind_ok hmp3
      obtain ⟨hs1b, hii_cb, hii_trap, hii_eval⟩ := idx64_ok (C := C) (Tot := Tot) hii; subst s1b
      obtain ⟨gi, s2a, hgi, hmp5⟩ := bind_ok hmp4
      obtain ⟨hpair2, hs2_eq⟩ := pure_ok hmp5; subst s2
      obtain ⟨hcur_eq, hpair2'⟩ := Prod.mk.inj hpair2
      obtain ⟨hpp_eq, hidxs_eq⟩ := Prod.mk.inj hpair2'
      subst cur pp idxs
      obtain ⟨_, s3, hrec1, hrest2⟩ := bind_ok hrest
      obtain ⟨v, s4, hval, hrest3⟩ := bind_ok hrest2
      -- unfold `assignPlacePath` for `.index (.var x) 0`
      simp only [assignPlacePath, readPlacePath, List.nil_append, List.length_nil,
        List.getD_cons_zero] at hrest3
      obtain ⟨b2, s4a, hlu2, hap1⟩ := bind_ok hrest3
      have hs4a : s4a = s4 ∧ s4.env.lookup x = some b2 := by
        unfold lookupVar at hlu2
        obtain ⟨st, s_tmp, hg, hlu'⟩ := bind_ok hlu2
        obtain ⟨hst, hs_tmp⟩ := get_ok hg; subst st s_tmp
        cases hl : s4.env.lookup x with
        | none => simp [hl] at hlu'; exact absurd hlu' throw_ne
        | some v0 =>
          simp only [hl] at hlu'
          obtain ⟨hb2, hs4a_eq⟩ := pure_ok hlu'
          exact ⟨hs4a_eq, by rw [← hb2]⟩
      obtain ⟨hs4a_eq, hlu2_x⟩ := hs4a; subst s4a
      obtain ⟨de2, s4b, hle2, hap2⟩ := bind_ok hap1
      obtain ⟨d2, E2⟩ := de2
      obtain ⟨hs4b, hb2T, _, _⟩ := listElem_ok hle2; subst s4b
      obtain ⟨si, s5, hsi, hap3⟩ := bind_ok hap2
      obtain ⟨_, s6, hrec2, hbv2⟩ := bind_ok hap3
      -- assemble steps
      obtain ⟨st1, nc1, gs1, out1⟩ := (ih (n + 1) (by omega)).e cx idx hi hP s s1 iv hiv
      obtain ⟨hf2, hmem2, hlt2⟩ := helperFn_spec hgi
      have st2 := hf2.step
      have st3 := record_step hrec1
      obtain ⟨st4, nc4, gs4, out4⟩ := (ih (n + 2) (by omega)).e cx value hv hP s3 s4 v hval
      obtain ⟨hf5, hmem5, hlt5⟩ := helperFn_spec hsi
      have st5 := hf5.step
      have st6 := record_step hrec2
      have st7 := bindVar_step hbv2
      have st67 := st6.trans st7
      have st57 := st5.trans st67
      have st47 := st4.trans st57
      have st37 := st3.trans st47
      have st27 := st2.trans st37
      let getTm : Tm := .call gi (pairTm b0.tm ii)
      let setTm : Tm := .call si (pairTm b2.tm (pairTm ii v.tm))
      have hcb_get : ∀ hn1 : NC Tot s, TP Tot s' →
          NC Tot s2a ∧ cbelow s2a.fns.size getTm = true := by
        intro hn1 hT'
        obtain ⟨n1, hiv1⟩ := nc1 (TP.of_step st27 hT') hn1
        refine ⟨hf2.nc n1, ?_⟩
        simp only [getTm, cbelow, pairTm, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hlt2 n1, cb_mono (st1.trans st2).fns.size _ (hn1.1 _ (mem_of_lookup hlu_x)),
          hii_cb _ (cb_mono st2.fns.size _ hiv1)⟩
      have hcb_set : ∀ hn1 : NC Tot s, TP Tot s' →
          NC Tot s5 ∧ cbelow s5.fns.size setTm = true := by
        intro hn1 hT'
        obtain ⟨n1, hiv1⟩ := nc1 (TP.of_step st27 hT') hn1
        obtain ⟨n2, hget_cb⟩ := hcb_get hn1 hT'
        have n3 := record_nc hrec1 (TP.of_step st37 hT') n2 hget_cb
        obtain ⟨n4, hv4⟩ := nc4 (TP.of_step st57 hT') n3
        refine ⟨hf5.nc n4, ?_⟩
        simp only [setTm, cbelow, pairTm, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hlt5 n4, cb_mono st5.fns.size _ (n4.1 _ (mem_of_lookup hlu2_x)),
          hii_cb _ (cb_mono (st2.trans (st3.trans (st4.trans st5))).fns.size _ hiv1),
          cb_mono st5.fns.size _ hv4⟩
      refine ⟨st1.trans st27, fun hT' hn => ?_,
        GS.trans st1 st27 gs1 (GS.trans st2 st37 hf2.gs (GS.trans st3 st47 (record_gs hrec1)
          (GS.trans st4 st57 gs4 (GS.trans st5 st67 hf5.gs
            (GS.trans st6 st7 (record_gs hrec2) (bindVar_gs hbv2)))))),
        fun K A m ρ O hN hG hρ hok => ?_⟩
      · obtain ⟨n5, hset_cb⟩ := hcb_set hn hT'
        have n6 := record_nc hrec2 (TP.of_step st67 hT') n5 hset_cb
        exact bindVar_nc hbv2 n6 (by rw [(record_fns hrec2).1]; exact hset_cb)
      · cases m with
        | zero => trivial
        | succ m =>
          simp only [CoreSem.exec]
          cases hrx : ρ.lookup x with
          | none => trivial
          | some bv0 =>
            cases bv0 with
            | seq ety0 xs0 =>
              have hrel_b0 : Rel C K A (.seq ety0 xs0) b0 := by
                have := hρ x; simp [hrx, hlu_x] at this; exact this
              have hrb0 := hrel_b0.1
              obtain ⟨hd1_eq, -⟩ := listElem_tyok hle1 hrel_b0.2
                (KPre.of_step st27 hG.q.kpre) (hG.q.ext.of_fp st27.dext st27.fns) hG.dok
              obtain ⟨n2, hget_cb⟩ := hcb_get hN hG.q.tp
              obtain ⟨n5, hset_cb⟩ := hcb_set hN hG.q.tp
              have t2 := TP.of_step st37 hG.q.tp
              have t5 := TP.of_step st67 hG.q.tp
              have hmem_gi := helper_in_sf hmem2 (hG.q.ext.of_fp st37.dext st37.fns)
              obtain ⟨fn_gi, _, hfn_gi, -⟩ := (hG.hok _ _ hmem_gi).2.1 d1 rfl
              have htot_gi : Tot gi = false :=
                helper_tot_false (totalHelper_get d1) hfn_gi
                  (hlt2 (nc1 (TP.of_step st27 hG.q.tp) hN).1) t2 (hG.q.ext.of_fp st37.dext st37.fns)
              have hmf_get : mayFail0 Tot getTm = true := by simp [getTm, mayFail0, mayFailT, htot_gi]
              have hmem_si := helper_in_sf hmem5 (hG.q.ext.of_fp st67.dext st67.fns)
              obtain ⟨fn_si, hfn_si, -⟩ := (hG.hok _ _ hmem_si).2.2.1 d2 rfl
              have htot_si : Tot si = false :=
                helper_tot_false (totalHelper_set d2) hfn_si
                  (hlt5 (nc4 (TP.of_step st57 hG.q.tp) (record_nc hrec1 t2 n2 hget_cb)).1)
                  t5 (hG.q.ext.of_fp st67.dext st67.fns)
              have hmf_set : mayFail0 Tot setTm = true := by simp [setTm, mayFail0, mayFailT, htot_si]
              have o1 := out1 K A m ρ O hN (hG.dn.l st27) hρ hok
              cases he1 : CoreSem.eval m cx.prog ρ idx with
              | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
              | trap =>
                rw [he1] at o1
                simp only [Clever.Kernel.CoreSem.trap_bind]
                rcases o1 with o1 | ⟨ht, hm⟩
                · exact allOk_false_step st27 o1
                · obtain ⟨hit, _⟩ := hii_trap A ⟨ht, hm⟩
                  have htr : ev C A getTm = .trap := by
                    simp only [getTm, ev, denWith, pairTm] at hrb0 hit ⊢; rw [hrb0, hit]; rfl
                  have hok3 : allOk C A s3.eff.toList = false := by
                    rw [allOk_record hrec1 t2 hget_cb, hmf_get, okR_ev.2 htr]; simp
                  exact allOk_false_step st47 hok3
              | ok res1 =>
                obtain ⟨iv_dv, ρ1⟩ := res1
                rw [he1] at o1
                obtain ⟨hok1, hrel1, henv1⟩ := o1
                simp only [Clever.Kernel.CoreSem.ok_bind]
                have hidx := hii_eval K A iv_dv hrel1
                cases hk : CoreSem.idxToNat iv_dv with
                | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
                | trap =>
                  rw [hk] at hidx
                  simp only [Clever.Kernel.CoreSem.trap_bind]
                  have htr : ev C A getTm = .trap := by
                    have hi1 := hidx.1
                    simp only [getTm, ev, denWith, pairTm] at hrb0 hi1 ⊢; rw [hrb0, hi1]; rfl
                  have hok3 : allOk C A s3.eff.toList = false := by
                    rw [allOk_record hrec1 t2 hget_cb, hmf_get, okR_ev.2 htr]; simp
                  exact allOk_false_step st47 hok3
                | ok k =>
                  rw [hk] at hidx
                  obtain ⟨hii_ok, hk64⟩ := hidx
                  simp only [Clever.Kernel.CoreSem.ok_bind]
                  have hget := getFn_eval (C := C) (sf := sf) (d := d1) (i := gi) hG.hok hmem_gi
                    (encs K xs0) k hk64
                  have hev_get : ev C A getTm = match (encs K xs0)[k]? with | some y => .ok y | none => .trap := by
                    simp only [getTm, ev, denWith, pairTm] at hrb0 hii_ok ⊢
                    rw [hrb0, hii_ok]
                    simp only [Res.bind, Op2.eval, Res.ofOption, enc, ← hd1_eq]
                    exact hget
                  by_cases hklt0 : k < xs0.length
                  · simp only [hklt0, ite_true]
                    have hklt0' : k < (encs K xs0).length := by rw [encs_length]; exact hklt0
                    rw [List.getElem?_eq_getElem hklt0'] at hev_get
                    have hok3 : allOk C A s3.eff.toList = true := by
                      rw [allOk_record hrec1 t2 hget_cb, hf2.2.1, hok1, okR_ok hev_get]; rfl
                    have henv3 : EnvRel C K A ρ1 s3.env := by
                      rw [(record_fns hrec1).2.2.2.1, hf2.1]; exact henv1
                    have n3 := record_nc hrec1 t2 n2 hget_cb
                    have o4 := out4 K A m ρ1 O n3 ((hG.dn.r (st1.trans (st2.trans st3))).l st57) henv3 hok3
                    cases he4 : CoreSem.eval m cx.prog ρ1 value with
                    | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
                    | trap =>
                      rw [he4] at o4
                      simp only [Clever.Kernel.CoreSem.trap_bind, OutS]
                      rcases o4 with o4 | ⟨ht, _⟩
                      · exact allOk_false_step st57 o4
                      · have htr : ev C A setTm = .trap := by
                          simp only [setTm, ev, denWith, pairTm] at hii_ok ht ⊢
                          cases hb2 : denWith C A b2.tm with
                          | more => exact absurd hb2 (ev_ne_more A b2.tm)
                          | trap => rfl
                          | ok _ => rw [hii_ok, ht]; rfl
                        rw [bindVar_ok hbv2, allOk_record hrec2 t5 hset_cb, hmf_set, okR_ev.2 htr]; simp
                    | ok res4 =>
                      obtain ⟨val_dv, ρ2⟩ := res4
                      rw [he4] at o4
                      obtain ⟨hok4, hrel4, henv4⟩ := o4
                      simp only [Clever.Kernel.CoreSem.ok_bind]
                      cases hrx2 : ρ2.lookup x with
                      | none => trivial
                      | some bv2 =>
                        cases bv2 with
                        | seq ety2 xs2 =>
                          have hrel_b2 : Rel C K A (.seq ety2 xs2) b2 := by
                            have := henv4 x; simp [hrx2, hlu2_x] at this; exact this
                          have hrb2 := hrel_b2.1
                          have hr4 := hrel4.1
                          obtain ⟨hd2_eq, -⟩ := listElem_tyok hle2 hrel_b2.2
                            (KPre.of_step st57 hG.q.kpre) (hG.q.ext.of_fp st57.dext st57.fns) hG.dok
                          have hset := setFn_eval (C := C) (sf := sf) (d := d2) (i := si) hG.hok
                            hmem_si (encs K xs2) k (enc K val_dv) hk64
                          have hev_set : ev C A setTm =
                              if k < xs2.length then .ok (enc K (.seq ety2 (xs2.set k val_dv))) else .trap := by
                            simp only [setTm, ev, denWith, pairTm] at hrb2 hii_ok hr4 ⊢
                            rw [hrb2, hii_ok, hr4]
                            simp only [Res.bind, Op2.eval, Res.ofOption, enc, ← hd2_eq]
                            rw [hset, encs_length, encs_set]
                          by_cases hklt2 : k < xs2.length
                          · simp only [hklt2, ite_true] at hev_set ⊢
                            split
                            · have hok6 : allOk C A s'.eff.toList = true := by
                                rw [bindVar_ok hbv2, allOk_record hrec2 t5 hset_cb, hf5.2.1, hok4,
                                  okR_ok hev_set]; rfl
                              refine ⟨hok6, ?_⟩
                              rw [bindVar_ok hbv2, (record_fns hrec2).2.2.2.1, hf5.1]
                              exact henv4.set ⟨hev_set, hrel_b2.2⟩
                            · trivial
                          · simp only [hklt2, ite_false] at hev_set ⊢
                            simp only [OutS]
                            rw [bindVar_ok hbv2, allOk_record hrec2 t5 hset_cb, hmf_set, okR_ev.2 hev_set]
                            simp
                        | _ => trivial
                  · simp only [hklt0, ite_false]
                    have hnone : (encs K xs0)[k]? = none := by
                      rw [List.getElem?_eq_none (by rw [encs_length]; omega)]
                    rw [hnone] at hev_get
                    have hok3 : allOk C A s3.eff.toList = false := by
                      rw [allOk_record hrec1 t2 hget_cb, hmf_get, okR_ev.2 hev_get]; simp
                    exact allOk_false_step st47 hok3
            | _ => simp [OutS]

private theorem forIn_stmts_ok {n : Nat} (ih : All C Tot sf G n) {cx : Ctx}
    (hP : FragG cx.prog G) :
    ∀ (body : List Stmt), fragSs G body = true → ∀ (s s' : St),
    (forIn body PUnit.unit fun st _ => do stmt n cx st; pure (ForInStep.yield PUnit.unit)) s = .ok (PUnit.unit, s') →
    Step s s' ∧ (TP Tot s' → NC Tot s → NC Tot s') ∧ GS C Tot sf cx.prog s s' ∧
    ∀ K A m ρ O, NC Tot s → GP C Tot sf cx.prog O s s' K m → EnvRel C K A ρ s.env →
      allOk C A s.eff.toList = true → OutS C K A (CoreSem.execs m cx.prog ρ body) s' := by
  intro body
  induction body with
  | nil =>
    intro _ s s' h
    simp only [List.forIn_nil] at h
    obtain ⟨_, rfl⟩ := pure_ok h
    exact ⟨Step.refl _, fun _ hn => hn, GS.refl _,
      fun K A m ρ O _ _ hρ hok => by cases m <;> simp [CoreSem.execs, OutS, hok, hρ]⟩
  | cons st rest ihr =>
    intro hf s s' h
    simp only [fragSs, Bool.and_eq_true] at hf
    simp only [List.forIn_cons] at h
    obtain ⟨step, s1, hstep, hrest⟩ := bind_ok h
    obtain ⟨_, s2, h1, h2⟩ := bind_ok hstep
    obtain ⟨hstep_eq, hs1⟩ := pure_ok h2; subst hstep_eq hs1
    obtain ⟨st1, nc1, gs1, out1⟩ := ih.s cx st hf.1 hP s s1 () h1
    obtain ⟨st2, nc2, gs2, out2⟩ := ihr hf.2 s1 s' hrest
    refine ⟨st1.trans st2, fun hT hn => nc2 hT (nc1 (TP.of_step st2 hT) hn),
      GS.trans st1 st2 gs1 gs2, fun K A m ρ O hN hG hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m =>
      simp only [CoreSem.execs]
      have o1 := out1 K A m ρ O hN (hG.dn.l st2) hρ hok
      cases he : CoreSem.exec m cx.prog ρ st with
      | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
      | trap =>
        rw [he] at o1; simp only [Clever.Kernel.CoreSem.trap_bind]
        exact allOk_false_step st2 o1
      | ok ρ1 =>
        rw [he] at o1; obtain ⟨hok1, henv1⟩ := o1
        simp only [Clever.Kernel.CoreSem.ok_bind]
        exact out2 K A m ρ1 O (nc1 (TP.of_step st2 hG.q.tp) hN) (hG.dn.r st1) henv1 hok1

private theorem list_range_succ_shift (a k : Nat) :
    (List.range (k + 1)).map (a + ·) = a :: (List.range k).map ((a + 1) + ·) := by
  induction k generalizing a with
  | zero => simp [List.range_succ]
  | succ k ih =>
    rw [List.range_succ, List.map_append, ih a]
    simp only [List.range_succ, List.map_append, List.map_singleton, List.cons_append]
    congr 2; simp; omega

private theorem forIn_range_ok {n : Nat} (ih : All C Tot sf G n) {cx : Ctx}
    (hP : FragG cx.prog G) {x : String} {w : Width} {body : List Stmt}
    (hb : fragSs G body = true) :
    ∀ (k cur : Nat) (s s' : St), (∀ j, j < k → cur + j < 2 ^ w.bits) →
    (forIn ((List.range k).map (cur + ·)) PUnit.unit fun idx _ => do
      bindVar x (bvLit w.bits idx)
      for st in body do stmt n cx st
      pure (ForInStep.yield PUnit.unit)) s = .ok (PUnit.unit, s') →
    Step s s' ∧ (TP Tot s' → NC Tot s → NC Tot s') ∧ GS C Tot sf cx.prog s s' ∧
    ∀ K A m ρ O, NC Tot s → GP C Tot sf cx.prog O s s' K m → EnvRel C K A ρ s.env →
      allOk C A s.eff.toList = true →
      OutS C K A (CoreSem.evalForUnroll m cx.prog ρ x w cur k body) s' := by
  intro k
  induction k with
  | zero =>
    intro cur s s' _ h
    simp only [List.range_zero, List.map_nil, List.forIn_nil] at h
    obtain ⟨_, rfl⟩ := pure_ok h
    exact ⟨Step.refl _, fun _ hn => hn, GS.refl _,
      fun K A m ρ O _ _ hρ hok => by cases m <;> simp [CoreSem.evalForUnroll, OutS, hok, hρ]⟩
  | succ k ihk =>
    intro cur s s' hlt h
    rw [list_range_succ_shift] at h
    simp only [List.forIn_cons] at h
    obtain ⟨step, s1, hstep, hrest⟩ := bind_ok h
    obtain ⟨_, sa, h1, h2⟩ := bind_ok hstep
    obtain ⟨_, sb, h3, h4⟩ := bind_ok h2
    obtain ⟨hstep_eq, hs1⟩ := pure_ok h4; subst hstep_eq hs1
    have hs1 := bindVar_ok h1
    have st1 := bindVar_step h1
    obtain ⟨st2, nc2, gs2, out2⟩ := forIn_stmts_ok ih hP body hb sa s1 h3
    obtain ⟨st3, nc3, gs3, out3⟩ := ihk (cur + 1) s1 s' (fun j hj => by
      have := hlt (j + 1) (by omega); omega) hrest
    have st23 := st2.trans st3
    refine ⟨st1.trans st23, fun hT hn => nc3 hT (nc2 (TP.of_step st3 hT) (bindVar_nc h1 hn rfl)),
      GS.trans st1 st23 (bindVar_gs h1) (GS.trans st2 st3 gs2 gs3),
      fun K A m ρ O hN hG hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m =>
      simp only [CoreSem.evalForUnroll]
      have hrel_cur : Rel C K A (.word w cur) (bvLit w.bits cur) :=
        ⟨rfl, rfl, by simpa using hlt 0 (Nat.zero_lt_succ k)⟩
      have hρ1 : EnvRel C K A (CoreSem.setVar ρ x (.word w cur)) sa.env := by
        rw [hs1]; exact hρ.set hrel_cur
      have n1 := bindVar_nc h1 hN rfl
      have o2 := out2 K A m _ O n1 ((hG.dn.r st1).l st3) hρ1 (by rw [hs1]; exact hok)
      cases he : CoreSem.execs m cx.prog (CoreSem.setVar ρ x (.word w cur)) body with
      | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
      | trap =>
        rw [he] at o2; simp only [Clever.Kernel.CoreSem.trap_bind]
        exact allOk_false_step st3 o2
      | ok ρ1 =>
        rw [he] at o2; obtain ⟨hok2, henv2⟩ := o2
        simp only [Clever.Kernel.CoreSem.ok_bind]
        exact out3 K A m ρ1 O (nc2 (TP.of_step st3 hG.q.tp) n1) (hG.dn.r (st1.trans st2)) henv2 hok2

private theorem forIn_map_list (xs : List Nat) (g : Nat → Nat) (f : Nat → M (ForInStep PUnit)) (s : St) :
    forIn xs PUnit.unit (fun i _ => f (g i)) s = forIn (xs.map g) PUnit.unit (fun idx _ => f idx) s := by
  induction xs generalizing s with
  | nil => simp [List.forIn_nil]
  | cons a as ih =>
    simp only [List.map_cons, List.forIn_cons]
    show (f (g a) >>= _) s = (f (g a) >>= _) s
    simp only [bind, StateT.bind]
    cases f (g a) s with
    | error e => rfl
    | ok p =>
      obtain ⟨step, s1⟩ := p
      cases step with
      | done _ => rfl
      | yield _ => exact ih s1

theorem ps_forRange {n : Nat} (ih : All C Tot sf G n) {cx : Ctx}
    {pos : Pos} {x : String} {w : Width} {ta tb : CTy} {a b : Nat} {body : List Stmt}
    (hb : fragSs G body = true) :
    PS1 C Tot sf G (n + 1) cx (.forRange pos x w (.lit ta a) (.lit tb b) body) := by
  intro hP s s' u h
  cases u
  unfold stmt at h; dsimp only at h
  split at h
  · obtain ⟨_, _, h1, _⟩ := bind_ok h; exact absurd h1 refuse_ne
  · rename_i hle
    obtain ⟨saved, s0, hg, h1⟩ := bind_ok h
    obtain ⟨hsav, hs0⟩ := get_ok hg; subst hsav hs0
    obtain ⟨u1, s1, hfor, h2⟩ := bind_ok h1
    cases u1
    have hs' := modify_ok h2
    rw [forIn_map_list (List.range (b - a)) (a + ·) (fun idx => do
      bindVar x (bvLit w.bits idx)
      for st in body do stmt n cx st
      pure (ForInStep.yield PUnit.unit))] at hfor
    have hstep_mod : Step s1 s' := by rw [hs']; exact ⟨DExt.refl _, ⟨[], by simp⟩, FP.of_eq rfl rfl⟩
    have hgs_mod : GS C Tot sf cx.prog s1 s' := by rw [hs']; exact GS.of_eq rfl
    by_cases hlt : b < 2 ^ w.bits
    · obtain ⟨st1, nc1, gs1, out1⟩ :=
        forIn_range_ok ih hP hb (b - a) a s0 s1 (fun j hj => by omega) hfor
      refine ⟨st1.trans hstep_mod, fun hT hn => ?_, GS.trans st1 hstep_mod gs1 hgs_mod,
        fun K A m ρ O hN hG hρ hok => ?_⟩
      · have n1 := nc1 (TP.of_step hstep_mod hT) hn
        rw [hs']
        refine ⟨fun p hp => ?_, n1.2.1, n1.2.2.1, n1.2.2.2⟩
        simp only [List.mem_map] at hp
        obtain ⟨⟨nm, v0⟩, hv0, rfl⟩ := hp
        cases hlu : s1.env.lookup nm with
        | none => exact cb_mono st1.fns.size _ (hn.1 _ hv0)
        | some v1 => exact n1.1 _ (mem_of_lookup hlu)
      · cases m with
        | zero => trivial
        | succ m =>
          have hle' : b ≤ a + 64 := Nat.not_lt.1 hle
          simp only [CoreSem.exec, hle', hlt, decide_true, Bool.and_self, ite_true]
          have o1 := out1 K A m ρ O hN (hG.dn.l hstep_mod) hρ hok
          cases he : CoreSem.evalForUnroll m cx.prog ρ x w a (b - a) body with
          | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
          | trap =>
            rw [he] at o1; simp only [Clever.Kernel.CoreSem.trap_bind, OutS]
            rw [hs']; exact o1
          | ok ρ1 =>
            rw [he] at o1; obtain ⟨hok1, henv1⟩ := o1
            simp only [Clever.Kernel.CoreSem.ok_bind, OutS]
            refine ⟨by rw [hs']; exact hok1, ?_⟩
            rw [hs']
            exact EnvRel.restore hρ henv1
    · have hsyn : ∀ (ks : List Nat) (s0 s2 : St),
          (forIn ks PUnit.unit fun idx _ => do
            bindVar x (bvLit w.bits idx)
            for st in body do stmt n cx st
            pure (ForInStep.yield PUnit.unit)) s0 = .ok (PUnit.unit, s2) →
          Step s0 s2 ∧ (TP Tot s2 → NC Tot s0 → NC Tot s2) ∧ GS C Tot sf cx.prog s0 s2 := by
        intro ks
        induction ks with
        | nil =>
          intro s0 s2 hf0
          simp only [List.forIn_nil] at hf0
          obtain ⟨_, rfl⟩ := pure_ok hf0
          exact ⟨Step.refl _, fun _ hn => hn, GS.refl _⟩
        | cons k ks ihks =>
          intro s0 s2 hf0
          simp only [List.forIn_cons] at hf0
          obtain ⟨step, s1, hstep, hrest⟩ := bind_ok hf0
          obtain ⟨_, sa, ha, hb0⟩ := bind_ok hstep
          obtain ⟨_, sb, hb1, hc0⟩ := bind_ok hb0
          obtain ⟨hstep_eq, hs1⟩ := pure_ok hc0; subst hstep_eq hs1
          have sta := bindVar_step ha
          obtain ⟨stb, ncb, gsb, -⟩ := forIn_stmts_ok ih hP body hb sa s1 hb1
          obtain ⟨stc, ncc, gsc⟩ := ihks s1 s2 hrest
          exact ⟨sta.trans (stb.trans stc),
            fun hT hn => ncc hT (ncb (TP.of_step stc hT) (bindVar_nc ha hn rfl)),
            GS.trans sta (stb.trans stc) (bindVar_gs ha) (GS.trans stb stc gsb gsc)⟩
      obtain ⟨st1, nc1, gs1⟩ := hsyn _ s0 s1 hfor
      refine ⟨st1.trans hstep_mod, fun hT hn => ?_, GS.trans st1 hstep_mod gs1 hgs_mod,
        fun K A m ρ O _ _ _ _ => ?_⟩
      · have n1 := nc1 (TP.of_step hstep_mod hT) hn
        rw [hs']
        refine ⟨fun p hp => ?_, n1.2.1, n1.2.2.1, n1.2.2.2⟩
        simp only [List.mem_map] at hp
        obtain ⟨⟨nm, v0⟩, hv0, rfl⟩ := hp
        cases hlu : s1.env.lookup nm with
        | none => exact cb_mono st1.fns.size _ (hn.1 _ hv0)
        | some v1 => exact n1.1 _ (mem_of_lookup hlu)
      · cases m with
        | zero => trivial
        | succ m => simp [CoreSem.exec, hlt, OutS]

end Clever.Kernel.Rec.FromCoreSound
