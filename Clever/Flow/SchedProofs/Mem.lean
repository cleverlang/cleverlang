import Clever.Flow.SchedSem

/-!
# Clever.Flow.SchedProofs.Mem — the interpreter's memory as bytes at locations

A `Mem` is its shape (`skel`: sizes, block structure, heap accounting, output, world) and a
byte at each location (`byteAt`: a byte of the flat memory, or a byte of a heap block). An
access of `n` bytes at address `x` touches the locations `touches x n`. `Mem.read` depends
only on the shape and the bytes it touches (`read_congr`); a successful `Mem.write` keeps the
shape (`write_skel`), changes only the bytes it touches (`write_frame`), writes bytes that do
not depend on the old memory (`write_congr`), and avoids the read-only range
(`write_ro`). Two memories with the same shape and the same bytes are equal (`mem_ext`).
Disjoint address intervals touch disjoint locations (`touches_disj`).
-/

namespace Clever.Flow.Sched.Sem

open Clever.Flow Interp


/-- A byte of the flat memory, or byte `off` of heap block `id`. -/
inductive Loc where
  | flat (i : Nat)
  | heap (id off : Nat)

/-- Byte `o` of block `id`. -/
def blockByte (bl : Array (Option ByteArray)) (id o : Nat) : Option UInt8 :=
  match bl[id]? with
  | some (some b) => b.data[o]?
  | _ => none

def byteAt (M : Mem) : Loc → Option UInt8
  | .flat i => M.b.data[i]?
  | .heap id o => blockByte M.h.blocks id o

/-- The locations an access of `n` bytes at `x` touches (flat below `heapBase`, else inside
the heap block `x` points into). -/
def touches (x n : Nat) : Loc → Prop
  | .flat i => x < heapBase ∧ x ≤ i ∧ i < x + n
  | .heap id o =>
    heapBase ≤ x ∧ id = (x - heapBase) >>> 32 ∧ (x - heapBase) % 2 ^ 32 ≤ o ∧
      o < (x - heapBase) % 2 ^ 32 + n

/-- Everything about a memory but its bytes. -/
def skel (M : Mem) :=
  (M.b.size, M.h.blocks.toList.map (Option.map ByteArray.size), M.h.used, M.out, M.err, M.ws,
    M.h.arenas, M.h.arenaOf)

/-- The two memories have the same byte at every location of `P`. -/
def AgreeOn (P : Loc → Prop) (M1 M2 : Mem) : Prop := ∀ ℓ, P ℓ → byteAt M1 ℓ = byteAt M2 ℓ

theorem AgreeOn.symm {P : Loc → Prop} {M1 M2 : Mem} (h : AgreeOn P M1 M2) : AgreeOn P M2 M1 :=
  fun ℓ hℓ => (h ℓ hℓ).symm

theorem AgreeOn.trans {P : Loc → Prop} {M1 M2 M3 : Mem} (h1 : AgreeOn P M1 M2)
    (h2 : AgreeOn P M2 M3) : AgreeOn P M1 M3 :=
  fun ℓ hℓ => (h1 ℓ hℓ).trans (h2 ℓ hℓ)

theorem AgreeOn.mono {P Q : Loc → Prop} {M1 M2 : Mem} (h : AgreeOn P M1 M2)
    (hq : ∀ ℓ, Q ℓ → P ℓ) : AgreeOn Q M1 M2 :=
  fun ℓ hℓ => h ℓ (hq ℓ hℓ)

/-! ## Extensionality -/

theorem blocks_eq {bl1 bl2 : Array (Option ByteArray)}
    (hs : bl1.toList.map (Option.map ByteArray.size) = bl2.toList.map (Option.map ByteArray.size))
    (hb : ∀ id o, blockByte bl1 id o = blockByte bl2 id o) : bl1 = bl2 := by
  have hlen : bl1.size = bl2.size := by
    have := congrArg List.length hs
    simpa using this
  apply Array.ext_getElem?
  intro id
  have hl := congrArg (fun l => l[id]?) hs
  simp only [List.getElem?_map, Array.getElem?_toList] at hl
  have hbi := hb id
  cases h1 : bl1[id]? with
  | none =>
    rw [h1] at hl
    cases h2 : bl2[id]? with
    | none => rfl
    | some o => rw [h2] at hl; cases hl
  | some o1 =>
    rw [h1] at hl
    cases h2 : bl2[id]? with
    | none => rw [h2] at hl; cases hl
    | some o2 =>
      rw [h2] at hl
      simp only [Option.map_some, Option.some.injEq] at hl
      cases o1 with
      | none =>
        cases o2 with
        | none => rfl
        | some _ => cases hl
      | some b1 =>
        cases o2 with
        | none => cases hl
        | some b2 =>
          simp only [blockByte, h1, h2] at hbi
          congr 2
          apply ByteArray.ext
          apply Array.ext_getElem?
          exact hbi

theorem mem_ext {M1 M2 : Mem} (hs : skel M1 = skel M2) (hb : ∀ ℓ, byteAt M1 ℓ = byteAt M2 ℓ) :
    M1 = M2 := by
  obtain ⟨b1, ⟨bl1, u1, a1, ao1⟩, o1, e1, w1⟩ := M1
  obtain ⟨b2, ⟨bl2, u2, a2, ao2⟩, o2, e2, w2⟩ := M2
  simp only [skel, Prod.mk.injEq] at hs
  obtain ⟨_, hbl, hu, ho, he, hw, ha, hao⟩ := hs
  subst hu ho he hw ha hao
  have hbb : b1 = b2 := by
    apply ByteArray.ext
    apply Array.ext_getElem?
    intro i
    exact hb (.flat i)
  have hbl' : bl1 = bl2 := blocks_eq hbl (fun id o => hb (.heap id o))
  subst hbb hbl'
  rfl

/-! ## Byte arrays -/

theorem getElem?_idx {α} (a : Array α) {i j : Nat} (h : i = j) : a[i]? = a[j]? := by rw [h]

theorem copySlice_size (src dest : ByteArray) (off : Nat) (h : off + src.size ≤ dest.size) :
    (src.copySlice 0 dest off src.size).size = dest.size := by
  rw [ByteArray.copySlice_eq_append]
  simp only [ByteArray.size_append, ByteArray.size_extract]
  simp only [ByteArray.size] at h ⊢
  omega

theorem copySlice_get (src dest : ByteArray) (off : Nat) (h : off + src.size ≤ dest.size)
    (i : Nat) : (src.copySlice 0 dest off src.size).data[i]? =
      if off ≤ i ∧ i < off + src.size then src.data[i - off]? else dest.data[i]? := by
  simp only [ByteArray.size] at h
  have h1 : min off dest.data.size = off := Nat.min_eq_left (by omega)
  rw [ByteArray.copySlice_eq_append, ByteArray.data_append, ByteArray.data_append,
    Array.getElem?_append, Array.getElem?_append]
  simp only [ByteArray.data_extract, Array.size_extract, Array.size_append, Array.getElem?_extract,
    ByteArray.size, Nat.sub_zero, Nat.zero_add, Nat.min_self, h1]
  by_cases ha : i < off
  · simp only [ha, show ¬ off ≤ i by omega, show i < off + src.data.size by omega, false_and,
      if_true, if_false]
  · by_cases hb : i < off + src.data.size
    · simp only [ha, hb, show off ≤ i by omega, show i - off < src.data.size by omega, and_self,
        if_true, if_false]
    · simp only [ha, hb, and_false, if_false]
      split
      · exact getElem?_idx _ (by omega)
      · rw [Array.getElem?_eq_none (by omega)]

theorem extract_get (a : ByteArray) (x n i : Nat) :
    (a.extract x (x + n)).data[i]? = if i < n then a.data[x + i]? else none := by
  rw [ByteArray.data_extract, Array.getElem?_extract]
  by_cases hi : i < n
  · rw [if_pos hi]
    by_cases hj : i < min (x + n) a.data.size - x
    · rw [if_pos hj]
    · rw [if_neg hj, Array.getElem?_eq_none (by omega)]
  · rw [if_neg hi, if_neg (by omega)]

theorem extract_congr {a b : ByteArray} (hs : a.size = b.size) (x n : Nat)
    (h : ∀ i, x ≤ i → i < x + n → a.data[i]? = b.data[i]?) :
    a.extract x (x + n) = b.extract x (x + n) := by
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro i
  rw [extract_get, extract_get]
  split
  · exact h _ (by omega) (by omega)
  · rfl

/-! ## Touched locations -/

theorem touches_flat_disj {x n y m : Nat} (h : n = 0 ∨ m = 0 ∨ x + n ≤ y ∨ y + m ≤ x) :
    ∀ ℓ, touches x n ℓ → touches y m ℓ → False := by
  intro ℓ h1 h2
  cases ℓ with
  | flat i => simp only [touches] at h1 h2; omega
  | heap id o =>
    simp only [touches] at h1 h2
    obtain ⟨hx, hid, ho1, ho2⟩ := h1
    obtain ⟨hy, hid', ho1', ho2'⟩ := h2
    -- the same block: the addresses are `heapBase + id·2^32 + offset`
    have ex := Nat.div_add_mod (x - heapBase) (2 ^ 32)
    have ey := Nat.div_add_mod (y - heapBase) (2 ^ 32)
    rw [Nat.shiftRight_eq_div_pow] at hid hid'
    have : (x - heapBase) / 2 ^ 32 = (y - heapBase) / 2 ^ 32 := hid.symm.trans hid'
    omega

/-- A heap location and a flat location are different. -/
theorem touches_kind {x n y m : Nat} (hx : x < heapBase) (hy : heapBase ≤ y) :
    ∀ ℓ, touches x n ℓ → touches y m ℓ → False := by
  intro ℓ h1 h2
  cases ℓ with
  | flat i => simp only [touches] at h2; omega
  | heap id o => simp only [touches] at h1; omega

/-! ## Unfolding the interpreter's memory functions

Only through these lemmas: the kernel must never unfold `Heap.readAt`/`Heap.writeAt` on a
block index that still mentions `heapBase` (it would evaluate `x - 2^62` in unary). -/

theorem heap_read_eq (H : Heap) (x n : Nat) : H.read x n = H.readAt (Heap.loc x).1 (Heap.loc x).2 n :=
  rfl

theorem heap_write_eq (H : Heap) (x : Nat) (bs : ByteArray) :
    H.write x bs = H.writeAt (Heap.loc x).1 (Heap.loc x).2 bs := rfl

theorem loc_fst (x : Nat) : (Heap.loc x).1 = (x - heapBase) >>> 32 := rfl
theorem loc_snd (x : Nat) : (Heap.loc x).2 = (x - heapBase) % 2 ^ 32 := rfl

theorem readAt_some {H : Heap} {id off n : Nat} {b : ByteArray}
    (hb : H.blocks[id]? = some (some b)) :
    H.readAt id off n = if off + n ≤ b.size then some (b.extract off (off + n)) else none := by
  unfold Heap.readAt; rw [hb]

theorem readAt_none {H : Heap} {id off n : Nat} (hb : ∀ b, H.blocks[id]? ≠ some (some b)) :
    H.readAt id off n = none := by
  unfold Heap.readAt
  split
  · rename_i b hb'; exact absurd hb' (hb b)
  · rfl

theorem writeAt_some {H : Heap} {id off : Nat} {bs b : ByteArray}
    (hb : H.blocks[id]? = some (some b)) :
    H.writeAt id off bs = if off + bs.size ≤ b.size then
      some { H with blocks := (H.blocks.set! id none).set! id (some (bs.copySlice 0 b off bs.size)) }
      else none := by
  unfold Heap.writeAt; rw [hb]

theorem writeAt_none {H : Heap} {id off : Nat} {bs : ByteArray}
    (hb : ∀ b, H.blocks[id]? ≠ some (some b)) : H.writeAt id off bs = none := by
  unfold Heap.writeAt
  split
  · rename_i b hb'; exact absurd hb' (hb b)
  · rfl

theorem mem_read_heap (M : Mem) (x n sp : Nat) (hx : heapBase ≤ x) :
    Mem.read M x n sp = M.h.read x n := by
  unfold Mem.read; rw [if_pos hx]

theorem mem_read_flat (M : Mem) (x n sp : Nat) (hx : ¬ heapBase ≤ x) :
    Mem.read M x n sp = if x + n ≤ sp then some (M.b.extract x (x + n)) else none := by
  unfold Mem.read; rw [if_neg hx]

theorem mem_write_heap (M : Mem) (x : Nat) (bs : ByteArray) (sp lo hi : Nat) (hx : heapBase ≤ x) :
    Mem.write M x bs sp lo hi = (M.h.write x bs).map fun h => { M with h } := by
  unfold Mem.write; rw [if_pos hx]

theorem mem_write_flat (M : Mem) (x : Nat) (bs : ByteArray) (sp lo hi : Nat)
    (hx : ¬ heapBase ≤ x) :
    Mem.write M x bs sp lo hi = if x + bs.size ≤ sp ∧ (x + bs.size ≤ lo ∨ hi ≤ x) then
      some { M with b := bs.copySlice 0 M.b x bs.size } else none := by
  unfold Mem.write; rw [if_neg hx]; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]

/-- Blocks of one shape: both absent, or both present with the same size. -/
theorem blocks_shape {bl1 bl2 : Array (Option ByteArray)}
    (hs : bl1.toList.map (Option.map ByteArray.size) = bl2.toList.map (Option.map ByteArray.size))
    (id : Nat) :
    (∀ b, bl1[id]? ≠ some (some b)) ∧ (∀ b, bl2[id]? ≠ some (some b)) ∨
    ∃ b1 b2, bl1[id]? = some (some b1) ∧ bl2[id]? = some (some b2) ∧ b1.size = b2.size := by
  have hl := congrArg (fun l => l[id]?) hs
  simp only [List.getElem?_map, Array.getElem?_toList] at hl
  cases h1 : bl1[id]? with
  | none =>
    rw [h1] at hl
    cases h2 : bl2[id]? with
    | none => left; simp
    | some o => rw [h2] at hl; cases hl
  | some o1 =>
    rw [h1] at hl
    cases h2 : bl2[id]? with
    | none => rw [h2] at hl; cases hl
    | some o2 =>
      rw [h2] at hl
      simp only [Option.map_some, Option.some.injEq] at hl
      cases o1 with
      | none =>
        cases o2 with
        | none => left; simp
        | some _ => cases hl
      | some b1 =>
        cases o2 with
        | none => cases hl
        | some b2 =>
          simp only [Option.map_some, Option.some.injEq] at hl
          right; exact ⟨b1, b2, rfl, rfl, hl⟩

/-! ## Heap blocks, by block and offset (no address arithmetic) -/

theorem readAt_congr {H1 H2 : Heap} (id off n : Nat)
    (hs : H1.blocks.toList.map (Option.map ByteArray.size) =
      H2.blocks.toList.map (Option.map ByteArray.size))
    (ha : ∀ o, off ≤ o → o < off + n → blockByte H1.blocks id o = blockByte H2.blocks id o) :
    H1.readAt id off n = H2.readAt id off n := by
  rcases blocks_shape hs id with ⟨h1, h2⟩ | ⟨b1, b2, h1, h2, hl⟩
  · rw [readAt_none h1, readAt_none h2]
  · rw [readAt_some h1, readAt_some h2, hl]
    by_cases hc : off + n ≤ b2.size
    · rw [if_pos hc, if_pos hc]
      apply congrArg some
      apply extract_congr hl
      intro i h1i h2i
      have := ha i h1i h2i
      simp only [blockByte, h1, h2] at this
      exact this
    · rw [if_neg hc, if_neg hc]

theorem readAt_size {H : Heap} {id off n : Nat} {B : ByteArray}
    (h : H.readAt id off n = some B) : B.size = n := by
  by_cases hb : ∃ b, H.blocks[id]? = some (some b)
  · obtain ⟨b, hb⟩ := hb
    rw [readAt_some hb] at h
    split at h
    · cases h; simp only [ByteArray.size_extract]; omega
    · cases h
  · rw [readAt_none (fun b hb' => hb ⟨b, hb'⟩)] at h; cases h

theorem writeAt_ar {H H' : Heap} {id off : Nat} {bs : ByteArray}
    (h : H.writeAt id off bs = some H') : H'.arenas = H.arenas ∧ H'.arenaOf = H.arenaOf := by
  unfold Heap.writeAt at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · cases h

theorem writeAt_spec {H H' : Heap} {id off : Nat} {bs : ByteArray}
    (h : H.writeAt id off bs = some H') :
    H'.blocks.toList.map (Option.map ByteArray.size) =
      H.blocks.toList.map (Option.map ByteArray.size) ∧ H'.used = H.used ∧
    (∀ id' o, ¬ (id' = id ∧ off ≤ o ∧ o < off + bs.size) →
      blockByte H'.blocks id' o = blockByte H.blocks id' o) ∧
    (∀ o, off ≤ o → o < off + bs.size → blockByte H'.blocks id o = bs.data[o - off]?) := by
  by_cases hb : ∃ b, H.blocks[id]? = some (some b)
  · obtain ⟨b, hb⟩ := hb
    rw [writeAt_some hb] at h
    split at h
    · rename_i hfit
      simp only [Option.some.injEq] at h
      subst h
      have hlt : id < H.blocks.size := by
        rcases Nat.lt_or_ge id H.blocks.size with h | h
        · exact h
        · rw [Array.getElem?_eq_none h] at hb; cases hb
      refine ⟨?_, rfl, ?_, ?_⟩
      · apply List.ext_getElem?
        intro j
        simp only [List.getElem?_map, Array.getElem?_toList, Array.set!,
          Array.getElem?_setIfInBounds]
        by_cases hj : id = j
        · subst hj
          simp only [hlt, ↓reduceIte, Array.size_setIfInBounds, hb, Option.map_some,
            copySlice_size _ _ _ hfit]
        · simp [hj]
      · intro id' o hno
        simp only [blockByte, Array.set!, Array.getElem?_setIfInBounds]
        by_cases hj : id = id'
        · subst hj
          simp only [hlt, ↓reduceIte, Array.size_setIfInBounds, hb]
          rw [copySlice_get _ _ _ hfit]
          split
          · rename_i hi; exact absurd ⟨rfl, hi⟩ hno
          · rfl
        · simp [hj]
      · intro o h1o h2o
        simp only [blockByte, Array.set!, Array.getElem?_setIfInBounds, ↓reduceIte,
          Array.size_setIfInBounds, hlt]
        rw [copySlice_get _ _ _ hfit]
        simp only [h1o, h2o, and_self, ↓reduceIte]
    · simp at h
  · rw [writeAt_none (fun b hb' => hb ⟨b, hb'⟩)] at h; simp at h

theorem writeAt_isSome {H1 H2 : Heap} (id off : Nat) (bs : ByteArray)
    (hs : H1.blocks.toList.map (Option.map ByteArray.size) =
      H2.blocks.toList.map (Option.map ByteArray.size)) :
    (H1.writeAt id off bs).isSome = (H2.writeAt id off bs).isSome := by
  rcases blocks_shape hs id with ⟨h1, h2⟩ | ⟨b1, b2, h1, h2, hl⟩
  · rw [writeAt_none h1, writeAt_none h2]
  · rw [writeAt_some h1, writeAt_some h2, hl]
    by_cases hc : off + bs.size ≤ b2.size
    · rw [if_pos hc, if_pos hc]; rfl
    · rw [if_neg hc, if_neg hc]

/-- The heap location `(id, o)` is touched by the access at `x` exactly when it lies in the
block `x` points into, at an offset in range. -/
theorem touches_heap {x n id o : Nat} (hx : heapBase ≤ x) :
    touches x n (.heap id o) ↔
      (id = (Heap.loc x).1 ∧ (Heap.loc x).2 ≤ o ∧ o < (Heap.loc x).2 + n) := by
  simp only [touches, loc_fst, loc_snd, hx, true_and]

/-! ## `Mem.read` -/

theorem read_congr {M1 M2 : Mem} (hs : skel M1 = skel M2) (x n sp : Nat)
    (ha : AgreeOn (touches x n) M1 M2) : Mem.read M1 x n sp = Mem.read M2 x n sp := by
  simp only [skel, Prod.mk.injEq] at hs
  obtain ⟨hsz, hbl, -, -, -, -, -, -⟩ := hs
  by_cases hx : heapBase ≤ x
  · rw [mem_read_heap _ _ _ _ hx, mem_read_heap _ _ _ _ hx, heap_read_eq, heap_read_eq]
    exact readAt_congr _ _ _ hbl fun o h1 h2 =>
      ha (.heap _ o) ((touches_heap hx).2 ⟨rfl, h1, h2⟩)
  · rw [mem_read_flat _ _ _ _ hx, mem_read_flat _ _ _ _ hx]
    by_cases hc : x + n ≤ sp
    · rw [if_pos hc, if_pos hc]
      congr 1
      apply extract_congr hsz
      intro i h1i h2i
      exact ha (.flat i) ⟨by omega, h1i, h2i⟩
    · rw [if_neg hc, if_neg hc]

theorem read_size {M : Mem} {x n sp : Nat} {B : ByteArray} (hin : inMem M x n = true)
    (h : Mem.read M x n sp = some B) : B.size = n := by
  by_cases hx : heapBase ≤ x
  · rw [mem_read_heap _ _ _ _ hx, heap_read_eq] at h
    exact readAt_size h
  · rw [mem_read_flat _ _ _ _ hx] at h
    simp only [inMem, Bool.or_eq_true, decide_eq_true_eq] at hin
    split at h
    · cases h; simp only [ByteArray.size_extract]; omega
    · cases h

/-! ## `Mem.write` -/

theorem write_ro {M M' : Mem} {x : Nat} {bs : ByteArray} {sp lo hi : Nat}
    (h : Mem.write M x bs sp lo hi = some M') : heapBase ≤ x ∨ x + bs.size ≤ lo ∨ hi ≤ x := by
  by_cases hx : heapBase ≤ x
  · exact Or.inl hx
  · rw [mem_write_flat _ _ _ _ _ _ hx] at h
    split at h
    · rename_i hc; exact Or.inr hc.2
    · cases h

/-- What a successful write does: the shape is kept, the touched bytes come from `bs` (their
values depend only on `bs` and the location), the others are unchanged. -/
theorem write_spec {M M' : Mem} {x : Nat} {bs : ByteArray} {sp lo hi : Nat}
    (hin : inMem M x bs.size = true) (h : Mem.write M x bs sp lo hi = some M') :
    skel M' = skel M ∧
    (∀ ℓ, ¬ touches x bs.size ℓ → byteAt M' ℓ = byteAt M ℓ) ∧
    (∀ ℓ, touches x bs.size ℓ → byteAt M' ℓ =
      match ℓ with
      | .flat i => bs.data[i - x]?
      | .heap _ o => bs.data[o - (Heap.loc x).2]?) := by
  by_cases hx : heapBase ≤ x
  · rw [mem_write_heap _ _ _ _ _ _ hx, heap_write_eq] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨H', hw, rfl⟩ := h
    obtain ⟨hshape, hused, hframe, hnew⟩ := writeAt_spec hw
    obtain ⟨har, hao⟩ := writeAt_ar hw
    refine ⟨?_, ?_, ?_⟩
    · simp only [skel, Prod.mk.injEq, hshape, hused, har, hao, and_self]
    · intro ℓ hℓ
      cases ℓ with
      | flat i => rfl
      | heap id o =>
        exact hframe id o fun ⟨h1, h2, h3⟩ => hℓ ((touches_heap hx).2 ⟨h1, h2, h3⟩)
    · intro ℓ hℓ
      cases ℓ with
      | flat i => simp only [touches] at hℓ; omega
      | heap id o =>
        obtain ⟨rfl, h2, h3⟩ := (touches_heap hx).1 hℓ
        exact hnew o h2 h3
  · rw [mem_write_flat _ _ _ _ _ _ hx] at h
    split at h
    · cases h
      simp only [inMem, Bool.or_eq_true, decide_eq_true_eq] at hin
      have hfit : x + bs.size ≤ M.b.size := by omega
      refine ⟨?_, ?_, ?_⟩
      · simp only [skel, Prod.mk.injEq, and_true]
        exact copySlice_size _ _ _ hfit
      · intro ℓ hℓ
        cases ℓ with
        | flat i =>
          simp only [byteAt]
          rw [copySlice_get _ _ _ hfit]
          simp only [touches, not_and] at hℓ
          split
          · rename_i hi; exact absurd hi.2 (hℓ (by omega) hi.1)
          · rfl
        | heap id o => rfl
      · intro ℓ hℓ
        cases ℓ with
        | flat i =>
          simp only [touches] at hℓ
          simp only [byteAt]
          rw [copySlice_get _ _ _ hfit]
          simp only [hℓ.2.1, hℓ.2.2, and_self, ↓reduceIte]
        | heap id o => simp only [touches] at hℓ; omega
    · cases h

/-- Whether a write succeeds depends only on the shape. -/
theorem write_isSome {M1 M2 : Mem} (hs : skel M1 = skel M2) (x : Nat) (bs : ByteArray)
    (sp lo hi : Nat) :
    (Mem.write M1 x bs sp lo hi).isSome = (Mem.write M2 x bs sp lo hi).isSome := by
  simp only [skel, Prod.mk.injEq] at hs
  obtain ⟨hsz, hbl, -, -, -, -, -, -⟩ := hs
  by_cases hx : heapBase ≤ x
  · rw [mem_write_heap _ _ _ _ _ _ hx, mem_write_heap _ _ _ _ _ _ hx, heap_write_eq, heap_write_eq,
      Option.isSome_map, Option.isSome_map]
    exact writeAt_isSome _ _ _ hbl
  · rw [mem_write_flat _ _ _ _ _ _ hx, mem_write_flat _ _ _ _ _ _ hx]
    by_cases hc : x + bs.size ≤ sp ∧ (x + bs.size ≤ lo ∨ hi ≤ x)
    · rw [if_pos hc, if_pos hc]; rfl
    · rw [if_neg hc, if_neg hc]

/-- Two memories that agree on the bytes a write touches give, after the write, memories that
agree there too (the written bytes come from `bs`). -/
theorem write_congr {M1 M2 M1' M2' : Mem} {x : Nat} {bs : ByteArray} {sp lo hi : Nat}
    (hin1 : inMem M1 x bs.size = true) (hin2 : inMem M2 x bs.size = true)
    (h1 : Mem.write M1 x bs sp lo hi = some M1') (h2 : Mem.write M2 x bs sp lo hi = some M2') :
    AgreeOn (touches x bs.size) M1' M2' := by
  intro ℓ hℓ
  rw [(write_spec hin1 h1).2.2 ℓ hℓ, (write_spec hin2 h2).2.2 ℓ hℓ]

theorem inMem_congr {M1 M2 : Mem} (hs : skel M1 = skel M2) (x n : Nat) :
    inMem M1 x n = inMem M2 x n := by
  simp only [skel, Prod.mk.injEq] at hs
  simp only [inMem, hs.1]

end Clever.Flow.Sched.Sem
