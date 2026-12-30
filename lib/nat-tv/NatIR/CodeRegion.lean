import NatIR.Machine

/-! Byte-memory facts for the machine bridges: code resident in the memory that the step functions
fetch from, and separation of 64-bit loads and stores. -/

namespace NatIR.Machine

/-- `code` occupies memory from `base` without wrapping around the address space. -/
def CodeAt (mem : Memory) (base : Word) (code : List (BitVec 8)) : Prop :=
  base.toNat + code.length ≤ 2 ^ 64 ∧
  ∃ front back, mem.toList = front ++ (code ++ back) ∧ front.length = base.toNat

def codeBytes (bytes : ByteArray) : List (BitVec 8) := bytes.data.toList.map UInt8.toBitVec

theorem offset_toNat {base : Word} {k n : Nat} (room : base.toNat + n ≤ 2 ^ 64) (h : k < n) :
    (base + BitVec.ofNat 64 k).toNat = base.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- A fetch inside the region reads its bytes, then whatever follows the region. -/
theorem CodeAt.fetch {mem : Memory} {base : Word} {code : List (BitVec 8)}
    (h : CodeAt mem base code) : ∃ back, ∀ k < code.length, ∀ count,
      fetchBytes mem (base + BitVec.ofNat 64 k) count = (code.drop k ++ back).take count := by
  obtain ⟨room, front, back, layout, size⟩ := h
  refine ⟨back, fun k inside count => ?_⟩
  rw [fetchBytes, offset_toNat room inside, layout, ← size, ← List.drop_drop,
    List.drop_left, List.drop_append_of_le_length (Nat.le_of_lt inside)]

/-- Code survives any change to memory outside its region. -/
theorem CodeAt.transport {mem mem' : Memory} {base : Word} {code : List (BitVec 8)}
    (h : CodeAt mem base code) (size : mem'.size = mem.size)
    (same : ∀ k < code.length, mem'[base.toNat + k]! = mem[base.toNat + k]!) :
    CodeAt mem' base code := by
  obtain ⟨room, front, back, layout, start⟩ := h
  have total : mem.size = base.toNat + (code.length + back.length) := by
    rw [← Array.length_toList, layout, List.length_append, List.length_append, start]
  refine ⟨room, mem'.toList.take base.toNat, mem'.toList.drop (base.toNat + code.length), ?_, ?_⟩
  · have region : (mem'.toList.drop base.toNat).take code.length = code := by
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop, Array.length_toList]; omega
      · intro k _ inside
        have eq := same k inside
        have inOld : base.toNat + k < mem.size := by omega
        rw [getElem!_pos mem' _ (by omega), getElem!_pos mem _ inOld] at eq
        rw [List.getElem_take, List.getElem_drop, Array.getElem_toList, eq, ← Array.getElem_toList]
        simp only [layout]
        rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
        congr 1
        omega
    rw [← List.drop_drop]
    conv => lhs; rw [← List.take_append_drop base.toNat mem'.toList,
      ← List.take_append_drop code.length (mem'.toList.drop base.toNat), region]
  · rw [List.length_take, Array.length_toList]; omega

/-! ### 64-bit accesses -/

private theorem set_bytes (f : Nat → BitVec 8) (start n : Nat) (mem : Memory)
    (room : start + n ≤ mem.size) :
    let after := (List.range n).foldl (fun bytes i => bytes.set! (start + i) (f i)) mem
    after.size = mem.size ∧ ∀ j, after[j]! =
      if start ≤ j ∧ j < start + n then f (j - start) else mem[j]! := by
  induction n with
  | zero => exact ⟨rfl, fun j => (ite_eq_right (by omega)).symm⟩
  | succ n ih =>
    obtain ⟨size, bytes⟩ := ih (by omega)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range n).foldl (fun bytes i => bytes.set! (start + i) (f i)) mem = after at *
    refine ⟨by rw [Array.size_set!, size], fun j => ?_⟩
    by_cases here : j = start + n
    · subst j
      rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
      simp [Array.set!, show start + n < after.size by omega]
    · have keep : (after.set! (start + n) (f n))[j]! = after[j]! := by
        simp [Array.set!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
          show ¬ start + n = j from fun e => here e.symm]
      rw [keep, bytes]
      by_cases inside : start ≤ j ∧ j < start + n
      · rw [ite_eq_left inside, ite_eq_left (by omega)]
      · rw [ite_eq_right inside, ite_eq_right (by omega)]

theorem load_congr {mem mem' : Memory} {addr : Word} (size : mem'.size = mem.size)
    (same : ∀ i < 8, mem'[addr.toNat + i]! = mem[addr.toNat + i]!) :
    mem'.load 64 addr = mem.load 64 addr := by
  have count : byteCount 64 = 8 := by decide
  simp only [Memory.load, count, size, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl,
    List.foldl_cons, List.foldl_nil, same 0 (by decide), same 1 (by decide), same 2 (by decide),
    same 3 (by decide), same 4 (by decide), same 5 (by decide), same 6 (by decide),
    same 7 (by decide)]

theorem load_some {mem : Memory} {addr : Word} (room : addr.toNat + 8 ≤ mem.size) :
    ∃ v, mem.load 64 addr = some v := by
  have count : byteCount 64 = 8 := by decide
  simp only [Memory.load, count, room, ite_true]
  exact ⟨_, rfl⟩

private theorem join_bytes (v : Word) (n : Nat) (small : n ≤ 8) (j : Nat) :
    ((List.range n).foldl (fun acc i =>
      acc ||| (((v >>> (8 * i)).setWidth 8).setWidth 64 <<< (8 * i))) (0 : Word)).getLsbD j =
      (decide (j < 8 * n) && v.getLsbD j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or,
      ih (by omega)]
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    by_cases below : j < 8 * n
    · simp [below, show j < 8 * (n + 1) by omega]
    · by_cases inside : j < 8 * (n + 1)
      · simp [below, inside, show j < 64 by omega, show j - 8 * n < 8 by omega,
          show j - 8 * n < 64 by omega, show 8 * n + (j - 8 * n) = j by omega]
      · simp [below, inside, show ¬ j - 8 * n < 8 by omega]

/-- An in-bounds 64-bit store succeeds, is read back, and changes no other byte. -/
theorem store_spec (mem : Memory) (addr v : Word) (room : addr.toNat + 8 ≤ mem.size) :
    ∃ after, mem.store 64 addr v = some after ∧ after.size = mem.size ∧
      after.load 64 addr = some v ∧
      ∀ j, j < addr.toNat ∨ addr.toNat + 8 ≤ j → after[j]! = mem[j]! := by
  have count : byteCount 64 = 8 := by decide
  obtain ⟨size, bytes⟩ := set_bytes (fun i => (v >>> (8 * i)).setWidth 8) addr.toNat 8 mem room
  refine ⟨_, by simp only [Memory.store, count, room, ite_true], size, ?_, fun j out => ?_⟩
  · generalize (List.range 8).foldl _ mem = after at *
    have read (i : Nat) (h : i < 8) : after[addr.toNat + i]! = (v >>> (8 * i)).setWidth 8 := by
      rw [bytes, ite_eq_left (by omega), Nat.add_sub_cancel_left]
    simp only [Memory.load, count, size, room, ite_true, Option.some.injEq]
    have joined : (List.range 8).foldl (fun acc i =>
        acc ||| (after[addr.toNat + i]!.setWidth 64 <<< (8 * i))) (0 : Word) = v := by
      have join := join_bytes v 8 (Nat.le_refl 8)
      simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl,
        List.foldl_cons, List.foldl_nil] at join ⊢
      rw [read 0 (by decide), read 1 (by decide), read 2 (by decide), read 3 (by decide),
        read 4 (by decide), read 5 (by decide), read 6 (by decide), read 7 (by decide)]
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [join j, decide_eq_true (show j < 8 * 8 from hj), Bool.true_and]
    rw [joined]
    simp [narrow]
  · rw [bytes, ite_eq_right (by omega)]

end NatIR.Machine
