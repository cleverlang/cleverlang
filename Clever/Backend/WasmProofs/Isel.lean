import Clever.Backend.WasmIsel
import Clever.Backend.WasmProofs.Base
import Clever.Backend.WasmProofs.Src
import Clever.Backend.WasmProofs.Arith

/-!
# Clever.Backend.WasmProofs.Isel — instruction selection is correct on the scalar fragment

`selList` (`Clever/Backend/WasmIsel.lean`) against `Src` (`Clever/Backend/WasmProofs/Src.lean`)
and `Wasm` (`Clever/Backend/WasmSem.lean`): for every function in the fragment (`fragL`:
scalar operations, comparisons, conversions, selects, `mulhiU`, data addresses, address
arithmetic, loads and stores, structured control, returns, traps), whatever the Flow run
returns or traps, the selected Wasm returns or traps the same way, with the same memory.
-/

namespace Clever.Backend.WasmDirect.Proof

open Clever.Flow
open Clever.Backend.Wasm

/-! ## `Except` -/

theorem bind_ok {α β ε : Type} {m : Except ε α} {k : α → Except ε β} {b : β} :
    (m >>= k) = .ok b ↔ ∃ a, m = .ok a ∧ k a = .ok b := by
  cases m <;> simp [bind, Except.bind]

theorem fail_def {α : Type} (E : Env) (msg : String) :
    (E.fail msg : R α) = .error s!"Wasm direct: function `{E.fname}`: {msg}" := rfl

theorem fail_ne {α : Type} (E : Env) (msg : String) (a : α) : E.fail msg ≠ .ok a := by
  rw [fail_def]; intro h; cases h

instance : LawfulBEq VT where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

instance : LawfulBEq W where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

@[simp] theorem map_error {α β ε : Type} (f : α → β) (e : ε) :
    (f <$> (Except.error e : Except ε α)) = .error e := rfl

@[simp] theorem map_ok {α β ε : Type} (f : α → β) (a : α) :
    (f <$> (Except.ok a : Except ε α)) = .ok (f a) := rfl

@[simp] theorem error_ne_ok {α ε : Type} (e : ε) (a : α) : (Except.error e : Except ε α) ≠ .ok a := by
  intro h; cases h

@[simp] theorem pure_ok {α ε : Type} (a : α) : (pure a : Except ε α) = .ok a := rfl

@[simp] theorem error_bind {α β ε : Type} (e : ε) (k : α → Except ε β) :
    ((Except.error e : Except ε α) >>= k) = .error e := rfl

@[simp] theorem ok_bind {α β ε : Type} (a : α) (k : α → Except ε β) :
    ((Except.ok a : Except ε α) >>= k) = k a := rfl

/-! ## Inversion of the selection helpers -/

theorem slotOf_ok {E : Env} {x : LocalId} {r : Nat × VT} (h : slotOf E x = .ok r) :
    E.slots.get? x = some r := by
  unfold slotOf at h
  split at h
  · simp at h; subst h; assumption
  · exact absurd h (fail_ne _ _ _)

theorem opnd_ok {E : Env} {t : VT} {o : Operand} {code : List Instr} (h : opnd E t o = .ok code) :
    (∃ x i, o = .local x ∧ E.slots.get? x = some (i, t) ∧ code = [.get i]) ∨
    (∃ w n, o = .imm w n ∧ w.bits ≤ t.bits ∧ t ≠ .v128 ∧ code = [.const t n]) := by
  cases o with
  | «local» x =>
    left
    simp only [opnd] at h
    rw [bind_ok] at h
    obtain ⟨⟨i, lt⟩, h1, h2⟩ := h
    have hs := slotOf_ok h1
    by_cases hlt : lt = t
    · subst hlt
      simp at h2
      exact ⟨x, i, rfl, hs, h2.symm⟩
    · have : (lt != t) = true := by simp [hlt]
      simp only [this, ite_true, fail_def] at h2
      simp at h2
  | imm w n =>
    right
    simp only [opnd] at h
    split at h
    · exact absurd h (fail_ne _ _ _)
    · rename_i hc
      simp at h hc
      exact ⟨w, n, rfl, by omega, hc.1, h.symm⟩

theorem setDst_ok {E : Env} {d : LocalId} {t : VT} {code : List Instr}
    (h : setDst E d t = .ok code) : ∃ i, E.slots.get? d = some (i, t) ∧ code = [.set i] := by
  simp only [setDst] at h
  rw [bind_ok] at h
  obtain ⟨⟨i, dt⟩, h1, h2⟩ := h
  have hs := slotOf_ok h1
  by_cases hdt : dt = t
  · subst hdt; simp at h2; exact ⟨i, hs, h2.symm⟩
  · have : (dt != t) = true := by simp [hdt]
    simp only [this, ite_true, fail_def] at h2
    simp at h2

/-! ## The simulation relation -/

/-- Every local Flow has written lives in its wasm local, within the wasm type's width. -/
def LocRel (E : Env) (env : LocalId → Option Nat) (L : Nat → Nat) : Prop :=
  ∀ x v, env x = some v → ∃ i t, E.slots.get? x = some (i, t) ∧ L i = v ∧ v < 2 ^ t.bits

/-- A Flow state and a Wasm configuration at an instruction boundary. -/
structure Rel (E : Env) (G : Nat → Nat) (σ : Src.St) (c : Cfg) : Prop where
  mem : c.mem = σ.mem
  size : σ.mem.size ≤ 2 ^ 32
  stack : c.stack = []
  glob : c.globals = G
  loc : LocRel E σ.env c.locals

/-- What the proof needs of the local map (checked by `slotsOk`). -/
structure Good (E : Env) : Prop where
  inj : ∀ x y i t t', E.slots.get? x = some (i, t) → E.slots.get? y = some (i, t') → x = y
  below : ∀ x i t, E.slots.get? x = some (i, t) → i < E.scratch.p01
  p10 : E.scratch.p10 = E.scratch.p01 + 1

/-- An immediate is below `2^w` (Flow's invariant, `IR.lean`). -/
def immOk : Operand → Bool
  | .imm w n => decide (n < 2 ^ w.bits)
  | .local _ => true

theorem rel_set {E : Env} (hG : Good E) {env : LocalId → Option Nat} {L : Nat → Nat}
    (hl : LocRel E env L) {d : LocalId} {i : Nat} {t : VT} {v : Nat}
    (hd : E.slots.get? d = some (i, t)) (hv : v < 2 ^ t.bits) :
    LocRel E (fun x => if x = d then some v else env x) (fun j => if j = i then v else L j) := by
  intro x w hx
  by_cases hxd : x = d
  · subst hxd; simp at hx; subst hx; exact ⟨i, t, hd, by simp, hv⟩
  · simp [hxd] at hx
    obtain ⟨i', t', h1, h2, h3⟩ := hl x w hx
    have hii : i' ≠ i := by
      intro he; subst he; exact hxd (hG.inj _ _ _ _ _ h1 hd)
    exact ⟨i', t', h1, by simp [hii, h2], h3⟩

/-- Pushing an operand. -/
theorem opnd_run {E : Env} {t : VT} {o : Operand} {code : List Instr} (h : opnd E t o = .ok code)
    (hi : immOk o = true) {σ : Src.St} {L : Nat → Nat} (hl : LocRel E σ.env L) {v : Nat}
    (hv : Src.opnd σ o = some v) :
    v < 2 ^ t.bits ∧ ∀ C n (c : Cfg) rest, c.locals = L →
      execL C n (code ++ rest) c = execL C n rest (c.push v) := by
  rcases opnd_ok h with ⟨x, i, rfl, hs, rfl⟩ | ⟨w, k, rfl, hw, _, rfl⟩
  · simp only [Src.opnd] at hv
    obtain ⟨i', t', h1, h2, h3⟩ := hl x v hv
    rw [hs] at h1; cases h1
    refine ⟨h3, fun C n c rest hc => ?_⟩
    simp [execL_cons, execI, step, hc, h2]
  · simp only [Src.opnd] at hv; cases hv
    simp [immOk] at hi
    have hk : v < 2 ^ t.bits := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) hw)
    refine ⟨hk, fun C n c rest _ => ?_⟩
    simp [execL_cons, execI, step, Nat.mod_eq_of_lt hk]

theorem setBool_ok {E : Env} {d : LocalId} {code : List Instr} (h : setBool E d = .ok code) :
    ∃ i, (E.slots.get? d = some (i, .i32) ∧ code = [.set i]) ∨
      (E.slots.get? d = some (i, .i64) ∧ code = [.num .extendU, .set i]) := by
  simp only [setBool] at h
  rw [bind_ok] at h
  obtain ⟨⟨i, dt⟩, h1, h2⟩ := h
  have hs := slotOf_ok h1
  cases dt with
  | i32 => simp at h2; exact ⟨i, .inl ⟨hs, h2.symm⟩⟩
  | i64 => simp at h2; exact ⟨i, .inr ⟨hs, h2.symm⟩⟩
  | v128 => exact absurd h2 (fail_ne _ _ _)

theorem ibinOf_eq {op : BinOp} {o : IOp} (h : Arith.ibin? op = some o) : ibinOf? op = some o := by
  cases op <;> simp [Arith.ibin?] at h <;> subst h <;> rfl

theorem irelOf_eq (op : BinOp) : irelOf? op = Arith.irel? op := by
  cases op <;> rfl

/-- Selection of a binary operation other than `mulhiU`. -/
theorem selBin_ok (E : Env) (d : LocalId) (op : BinOp) (w : W) (a b : Operand) (code : List Instr)
    (h : selBin E d op w a b = .ok code) (hop : op ≠ .mulhiU) : (w = .w32 ∨ w = .w64) ∧
    ((∃ r ca cb cs, irelOf? op = some r ∧ opnd E (holder w) a = .ok ca ∧
        opnd E (holder w) b = .ok cb ∧ setBool E d = .ok cs ∧
        code = ca ++ (cb ++ .num (.irel (iw (holder w)) r) :: cs)) ∨
     (irelOf? op = none ∧ ∃ o ca cb cs, ibinOf? op = some o ∧ opnd E (holder w) a = .ok ca ∧
        opnd E (holder w) b = .ok cb ∧ setDst E d (holder w) = .ok cs ∧
        code = ca ++ (cb ++ .num (.ibin (iw (holder w)) o) :: cs))) := by
  simp only [selBin] at h
  split at h
  · rw [bind_ok] at h; obtain ⟨_, h1, _⟩ := h; exact absurd h1 (fail_ne _ _ _)
  · rename_i hw
    have hw' : w = .w32 ∨ w = .w64 := by cases w <;> simp_all <;> contradiction
    refine ⟨hw', ?_⟩
    have hm : ¬ ((op == .mulhiU) = true) := by
      intro h'; cases op <;> first | exact hop rfl | cases h'
    simp only [hm, Bool.false_eq_true, ite_false] at h
    split at h
    · rename_i r hr
      left
      rw [bind_ok] at h; obtain ⟨ca, h1, h⟩ := h
      rw [bind_ok] at h; obtain ⟨cb, h2, h⟩ := h
      rw [bind_ok] at h; obtain ⟨cs, h3, h⟩ := h
      simp at h
      exact ⟨r, ca, cb, cs, hr, h1, h2, h3, h.symm⟩
    · rename_i hr
      right
      split at h
      · rename_i o ho
        rw [bind_ok] at h; obtain ⟨ca, h1, h⟩ := h
        rw [bind_ok] at h; obtain ⟨cb, h2, h⟩ := h
        rw [bind_ok] at h; obtain ⟨cs, h3, h⟩ := h
        simp at h
        refine ⟨?_, o, ca, cb, cs, ho, h1, h2, h3, h.symm⟩
        cases hh : irelOf? op with
        | none => rfl
        | some r => exact absurd hh (hr r)
      · exact absurd h (fail_ne _ _ _)

/-! ## Straight-line steps -/

theorem exec_num2 (C : Ctx) (n : Nat) (op : NumOp) (rest : List Instr) (c : Cfg) {x y v : Nat}
    {s : List Nat} (hs : c.stack = y :: x :: s) (ha : op.arity = 2) (he : op.eval [x, y] = some v) :
    execL C n (.num op :: rest) c = execL C n rest { c with stack := v :: s } := by
  rw [execL_cons]
  simp only [execI, step, ha, hs, popN, he]
  rfl

theorem exec_num1 (C : Ctx) (n : Nat) (op : NumOp) (rest : List Instr) (c : Cfg) {x v : Nat}
    {s : List Nat} (hs : c.stack = x :: s) (ha : op.arity = 1) (he : op.eval [x] = some v) :
    execL C n (.num op :: rest) c = execL C n rest { c with stack := v :: s } := by
  rw [execL_cons]
  simp only [execI, step, ha, hs, popN, he]
  rfl

theorem exec_set (C : Ctx) (n : Nat) (i : Nat) (rest : List Instr) (c : Cfg) {v : Nat}
    {s : List Nat} (hs : c.stack = v :: s) :
    execL C n (.set i :: rest) c = execL C n rest ({ c with stack := s }.setLocal i v) := by
  rw [execL_cons]
  simp only [execI, step, hs]
  rfl

theorem holder_bits {w : W} (hw : w = .w32 ∨ w = .w64) : (iw (holder w)).bits = w.bits ∧
    (holder w).bits = w.bits := by
  rcases hw with rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- After a value `v` is set into the slot of `d`, from a configuration `c'` that only
differs from `c` in its stack. -/
theorem rel_after_set {E : Env} (hG : Good E) {G : Nat → Nat} {σ : Src.St} {c c' : Cfg}
    (hr : Rel E G σ c) (hm : c'.mem = c.mem) (hg : c'.globals = c.globals)
    (hl : c'.locals = c.locals) {d : LocalId} {i : Nat} {t : VT} {v : Nat}
    (hd : E.slots.get? d = some (i, t)) (hv : v < 2 ^ t.bits) :
    Rel E G (σ.set d v) ({ c' with stack := [] }.setLocal i v) :=
  { mem := by simp [Cfg.setLocal, hm, hr.mem, Src.St.set], size := hr.size, stack := rfl,
    glob := by simp [Cfg.setLocal, hg, hr.glob],
    loc := by
      have := rel_set hG hr.loc hd hv
      simpa [Cfg.setLocal, hl, Src.St.set] using this }

theorem push_locals (c : Cfg) (v : Nat) : (c.push v).locals = c.locals := rfl

/-- A binary operation other than `mulhiU`, in the fragment. -/
theorem bin_sim {E : Env} (hG : Good E) {d : LocalId} {op : BinOp} {w : W} {a b : Operand}
    {code : List Instr} (h : selBin E d op w a b = .ok code) (hop : op ≠ .mulhiU)
    (hfrag : (Arith.ibin? op).isSome ∨ (Arith.irel? op).isSome)
    (hia : immOk a = true) (hib : immOk b = true)
    {G : Nat → Nat} {σ : Src.St} {c : Cfg} (hr : Rel E G σ c) (Γ : Src.Ctx) (C : Ctx) (n : Nat)
    {σ' : Src.St} (hs : Src.step Γ (.bin d op w a b) σ = .next σ') :
    ∃ c', execL C n code c = .next c' ∧ Rel E G σ' c' := by
  obtain ⟨hw, hpath⟩ := selBin_ok E d op w a b code h hop
  have ⟨hib', hb'⟩ := holder_bits hw
  simp only [Src.step] at hs
  cases hx : Src.opnd σ a with
  | none => rw [hx] at hs; cases hs
  | some x =>
  cases hy : Src.opnd σ b with
  | none => rw [hx, hy] at hs; cases hs
  | some y =>
  rw [hx, hy] at hs
  simp only at hs
  split at hs
  · rename_i hp
    simp only [Src.Out.next.injEq] at hs
    subst hs
    rcases hpath with ⟨r, ca, cb, cs, hrr, h1, h2, h3, rfl⟩ | ⟨hnone, o, ca, cb, cs, ho, h1, h2, h3, rfl⟩
    · -- a comparison
      obtain ⟨hxl, ex⟩ := opnd_run h1 hia hr.loc hx
      obtain ⟨hyl, ey⟩ := opnd_run h2 hib hr.loc hy
      rw [hb'] at hxl hyl
      rw [irelOf_eq] at hrr
      have hval := Arith.irel_eq op r w x y hrr hxl hyl
      rw [ex C n c _ rfl, ey C n (c.push x) _ (push_locals _ _)]
      have hst : ((c.push x).push y).stack = y :: x :: [] := by simp [Cfg.push, hr.stack]
      rw [exec_num2 C n _ cs _ hst rfl (v := r.eval w.bits x y) (by simp [NumOp.eval, hib'])]
      have hbits : 0 < w.bits := by rcases hw with rfl | rfl <;> decide
      have hlt := Arith.irel_lt r w.bits x y hbits
      rw [hval] at hlt
      obtain ⟨i, ⟨hd, rfl⟩ | ⟨hd, rfl⟩⟩ := setBool_ok h3
      · rw [exec_set C n i [] _ rfl, execL_nil]
        refine ⟨_, rfl, ?_⟩
        have hlt' : Interp.binNat op w x y < 2 ^ VT.i32.bits := by
          rw [← hval]; unfold ROp.eval
          exact Nat.lt_of_le_of_lt (Arith.bool_le _) (by decide)
        rw [hval]
        exact rel_after_set hG hr rfl rfl rfl hd hlt'
      · have hv1 : Interp.binNat op w x y < 2 ^ 32 := by
          rw [← hval]; unfold ROp.eval
          exact Nat.lt_of_le_of_lt (Arith.bool_le _) (by decide)
        have hst2 : ({ ((c.push x).push y) with stack := r.eval w.bits x y :: [] } : Cfg).stack =
            r.eval w.bits x y :: [] := rfl
        rw [exec_num1 C n .extendU _ _ hst2 rfl (v := r.eval w.bits x y)
          (by simp [NumOp.eval]; rw [hval]; exact hv1)]
        rw [exec_set C n i [] _ rfl, execL_nil]
        refine ⟨_, rfl, ?_⟩
        have hlt' : Interp.binNat op w x y < 2 ^ VT.i64.bits :=
          Nat.lt_of_lt_of_le hv1 (by decide)
        rw [hval]
        exact rel_after_set hG hr rfl rfl rfl hd hlt'
    · -- an arithmetic operation
      have hio : Arith.ibin? op = some o := by
        rw [irelOf_eq] at hnone
        rcases hfrag with hf | hf
        · obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp hf
          rw [ibinOf_eq ho'] at ho; cases ho; exact ho'
        · rw [hnone] at hf; cases hf
      obtain ⟨hxl, ex⟩ := opnd_run h1 hia hr.loc hx
      obtain ⟨hyl, ey⟩ := opnd_run h2 hib hr.loc hy
      rw [hb'] at hxl hyl
      have hval := Arith.ibin_eq op o w x y hio hxl hyl hp
      rw [ex C n c _ rfl, ey C n (c.push x) _ (push_locals _ _)]
      have hst : ((c.push x).push y).stack = y :: x :: [] := by simp [Cfg.push, hr.stack]
      rw [exec_num2 C n _ cs _ hst rfl (v := Interp.binNat op w x y)
        (by simp [NumOp.eval, hib', hval])]
      obtain ⟨i, hd, rfl⟩ := setDst_ok h3
      rw [exec_set C n i [] _ rfl, execL_nil]
      refine ⟨_, rfl, ?_⟩
      have hlt := Arith.ibin_lt o w.bits x y _ hxl hyl hval
      rw [← hb'] at hlt
      exact rel_after_set hG hr rfl rfl rfl hd hlt
  · cases hs

/-! ## `mulhiU 64`: the four multiplies -/

theorem step_get (C : Ctx) (n i : Nat) (rest : List Instr) (c : Cfg) :
    execL C n (.get i :: rest) c = execL C n rest (c.push (c.locals i)) := by
  rw [execL_cons]; rfl

theorem step_const (C : Ctx) (n : Nat) (t : VT) (k : Nat) (rest : List Instr) (c : Cfg) :
    execL C n (.const t k :: rest) c = execL C n rest (c.push (k % 2 ^ t.bits)) := by
  rw [execL_cons]; rfl

theorem step_bin64 (C : Ctx) (n : Nat) (o : IOp) (rest : List Instr) (c : Cfg) {x y v : Nat}
    {s : List Nat} (hs : c.stack = y :: x :: s) (he : o.eval 64 x y = some v) :
    execL C n (.num (.ibin .w64 o) :: rest) c = execL C n rest { c with stack := v :: s } :=
  exec_num2 C n _ rest c hs rfl he

theorem M64 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide

theorem and_mask {x : Nat} (hx : x < 2 ^ 64) : IOp.eval 64 .and x mask32 = some (x % 2 ^ 32) := by
  have hm : mask32 % 2 ^ 64 = 2 ^ 32 - 1 := by decide
  simp only [IOp.eval, Nat.mod_eq_of_lt hx, hm, Nat.and_two_pow_sub_one_eq_mod]

theorem shr32 {x : Nat} (hx : x < 2 ^ 64) : IOp.eval 64 .shrU x 32 = some (x / 2 ^ 32) := by
  have h32 : 32 % 2 ^ 64 % 64 = 32 := by decide
  simp only [IOp.eval, Nat.mod_eq_of_lt hx, h32, Nat.shiftRight_eq_div_pow]

theorem mul32 {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    IOp.eval 64 .mul x y = some (x * y) := by
  have hxy : x * y < 2 ^ 64 := by
    rw [M64]; exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  simp only [IOp.eval, Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide : (2:Nat)^32 < 2^64)),
    Nat.mod_eq_of_lt (Nat.lt_trans hy (by decide : (2:Nat)^32 < 2^64)), Nat.mod_eq_of_lt hxy]

theorem add64' {x y : Nat} (hxy : x + y < 2 ^ 64) : IOp.eval 64 .add x y = some (x + y) := by
  have hx : x < 2 ^ 64 := by omega
  have hy : y < 2 ^ 64 := by omega
  simp only [IOp.eval, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hxy]

/-- Code that pushes `v`, reading only locals other than `p01` and `p10` (agreeing with
`L` there). -/
def Pushes (code : List Instr) (v : Nat) (p01 p10 : Nat) (L : Nat → Nat) : Prop :=
  ∀ C n (c : Cfg) rest, (∀ j, j ≠ p01 → j ≠ p10 → c.locals j = L j) →
    execL C n (code ++ rest) c = execL C n rest (c.push v)

theorem agree_set {L : Nat → Nat} {c : Cfg} {p01 p10 : Nat}
    (h : ∀ j, j ≠ p01 → j ≠ p10 → c.locals j = L j) (i v : Nat) (hi : i = p01 ∨ i = p10) :
    ∀ j, j ≠ p01 → j ≠ p10 → (c.setLocal i v).locals j = L j := by
  intro j h1 h2
  simp only [Cfg.setLocal]
  have : j ≠ i := by rcases hi with rfl | rfl <;> assumption
  simp [this, h j h1 h2]

theorem agree_push {L : Nat → Nat} {c : Cfg} {p01 p10 : Nat}
    (h : ∀ j, j ≠ p01 → j ≠ p10 → c.locals j = L j) (v : Nat) :
    ∀ j, j ≠ p01 → j ≠ p10 → (c.push v).locals j = L j := h

theorem agree_stack {L : Nat → Nat} {c : Cfg} {p01 p10 : Nat}
    (h : ∀ j, j ≠ p01 → j ≠ p10 → c.locals j = L j) (s : List Nat) :
    ∀ j, j ≠ p01 → j ≠ p10 → ({ c with stack := s } : Cfg).locals j = L j := h

theorem hi32_cons (X : List Instr) : hi32 ++ X = .const .i64 32 :: .num (.ibin .w64 .shrU) :: X := rfl
theorem lo32_cons (X : List Instr) : lo32 ++ X = .const .i64 mask32 :: .num (.ibin .w64 .and) :: X := rfl
theorem mul64_def : mul64 = .num (.ibin .w64 .mul) := rfl
theorem add64_def : add64 = .num (.ibin .w64 .add) := rfl
theorem c32 : 32 % 2 ^ VT.i64.bits = 32 := by decide
theorem cmask : mask32 % 2 ^ VT.i64.bits = mask32 := by decide

/-- A configuration with the same locals, memory and globals as `c`. -/
def Same (c c' : Cfg) : Prop := c'.locals = c.locals ∧ c'.mem = c.mem ∧ c'.globals = c.globals

theorem ex_push {code : List Instr} {v p01 p10 : Nat} {L : Nat → Nat}
    (h : Pushes code v p01 p10 L) (C : Ctx) (n : Nat) (c : Cfg) (rest : List Instr)
    (hc : ∀ j, j ≠ p01 → j ≠ p10 → c.locals j = L j) :
    ∃ c', execL C n (code ++ rest) c = execL C n rest c' ∧ c'.stack = v :: c.stack ∧ Same c c' :=
  ⟨c.push v, h C n c rest hc, rfl, rfl, rfl, rfl⟩

theorem ex_get (C : Ctx) (n i : Nat) (rest : List Instr) (c : Cfg) :
    ∃ c', execL C n (.get i :: rest) c = execL C n rest c' ∧
      c'.stack = c.locals i :: c.stack ∧ Same c c' :=
  ⟨c.push (c.locals i), step_get C n i rest c, rfl, rfl, rfl, rfl⟩

theorem ex_const (C : Ctx) (n : Nat) (t : VT) (k : Nat) (rest : List Instr) (c : Cfg) :
    ∃ c', execL C n (.const t k :: rest) c = execL C n rest c' ∧
      c'.stack = k % 2 ^ t.bits :: c.stack ∧ Same c c' :=
  ⟨c.push (k % 2 ^ t.bits), step_const C n t k rest c, rfl, rfl, rfl, rfl⟩

theorem ex_bin64 (C : Ctx) (n : Nat) (o : IOp) (rest : List Instr) (c : Cfg) {x y v : Nat}
    {s : List Nat} (hs : c.stack = y :: x :: s) (he : o.eval 64 x y = some v) :
    ∃ c', execL C n (.num (.ibin .w64 o) :: rest) c = execL C n rest c' ∧
      c'.stack = v :: s ∧ Same c c' :=
  ⟨_, step_bin64 C n o rest c hs he, rfl, rfl, rfl, rfl⟩

theorem ex_set (C : Ctx) (n : Nat) (i : Nat) (rest : List Instr) (c : Cfg) {v : Nat}
    {s : List Nat} (hs : c.stack = v :: s) :
    ∃ c', execL C n (.set i :: rest) c = execL C n rest c' ∧ c'.stack = s ∧
      c'.locals = (fun j => if j = i then v else c.locals j) ∧ c'.mem = c.mem ∧
      c'.globals = c.globals :=
  ⟨_, exec_set C n i rest c hs, rfl, rfl, rfl, rfl⟩

/-- `WasmDirect.mulhi64` pushes the high 64 bits of `a * b`, changing only the locals
`p01` and `p10`. -/
theorem mulhi64_run {aLo aHi bLo bHi : List Instr} {p01 p10 : Nat} {a b : Nat} {L : Nat → Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hp : p01 ≠ p10)
    (hAl : Pushes aLo (a % 2 ^ 32) p01 p10 L) (hAh : Pushes aHi (a / 2 ^ 32) p01 p10 L)
    (hBl : Pushes bLo (b % 2 ^ 32) p01 p10 L) (hBh : Pushes bHi (b / 2 ^ 32) p01 p10 L)
    (C : Ctx) (n : Nat) (c : Cfg) (rest : List Instr)
    (hc : ∀ j, j ≠ p01 → j ≠ p10 → c.locals j = L j) :
    ∃ c', execL C n (mulhi64 aLo aHi bLo bHi p01 p10 ++ rest) c = execL C n rest c' ∧
      c'.stack = (a * b / 2 ^ 64) :: c.stack ∧ c'.mem = c.mem ∧ c'.globals = c.globals ∧
      (∀ j, j ≠ p01 → j ≠ p10 → c'.locals j = c.locals j) := by
  unfold mulhi64
  simp only [List.append_assoc, List.cons_append, List.nil_append, hi32_cons, lo32_cons,
    mul64_def, add64_def]
  have e := Arith.mulhi_halves a b
  have ha0 : a % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have ha1 : a / 2 ^ 32 < 2 ^ 32 := by omega
  have hb0 : b % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb1 : b / 2 ^ 32 < 2 ^ 32 := by omega
  have hab : a * b < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt ha hb
  have htot : a * b / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]; exact hab
  rw [e] at htot ⊢
  generalize a % 2 ^ 32 = a0 at *
  generalize a / 2 ^ 32 = a1 at *
  generalize b % 2 ^ 32 = b0 at *
  generalize b / 2 ^ 32 = b1 at *
  have hp01 : a0 * b1 < 2 ^ 64 := by rw [M64]; exact Nat.mul_lt_mul_of_lt_of_lt ha0 hb1
  have hp10 : a1 * b0 < 2 ^ 64 := by rw [M64]; exact Nat.mul_lt_mul_of_lt_of_lt ha1 hb0
  have hp11 : a1 * b1 < 2 ^ 64 := by rw [M64]; exact Nat.mul_lt_mul_of_lt_of_lt ha1 hb1
  have hp00 : a0 * b0 < 2 ^ 64 := by rw [M64]; exact Nat.mul_lt_mul_of_lt_of_lt ha0 hb0
  -- p01 := lo(a) · hi(b)
  obtain ⟨d1, e1, s1, q1⟩ := ex_push hAl C n c _ hc
  rw [e1]
  obtain ⟨d2, e2, s2, q2⟩ := ex_push hBh C n d1 _ (by rw [q1.1]; exact hc)
  rw [e2]
  obtain ⟨d3, e3, s3, q3⟩ := ex_bin64 C n .mul _ d2 (by rw [s2, s1]) (mul32 ha0 hb1)
  rw [e3]
  obtain ⟨c1, e4, s4, l4, m4, gl4⟩ := ex_set C n p01 _ d3 s3
  rw [e4]
  have hc1l : ∀ j, j ≠ p01 → j ≠ p10 → c1.locals j = L j := by
    intro j h1 h2; rw [l4]; simp only [h1, ite_false]; rw [q3.1, q2.1, q1.1]; exact hc j h1 h2
  -- p10 := hi(a) · lo(b)
  obtain ⟨d5, e5, s5, q5⟩ := ex_push hAh C n c1 _ hc1l
  rw [e5]
  obtain ⟨d6, e6, s6, q6⟩ := ex_push hBl C n d5 _ (by rw [q5.1]; exact hc1l)
  rw [e6]
  obtain ⟨d7, e7, s7, q7⟩ := ex_bin64 C n .mul _ d6 (by rw [s6, s5]) (mul32 ha1 hb0)
  rw [e7]
  obtain ⟨c2, e8, s8, l8, m8, gl8⟩ := ex_set C n p10 _ d7 s7
  rw [e8]
  have hc2l : ∀ j, j ≠ p01 → j ≠ p10 → c2.locals j = L j := by
    intro j h1 h2; rw [l8]; simp only [h2, ite_false]; rw [q7.1, q6.1, q5.1]; exact hc1l j h1 h2
  have hc2p : c2.locals p01 = a0 * b1 := by
    rw [l8]; simp only [hp, if_false]; rw [q7.1, q6.1, q5.1, l4]; simp
  have hc2q : c2.locals p10 = a1 * b0 := by rw [l8]; simp
  have hc2s : c2.stack = c.stack := by rw [s8, s4]
  -- hi(a)·hi(b) + hi(p01) + hi(p10)
  have u1 : a1 * b1 + a0 * b1 / 2 ^ 32 < 2 ^ 64 := by omega
  have u2 : a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32 < 2 ^ 64 := by omega
  obtain ⟨f1, e9, s9, r9⟩ := ex_push hAh C n c2 _ hc2l
  rw [e9]
  obtain ⟨f2, e10, s10, r10⟩ := ex_push hBh C n f1 _ (by rw [r9.1]; exact hc2l)
  rw [e10]
  obtain ⟨f3, e11, s11, r11⟩ := ex_bin64 C n .mul _ f2 (by rw [s10, s9]) (mul32 ha1 hb1)
  rw [e11]
  obtain ⟨f4, e12, s12, r12⟩ := ex_get C n p01 _ f3
  rw [e12]
  obtain ⟨f5, e13, s13, r13⟩ := ex_const C n .i64 32 _ f4
  rw [e13]
  have v3 : f3.locals p01 = a0 * b1 := by rw [r11.1, r10.1, r9.1]; exact hc2p
  obtain ⟨f6, e14, s14, r14⟩ := ex_bin64 C n .shrU _ f5 (by rw [s13, s12, c32, v3]) (shr32 hp01)
  rw [e14]
  obtain ⟨f7, e15, s15, r15⟩ := ex_bin64 C n .add _ f6 (by rw [s14, s11]) (add64' u1)
  rw [e15]
  obtain ⟨f8, e16, s16, r16⟩ := ex_get C n p10 _ f7
  rw [e16]
  have v7 : f7.locals p10 = a1 * b0 := by
    rw [r15.1, r14.1, r13.1, r12.1, r11.1, r10.1, r9.1]; exact hc2q
  obtain ⟨f9, e17, s17, r17⟩ := ex_const C n .i64 32 _ f8
  rw [e17]
  obtain ⟨f10, e18, s18, r18⟩ := ex_bin64 C n .shrU _ f9 (by rw [s17, s16, c32, v7]) (shr32 hp10)
  rw [e18]
  obtain ⟨f11, e19, s19, r19⟩ := ex_bin64 C n .add _ f10 (by rw [s18, s15]) (add64' u2)
  rw [e19]
  have l11 : f11.locals = c2.locals := by
    rw [r19.1, r18.1, r17.1, r16.1, r15.1, r14.1, r13.1, r12.1, r11.1, r10.1, r9.1]
  -- the middle column: hi(lo(a)·lo(b)) + lo(p01) + lo(p10)
  have u3 : a0 * b0 / 2 ^ 32 + a0 * b1 % 2 ^ 32 < 2 ^ 64 := by omega
  have u4 : a0 * b0 / 2 ^ 32 + a0 * b1 % 2 ^ 32 + a1 * b0 % 2 ^ 32 < 2 ^ 64 := by omega
  obtain ⟨g1, e20, t1, w1⟩ := ex_push hAl C n f11 _ (by rw [l11]; exact hc2l)
  rw [e20]
  obtain ⟨g2, e21, t2, w2⟩ := ex_push hBl C n g1 _ (by rw [w1.1, l11]; exact hc2l)
  rw [e21]
  obtain ⟨g3, e22, t3, w3⟩ := ex_bin64 C n .mul _ g2 (by rw [t2, t1]) (mul32 ha0 hb0)
  rw [e22]
  obtain ⟨g4, e23, t4, w4⟩ := ex_const C n .i64 32 _ g3
  rw [e23]
  obtain ⟨g5, e24, t5, w5⟩ := ex_bin64 C n .shrU _ g4 (by rw [t4, t3, c32]) (shr32 hp00)
  rw [e24]
  have lg5 : g5.locals = c2.locals := by rw [w5.1, w4.1, w3.1, w2.1, w1.1, l11]
  obtain ⟨g6, e25, t6, w6⟩ := ex_get C n p01 _ g5
  rw [e25]
  obtain ⟨g7, e26, t7, w7⟩ := ex_const C n .i64 mask32 _ g6
  rw [e26]
  obtain ⟨g8, e27, t8, w8⟩ := ex_bin64 C n .and _ g7 (by rw [t7, t6, cmask, lg5, hc2p]) (and_mask hp01)
  rw [e27]
  obtain ⟨g9, e28, t9, w9⟩ := ex_bin64 C n .add _ g8 (by rw [t8, t5]) (add64' u3)
  rw [e28]
  have lg9 : g9.locals = c2.locals := by rw [w9.1, w8.1, w7.1, w6.1, lg5]
  obtain ⟨g10, e29, t10, w10⟩ := ex_get C n p10 _ g9
  rw [e29]
  obtain ⟨g11, e30, t11, w11⟩ := ex_const C n .i64 mask32 _ g10
  rw [e30]
  obtain ⟨g12, e31, t12, w12⟩ := ex_bin64 C n .and _ g11 (by rw [t11, t10, cmask, lg9, hc2q]) (and_mask hp10)
  rw [e31]
  obtain ⟨g13, e32, t13, w13⟩ := ex_bin64 C n .add _ g12 (by rw [t12, t9]) (add64' u4)
  rw [e32]
  obtain ⟨g14, e33, t14, w14⟩ := ex_const C n .i64 32 _ g13
  rw [e33]
  obtain ⟨g15, e34, t15, w15⟩ := ex_bin64 C n .shrU _ g14 (by rw [t14, t13, c32]) (shr32 u4)
  rw [e34]
  obtain ⟨g16, e35, t16, w16⟩ := ex_bin64 C n .add _ g15 (by rw [t15, s19]) (add64' htot)
  rw [e35]
  refine ⟨g16, rfl, ?_, ?_, ?_, ?_⟩
  · rw [t16, hc2s]
  · rw [w16.2.1, w15.2.1, w14.2.1, w13.2.1, w12.2.1, w11.2.1, w10.2.1, w9.2.1, w8.2.1, w7.2.1,
      w6.2.1, w5.2.1, w4.2.1, w3.2.1, w2.2.1, w1.2.1, r19.2.1, r18.2.1, r17.2.1, r16.2.1,
      r15.2.1, r14.2.1, r13.2.1, r12.2.1, r11.2.1, r10.2.1, r9.2.1, m8, q7.2.1, q6.2.1,
      q5.2.1, m4, q3.2.1, q2.2.1, q1.2.1]
  · rw [w16.2.2, w15.2.2, w14.2.2, w13.2.2, w12.2.2, w11.2.2, w10.2.2, w9.2.2, w8.2.2, w7.2.2,
      w6.2.2, w5.2.2, w4.2.2, w3.2.2, w2.2.2, w1.2.2, r19.2.2, r18.2.2, r17.2.2, r16.2.2,
      r15.2.2, r14.2.2, r13.2.2, r12.2.2, r11.2.2, r10.2.2, r9.2.2, gl8, q7.2.2, q6.2.2,
      q5.2.2, gl4, q3.2.2, q2.2.2, q1.2.2]
  · intro j h1 h2
    rw [w16.1, w15.1, w14.1, w13.1, w12.1, w11.1, w10.1, w9.1, w8.1, w7.1, w6.1, lg5, l8]
    simp only [h2, ite_false]
    rw [q7.1, q6.1, q5.1, l4]
    simp only [h1, ite_false]
    rw [q3.1, q2.1, q1.1]

/-! ### Selection of `mulhiU 64` -/

theorem halves_ok {E : Env} {o : Operand} {lo hi : List Instr} (h : halves E o = .ok (lo, hi)) :
    (∃ w n, o = .imm w n ∧ lo = [.const .i64 (n % 2 ^ 32)] ∧ hi = [.const .i64 (n / 2 ^ 32 % 2 ^ 32)]) ∨
    (∃ x i, o = .local x ∧ E.slots.get? x = some (i, .i64) ∧ lo = .get i :: lo32 ∧
      hi = .get i :: hi32) := by
  cases o with
  | imm w n =>
    left; simp only [halves] at h; simp at h
    exact ⟨w, n, rfl, h.1.symm, h.2.symm⟩
  | «local» x =>
    right; simp only [halves] at h
    rw [bind_ok] at h; obtain ⟨c, h1, h2⟩ := h
    simp at h2
    rcases opnd_ok h1 with ⟨x', i, hx, hs, rfl⟩ | ⟨w, n, hx, _⟩
    · cases hx; exact ⟨x, i, rfl, hs, by rw [← h2.1]; rfl, by rw [← h2.2]; rfl⟩
    · cases hx

theorem selBin_mulhi64_ok {E : Env} {d : LocalId} {a b : Operand} {code : List Instr}
    (h : selBin E d .mulhiU .w64 a b = .ok code) :
    ∃ al ah bl bh cs, halves E a = .ok (al, ah) ∧ halves E b = .ok (bl, bh) ∧
      setDst E d .i64 = .ok cs ∧ code = mulhi64 al ah bl bh E.scratch.p01 E.scratch.p10 ++ cs := by
  simp only [selBin] at h
  have hm : (BinOp.mulhiU == BinOp.mulhiU) = true := rfl
  simp only [hm, ite_true] at h
  simp at h
  rw [bind_ok] at h; obtain ⟨⟨al, ah⟩, h1, h⟩ := h
  rw [bind_ok] at h; obtain ⟨⟨bl, bh⟩, h2, h⟩ := h
  rw [bind_ok] at h; obtain ⟨cs, h3, h⟩ := h
  simp at h
  exact ⟨al, ah, bl, bh, cs, h1, h2, h3, h.symm⟩

/-- The halves of an operand push the halves of its value. -/
theorem halves_push {E : Env} (hG : Good E) {o : Operand} {lo hi : List Instr}
    (h : halves E o = .ok (lo, hi)) (hi' : immOk o = true) {σ : Src.St} {L : Nat → Nat}
    (hl : LocRel E σ.env L) {v : Nat} (hv : Src.opnd σ o = some v) (hv64 : v < 2 ^ 64) :
    Pushes lo (v % 2 ^ 32) E.scratch.p01 E.scratch.p10 L ∧
    Pushes hi (v / 2 ^ 32) E.scratch.p01 E.scratch.p10 L := by
  rcases halves_ok h with ⟨w, n, rfl, rfl, rfl⟩ | ⟨x, i, rfl, hs, rfl, rfl⟩
  · simp only [Src.opnd, Option.some.injEq] at hv; subst hv
    have h1 : n % 2 ^ 32 % 2 ^ VT.i64.bits = n % 2 ^ 32 :=
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
    have h2 : n / 2 ^ 32 % 2 ^ 32 % 2 ^ VT.i64.bits = n / 2 ^ 32 := by
      have : n / 2 ^ 32 < 2 ^ 32 := by omega
      rw [Nat.mod_eq_of_lt this]; exact Nat.mod_eq_of_lt (Nat.lt_trans this (by decide))
    refine ⟨fun C n c rest _ => ?_, fun C n c rest _ => ?_⟩
    · rw [List.singleton_append, step_const, h1]
    · rw [List.singleton_append, step_const, h2]
  · simp only [Src.opnd] at hv
    obtain ⟨i', t', h1, h2, _⟩ := hl x v hv
    rw [hs] at h1; cases h1
    have hb := hG.below _ _ _ hs
    have hp1 : i ≠ E.scratch.p01 := by omega
    have hp2 : i ≠ E.scratch.p10 := by rw [hG.p10]; omega
    refine ⟨fun C n c rest hc => ?_, fun C n c rest hc => ?_⟩
    · rw [List.cons_append, step_get, lo32_cons, step_const, cmask]
      have hci : c.locals i = v := by rw [hc i hp1 hp2, h2]
      rw [exec_num2 C n _ rest _ (x := v) (y := mask32) (v := v % 2 ^ 32) (s := c.stack)
        (by simp [Cfg.push, hci]) rfl (by simp only [NumOp.eval]; exact and_mask hv64)]
      rfl
    · rw [List.cons_append, step_get, hi32_cons, step_const, c32]
      have hci : c.locals i = v := by rw [hc i hp1 hp2, h2]
      rw [exec_num2 C n _ rest _ (x := v) (y := 32) (v := v / 2 ^ 32) (s := c.stack)
        (by simp [Cfg.push, hci]) rfl (by simp only [NumOp.eval]; exact shr32 hv64)]
      rfl

theorem locrel_frame {E : Env} (hG : Good E) {env : LocalId → Option Nat} {L L' : Nat → Nat}
    (hl : LocRel E env L) (h : ∀ j, j ≠ E.scratch.p01 → j ≠ E.scratch.p10 → L' j = L j) :
    LocRel E env L' := by
  intro x v hx
  obtain ⟨i, t, h1, h2, h3⟩ := hl x v hx
  have hb := hG.below _ _ _ h1
  refine ⟨i, t, h1, ?_, h3⟩
  rw [h i (by omega) (by rw [hG.p10]; omega), h2]

/-- `mulhiU 64`. -/
theorem mulhi_sim {E : Env} (hG : Good E) {d : LocalId} {a b : Operand} {code : List Instr}
    (h : selBin E d .mulhiU .w64 a b = .ok code) (hia : immOk a = true) (hib : immOk b = true)
    (hia64 : ∀ w k, a = .imm w k → k < 2 ^ 64) (hib64 : ∀ w k, b = .imm w k → k < 2 ^ 64)
    {G : Nat → Nat} {σ : Src.St} {c : Cfg} (hr : Rel E G σ c) (Γ : Src.Ctx) (C : Ctx) (n : Nat)
    {σ' : Src.St} (hs : Src.step Γ (.bin d .mulhiU .w64 a b) σ = .next σ') :
    ∃ c', execL C n code c = .next c' ∧ Rel E G σ' c' := by
  obtain ⟨al, ah, bl, bh, cs, h1, h2, h3, hcode⟩ := selBin_mulhi64_ok h
  clear h
  rw [hcode]
  simp only [Src.step] at hs
  cases hx : Src.opnd σ a with
  | none => rw [hx] at hs; cases hs
  | some x =>
  cases hy : Src.opnd σ b with
  | none => rw [hx, hy] at hs; cases hs
  | some y =>
  rw [hx, hy] at hs
  simp only at hs
  split at hs
  · rename_i hp; clear hp
    simp only [Src.Out.next.injEq] at hs
    subst hs
    -- the operands are 64-bit values
    have hx64 : x < 2 ^ 64 := by
      rcases halves_ok h1 with ⟨w, k, rfl, _, _⟩ | ⟨x', i, rfl, hsl, _, _⟩
      · simp only [Src.opnd, Option.some.injEq] at hx; subst hx
        exact hia64 w k rfl
      · obtain ⟨i', t', e1, _, e3⟩ := hr.loc x' x hx
        rw [hsl] at e1; cases e1; exact e3
    have hy64 : y < 2 ^ 64 := by
      rcases halves_ok h2 with ⟨w, k, rfl, _, _⟩ | ⟨x', i, rfl, hsl, _, _⟩
      · simp only [Src.opnd, Option.some.injEq] at hy; subst hy
        exact hib64 w k rfl
      · obtain ⟨i', t', e1, _, e3⟩ := hr.loc x' y hy
        rw [hsl] at e1; cases e1; exact e3
    obtain ⟨pA1, pA2⟩ := halves_push hG h1 hia hr.loc hx hx64
    obtain ⟨pB1, pB2⟩ := halves_push hG h2 hib hr.loc hy hy64
    have hp : E.scratch.p01 ≠ E.scratch.p10 := by rw [hG.p10]; omega
    obtain ⟨c', e, hst, hm, hg, hl⟩ := mulhi64_run hx64 hy64 hp pA1 pA2 pB1 pB2 C n c cs
      (fun j _ _ => rfl)
    rw [e]
    obtain ⟨i, hd, rfl⟩ := setDst_ok h3
    rw [hr.stack] at hst
    rw [exec_set C n i [] c' hst, execL_nil]
    refine ⟨_, rfl, ?_⟩
    have hval : Interp.binNat .mulhiU .w64 x y = x * y / 2 ^ 64 := by
      have e : Interp.binNat .mulhiU .w64 x y = x * y / 2 ^ 64 % 2 ^ 64 := rfl
      rw [e]
      apply Nat.mod_eq_of_lt
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      exact Nat.mul_lt_mul_of_lt_of_lt hx64 hy64
    have hlt : x * y / 2 ^ 64 < 2 ^ VT.i64.bits := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      exact Nat.mul_lt_mul_of_lt_of_lt hx64 hy64
    rw [hval]
    have hr' : Rel E G σ { c' with stack := [] } :=
      { mem := by rw [← hr.mem]; exact hm, size := hr.size, stack := rfl,
        glob := by rw [← hr.glob]; exact hg,
        loc := locrel_frame hG hr.loc hl }
    exact rel_after_set hG hr' rfl rfl rfl hd hlt
  · cases hs

/-! ## Other straight-line instructions -/

/-- A straight-line instruction maps related states to related states. -/
def StepSim (E : Env) (i : Inst) (code : List Instr) : Prop :=
  ∀ (G : Nat → Nat) (σ : Src.St) (c : Cfg), Rel E G σ c → ∀ (Γ : Src.Ctx) (C : Ctx) (n : Nat)
    (σ' : Src.St), Src.step Γ i σ = .next σ' → ∃ c', execL C n code c = .next c' ∧ Rel E G σ' c'

theorem mov_sim {E : Env} (hG : Good E) {labels : List (Option String)} {d : LocalId}
    {a : Operand} {code : List Instr} (h : selInst E labels (.mov d a) = .ok code)
    (hia : immOk a = true) : StepSim E (.mov d a) code := by
  intro G σ c hr Γ C n σ' hs
  simp only [selInst] at h
  rw [bind_ok] at h; obtain ⟨⟨i, t⟩, h1, h⟩ := h
  simp only at h
  rw [bind_ok] at h; obtain ⟨ca, h2, h⟩ := h
  simp at h
  rw [← h]
  simp only [Src.step] at hs
  cases hx : Src.opnd σ a with
  | none => rw [hx] at hs; cases hs
  | some x =>
    rw [hx] at hs; simp only [Src.Out.next.injEq] at hs
    rw [← hs]
    obtain ⟨hxl, ex⟩ := opnd_run h2 hia hr.loc hx
    rw [ex C n c _ rfl, exec_set C n i [] _ (v := x) (s := []) (by simp [Cfg.push, hr.stack]),
      execL_nil]
    exact ⟨_, rfl, rel_after_set hG hr rfl rfl rfl (slotOf_ok h1) hxl⟩

theorem holder_le {f t : W} (h : f.bits ≤ t.bits) (ht : t ≠ .w128) :
    (holder f).bits ≤ (holder t).bits := by
  cases f <;> cases t <;> simp [holder, W.bits, VT.bits] at h ht ⊢

theorem zext_sim {E : Env} (hG : Good E) {labels : List (Option String)} {d : LocalId}
    {f t : W} {a : Operand} {code : List Instr} (h : selInst E labels (.zext d f t a) = .ok code)
    (hia : immOk a = true) (ht : t ≠ .w128) : StepSim E (.zext d f t a) code := by
  intro G σ c hr Γ C n σ' hs
  simp only [selInst] at h
  split at h
  · rw [bind_ok] at h; obtain ⟨_, h1, _⟩ := h; exact absurd h1 (fail_ne _ _ _)
  rename_i hft
  have hle : f.bits ≤ t.bits := by simp at hft; omega
  rw [bind_ok] at h; obtain ⟨ca, h2, h⟩ := h
  rw [bind_ok] at h; obtain ⟨cs, h3, h⟩ := h
  simp at h
  rw [← h]
  simp only [Src.step] at hs
  cases hx : Src.opnd σ a with
  | none => rw [hx] at hs; cases hs
  | some x =>
    rw [hx] at hs; simp only [Src.Out.next.injEq] at hs
    rw [← hs]
    obtain ⟨hxl, ex⟩ := opnd_run h2 hia hr.loc hx
    obtain ⟨i, hd, rfl⟩ := setDst_ok h3
    have hxt : x < 2 ^ (holder t).bits :=
      Nat.lt_of_lt_of_le hxl (Nat.pow_le_pow_right (by decide) (holder_le hle ht))
    rw [ex C n c _ rfl]
    by_cases hw : holder f = VT.i32 ∧ holder t = VT.i64
    · rw [if_pos hw, List.singleton_append]
      have hx32 : x < 2 ^ 32 := by
        have := hw.1; rw [this] at hxl; exact hxl
      rw [exec_num1 C n .extendU _ _ (x := x) (v := x) (s := [])
        (by simp [Cfg.push, hr.stack]) rfl (by simp [NumOp.eval, Nat.mod_eq_of_lt hx32])]
      rw [exec_set C n i [] _ (v := x) (s := []) rfl, execL_nil]
      exact ⟨_, rfl, rel_after_set hG hr rfl rfl rfl hd hxt⟩
    · rw [if_neg hw, List.nil_append]
      rw [exec_set C n i [] _ (v := x) (s := []) (by simp [Cfg.push, hr.stack]), execL_nil]
      exact ⟨_, rfl, rel_after_set hG hr rfl rfl rfl hd hxt⟩

/-! ## Addresses: offset folding -/

theorem step_bin32 (C : Ctx) (n : Nat) (o : IOp) (rest : List Instr) (c : Cfg) {x y v : Nat}
    {s : List Nat} (hs : c.stack = y :: x :: s) (he : o.eval 32 x y = some v) :
    execL C n (.num (.ibin .w32 o) :: rest) c = execL C n rest { c with stack := v :: s } :=
  exec_num2 C n _ rest c hs rfl he

theorem eval_add32 (x y : Nat) : IOp.eval 32 .add x y = some ((x + y) % 2 ^ 32) := by
  simp only [IOp.eval, Option.some.injEq, Nat.mod_mod]; exact (Nat.add_mod x y _).symm

theorem eval_mul32 (x y : Nat) : IOp.eval 32 .mul x y = some ((x * y) % 2 ^ 32) := by
  simp only [IOp.eval, Option.some.injEq, Nat.mod_mod]; exact (Nat.mul_mod x y _).symm

theorem i32add_def : i32add = .num (.ibin .w32 .add) := rfl

theorem eval_shl32 (x k : Nat) (hk : k < 32) :
    IOp.eval 32 .shl x k = some ((x * 2 ^ k) % 2 ^ 32) := by
  have hk' : k % 2 ^ 32 % 32 = k := by
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide)), Nat.mod_eq_of_lt hk]
  simp only [IOp.eval, hk', Nat.shiftLeft_eq, Option.some.injEq]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- `addrBase` pushes `B mod 2^32` with `B = base + index·scale`, the exact address less the
folded offset. -/
theorem addrBase_run {E : Env} {a : Addr} {code : List Instr} {off : Nat}
    (hab : addrBase E a = .ok (code, off)) (hib : immOk a.base = true)
    (hii : ∀ o, a.index = some o → immOk o = true)
    {σ : Src.St} {L : Nat → Nat} (hl : LocRel E σ.env L) {X : Nat}
    (hx : Src.addrOf σ a = some X) :
    ∃ B, X = B + off ∧ ∀ C n (c : Cfg) rest, c.locals = L →
      execL C n (code ++ rest) c = execL C n rest (c.push (B % 2 ^ 32)) := by
  simp only [addrBase] at hab
  rw [bind_ok] at hab; obtain ⟨cb, h1, hab⟩ := hab
  simp only [Src.addrOf] at hx
  cases hb : Src.opnd σ a.base with
  | none => rw [hb] at hx; cases hx
  | some vb =>
  rw [hb] at hx
  obtain ⟨hvb, eb⟩ := opnd_run h1 hib hl hb
  have hvb' : vb % 2 ^ 32 = vb := Nat.mod_eq_of_lt hvb
  cases hidx : a.index with
  | none =>
    rw [hidx] at hab hx; simp at hab hx
    refine ⟨vb, by rw [← hx, ← hab.2], fun C n c rest hc => ?_⟩
    rw [← hab.1, eb C n c rest hc, hvb']
  | some o =>
    rw [hidx] at hab hx
    cases o with
    | imm w k =>
      simp [Src.opnd] at hab hx
      refine ⟨vb, by rw [← hx, ← hab.2]; omega, fun C n c rest hc => ?_⟩
      rw [← hab.1, eb C n c rest hc, hvb']
    | «local» id =>
      simp only at hab hx
      cases hv : Src.opnd σ (.local id) with
      | none => rw [hv] at hx; cases hx
      | some v =>
      rw [hv] at hx; simp only [Option.some.injEq] at hx
      split at hab
      · rename_i h0
        simp at hab h0
        refine ⟨vb, by rw [← hx, ← hab.2, h0]; simp, fun C n c rest hc => ?_⟩
        rw [← hab.1, eb C n c rest hc, hvb']
      · rename_i h0
        rw [bind_ok] at hab; obtain ⟨⟨i, t⟩, h2, hab⟩ := hab
        simp at hab
        have hs := slotOf_ok h2
        simp only [Src.opnd] at hv
        obtain ⟨i', t', e1, e2, e3⟩ := hl id v hv
        rw [hs] at e1; cases e1
        refine ⟨vb + v * a.scale, by rw [← hx, ← hab.2], fun C n c rest hc => ?_⟩
        rw [← hab.1]
        simp only [List.append_assoc, List.cons_append]
        rw [eb C n c _ hc, step_get]
        have hci : (c.push vb).locals i = v := by rw [push_locals, hc, e2]
        rw [hci]
        -- the index, wrapped to 32 bits
        have hidx32 : ∀ rest', ∃ v32, v32 % 2 ^ 32 = v % 2 ^ 32 ∧
            execL C n ((if t = VT.i64 then [Instr.num NumOp.wrap] else []) ++ rest')
              ((c.push vb).push v) = execL C n rest' ((c.push vb).push v32) := by
          intro rest'
          by_cases ht : t = VT.i64
          · rw [if_pos ht, List.singleton_append]
            refine ⟨v % 2 ^ 32, Nat.mod_mod _ _, ?_⟩
            rw [exec_num1 C n .wrap _ _ (x := v) (v := v % 2 ^ 32) (s := (c.push vb).stack) rfl rfl
              (by simp [NumOp.eval])]
            rfl
          · rw [if_neg ht, List.nil_append]; exact ⟨v, rfl, rfl⟩
        obtain ⟨v32, hv32, ew⟩ := hidx32 _
        rw [ew]
        have hst : ((c.push vb).push v32).stack = v32 :: vb :: c.stack := rfl
        split
        · -- scale 1
          rename_i h1'
          rw [List.nil_append, i32add_def, step_bin32 C n .add _ _ hst (eval_add32 vb v32)]
          have : (vb + v32) % 2 ^ 32 = (vb + v * a.scale) % 2 ^ 32 := by
            rw [h1', Nat.mul_one, Nat.add_mod, hv32, ← Nat.add_mod]
          rw [this]; rfl
        · rename_i h1'
          split
          · -- a power of two
            rename_i hp2
            obtain ⟨hpow, hlt⟩ := hp2
            simp only [List.cons_append, List.nil_append, i32add_def]
            rw [step_const]
            have hk : a.scale.log2 % 2 ^ VT.i32.bits = a.scale.log2 :=
              Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))
            rw [hk]
            rw [step_bin32 C n .shl _ _ (x := v32) (y := a.scale.log2) (s := vb :: c.stack) rfl
              (eval_shl32 v32 _ hlt)]
            rw [step_bin32 C n .add _ _ (x := vb) (y := v32 * 2 ^ a.scale.log2 % 2 ^ 32)
              (s := c.stack) rfl (eval_add32 _ _)]
            have : (vb + v32 * 2 ^ a.scale.log2 % 2 ^ 32) % 2 ^ 32 =
                (vb + v * a.scale) % 2 ^ 32 := by
              rw [← hpow, Nat.add_mod, Nat.mod_mod, Nat.mul_mod, hv32, ← Nat.mul_mod,
                ← Nat.add_mod, Nat.add_mod vb, Nat.mul_mod v, ← Nat.add_mod]
            rw [this]; rfl
          · -- any other scale
            simp only [List.cons_append, List.nil_append, i32add_def]
            rw [step_const]
            rw [step_bin32 C n .mul _ _ (x := v32) (y := a.scale % 2 ^ VT.i32.bits)
              (s := vb :: c.stack) rfl (eval_mul32 _ _)]
            rw [step_bin32 C n .add _ _ (x := vb) (y := v32 * (a.scale % 2 ^ VT.i32.bits) % 2 ^ 32)
              (s := c.stack) rfl (eval_add32 _ _)]
            have : (vb + v32 * (a.scale % 2 ^ VT.i32.bits) % 2 ^ 32) % 2 ^ 32 =
                (vb + v * a.scale) % 2 ^ 32 := by
              show (vb + v32 * (a.scale % 2 ^ 32) % 2 ^ 32) % 2 ^ 32 = (vb + v * a.scale) % 2 ^ 32
              rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, hv32, ← Nat.mul_mod,
                ← Nat.add_mod]
            rw [this]; rfl

theorem read_lt (m : Mem) (a n : Nat) : m.read a n < 2 ^ (8 * n) := by
  induction n generalizing a with
  | zero => simp [Mem.read]
  | succ n ih =>
    simp only [Mem.read]
    have h1 := ih (a + 1)
    have h2 : m.byte a % 256 < 256 := Nat.mod_lt _ (by decide)
    have : 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
      rw [Nat.mul_succ, Nat.pow_add]; omega
    rw [this]; omega

theorem loadK_spec {dt : VT} {w : W} {k : LoadK} (h : loadK? dt w = some k)
    (hp : ¬ (dt = .i32 ∧ w = .w64)) :
    k.bytes = w.bytes ∧ k.signed = false ∧ k.vt = dt ∧ 8 * w.bytes ≤ dt.bits := by
  cases dt <;> cases w <;> simp [loadK?] at h hp <;> subst h <;> decide

theorem storeK_spec {vt : VT} {w : W} {k : StoreK} (h : storeK? vt w = some k)
    (hp : ¬ (vt = .i32 ∧ w = .w64)) : k.bytes = w.bytes := by
  cases vt <;> cases w <;> simp [storeK?] at h hp <;> subst h <;> rfl

theorem access_ok {f : Nat → Instr} {off : Nat} (h : off < 2 ^ 32) : access f off = [f off] := by
  simp [access, Nat.not_le.mpr h]

theorem exec_load (C : Ctx) (n : Nat) (k : LoadK) (off : Nat) (rest : List Instr) (c : Cfg)
    {a : Nat} {s : List Nat} (hs : c.stack = a :: s) (hin : a % 2 ^ 32 + off + k.bytes ≤ c.mem.size)
    (hk : k.signed = false) :
    execL C n (.load k off :: rest) c =
      execL C n rest { c with stack := c.mem.read (a % 2 ^ 32 + off) k.bytes :: s } := by
  rw [execL_cons]
  simp only [execI, step, hs, hin, if_true, hk, Bool.false_eq_true, ite_false]
  rfl

theorem exec_store (C : Ctx) (n : Nat) (k : StoreK) (off : Nat) (rest : List Instr) (c : Cfg)
    {a v : Nat} {s : List Nat} (hs : c.stack = v :: a :: s)
    (hin : a % 2 ^ 32 + off + k.bytes ≤ c.mem.size) :
    execL C n (.store k off :: rest) c =
      execL C n rest { c with stack := s, mem := c.mem.write (a % 2 ^ 32 + off) k.bytes v } := by
  rw [execL_cons]
  simp only [execI, step, hs, hin, if_true]
  rfl

/-- `load`: the folded offset becomes the `memarg` offset. -/
theorem load_sim {E : Env} (hG : Good E) {labels : List (Option String)} {d : LocalId}
    {w : W} {a : Addr} {code : List Instr} (h : selInst E labels (.load d w a) = .ok code)
    (hib : immOk a.base = true) (hii : ∀ o, a.index = some o → immOk o = true)
    (hps : ∀ i t, E.slots.get? d = some (i, t) → ¬ (t = .i32 ∧ w = .w64)) :
    StepSim E (.load d w a) code := by
  intro G σ c hr Γ C n σ' hs
  simp only [selInst] at h
  rw [bind_ok] at h; obtain ⟨⟨i, dt⟩, h1, h⟩ := h
  simp only at h
  split at h
  · rename_i k hk
    rw [bind_ok] at h; obtain ⟨⟨base, off⟩, h2, h⟩ := h
    simp at h
    have hd := slotOf_ok h1
    obtain ⟨hkb, hks, hkv, hbits⟩ := loadK_spec hk (hps _ _ hd)
    simp only [Src.step] at hs
    cases hx : Src.addrOf σ a with
    | none => rw [hx] at hs; cases hs
    | some X =>
    rw [hx] at hs
    simp only at hs
    split at hs
    · rename_i hin
      obtain ⟨B, hXB, eb⟩ := addrBase_run h2 hib hii hr.loc hx
      have hw1 : 1 ≤ w.bytes := by cases w <;> decide
      have hX : X < 2 ^ 32 := by have := hr.size; omega
      have hoff : off < 2 ^ 32 := by omega
      have hB : B % 2 ^ 32 = B := Nat.mod_eq_of_lt (by omega)
      rw [← h, eb C n c _ rfl, access_ok hoff, List.singleton_append]
      have hin' : B % 2 ^ 32 % 2 ^ 32 + off + k.bytes ≤ (c.push (B % 2 ^ 32)).mem.size := by
        simp only [Cfg.push]; rw [hr.mem, Nat.mod_mod, hB, hkb, ← hXB]; exact hin
      rw [exec_load C n k off _ _ (a := B % 2 ^ 32) (s := c.stack) rfl hin' hks]
      simp only [Nat.mod_mod]
      simp only [Cfg.push, hr.stack, hB, ← hXB, hkb, hr.mem]
      split at hs
      · cases hs
      · simp only [Src.Out.next.injEq] at hs
        rw [← hs]
        rw [exec_set C n i [] _ (v := σ.mem.read X w.bytes) (s := []) rfl, execL_nil]
        refine ⟨_, rfl, ?_⟩
        have hlt : σ.mem.read X w.bytes < 2 ^ dt.bits :=
          Nat.lt_of_lt_of_le (read_lt _ _ _) (Nat.pow_le_pow_right (by decide) hbits)
        have hm : ({ stack := [σ.mem.read X w.bytes], locals := c.locals, globals := c.globals, mem := σ.mem } : Cfg).mem = c.mem := by simp [hr.mem]
        exact rel_after_set hG hr hm rfl rfl hd hlt
    · cases hs
  · exact absurd h (fail_ne _ _ _)

/-- The value a store writes: the operand, or (`w1`) its low bit. -/
theorem storeVal_run {E : Env} {w : W} {vt : VT} {v : Operand} {val : List Instr}
    (hval : storeVal E w vt v = .ok val)
    (hvt : vt ≠ .v128) (hfit : ∀ w' n, v = .imm w' n → n < 2 ^ vt.bits)
    {σ : Src.St} {L : Nat → Nat} (hl : LocRel E σ.env L) {x : Nat} (hx : Src.opnd σ v = some x) :
    ∀ C n (c : Cfg) rest, c.locals = L →
      execL C n (val ++ rest) c = execL C n rest (c.push (if w = W.w1 then x % 2 else x)) := by
  intro C n c rest hc
  cases v with
  | imm w' k =>
    simp only [Src.opnd, Option.some.injEq] at hx; subst hx
    simp [storeVal] at hval; rw [← hval, List.singleton_append, step_const]
    have hk := hfit w' k rfl
    by_cases h1 : w = .w1
    · simp [h1, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hk)]
    · simp [h1, Nat.mod_eq_of_lt hk]
  | «local» y =>
    simp only [storeVal] at hval
    rw [bind_ok] at hval; obtain ⟨cx, h1, hval⟩ := hval
    simp at hval
    obtain ⟨hxl, ex⟩ := opnd_run h1 (by rfl) hl hx
    by_cases h1 : w = .w1
    · simp only [h1, ite_true] at hval ⊢
      rw [← hval, List.append_assoc, ex C n c _ hc, List.cons_append, step_const]
      have h1v : 1 % 2 ^ vt.bits = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by cases vt <;> simp_all [VT.bits]))
      rw [h1v, List.singleton_append,
        exec_num2 C n (.ibin (iw vt) .and) rest _ (x := x) (y := 1) (v := x % 2) (s := c.stack) rfl rfl]
      · rfl
      · simp only [NumOp.eval, IOp.eval]
        have hb : (iw vt).bits = vt.bits := by cases vt <;> simp_all [iw, IW.bits, VT.bits]
        rw [hb, Nat.mod_eq_of_lt hxl, h1v]
        exact congrArg some (Nat.and_one_is_mod x)
    · simp only [h1, ite_false] at hval ⊢
      rw [← hval, ex C n c _ hc]

/-- `store`: the folded offset becomes the `memarg` offset; the same bytes are written. -/
theorem store_sim {E : Env} {labels : List (Option String)} {w : W} {a : Addr} {v : Operand}
    {code : List Instr} (h : selInst E labels (.store w a v) = .ok code)
    (hib : immOk a.base = true) (hii : ∀ o, a.index = some o → immOk o = true)
    (hps : ∀ x i, v = .local x → E.slots.get? x = some (i, .i32) → w ≠ .w64)
    (hfit' : ∀ w' n, v = .imm w' n → n < 2 ^ (holder w).bits) :
    StepSim E (.store w a v) code := by
  intro G σ c hr Γ C n σ' hs
  simp only [selInst] at h
  rw [bind_ok] at h; obtain ⟨vt, hvt, h⟩ := h
  split at h
  · rename_i k hk
    rw [bind_ok] at h; obtain ⟨⟨base, off⟩, h2, h⟩ := h
    simp only at h
    rw [bind_ok] at h; obtain ⟨val, h3, h⟩ := h
    simp at h
    -- the value's type
    have hvt' : vt ≠ .v128 ∧ (∀ w' n, v = .imm w' n → n < 2 ^ vt.bits) ∧ ¬ (vt = .i32 ∧ w = .w64) := by
      cases v with
      | imm w' n =>
        simp [storeTy] at hvt; subst hvt
        refine ⟨by simp [holder]; split <;> simp, fun w'' n' he => ?_, ?_⟩
        · cases he; exact hfit' _ _ rfl
        · intro ⟨h1, h2⟩; subst h2; simp [holder] at h1
      | «local» x =>
        simp only [storeTy, opTy] at hvt
        rw [bind_ok] at hvt; obtain ⟨⟨i, t⟩, e1, e2⟩ := hvt
        simp at e2; subst e2
        have hs := slotOf_ok e1
        refine ⟨?_, ?_, ?_⟩
        · intro hv; subst hv; simp [storeK?] at hk
        · intro w'' n' he; cases he
        · intro hh; exact hps x i rfl (by rw [hh.1] at hs; exact hs) hh.2
    obtain ⟨hvtv, hvtfit, hnps⟩ := hvt'
    have hkb := storeK_spec hk hnps
    simp only [Src.step] at hs
    cases hx : Src.addrOf σ a with
    | none => rw [hx] at hs; cases hs
    | some X =>
    cases hy : Src.opnd σ v with
    | none => rw [hx, hy] at hs; cases hs
    | some y =>
    rw [hx, hy] at hs
    simp only at hs
    split at hs
    · rename_i hin
      simp only [Src.Out.next.injEq] at hs
      rw [← hs]
      obtain ⟨B, hXB, eb⟩ := addrBase_run h2 hib hii hr.loc hx
      have hw1 : 1 ≤ w.bytes := by cases w <;> decide
      have hX : X < 2 ^ 32 := by have := hr.size; omega
      have hoff : off < 2 ^ 32 := by omega
      have hB : B % 2 ^ 32 = B := Nat.mod_eq_of_lt (by omega)
      rw [← h, eb C n c _ rfl]
      rw [storeVal_run h3 hvtv hvtfit hr.loc hy C n _ _ (push_locals _ _)]
      rw [access_ok hoff]
      have hin' : B % 2 ^ 32 % 2 ^ 32 + off + k.bytes ≤ ((c.push (B % 2 ^ 32)).push (if w = .w1 then y % 2 else y)).mem.size := by
        simp only [Cfg.push]; rw [hr.mem, Nat.mod_mod, hB, hkb, ← hXB]; exact hin
      rw [exec_store C n k off [] _ (a := B % 2 ^ 32) (s := c.stack) rfl hin', execL_nil]
      refine ⟨_, rfl, ?_⟩
      exact { mem := by simp [Cfg.push, Nat.mod_mod, hB, ← hXB, hkb, hr.mem],
              size := by simp [Mem.write]; exact hr.size,
              stack := by simp [hr.stack], glob := hr.glob, loc := hr.loc }
    · cases hs
  · exact absurd h (fail_ne _ _ _)

/-- `addr`: the full address, `base + index·scale + offset`, in an `i32`. -/
theorem addr_sim {E : Env} (hG : Good E) {labels : List (Option String)} {d : LocalId} {a : Addr}
    {code : List Instr} (h : selInst E labels (.addr d a) = .ok code)
    (hib : immOk a.base = true) (hii : ∀ o, a.index = some o → immOk o = true) :
    StepSim E (.addr d a) code := by
  intro G σ c hr Γ C n σ' hs
  simp only [selInst] at h
  rw [bind_ok] at h; obtain ⟨ca, h1, h⟩ := h
  rw [bind_ok] at h; obtain ⟨cs, h3, h⟩ := h
  simp at h
  simp only [addrFull] at h1
  rw [bind_ok] at h1; obtain ⟨⟨base, off⟩, h2, h1⟩ := h1
  simp at h1
  simp only [Src.step] at hs
  cases hx : Src.addrOf σ a with
  | none => rw [hx] at hs; cases hs
  | some X =>
  rw [hx] at hs
  simp only at hs
  split at hs
  · rename_i hX
    simp only [Src.Out.next.injEq] at hs
    rw [← hs]
    obtain ⟨B, hXB, eb⟩ := addrBase_run h2 hib hii hr.loc hx
    obtain ⟨i, hd, rfl⟩ := setDst_ok h3
    rw [← h, ← h1]
    have hlt : X < 2 ^ VT.i32.bits := hX
    by_cases ho : off = 0
    · simp only [ho, ite_true]
      rw [eb C n c _ rfl]
      have : B % 2 ^ 32 = X := by rw [hXB, ho, Nat.add_zero]; exact Nat.mod_eq_of_lt (by omega)
      rw [this, exec_set C n i [] _ (v := X) (s := []) (by simp [Cfg.push, hr.stack]), execL_nil]
      exact ⟨_, rfl, rel_after_set hG hr rfl rfl rfl hd hlt⟩
    · simp only [ho, ite_false]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [eb C n c _ rfl, step_const, i32add_def]
      rw [step_bin32 C n .add _ _ (x := B % 2 ^ 32) (y := off % 2 ^ VT.i32.bits) (s := c.stack) rfl
        (eval_add32 _ _)]
      have : (B % 2 ^ 32 + off % 2 ^ VT.i32.bits) % 2 ^ 32 = X := by
        show (B % 2 ^ 32 + off % 2 ^ 32) % 2 ^ 32 = X
        rw [← Nat.add_mod, ← hXB]; exact Nat.mod_eq_of_lt hX
      rw [this, exec_set C n i [] _ (v := X) (s := []) (by simp [hr.stack]), execL_nil]
      exact ⟨_, rfl, rel_after_set hG hr rfl rfl rfl hd hlt⟩
  · cases hs

/-! ## Conditions and labels -/

theorem condCode_run {E : Env} {o : Operand} {code : List Instr} (h : condCode E o = .ok code)
    {σ : Src.St} {L : Nat → Nat} (hl : LocRel E σ.env L) {v : Nat} (hv : Src.opnd σ o = some v) :
    ∃ k, (k % 2 ^ 32 ≠ 0 ↔ v ≠ 0) ∧ ∀ C n (c : Cfg) rest, c.locals = L →
      execL C n (code ++ rest) c = execL C n rest (c.push k) := by
  cases o with
  | imm w m =>
    simp only [condCode] at h; simp at h
    simp only [Src.opnd, Option.some.injEq] at hv; subst hv
    refine ⟨(if m = 0 then 0 else 1) % 2 ^ VT.i32.bits, ?_, fun C n c rest _ => ?_⟩
    · by_cases h0 : m = 0 <;> simp [h0, VT.bits]
    · rw [← h, List.singleton_append, step_const]
  | «local» x =>
    simp only [condCode] at h
    rw [bind_ok] at h; obtain ⟨⟨i, t⟩, h1, h⟩ := h
    have hs := slotOf_ok h1
    simp only [Src.opnd] at hv
    obtain ⟨i', t', e1, e2, e3⟩ := hl x v hv
    rw [hs] at e1; cases e1
    cases t with
    | i32 =>
      simp at h
      have e3' : v < 2 ^ 32 := e3
      refine ⟨v, by rw [Nat.mod_eq_of_lt e3'], fun C n c rest hc => ?_⟩
      rw [← h, List.singleton_append, step_get, hc, e2]
    | i64 =>
      simp at h
      refine ⟨Wasm.bool (Wasm.bool (v % 2 ^ 64 == 0) % 2 ^ 32 == 0), ?_, fun C n c rest hc => ?_⟩
      · have : v % 2 ^ 64 = v := Nat.mod_eq_of_lt e3
        by_cases h0 : v = 0 <;> simp [this, h0, Wasm.bool]
      · rw [← h, List.cons_append, step_get, hc, e2, List.cons_append, List.cons_append,
          List.nil_append]
        rw [exec_num1 C n (.eqz .w64) _ _ (x := v) (v := Wasm.bool (v % 2 ^ 64 == 0)) (s := c.stack)
          rfl rfl rfl]
        rw [exec_num1 C n (.eqz .w32) _ _ (x := Wasm.bool (v % 2 ^ 64 == 0))
          (v := Wasm.bool (Wasm.bool (v % 2 ^ 64 == 0) % 2 ^ 32 == 0)) (s := c.stack) rfl rfl rfl]
        rfl
    | v128 => exact absurd h (fail_ne _ _ _)

theorem labelDepth_ok {E : Env} {labels : List (Option String)} {l : String} {d : Nat}
    (h : labelDepth E labels l = .ok d) : labels.findIdx? (· == some l) = some d := by
  unfold labelDepth at h
  split at h
  · rename_i d' hd; simp at h; rw [← h]; exact hd
  · exact absurd h (fail_ne _ _ _)

theorem findIdx_cons_self (labels : List (Option String)) (l : String) :
    (some l :: labels).findIdx? (· == some l) = some 0 := by
  simp [List.findIdx?_cons]

theorem findIdx_cons_ne (labels : List (Option String)) (l l' : String) (hne : l' ≠ l) (d : Nat) :
    (some l :: labels).findIdx? (· == some l') = some (d + 1) ↔
      labels.findIdx? (· == some l') = some d := by
  have : (some l == some l') = false := by simp; exact fun h => hne h.symm
  simp [List.findIdx?_cons, this]

theorem findIdx_cons_eq_zero (labels : List (Option String)) (l l' : String) :
    (some l :: labels).findIdx? (· == some l') = some 0 → l' = l := by
  intro h
  by_cases he : l = l'
  · exact he.symm
  · have : (some l == some l') = false := by simp [he]
    simp [List.findIdx?_cons, this] at h

theorem findIdx_none (labels : List (Option String)) (l' : String) (d : Nat) :
    (none :: labels).findIdx? (· == some l') = some (d + 1) ↔
      labels.findIdx? (· == some l') = some d := by
  simp [List.findIdx?_cons]

theorem findIdx_none_ne_zero (labels : List (Option String)) (l' : String) :
    (none :: labels).findIdx? (· == some l') ≠ some 0 := by
  simp [List.findIdx?_cons]

/-! ## `not` and `select` -/

theorem not_sim {E : Env} (hG : Good E) {labels : List (Option String)} {d : LocalId} {w : W}
    {a : Operand} {code : List Instr} (h : selInst E labels (.not d w a) = .ok code)
    (hia : immOk a = true) (hw : w = .w32 ∨ w = .w64) : StepSim E (.not d w a) code := by
  intro G σ c hr Γ C n σ' hs
  simp only [selInst] at h
  rw [bind_ok] at h; obtain ⟨ca, h1, h⟩ := h
  rw [bind_ok] at h; obtain ⟨cs, h3, h⟩ := h
  simp at h
  rw [← h]
  simp only [Src.step] at hs
  cases hx : Src.opnd σ a with
  | none => rw [hx] at hs; cases hs
  | some x =>
    rw [hx] at hs; simp only [Src.Out.next.injEq] at hs
    rw [← hs]
    obtain ⟨hxl, ex⟩ := opnd_run h1 hia hr.loc hx
    obtain ⟨i, hd, rfl⟩ := setDst_ok h3
    have ⟨hib, hb⟩ := holder_bits hw
    rw [hb] at hxl
    rw [step_const, ex C n _ _ (push_locals _ _)]
    have hm1 : (2 ^ (holder w).bits - 1) % 2 ^ (holder w).bits = 2 ^ (holder w).bits - 1 := by
      have := Nat.two_pow_pos (holder w).bits
      exact Nat.mod_eq_of_lt (by omega)
    rw [hm1]
    have hval : IOp.eval (iw (holder w)).bits .sub (2 ^ (holder w).bits - 1) x =
        some (Interp.notNat w x) := by
      rw [hib, hb]
      simp only [IOp.eval, Interp.notNat, W.mask, W.modulus, Nat.mod_eq_of_lt hxl, Option.some.injEq]
      rcases hw with rfl | rfl <;> simp only [W.bits] at hxl ⊢ <;> omega
    rw [exec_num2 C n _ _ _ (x := 2 ^ (holder w).bits - 1) (y := x)
      (s := []) (by simp [Cfg.push, hr.stack]) rfl (by simp only [NumOp.eval]; exact hval)]
    rw [exec_set C n i [] _ (v := Interp.notNat w x) (s := []) rfl, execL_nil]
    refine ⟨_, rfl, ?_⟩
    have hlt : Interp.notNat w x < 2 ^ (holder w).bits := by
      rw [hb]; simp only [Interp.notNat, W.mask, W.modulus]
      have := Nat.two_pow_pos w.bits; omega
    exact rel_after_set hG hr rfl rfl rfl hd hlt

theorem select_sim {E : Env} (hG : Good E) {labels : List (Option String)} {d : LocalId}
    {ty : VTy} {cnd a b : Operand} {code : List Instr}
    (h : selInst E labels (.select d ty cnd a b) = .ok code)
    (hia : immOk a = true) (hib : immOk b = true) : StepSim E (.select d ty cnd a b) code := by
  intro G σ c hr Γ C n σ' hs
  simp only [selInst] at h
  split at h
  · rename_i t ht
    rw [bind_ok] at h; obtain ⟨ca, h1, h⟩ := h
    rw [bind_ok] at h; obtain ⟨cb, h2, h⟩ := h
    rw [bind_ok] at h; obtain ⟨cc, h4, h⟩ := h
    rw [bind_ok] at h; obtain ⟨cs, h3, h⟩ := h
    simp at h
    rw [← h]
    simp only [Src.step] at hs
    cases hv : Src.opnd σ cnd with
    | none => rw [hv] at hs; cases hs
    | some vc =>
    cases hx : Src.opnd σ a with
    | none => rw [hv, hx] at hs; cases hs
    | some x =>
    cases hy : Src.opnd σ b with
    | none => rw [hv, hx, hy] at hs; cases hs
    | some y =>
    rw [hv, hx, hy] at hs; simp only [Src.Out.next.injEq] at hs
    rw [← hs]
    obtain ⟨hxl, ex⟩ := opnd_run h1 hia hr.loc hx
    obtain ⟨hyl, ey⟩ := opnd_run h2 hib hr.loc hy
    obtain ⟨k, hk, ek⟩ := condCode_run h4 hr.loc hv
    obtain ⟨i, hd, rfl⟩ := setDst_ok h3
    rw [ex C n c _ rfl, ey C n _ _ (push_locals _ _), ek C n _ _ (by rw [push_locals, push_locals])]
    rw [execL_cons]
    simp only [execI, step, Cfg.push, hr.stack]
    have hsel : (if k % 2 ^ 32 ≠ 0 then x else y) = (if vc ≠ 0 then x else y) := by
      by_cases h0 : vc ≠ 0
      · rw [if_pos h0, if_pos (hk.mpr h0)]
      · rw [if_neg h0, if_neg (fun h' => h0 (hk.mp h'))]
    simp only [Out.bind_next, hsel]
    rw [exec_set C n i [] _ (v := if vc ≠ 0 then x else y) (s := []) rfl, execL_nil]
    refine ⟨_, rfl, ?_⟩
    have hlt : (if vc ≠ 0 then x else y) < 2 ^ t.bits := by split <;> assumption
    exact rel_after_set hG hr rfl rfl rfl hd hlt
  · exact absurd h (fail_ne _ _ _)

/-! ## The fragment, and the simulation of whole instruction lists -/

/-- An immediate operand of at most 64 bits. -/
def Imm64 (o : Operand) : Prop := ∀ w k, o = .imm w k → k < 2 ^ 64

mutual
/-- The instructions the proof covers, with the side conditions the emitter's input meets
(immediates within their width; no pointer-slot `load`/`store`, see `IR.lean`). -/
def FragI (E : Env) : Inst → Prop
  | .bin _ op w a b =>
    immOk a = true ∧ immOk b = true ∧
      ((op = .mulhiU ∧ w = .w64 ∧ Imm64 a ∧ Imm64 b) ∨
       (op ≠ .mulhiU ∧ ((Arith.ibin? op).isSome ∨ (Arith.irel? op).isSome)))
  | .mov _ a => immOk a = true
  | .not _ w a => immOk a = true ∧ (w = .w32 ∨ w = .w64)
  | .select _ _ _ a b => immOk a = true ∧ immOk b = true
  | .zext _ _ t a => immOk a = true ∧ t ≠ .w128
  | .load d w a => immOk a.base = true ∧ (∀ o, a.index = some o → immOk o = true) ∧
      (∀ i t, E.slots.get? d = some (i, t) → ¬ (t = .i32 ∧ w = .w64))
  | .store w a v => immOk a.base = true ∧ (∀ o, a.index = some o → immOk o = true) ∧
      (∀ x i, v = .local x → E.slots.get? x = some (i, .i32) → w ≠ .w64) ∧
      (∀ w' n, v = .imm w' n → n < 2 ^ (holder w).bits)
  | .addr _ a => immOk a.base = true ∧ (∀ o, a.index = some o → immOk o = true)
  | .assume _ _ => True
  | .trap _ _ => True
  | .br _ => True
  | .brIf _ _ => True
  | .ite _ t e => FragL E t ∧ FragL E e
  | .block _ b => FragL E b
  | .loop _ b => FragL E b
  | .ret vs => ∀ v ∈ vs, immOk v = true
  | _ => False

def FragL (E : Env) : List Inst → Prop
  | [] => True
  | i :: is => FragI E i ∧ FragL E is
end

/-- Outcomes of Flow and of the selected Wasm that correspond: the same kind of exit, related
states, branches to the same label (as a depth), returns of the same values. -/
def ORel (E : Env) (G : Nat → Nat) (labels : List (Option String)) : Src.Out → Out → Prop
  | .next σ, .next c => Rel E G σ c
  | .br l σ, .br d c => labels.findIdx? (· == some l) = some d ∧ Rel E G σ c
  | .ret vs m, .ret c => c.stack = vs.reverse ∧ c.mem = m ∧ c.globals = G ∧
      vs.length = E.results.length
  | .trap, .trap => True
  | .err, _ => True
  | _, _ => False

theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {xs : List β}, l.mapM f = some xs → xs.length = l.length
  | [], xs, h => by simp at h; subst h; rfl
  | a :: l, xs, h => by
    simp only [List.mapM_cons] at h
    cases ha : f a with
    | none => rw [ha] at h; simp at h
    | some b =>
      rw [ha] at h
      cases hl : l.mapM f with
      | none => rw [hl] at h; simp at h
      | some ys => rw [hl] at h; simp at h; subst h; simp [mapM_length hl]

/-- A straight-line instruction whose step is `next` or `err`. -/
theorem straight_sim {E : Env} {i : Inst} {code : List Instr} {labels : List (Option String)}
    (hsim : StepSim E i code) (Γ : Src.Ctx) (n : Nat)
    (hexec : ∀ σ, Src.exec Γ n i σ = Src.step Γ i σ)
    (hstep : ∀ σ, Src.step Γ i σ = .err ∨ ∃ σ', Src.step Γ i σ = .next σ')
    (G : Nat → Nat) (σ : Src.St) (c : Cfg) (C : Ctx) (hr : Rel E G σ c) :
    ORel E G labels (Src.exec Γ n i σ) (execL C n code c) := by
  rw [hexec]
  rcases hstep σ with h | ⟨σ', h⟩
  · rw [h]; trivial
  · rw [h]; obtain ⟨c', e, hr'⟩ := hsim G σ c hr Γ C n σ' h; rw [e]; exact hr'

theorem step_cases {Γ : Src.Ctx} {i : Inst} {σ : Src.St}
    (hi : (∃ d op w a b, i = .bin d op w a b) ∨ (∃ d a, i = .mov d a) ∨
      (∃ d f t a, i = .zext d f t a) ∨ (∃ d w a, i = .load d w a) ∨
      (∃ w a v, i = .store w a v) ∨ (∃ d a, i = .addr d a) ∨ (∃ d w a, i = .not d w a) ∨
      (∃ d ty c a b, i = .select d ty c a b)) :
    Src.step Γ i σ = .err ∨ ∃ σ', Src.step Γ i σ = .next σ' := by
  rcases hi with ⟨d, op, w, a, b, rfl⟩ | ⟨d, a, rfl⟩ | ⟨d, f, t, a, rfl⟩ | ⟨d, w, a, rfl⟩ |
    ⟨w, a, v, rfl⟩ | ⟨d, a, rfl⟩ | ⟨d, w, a, rfl⟩ | ⟨d, ty, c, a, b, rfl⟩ <;>
  simp only [Src.step] <;> (repeat' split) <;> simp

/-- Pushing the values of a list of operands. -/
theorem pushes_run {E : Env} {vals : List Operand} {ts : List VT} {ps : List (List Instr)}
    (h : (vals.zip ts).mapM (fun (p : Operand × VT) => opnd E p.2 p.1) = .ok ps)
    (hlen : vals.length = ts.length) (hi : ∀ v ∈ vals, immOk v = true)
    {σ : Src.St} {L : Nat → Nat} (hl : LocRel E σ.env L) {xs : List Nat}
    (hx : vals.mapM (Src.opnd σ) = some xs) :
    ∀ C n (c : Cfg) rest, c.locals = L →
      execL C n (ps.flatten ++ rest) c = execL C n rest { c with stack := xs.reverse ++ c.stack } := by
  induction vals generalizing ts ps xs with
  | nil =>
    simp at hx; subst hx
    cases ts with
    | nil => simp at h; subst h; intro C n c rest _; rfl
    | cons t ts => simp at hlen
  | cons v vs ih =>
    cases ts with
    | nil => simp at hlen
    | cons t ts =>
      simp only [List.zip_cons_cons, List.mapM_cons] at h
      rw [bind_ok] at h; obtain ⟨p, h1, h⟩ := h
      rw [bind_ok] at h; obtain ⟨ps', h2, h⟩ := h
      simp at h; subst h
      simp only [List.mapM_cons] at hx
      cases hv : Src.opnd σ v with
      | none => rw [hv] at hx; simp at hx
      | some x =>
        rw [hv] at hx
        cases hvs : vs.mapM (Src.opnd σ) with
        | none => rw [hvs] at hx; simp at hx
        | some xs' =>
          rw [hvs] at hx; simp at hx; subst hx
          intro C n c rest hc
          obtain ⟨_, ex⟩ := opnd_run h1 (hi v (by simp)) hl hv
          rw [List.flatten_cons, List.append_assoc, ex C n c _ hc]
          rw [ih h2 (by simpa using hlen) (fun w hw => hi w (by simp [hw])) hvs C n _ rest
            (by rw [push_locals]; exact hc)]
          simp [Cfg.push]

theorem rel_stack {E : Env} {G : Nat → Nat} {σ : Src.St} {c : Cfg} (hr : Rel E G σ c)
    (c' : Cfg) (hs : c'.stack = []) (hl : c'.locals = c.locals) (hm : c'.mem = c.mem)
    (hg : c'.globals = c.globals) : Rel E G σ c' :=
  { mem := by rw [hm, hr.mem], size := hr.size, stack := hs, glob := by rw [hg, hr.glob],
    loc := by rw [hl]; exact hr.loc }

/-- Leaving a block: Flow's exit of `block l` and Wasm's `exitBlock` correspond. -/
theorem block_exit {E : Env} {G : Nat → Nat} {labels : List (Option String)} {l : String}
    {o : Src.Out} {o' : Out} (h : ORel E G (some l :: labels) o o') :
    ORel E G labels (o.exitBlock l) o'.exitBlock := by
  cases o <;> cases o' <;> simp only [ORel, Src.Out.exitBlock] at h ⊢ <;> try exact h
  all_goals try trivial
  case br.br l' σ d c =>
    obtain ⟨hd, hr⟩ := h
    by_cases hl : l' = l
    · subst hl
      rw [findIdx_cons_self] at hd; cases hd
      simp [Out.exitBlock, ORel, hr]
    · cases d with
      | zero => exact absurd (findIdx_cons_eq_zero _ _ _ hd) hl
      | succ d =>
        rw [findIdx_cons_ne _ _ _ hl] at hd
        simp [Out.exitBlock, ORel, hl, hd, hr]
  all_goals (simp [Out.exitBlock, ORel] at *; try assumption)

/-- An `if` arm: its branches go one label further out in Wasm. -/
theorem ite_exit {E : Env} {G : Nat → Nat} {labels : List (Option String)}
    {o : Src.Out} {o' : Out} (h : ORel E G (none :: labels) o o') :
    ORel E G labels o o'.exitBlock := by
  cases o <;> cases o' <;> simp only [ORel] at h ⊢ <;> try exact h
  all_goals try trivial
  case br.br l' σ d c =>
    obtain ⟨hd, hr⟩ := h
    cases d with
    | zero => exact absurd hd (findIdx_none_ne_zero _ _)
    | succ d =>
      rw [findIdx_none] at hd
      simp [Out.exitBlock, ORel, hd, hr]
  all_goals (simp [Out.exitBlock, ORel] at *; try assumption)

theorem loop_sim {E : Env} {G : Nat → Nat} {labels : List (Option String)} {l : String}
    {body : Src.St → Src.Out} {body' : Cfg → Out}
    (hb : ∀ σ c, Rel E G σ c → ORel E G (some l :: labels) (body σ) (body' c)) :
    ∀ k σ c, Rel E G σ c → ORel E G labels (Src.loopIter l body k σ) (loopIter body' k c) := by
  intro k
  induction k with
  | zero => intro σ c _; simp [Src.loopIter, loopIter, ORel]
  | succ k ih =>
    intro σ c hr
    have h := hb σ c hr
    simp only [Src.loopIter, loopIter]
    cases hσ : body σ <;> cases hc : body' c <;> rw [hσ, hc] at h <;> simp only [ORel] at h ⊢ <;>
      try exact h
    all_goals try trivial
    case br.br l' σ' d c' =>
      obtain ⟨hd, hr'⟩ := h
      by_cases hl : l' = l
      · subst hl
        rw [findIdx_cons_self] at hd; cases hd
        simp only [if_pos rfl]
        exact ih σ' c' hr'
      · cases d with
        | zero => exact absurd (findIdx_cons_eq_zero _ _ _ hd) hl
        | succ d =>
          rw [findIdx_cons_ne _ _ _ hl] at hd
          simp [hl, ORel, hd, hr']
    all_goals (simp [ORel] at *)

theorem bind_nil (C : Ctx) (n : Nat) (o : Out) : o.bind (execL C n []) = o := by
  cases o <;> rfl

theorem selInst_bin {E : Env} {labels : List (Option String)} {d : LocalId} {op : BinOp} {w : W}
    {a b : Operand} {code : List Instr} (h : selInst E labels (.bin d op w a b) = .ok code) :
    selBin E d op w a b = .ok code := by
  simp only [selInst] at h; exact h

mutual
/-- **Instruction selection is correct** on the fragment: from related states, the Flow run
and the selected Wasm end the same way, with related states. -/
theorem sel_inst {E : Env} (hG : Good E) (hf : E.frame = none) (Γ : Src.Ctx) (n : Nat) :
    ∀ (i : Inst) (labels : List (Option String)) (code : List Instr),
    selInst E labels i = .ok code → FragI E i →
    ∀ (G : Nat → Nat) (σ : Src.St) (c : Cfg) (C : Ctx), Rel E G σ c →
      ORel E G labels (Src.exec Γ n i σ) (execL C n code c)
  | .bin d op w a b, labels, code, h, hfr, G, σ, c, C, hr => by
    obtain ⟨hia, hib, hop⟩ := hfr
    have h' := selInst_bin h
    rcases hop with ⟨rfl, rfl, h64a, h64b⟩ | ⟨hne, hk⟩
    · exact straight_sim (fun G σ c hr Γ C n σ' hs => mulhi_sim hG h' hia hib h64a h64b hr Γ C n hs)
        Γ n (fun _ => rfl) (fun _ => step_cases (.inl ⟨_, _, _, _, _, rfl⟩)) G σ c C hr
    · exact straight_sim (fun G σ c hr Γ C n σ' hs => bin_sim hG h' hne hk hia hib hr Γ C n hs)
        Γ n (fun _ => rfl) (fun _ => step_cases (.inl ⟨_, _, _, _, _, rfl⟩)) G σ c C hr
  | .mov d a, labels, code, h, hfr, G, σ, c, C, hr =>
    straight_sim (mov_sim hG h hfr) Γ n (fun _ => rfl)
      (fun _ => step_cases (.inr (.inl ⟨_, _, rfl⟩))) G σ c C hr
  | .zext d f t a, labels, code, h, hfr, G, σ, c, C, hr =>
    straight_sim (zext_sim hG h hfr.1 hfr.2) Γ n (fun _ => rfl)
      (fun _ => step_cases (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩)))) G σ c C hr
  | .load d w a, labels, code, h, hfr, G, σ, c, C, hr =>
    straight_sim (load_sim hG h hfr.1 hfr.2.1 hfr.2.2) Γ n (fun _ => rfl)
      (fun _ => step_cases (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩))))) G σ c C hr
  | .store w a v, labels, code, h, hfr, G, σ, c, C, hr =>
    straight_sim (store_sim h hfr.1 hfr.2.1 hfr.2.2.1 hfr.2.2.2) Γ n (fun _ => rfl)
      (fun _ => step_cases (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩)))))) G σ c C hr
  | .addr d a, labels, code, h, hfr, G, σ, c, C, hr =>
    straight_sim (addr_sim hG h hfr.1 hfr.2) Γ n (fun _ => rfl)
      (fun _ => step_cases (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩))))))) G σ c C hr
  | .not d w a, labels, code, h, hfr, G, σ, c, C, hr =>
    straight_sim (not_sim hG h hfr.1 hfr.2) Γ n (fun _ => rfl)
      (fun _ => step_cases (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩)))))))) G σ c C hr
  | .select d ty cnd a b, labels, code, h, hfr, G, σ, c, C, hr =>
    straight_sim (select_sim hG h hfr.1 hfr.2) Γ n (fun _ => rfl)
      (fun _ => step_cases (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, _, _, rfl⟩)))))))) G σ c C hr
  | .trunc .., _, _, _, hfr, _, _, _, _, _ => absurd hfr id
  | .assume cnd o, labels, code, h, _, G, σ, c, C, hr => by
    simp only [selInst] at h; simp at h; subst h
    simp only [Src.exec, Src.step]
    cases hv : Src.opnd σ cnd with
    | none => trivial
    | some v =>
      simp only
      split
      · rw [execL_nil]; exact hr
      · trivial
  | .trap r k, labels, code, h, _, G, σ, c, C, hr => by
    simp only [selInst] at h; simp at h; subst h
    simp [Src.exec, Src.step, execL_cons, execI, step, ORel]
  | .br l, labels, code, h, _, G, σ, c, C, hr => by
    simp only [selInst] at h
    rw [bind_ok] at h; obtain ⟨d, hd, h⟩ := h
    simp at h; subst h
    simp only [Src.exec, Src.step, execL_cons, execI, step, Out.bind_br]
    exact ⟨labelDepth_ok hd, hr⟩
  | .brIf cnd l, labels, code, h, _, G, σ, c, C, hr => by
    simp only [selInst] at h
    rw [bind_ok] at h; obtain ⟨cc, h1, h⟩ := h
    rw [bind_ok] at h; obtain ⟨d, hd, h⟩ := h
    simp at h; subst h
    simp only [Src.exec, Src.step]
    cases hv : Src.opnd σ cnd with
    | none => trivial
    | some v =>
      simp only
      obtain ⟨k, hk, ek⟩ := condCode_run h1 hr.loc hv
      rw [ek C n c _ rfl]
      simp only [execL_cons, execI, step, Cfg.push]
      by_cases hv0 : v ≠ 0
      · rw [if_pos hv0, if_pos (hk.mpr hv0)]
        exact ⟨labelDepth_ok hd, rel_stack hr _ hr.stack rfl rfl rfl⟩
      · rw [if_neg hv0, if_neg (fun h => hv0 (hk.mp h))]
        simp only [Out.bind_next, execL_nil]
        exact rel_stack hr _ hr.stack rfl rfl rfl
  | .ite cnd t e, labels, code, h, hfr, G, σ, c, C, hr => by
    simp only [selInst] at h
    rw [bind_ok] at h; obtain ⟨cc, h1, h⟩ := h
    rw [bind_ok] at h; obtain ⟨ct, h2, h⟩ := h
    rw [bind_ok] at h; obtain ⟨ce, h3, h⟩ := h
    simp at h; subst h
    simp only [Src.exec]
    cases hv : Src.opnd σ cnd with
    | none => trivial
    | some v =>
      simp only
      obtain ⟨k, hk, ek⟩ := condCode_run h1 hr.loc hv
      rw [ek C n c _ rfl]
      simp only [execL_cons, execI, Cfg.push]
      have hr' : Rel E G σ { c with stack := c.stack } := rel_stack hr _ hr.stack rfl rfl rfl
      by_cases hv0 : v ≠ 0
      · rw [if_pos hv0, if_pos (hk.mpr hv0)]
        rw [bind_nil]
        exact ite_exit (sel_list hG hf Γ n t _ ct h2 hfr.1 G σ _ C hr')
      · rw [if_neg hv0, if_neg (fun h => hv0 (hk.mp h))]
        rw [bind_nil]
        exact ite_exit (sel_list hG hf Γ n e _ ce h3 hfr.2 G σ _ C hr')
  | .block l b, labels, code, h, hfr, G, σ, c, C, hr => by
    simp only [selInst] at h
    rw [bind_ok] at h; obtain ⟨cb, h1, h⟩ := h
    simp at h; subst h
    simp only [Src.exec, execL_cons, execI]
    rw [bind_nil]
    exact block_exit (sel_list hG hf Γ n b _ cb h1 hfr G σ c C hr)
  | .loop l b, labels, code, h, hfr, G, σ, c, C, hr => by
    simp only [selInst] at h
    rw [bind_ok] at h; obtain ⟨cb, h1, h⟩ := h
    simp at h; subst h
    simp only [Src.exec, execL_cons, execI]
    have hx := loop_sim (body := fun σ => Src.execL Γ n b σ) (body' := fun c => execL C n cb c)
      (fun σ c hr => sel_list hG hf Γ n b _ cb h1 hfr G σ c C hr) n σ c hr
    rw [bind_nil]; exact hx
  | .ret vals, labels, code, h, hfr, G, σ, c, C, hr => by
    simp only [selInst] at h
    split at h
    · rw [bind_ok] at h; obtain ⟨_, h1, _⟩ := h; exact absurd h1 (fail_ne _ _ _)
    · rename_i hlen
      rw [bind_ok] at h; obtain ⟨ps, h1, h⟩ := h
      simp at h; subst h
      simp at hlen
      simp only [Src.exec, Src.step]
      cases hx : vals.mapM (Src.opnd σ) with
      | none => trivial
      | some xs =>
        simp only
        have hrs : restoreSp E = [] := by simp [restoreSp, hf]
        rw [hrs, List.nil_append, pushes_run h1 hlen hfr hr.loc hx C n c _ rfl]
        simp only [execL_cons, execI, step, Out.bind_ret, ORel]
        exact ⟨by rw [hr.stack, List.append_nil], hr.mem, hr.glob, by rw [mapM_length hx]; exact hlen⟩
  | .sext .., _, _, _, hfr, _, _, _, _, _ => absurd hfr id
  | .alloca .., _, _, _, hfr, _, _, _, _, _ => absurd hfr id
  | .dataAddr .., _, _, _, hfr, _, _, _, _, _ => absurd hfr id
  | .memcpy .., _, _, _, hfr, _, _, _, _, _ => absurd hfr id
  | .memset .., _, _, _, hfr, _, _, _, _, _ => absurd hfr id
  | .prim .., _, _, _, hfr, _, _, _, _, _ => absurd hfr id
  | .vload .., _, _, _, hfr, _, _, _, _, _ => absurd hfr id
  | .vstore .., _, _, _, hfr, _, _, _, _, _ => absurd hfr id
  | .par .., _, _, _, hfr, _, _, _, _, _ => absurd hfr id
  | .copyBytes .., _, _, _, hfr, _, _, _, _, _ => absurd hfr id
  | .fillBytes .., _, _, _, hfr, _, _, _, _, _ => absurd hfr id
  | .call .., _, _, _, hfr, _, _, _, _, _ => absurd hfr id
  | .halloc .., _, _, _, hfr, _, _, _, _, _ => absurd hfr id
  | .hfree .., _, _, _, hfr, _, _, _, _, _ => absurd hfr id
  | .hrealloc .., _, _, _, hfr, _, _, _, _, _ | .arenaEnter .., _, _, _, hfr, _, _, _, _, _ | .arenaExit .., _, _, _, hfr, _, _, _, _, _ => absurd hfr id

theorem sel_list {E : Env} (hG : Good E) (hf : E.frame = none) (Γ : Src.Ctx) (n : Nat) :
    ∀ (is : List Inst) (labels : List (Option String)) (code : List Instr),
    selList E labels is = .ok code → FragL E is →
    ∀ (G : Nat → Nat) (σ : Src.St) (c : Cfg) (C : Ctx), Rel E G σ c →
      ORel E G labels (Src.execL Γ n is σ) (execL C n code c)
  | [], labels, code, h, _, G, σ, c, C, hr => by
    simp only [selList] at h; simp at h; subst h
    simp only [Src.execL, execL_nil]; exact hr
  | i :: is, labels, code, h, hfr, G, σ, c, C, hr => by
    simp only [selList] at h
    rw [bind_ok] at h; obtain ⟨ci, h1, h⟩ := h
    rw [bind_ok] at h; obtain ⟨cs, h2, h⟩ := h
    simp at h; subst h
    simp only [Src.execL]
    rw [execL_append]
    have hi := sel_inst hG hf Γ n i labels ci h1 hfr.1 G σ c C hr
    cases ho : Src.exec Γ n i σ <;> cases ho' : execL C n ci c <;> rw [ho, ho'] at hi <;>
      simp only [ORel] at hi ⊢ <;> try trivial
    case next.next σ' c' => exact sel_list hG hf Γ n is labels cs h2 hfr.2 G σ' c' C hi
    all_goals (simp only [Out.bind_br, Out.bind_ret, Out.bind_trap, ORel]; first | exact hi | trivial)
end

/-! ## The fragment, as a test the emitter can run -/

def imm64B : Operand → Bool
  | .imm _ k => decide (k < 2 ^ 64)
  | .local _ => true

def idxOkB : Option Operand → Bool
  | some o => immOk o
  | none => true

mutual
def fragIB (E : Env) : Inst → Bool
  | .bin _ op w a b =>
    immOk a && immOk b &&
      ((op == .mulhiU && w == .w64 && imm64B a && imm64B b) ||
       (!(op == .mulhiU) && ((Arith.ibin? op).isSome || (Arith.irel? op).isSome)))
  | .mov _ a => immOk a
  | .not _ w a => immOk a && (w == .w32 || w == .w64)
  | .select _ _ _ a b => immOk a && immOk b
  | .zext _ _ t a => immOk a && !(t == .w128)
  | .load d w a => immOk a.base && idxOkB a.index &&
      (match E.slots.get? d with
       | some (_, t) => !(t == .i32 && w == .w64)
       | none => true)
  | .store w a v => immOk a.base && idxOkB a.index &&
      (match v with
       | .local x => (match E.slots.get? x with
         | some (_, t) => !(t == .i32 && w == .w64)
         | none => true)
       | .imm _ n => decide (n < 2 ^ (holder w).bits))
  | .addr _ a => immOk a.base && idxOkB a.index
  | .assume _ _ => true
  | .trap _ _ => true
  | .br _ => true
  | .brIf _ _ => true
  | .ite _ t e => fragLB E t && fragLB E e
  | .block _ b => fragLB E b
  | .loop _ b => fragLB E b
  | .ret vs => vs.all immOk
  | _ => false

def fragLB (E : Env) : List Inst → Bool
  | [] => true
  | i :: is => fragIB E i && fragLB E is
end

theorem idxOkB_sound {a : Addr} (h : idxOkB a.index = true) :
    ∀ o, a.index = some o → immOk o = true := by
  intro o ho; rw [ho] at h; exact h

mutual
theorem fragIB_sound (E : Env) : ∀ i, fragIB E i = true → FragI E i
  | .bin _ op w a b, h => by
    simp only [fragIB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
      beq_eq_false_iff_ne] at h
    obtain ⟨⟨ha, hb⟩, h⟩ := h
    refine ⟨ha, hb, ?_⟩
    rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨h1, h2⟩
    · left
      refine ⟨?_, h2, ?_, ?_⟩
      · cases op <;> first | rfl | cases h1
      · intro w k hk; subst hk; simpa [imm64B] using h3
      · intro w k hk; subst hk; simpa [imm64B] using h4
    · right
      refine ⟨?_, by simpa using h2⟩
      intro he; subst he; cases h1
  | .mov _ a, h => by simp only [fragIB] at h; exact h
  | .not _ w a, h => by
    simp only [fragIB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h; exact h
  | .select _ _ _ a b, h => by
    simp only [fragIB, Bool.and_eq_true] at h; exact h
  | .zext _ _ t a, h => by
    simp only [fragIB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨h.1, by intro ht; subst ht; exact absurd h.2 (by decide)⟩
  | .load d w a, h => by
    simp only [fragIB, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨h1, idxOkB_sound h2, fun i t hs => ?_⟩
    rw [hs] at h3; simp at h3
    intro ⟨ht, hw⟩; subst ht; subst hw; simp at h3
  | .store w a v, h => by
    simp only [fragIB, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨h1, idxOkB_sound h2, fun x i hv hs => ?_, fun w' n hv => ?_⟩
    · subst hv; simp only at h3; rw [hs] at h3; simp at h3
      intro hw; subst hw; simp at h3
    · subst hv; simpa using h3
  | .addr _ a, h => by
    simp only [fragIB, Bool.and_eq_true] at h
    exact ⟨h.1, idxOkB_sound h.2⟩
  | .assume _ _, _ => trivial
  | .trap _ _, _ => trivial
  | .br _, _ => trivial
  | .brIf _ _, _ => trivial
  | .ite _ t e, h => by
    simp only [fragIB, Bool.and_eq_true] at h
    exact ⟨fragLB_sound E t h.1, fragLB_sound E e h.2⟩
  | .block _ b, h => by
    simp only [fragIB] at h; exact fragLB_sound E b h
  | .loop _ b, h => by
    simp only [fragIB] at h; exact fragLB_sound E b h
  | .ret vs, h => by
    simp only [fragIB, List.all_eq_true] at h; exact h
  | .trunc .., h | .sext .., h | .alloca .., h | .dataAddr .., h
  | .memcpy .., h | .memset .., h | .prim .., h | .vload .., h | .vstore .., h | .par .., h
  | .copyBytes .., h | .fillBytes .., h | .call .., h | .halloc .., h | .hfree .., h
  | .hrealloc .., h | .arenaEnter .., h | .arenaExit .., h => by simp [fragIB] at h

theorem fragLB_sound (E : Env) : ∀ is, fragLB E is = true → FragL E is
  | [], _ => trivial
  | i :: is, h => by
    simp only [fragLB, Bool.and_eq_true] at h
    exact ⟨fragIB_sound E i h.1, fragLB_sound E is h.2⟩
end

end Clever.Backend.WasmDirect.Proof
