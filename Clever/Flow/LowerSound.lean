import Clever.Flow.Lower
import Clever.Flow.CallSem
import Clever.Kernel.CoreSem

/-!
# Clever.Flow.LowerSound — Core → Flow lowering preserves the semantics (scalar fragment)

`Clever/Flow/Lower.lean` lowers typed Core to Flow. Its recursive functions (`scalar`,
`binary`, `stmtLower`, …) form one `partial` block, which Lean cannot unfold; the code each
construct of the scalar fragment emits is in total definitions that block calls
(`Lower.binScheme`, `shortCircuit`, `unaryScheme`, `castScheme`, `iteScheme`,
`letScheme`, `forScheme`). This file proves those schemes against the two reference
semantics:

* the source: `Clever/Kernel/CoreSem.lean` (`CoreSem.evalBin`, `evalCast`, `eval`), whose
  values are Core `Value`s and whose outcomes are a value, a trap, or `err` (not described);
* the target: `Clever/Flow/CallSem.lean` (`CallSem.exec`), which is `FlowSem.exec` (the
  validator's semantics) plus direct calls.

A Core value of a scalar type lives in Flow as a number (`fv`): `uint w n` as `n` in a
`bv w`, `bool b` as `0`/`1` in a `bv 1`. Each theorem says: run the scheme from any lowering
state (not ghost code); it appends code `cs`, allocates only fresh locals (ids from the
state's `locals.size` on) and returns an operand; whenever the operands hold Core values the
scheme's Core operation maps to a result, running `cs` falls through with the result operand
holding that result and every older local unchanged; whenever the Core operation traps,
running `cs` traps, with the reason the trap table of `Lower.lean` gives.

The schemes (`binScheme_sound`, `unaryScheme_sound`, `castScheme_sound`) are theorems about
the code `Lower` runs. The recursion that strings them together cannot be unfolded, so
`Ref.lowerE` restates it, total by fuel, calling the very same schemes (and Lower's own
`stabilize`, `need`, `wOfTy`, `collect`); `lowerE_pure` proves it sound for the pure
fragment (literals, variables, unary and binary operators with every check, `&&`/`||`,
conversions, value and `Unit` `if`). That the real `Lower` agrees with `Ref.lowerE` beyond
calling the same schemes is not proved here.

`lower_ok` extends this to the statement fragment (`FragE`, `FragSs`, `FragS`): `let`,
assignments to `var` slots, expression statements, blocks (with Core's scoping, `restore`),
`if`s whose arms are statement-level expressions, `for` loops (against `CoreSem.loop`) and
direct calls with pure by-value scalar arguments. A call is simulated given `CallOk` at the
callee's fuel: the callee, run in the module, returns what Core's `callFn` returns (or traps
when it traps). `Ref.lowerFn` and `Ref.lowerProg` have no theorem yet.
-/

namespace Clever.Flow.LowerSound

open Clever.Flow Lower CallSem
open Clever.Flow.FlowSem (State opnd Out Res)
open Clever.Core (Ty Width Value)

/-! ## Running the lowering monad -/

theorem run_bind {α β : Type} (k : M α) (f : α → M β) (ctx : Ctx) (s : St) :
    ((k >>= f).run ctx).run s = (match (k.run ctx).run s with
      | .ok (a, s1) => ((f a).run ctx).run s1
      | .error e => .error e) := by
  simp only [ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind]
  cases k ctx s with
  | error e => rfl
  | ok p => rfl

theorem run_pure {α : Type} (a : α) (ctx : Ctx) (s : St) :
    ((pure a : M α).run ctx).run s = .ok (a, s) := rfl

theorem fresh_run (ty : VTy) (name : String) (mu : Bool) (ctx : Ctx) (s : St) :
    ((fresh ty name mu).run ctx).run s =
      .ok (s.locals.size,
        { s with locals := s.locals.push { id := s.locals.size, name, ty, mutable := mu } }) :=
  rfl

theorem emit_run (i : Inst) (ctx : Ctx) (s : St) :
    ((emit i).run ctx).run s = .ok ((), { s with code := s.code.push i }) := rfl

theorem bin_run (op : BinOp) (w : W) (a b : Operand) (name : String) (ctx : Ctx) (s : St) :
    ((bin op w a b name).run ctx).run s =
      .ok (.local s.locals.size, { s with
        locals := s.locals.push (Local.mk s.locals.size name (if op.isComparison then .bv .w1 else .bv w) false none)
        code := s.code.push (.bin s.locals.size op w a b) }) := rfl

theorem trapIf_run (c : Operand) (r : TrapReason) (ctx : Ctx) (s : St) (hg : s.ghost = false) :
    ((trapIf c r).run ctx).run s =
      .ok ((), { s with sites := s.sites.push { pos := s.here.1, text := s.here.2, reason := r }
                        code := s.code.push (.ite c [.trap r s.sites.size] []) }) := by
  simp [trapIf, hg, newSite, emit, bind, ReaderT.bind, StateT.bind, get, getThe,
    MonadStateOf.get, ReaderT.run, StateT.run, set, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, pure, ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift,
    MonadLift.monadLift, StateT.get, StateT.set, Except.bind]

theorem collect_run {α : Type} (k : M α) (ctx : Ctx) (s : St) :
    ((collect k).run ctx).run s = (match (k.run ctx).run { s with code := #[] } with
      | .ok (r, s1) => .ok ((r, s1.code.toList),
          { s1 with code := s.code, cowFacts := s.cowFacts.filter s1.cowFacts.contains })
      | .error e => .error e) := by
  simp only [collect, bind, ReaderT.bind, StateT.bind, get, getThe, MonadStateOf.get,
    ReaderT.run, StateT.run, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift, StateT.get,
    Except.bind]
  cases k ctx { s with code := #[] } with
  | error e => rfl
  | ok p => rfl

theorem w_beq (a b : W) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl

/-- What running a scheme did to the lowering state: appended `cs` to the code, allocated
locals (never fewer), and left the bindings, the slots, the ghost flag and the labels as
they were. -/
structure Grew (s s' : St) (cs : List Inst) : Prop where
  code : s'.code.toList = s.code.toList ++ cs
  size : s.locals.size ≤ s'.locals.size
  vars : s'.vars = s.vars
  varSlots : s'.varSlots = s.varSlots
  ghost : s'.ghost = s.ghost
  labels : s'.labels = s.labels

/-! ## Values and states -/

/-- The Flow value of a scalar Core value: `uint w n ↦ n`, `bool b ↦ 0/1`. -/
def fv : Value → Nat
  | .uint _ n => n
  | .bool b => b.toNat
  | _ => 0

/-- `v` is a value of the scalar type `t` (a `U*` below its bound, or a `Bool`). -/
def VRel : Ty → Value → Prop
  | .uint cw, .uint cw' n => cw' = cw ∧ n < 2 ^ cw.bits
  | .bool, .bool _ => True
  | _, _ => False

/-- `o` is an immediate or a local allocated before `n`. -/
def Below (n : Nat) : Operand → Prop
  | .imm .. => True
  | .local i => @LT.lt Nat instLTNat i n

/-- `σ'` agrees with `σ` on every local allocated before `n`. -/
def Same (n : Nat) (σ σ' : State) : Prop := ∀ i, i < n → σ'.env[i]? = σ.env[i]?

theorem Below.mono {n m : Nat} {o : Operand} (h : Below n o) (hm : n ≤ m) : Below m o := by
  cases o with
  | imm => trivial
  | «local» i => exact Nat.lt_of_lt_of_le h hm

theorem Same.refl (n : Nat) (σ : State) : Same n σ σ := fun _ _ => rfl

theorem Same.trans {n : Nat} {σ1 σ2 σ3 : State} (h1 : Same n σ1 σ2) (h2 : Same n σ2 σ3) :
    Same n σ1 σ3 := fun i hi => (h2 i hi).trans (h1 i hi)

theorem Same.mono {n m : Nat} {σ σ' : State} (h : Same m σ σ') (hm : n ≤ m) : Same n σ σ' :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi hm)

theorem Same.set {n d : Nat} {σ : State} {v : Nat} (h : n ≤ d) : Same n σ (σ.set d v) := by
  intro i hi
  have hne : ¬ d = i := Nat.ne_of_gt (Nat.lt_of_lt_of_le hi h)
  simp only [State.set, Std.TreeMap.getElem?_insert, Nat.compare_eq_eq, hne, ↓reduceIte]

theorem opnd_set_self (σ : State) (d v : Nat) : opnd (σ.set d v) (.local d) = some v := by
  simp [opnd, State.set]

theorem opnd_set_below {σ : State} {d v : Nat} {o : Operand} (h : Below d o) :
    opnd (σ.set d v) o = opnd σ o := by
  cases o with
  | imm => rfl
  | «local» i =>
    have h' : i < d := h
    have hne : ¬ d = i := Nat.ne_of_gt h'
    simp only [opnd, State.set, Std.TreeMap.getElem?_insert, Nat.compare_eq_eq, hne, ↓reduceIte]

theorem opnd_same {n : Nat} {σ σ' : State} {o : Operand} (hb : Below n o) (hs : Same n σ σ') :
    opnd σ' o = opnd σ o := by
  cases o with
  | imm => rfl
  | «local» i => exact hs i hb

/-! ## Running Flow code, one instruction at a time -/

section Steps

variable {call : Oracle} {σ : State} {rest : List Inst} {o : Out}

/-- One step of a straight-line instruction `i` from `σ` to `σ1`. -/
theorem reach_step {i : Inst} {σ1 : State}
    (he : ∀ n, exec call (n + 1) (i :: rest) σ = exec call n rest σ1)
    (h : Reach call rest σ1 o) : Reach call (i :: rest) σ o := by
  obtain ⟨n, hn, ho⟩ := h
  exact ⟨n + 1, by rw [he, hn], ho⟩

theorem reach_bin {d : LocalId} {op : BinOp} {w : W} {a b : Operand} {x y : Nat}
    (ha : opnd σ a = some x) (hb : opnd σ b = some y)
    (h : Reach call rest (σ.set d (Interp.binNat op w x y)) o) :
    Reach call (.bin d op w a b :: rest) σ o :=
  reach_step (fun n => by simp only [exec, ha, hb]) h

theorem reach_not {d : LocalId} {w : W} {a : Operand} {x : Nat} (ha : opnd σ a = some x)
    (h : Reach call rest (σ.set d (Interp.notNat w x)) o) : Reach call (.not d w a :: rest) σ o :=
  reach_step (fun n => by simp only [exec, ha]) h

theorem reach_zext {d : LocalId} {f t : W} {a : Operand} {x : Nat} (ha : opnd σ a = some x)
    (h : Reach call rest (σ.set d x) o) : Reach call (.zext d f t a :: rest) σ o :=
  reach_step (fun n => by simp only [exec, ha]) h

theorem reach_trunc {d : LocalId} {f t : W} {a : Operand} {x : Nat} (ha : opnd σ a = some x)
    (h : Reach call rest (σ.set d (FlowSem.truncNat t x)) o) :
    Reach call (.trunc d f t a :: rest) σ o :=
  reach_step (fun n => by simp only [exec, ha]) h

theorem reach_mov {d : LocalId} {a : Operand} {x : Nat} (ha : opnd σ a = some x)
    (h : Reach call rest (σ.set d x) o) : Reach call (.mov d a :: rest) σ o :=
  reach_step (fun n => by simp only [exec, ha]) h

theorem reach_trap {r : TrapReason} {k : Nat} : Reach call (.trap r k :: rest) σ (.trap r σ) :=
  ⟨1, by simp [exec], by simp⟩

theorem reach_br {l : String} : Reach call (.br l :: rest) σ (.br l σ) :=
  ⟨1, by simp [exec], by simp⟩

theorem exec_ite_eq {c : Operand} {t e : List Inst} {v : Nat} (hc : opnd σ c = some v)
    (n : Nat) : exec call (n + 1) (.ite c t e :: rest) σ =
      thenK call n rest (exec call n (if v ≠ 0 then t else e) σ) := by
  simp only [exec, hc]
  cases exec call n (if v ≠ 0 then t else e) σ <;> rfl

/-- A branch: the arm its condition picks, then the rest. -/
theorem reach_ite {c : Operand} {t e : List Inst} {v : Nat} (hc : opnd σ c = some v)
    (h : Reach call ((if v ≠ 0 then t else e) ++ rest) σ o) :
    Reach call (.ite c t e :: rest) σ o := by
  obtain ⟨r, ⟨N, hN, hr⟩, hk⟩ := reach_append.1 h
  rcases hk with ⟨σ', rfl, M, hM, ho⟩ | ⟨hs, rfl⟩
  · refine ⟨N + M + 1, ?_, ho⟩
    rw [exec_ite_eq hc, exec_mono (OLe.refl call) N M _ _ (by rw [hN]; exact hr), hN]
    simp only [thenK]
    rw [Nat.add_comm, exec_mono (OLe.refl call) M N _ _ (by rw [hM]; exact ho), hM]
  · refine ⟨N + 1, ?_, hr⟩
    rw [exec_ite_eq hc, hN]
    cases r <;> simp_all [thenK, Stops]

theorem reach_brIf_no {c : Operand} {l : String} (hc : opnd σ c = some 0)
    (h : Reach call rest σ o) : Reach call (.brIf c l :: rest) σ o :=
  reach_step (fun n => by simp [exec, hc]) h

theorem reach_brIf_yes {c : Operand} {l : String} {v : Nat} (hc : opnd σ c = some v)
    (hv : v ≠ 0) : Reach call (.brIf c l :: rest) σ (.br l σ) :=
  ⟨1, by simp [exec, hc, hv], by simp⟩

/-- A check `ite c [trap r k] []` that does not fire. -/
theorem reach_check_pass {c : Operand} {r : TrapReason} {k : Nat} (hc : opnd σ c = some 0)
    (h : Reach call rest σ o) : Reach call (.ite c [.trap r k] [] :: rest) σ o :=
  reach_ite hc (by simpa using h)

/-- A check that fires. -/
theorem reach_check_fire {c : Operand} {r : TrapReason} {k : Nat} {v : Nat}
    (hc : opnd σ c = some v) (hv : v ≠ 0) :
    Reach call (.ite c [.trap r k] [] :: rest) σ (.trap r σ) :=
  reach_ite hc (by simpa [hv] using (reach_trap : Reach call (.trap r k :: rest) σ _))

end Steps

/-! ## The operators -/

theorem wOf_bits (cw : Width) : (wOf cw).bits = cw.bits := by cases cw <;> rfl

theorem wOf_modulus (cw : Width) : (wOf cw).modulus = 2 ^ cw.bits := by
  cases cw <;> rfl

/-- The operators `CoreSem.evalBin` describes: the unsigned and Boolean ones (the signed
ones are `err` there, `&&`/`||` short-circuit and have their own scheme). -/
def uOp : Core.BinOp → Bool
  | .addChecked | .subChecked | .mulChecked | .addWrap | .subWrap | .mulWrap
  | .udivChecked | .uremChecked | .udivNZ | .uremNZ | .band | .bor | .bxor
  | .shlChecked | .lshrChecked | .shlInRange | .lshrInRange
  | .eq | .ne | .ult | .ule | .ugt | .uge => true
  | _ => false

/-- The reason a check of `op` traps with (`Lower.lean`, *Checks*). -/
def trapOf : Core.BinOp → TrapReason
  | .udivChecked | .uremChecked => .divByZero
  | .shlChecked | .lshrChecked => .badShift
  | _ => .overflow

/-- The Flow operator of an operator whose scheme is one instruction. -/
def flowOp : Core.BinOp → Option BinOp
  | .addWrap => some .add | .subWrap => some .sub | .mulWrap => some .mul
  | .udivNZ => some .udiv | .uremNZ => some .urem
  | .band => some .and | .bor => some .or | .bxor => some .xor
  | .shlInRange => some .shl | .lshrInRange => some .lshr
  | .eq => some .eq | .ne => some .ne | .ult => some .ult | .ule => some .ule
  | .ugt => some .ugt | .uge => some .uge
  | _ => none

theorem binScheme_one (op : Core.BinOp) (op' : BinOp) (h : flowOp op = some op') (w : W)
    (lv rv : Operand) : binScheme op w lv rv = bin op' w lv rv := by
  cases op <;> simp [flowOp] at h <;> subst h <;> rfl

theorem width_bne_self (w : Width) : (w != w) = false := by cases w <;> rfl

theorem toNat_beq (x y : Nat) : (x == y).toNat = (decide (x = y)).toNat := by
  by_cases h : x = y <;> simp [h]

theorem toNat_bne (x y : Nat) : (x != y).toNat = (decide (x ≠ y)).toNat := by
  by_cases h : x = y <;> simp [h]

/-- A one-instruction operator computes what `evalBin` computes. -/
theorem one_val (op : Core.BinOp) (op' : BinOp) (h : flowOp op = some op') (t : Ty) (w : W)
    (ht : scalarW? t = some w) (a b v : Value) (ha : VRel t a) (hb : VRel t b)
    (he : Kernel.CoreSem.evalBin op a b = .ok v) :
    Interp.binNat op' w (fv a) (fv b) = fv v := by
  cases t with
  | uint cw =>
    simp only [scalarW?, Option.some.injEq] at ht; subst ht
    cases a with
    | uint ca x =>
      cases b with
      | uint cb y =>
        have hm := wOf_modulus cw
        have hk := wOf_bits cw
        obtain ⟨h1, hx⟩ := ha
        obtain ⟨h2, hy⟩ := hb
        subst h1 h2
        cases op <;> simp [flowOp] at h <;> subst h <;>
          simp only [Kernel.CoreSem.evalBin, width_bne_self, Bool.false_eq_true,
            ↓reduceIte] at he
        all_goals
          (repeat' split at he) <;> cases he <;>
          simp only [fv, Interp.binNat, hm, hk, toNat_beq, toNat_bne] <;>
          (repeat' split) <;>
          first | rfl | omega | simp_all | (rw [Nat.mod_eq_of_lt hy]; congr 1; omega)
      | _ => simp [VRel] at hb
    | _ => simp [VRel] at ha
  | bool =>
    simp only [scalarW?, Option.some.injEq] at ht; subst ht
    cases a with
    | bool x =>
      cases b with
      | bool y =>
        cases op <;> simp [flowOp] at h <;> subst h <;>
          simp only [Kernel.CoreSem.evalBin] at he <;> cases he <;>
          cases x <;> cases y <;> rfl
      | _ => simp [VRel] at hb
    | _ => simp [VRel] at ha
  | _ => simp [VRel] at ha

theorem one_noTrap (op : Core.BinOp) (op' : BinOp) (h : flowOp op = some op') (a b : Value) :
    Kernel.CoreSem.evalBin op a b ≠ .trap := by
  intro he
  cases op <;> simp [flowOp] at h <;> cases a <;> cases b <;>
    simp only [Kernel.CoreSem.evalBin] at he <;> (repeat' split at he) <;> simp at he

/-- The scheme of `op` on operands of type `t` (`Bool` or `U*`, Flow width `w`). -/
def SchemeOk (op : Core.BinOp) (t : Ty) (lv rv res : Operand) (n : Nat) (cs : List Inst) : Prop :=
  ∀ (call : Oracle) (σ : State) (a b : Value), VRel t a → VRel t b →
    Below n lv → Below n rv → opnd σ lv = some (fv a) → opnd σ rv = some (fv b) →
    (∀ v, Kernel.CoreSem.evalBin op a b = .ok v →
      ∃ σ', Reach call cs σ (.next σ') ∧ opnd σ' res = some (fv v) ∧ Same n σ σ') ∧
    (Kernel.CoreSem.evalBin op a b = .trap → ∃ σ', Reach call cs σ (.trap (trapOf op) σ'))

theorem runs_of {α : Type} {k : M α} {ctx : Ctx} {s : St} {P : α → St → Prop} (r : α × St)
    (hr : (k.run ctx).run s = .ok r) (hp : P r.1 r.2) :
    ∃ a s', (k.run ctx).run s = .ok (a, s') ∧ P a s' := ⟨r.1, r.2, hr, hp⟩

/-- The operands of a `U*` operator: values of one width, below its bound. -/
theorem uint_args {t : Ty} {w : W} (ht : scalarW? t = some w) {a b : Value} (ha : VRel t a)
    (hb : VRel t b) :
    (∃ cw x y, t = .uint cw ∧ w = wOf cw ∧ a = .uint cw x ∧ b = .uint cw y ∧
      x < (wOf cw).modulus ∧ y < (wOf cw).modulus) ∨
    (∃ x y, t = .bool ∧ w = .w1 ∧ a = .bool x ∧ b = .bool y) := by
  cases t with
  | uint cw =>
    simp only [scalarW?, Option.some.injEq] at ht
    cases a <;> cases b <;> simp only [VRel] at ha hb
    obtain ⟨rfl, hx⟩ := ha; obtain ⟨rfl, hy⟩ := hb
    exact Or.inl ⟨_, _, _, rfl, ht.symm, rfl, rfl, by rw [wOf_modulus]; exact hx,
      by rw [wOf_modulus]; exact hy⟩
  | bool =>
    simp only [scalarW?, Option.some.injEq] at ht
    cases a <;> cases b <;> simp only [VRel] at ha hb
    exact Or.inr ⟨_, _, rfl, ht.symm, rfl, rfl⟩
  | _ => simp [VRel] at ha

theorem toNat_decide_eq_zero (p : Prop) [Decidable p] : (decide p).toNat = 0 ↔ ¬ p := by
  by_cases h : p <;> simp [h]

theorem toNat_decide_ne_zero (p : Prop) [Decidable p] : (decide p).toNat ≠ 0 ↔ p := by
  by_cases h : p <;> simp [h]

/-- `x + y` checked: the sum, and the carry test `s <u x`. -/
theorem addChecked_ok (call : Oracle) (σ : State) (n k : Nat) (w : W) (lv rv : Operand) (x y : Nat)
    (_hx : x < w.modulus) (_hy : y < w.modulus) (hs : x + y < w.modulus)
    (hl : Below n lv) (ea : opnd σ lv = some x) (eb : opnd σ rv = some y) :
    ∃ σ', Reach call [.bin n .add w lv rv, .bin (n + 1) .ult w (.local n) lv,
        .ite (.local (n + 1)) [.trap .overflow k] []] σ (.next σ') ∧
      opnd σ' (.local n) = some (x + y) ∧ Same n σ σ' := by
  have hc : Interp.binNat .ult w (Interp.binNat .add w x y) x = 0 := by
    simp only [Interp.binNat, Nat.mod_eq_of_lt hs]
    rw [toNat_decide_eq_zero]; omega
  refine ⟨_, reach_bin ea eb (reach_bin (opnd_set_self _ _ _) (by rw [opnd_set_below hl]; exact ea)
    (reach_check_pass (by rw [opnd_set_self, hc]) reach_nil)), ?_, ?_⟩
  · rw [opnd_set_below (show Below (n + 1) (.local n) from Nat.lt_succ_self n), opnd_set_self,
      Interp.binNat, Nat.mod_eq_of_lt hs]
  · exact (Same.set (Nat.le_refl n)).trans (Same.set (Nat.le_succ n))

theorem addChecked_trap (call : Oracle) (σ : State) (n k : Nat) (w : W) (lv rv : Operand)
    (x y : Nat) (hx : x < w.modulus) (hy : y < w.modulus) (hs : ¬ x + y < w.modulus)
    (hl : Below n lv) (ea : opnd σ lv = some x) (eb : opnd σ rv = some y) :
    ∃ σ', Reach call [.bin n .add w lv rv, .bin (n + 1) .ult w (.local n) lv,
        .ite (.local (n + 1)) [.trap .overflow k] []] σ (.trap .overflow σ') := by
  have hc : Interp.binNat .ult w (Interp.binNat .add w x y) x ≠ 0 := by
    apply (toNat_decide_ne_zero _).2
    show (x + y) % w.modulus < x
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  exact ⟨_, reach_bin ea eb (reach_bin (opnd_set_self _ _ _) (by rw [opnd_set_below hl]; exact ea)
    (reach_check_fire (opnd_set_self _ _ _) hc))⟩

theorem subChecked_ok (call : Oracle) (σ : State) (n k : Nat) (w : W) (lv rv : Operand) (x y : Nat)
    (hx : x < w.modulus) (hy : y < w.modulus) (hs : y ≤ x) (hl : Below n lv) (hr : Below n rv)
    (ea : opnd σ lv = some x) (eb : opnd σ rv = some y) :
    ∃ σ', Reach call [.bin n .ult w lv rv, .ite (.local n) [.trap .overflow k] [],
        .bin (n + 1) .sub w lv rv] σ (.next σ') ∧
      opnd σ' (.local (n + 1)) = some (x - y) ∧ Same n σ σ' := by
  have hc : Interp.binNat .ult w x y = 0 := by
    apply (toNat_decide_eq_zero _).2; omega
  refine ⟨_, reach_bin ea eb (reach_check_pass (by rw [opnd_set_self, hc])
    (reach_bin (by rw [opnd_set_below hl]; exact ea) (by rw [opnd_set_below hr]; exact eb)
      reach_nil)), ?_, ?_⟩
  · rw [opnd_set_self]; simp only [Interp.binNat, Nat.mod_eq_of_lt hy]
    rw [show x + (w.modulus - y) = (x - y) + w.modulus by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · exact (Same.set (Nat.le_refl n)).trans (Same.set (Nat.le_succ n))

theorem subChecked_trap (call : Oracle) (σ : State) (n k : Nat) (w : W) (lv rv : Operand)
    (x y : Nat) (hs : ¬ y ≤ x) (ea : opnd σ lv = some x) (eb : opnd σ rv = some y) :
    ∃ σ', Reach call [.bin n .ult w lv rv, .ite (.local n) [.trap .overflow k] [],
        .bin (n + 1) .sub w lv rv] σ (.trap .overflow σ') := by
  have hc : Interp.binNat .ult w x y ≠ 0 := by
    apply (toNat_decide_ne_zero _).2; omega
  exact ⟨_, reach_bin ea eb (reach_check_fire (opnd_set_self _ _ _) hc)⟩

theorem mul_div_lt (m x y : Nat) (hx : x < m) (hy : y < m) : x * y / m < m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · omega
  · exact (Nat.div_lt_iff_lt_mul hm).2 (Nat.mul_lt_mul_of_lt_of_lt hx hy)

theorem mulChecked_ok (call : Oracle) (σ : State) (n k : Nat) (w : W) (lv rv : Operand)
    (x y : Nat) (_hx : x < w.modulus) (_hy : y < w.modulus) (hs : x * y < w.modulus)
    (hl : Below n lv) (hr : Below n rv) (ea : opnd σ lv = some x) (eb : opnd σ rv = some y) :
    ∃ σ', Reach call [.bin n .mulhiU w lv rv, .bin (n + 1) .ne w (.local n) (.imm w 0),
        .ite (.local (n + 1)) [.trap .overflow k] [], .bin (n + 1 + 1) .mul w lv rv] σ (.next σ') ∧
      opnd σ' (.local (n + 1 + 1)) = some (x * y) ∧ Same n σ σ' := by
  have hc : Interp.binNat .ne w (Interp.binNat .mulhiU w x y) 0 = 0 := by
    apply (toNat_decide_eq_zero _).2
    show ¬ (x * y / w.modulus % w.modulus ≠ 0)
    rw [Nat.div_eq_of_lt hs]; simp
  have hb2 : Below (n + 1) lv := hl.mono (Nat.le_succ n)
  have hr2 : Below (n + 1) rv := hr.mono (Nat.le_succ n)
  refine ⟨_, reach_bin ea eb (reach_bin (opnd_set_self _ _ _) rfl
    (reach_check_pass (by rw [opnd_set_self, hc])
      (reach_bin (by rw [opnd_set_below hb2, opnd_set_below hl]; exact ea)
        (by rw [opnd_set_below hr2, opnd_set_below hr]; exact eb) reach_nil))), ?_, ?_⟩
  · rw [opnd_set_self]; simp only [Interp.binNat, Nat.mod_eq_of_lt hs]
  · exact ((Same.set (Nat.le_refl n)).trans (Same.set (Nat.le_succ n))).trans
      (Same.set (by omega))

theorem mulChecked_trap (call : Oracle) (σ : State) (n k : Nat) (w : W) (lv rv : Operand)
    (x y : Nat) (hx : x < w.modulus) (hy : y < w.modulus) (hs : ¬ x * y < w.modulus)
    (ea : opnd σ lv = some x) (eb : opnd σ rv = some y) :
    ∃ σ', Reach call [.bin n .mulhiU w lv rv, .bin (n + 1) .ne w (.local n) (.imm w 0),
        .ite (.local (n + 1)) [.trap .overflow k] [], .bin (n + 1 + 1) .mul w lv rv] σ
        (.trap .overflow σ') := by
  have hc : Interp.binNat .ne w (Interp.binNat .mulhiU w x y) 0 ≠ 0 := by
    apply (toNat_decide_ne_zero _).2
    show x * y / w.modulus % w.modulus ≠ 0
    rw [Nat.mod_eq_of_lt (mul_div_lt _ _ _ hx hy)]
    intro h0
    have hpos : 0 < w.modulus := by omega
    have := (Nat.div_eq_zero_iff_lt hpos).1 h0
    omega
  exact ⟨_, reach_bin ea eb (reach_bin (opnd_set_self _ _ _) rfl
    (reach_check_fire (opnd_set_self _ _ _) hc))⟩

/-- The `U128` product check: `q = p / x` must give back `y`. -/
theorem mul_div_check (m x y : Nat) (hx : 0 < x) (hy : y < m) :
    (x * y % m) / x = y ↔ x * y < m := by
  constructor
  · intro h
    by_cases hc : x * y < m
    · exact hc
    · exfalso
      have hlt : x * y % m < x * y := by
        have := Nat.mod_lt (x * y) (show 0 < m by omega)
        omega
      have : x * y % m / x < y := by
        rw [Nat.div_lt_iff_lt_mul hx, Nat.mul_comm y x]; exact hlt
      omega
  · intro h
    rw [Nat.mod_eq_of_lt h, Nat.mul_div_cancel_left _ hx]

/-- A check on `(ca, cb)` (`d := ca cop cb`, trap `r` if nonzero), then `lv op rv`: the shape
of the division and shift schemes. When the check passes. -/
theorem check_op_ok (call : Oracle) (σ : State) (n k : Nat) (w : W) (cop op : BinOp) (r : TrapReason)
    (ca cb lv rv : Operand) (cx cy x y : Nat) (hl : Below n lv) (hr : Below n rv)
    (eca : opnd σ ca = some cx) (ecb : opnd σ cb = some cy)
    (ea : opnd σ lv = some x) (eb : opnd σ rv = some y) (hc : Interp.binNat cop w cx cy = 0) :
    ∃ σ', Reach call [.bin n cop w ca cb, .ite (.local n) [.trap r k] [], .bin (n + 1) op w lv rv] σ
        (.next σ') ∧ opnd σ' (.local (n + 1)) = some (Interp.binNat op w x y) ∧ Same n σ σ' := by
  refine ⟨_, reach_bin eca ecb (reach_check_pass (by rw [opnd_set_self, hc])
    (reach_bin (by rw [opnd_set_below hl]; exact ea) (by rw [opnd_set_below hr]; exact eb)
      reach_nil)), by rw [opnd_set_self], ?_⟩
  exact (Same.set (Nat.le_refl n)).trans (Same.set (Nat.le_succ n))

theorem check_op_ok' (call : Oracle) (σ : State) (n k : Nat) (w : W) (cop op : BinOp)
    (r : TrapReason) (ca cb lv rv : Operand) (cx cy x y z : Nat) (hl : Below n lv) (hr : Below n rv)
    (eca : opnd σ ca = some cx) (ecb : opnd σ cb = some cy)
    (ea : opnd σ lv = some x) (eb : opnd σ rv = some y) (hc : Interp.binNat cop w cx cy = 0)
    (hz : Interp.binNat op w x y = z) :
    ∃ σ', Reach call [.bin n cop w ca cb, .ite (.local n) [.trap r k] [], .bin (n + 1) op w lv rv] σ
        (.next σ') ∧ opnd σ' (.local (n + 1)) = some z ∧ Same n σ σ' := by
  rw [← hz]; exact check_op_ok call σ n k w cop op r ca cb lv rv cx cy x y hl hr eca ecb ea eb hc

/-- The same when the check fires. -/
theorem check_op_trap (call : Oracle) (σ : State) (n k : Nat) (w : W) (cop op : BinOp)
    (r : TrapReason) (ca cb lv rv : Operand) (cx cy : Nat)
    (eca : opnd σ ca = some cx) (ecb : opnd σ cb = some cy) (hc : Interp.binNat cop w cx cy ≠ 0) :
    ∃ σ', Reach call [.bin n cop w ca cb, .ite (.local n) [.trap r k] [], .bin (n + 1) op w lv rv] σ
        (.trap r σ') :=
  ⟨_, reach_bin eca ecb (reach_check_fire (opnd_set_self _ _ _) hc)⟩

/-- The `U128` product: `p = x * y`, and if `x ≠ 0` the check `p / x = y`. -/
theorem mul128_ok (call : Oracle) (σ : State) (n k : Nat) (w : W) (lv rv : Operand) (x y : Nat)
    (_hy : y < w.modulus) (hs : x * y < w.modulus) (hl : Below n lv) (hr : Below n rv)
    (ea : opnd σ lv = some x) (eb : opnd σ rv = some y) :
    ∃ σ', Reach call [.bin n .mul w lv rv, .bin (n + 1) .ne w lv (.imm w 0),
        .ite (.local (n + 1)) [.bin (n + 1 + 1) .udiv w (.local n) lv,
          .bin (n + 1 + 1 + 1) .ne w (.local (n + 1 + 1)) rv, .ite (.local (n + 1 + 1 + 1)) [.trap .overflow k] []] []]
        σ (.next σ') ∧ opnd σ' (.local n) = some (x * y) ∧ Same n σ σ' := by
  have hp : Interp.binNat .mul w x y = x * y := Nat.mod_eq_of_lt hs
  have hl1 : Below (n + 1) lv := hl.mono (Nat.le_succ n)
  have hr1 : Below (n + 1) rv := hr.mono (Nat.le_succ n)
  have e1 : opnd ((σ.set n (Interp.binNat .mul w x y)).set (n + 1)
      (Interp.binNat .ne w x 0)) (.local n) = some (x * y) := by
    rw [opnd_set_below (show Below (n + 1) (.local n) from Nat.lt_succ_self n), opnd_set_self, hp]
  have s1 : Same n σ ((σ.set n (Interp.binNat .mul w x y)).set (n + 1) (Interp.binNat .ne w x 0)) :=
    (Same.set (Nat.le_refl n)).trans (Same.set (Nat.le_succ n))
  by_cases hx0 : x = 0
  · subst hx0
    have hz : Interp.binNat .ne w 0 0 = 0 := (toNat_decide_eq_zero _).2 (by simp)
    refine ⟨_, reach_bin ea eb (reach_bin (by rw [opnd_set_below hl]; exact ea) rfl
      (reach_ite (by rw [opnd_set_self]) (by simp only [hz]; exact reach_nil))), ?_, s1⟩
    rw [hz] at e1; exact e1
  · have hnz : Interp.binNat .ne w x 0 ≠ 0 := (toNat_decide_ne_zero _).2 hx0
    have hq : Interp.binNat .udiv w (x * y) x = y := by
      simp only [Interp.binNat, hx0, ↓reduceIte]; exact Nat.mul_div_cancel_left _ (by omega)
    have hc : Interp.binNat .ne w y y = 0 := (toNat_decide_eq_zero _).2 (by simp)
    have eb3 : opnd (((σ.set n (Interp.binNat .mul w x y)).set (n + 1)
        (Interp.binNat .ne w x 0)).set (n + 1 + 1) (Interp.binNat .udiv w (x * y) x)) rv = some y := by
      rw [opnd_set_below (hr.mono (by omega)), opnd_set_below hr1, opnd_set_below hr]; exact eb
    exact ⟨_, reach_bin ea eb (reach_bin (by rw [opnd_set_below hl]; exact ea) rfl
      (reach_ite (by rw [opnd_set_self]) (by
        rw [ite_eq_left hnz, List.append_nil]
        exact reach_bin e1 (by rw [opnd_set_below hl1, opnd_set_below hl]; exact ea)
          (reach_bin (by rw [opnd_set_self, hq]) eb3
            (reach_check_pass (by rw [opnd_set_self, hc]) reach_nil))))),
      by rw [opnd_set_below (show Below (n + 1 + 1 + 1) (.local n) from by simp [Below]; omega),
        opnd_set_below (show Below (n + 1 + 1) (.local n) from by simp [Below]; omega), e1],
      (s1.trans (Same.set (by omega))).trans (Same.set (by omega))⟩

theorem mul128_trap (call : Oracle) (σ : State) (n k : Nat) (w : W) (lv rv : Operand) (x y : Nat)
    (hy : y < w.modulus) (hs : ¬ x * y < w.modulus) (hl : Below n lv) (hr : Below n rv)
    (ea : opnd σ lv = some x) (eb : opnd σ rv = some y) :
    ∃ σ', Reach call [.bin n .mul w lv rv, .bin (n + 1) .ne w lv (.imm w 0),
        .ite (.local (n + 1)) [.bin (n + 1 + 1) .udiv w (.local n) lv,
          .bin (n + 1 + 1 + 1) .ne w (.local (n + 1 + 1)) rv, .ite (.local (n + 1 + 1 + 1)) [.trap .overflow k] []] []]
        σ (.trap .overflow σ') := by
  have hx0 : x ≠ 0 := by intro h; subst h; simp at hs; omega
  have hl1 : Below (n + 1) lv := hl.mono (Nat.le_succ n)
  have hr1 : Below (n + 1) rv := hr.mono (Nat.le_succ n)
  have hnz : Interp.binNat .ne w x 0 ≠ 0 := (toNat_decide_ne_zero _).2 hx0
  have hq : Interp.binNat .udiv w (Interp.binNat .mul w x y) x ≠ y := by
    simp only [Interp.binNat, hx0, ↓reduceIte]
    intro h; exact hs ((mul_div_check _ _ _ (by omega) hy).1 h)
  have hc : Interp.binNat .ne w (Interp.binNat .udiv w (Interp.binNat .mul w x y) x) y ≠ 0 :=
    (toNat_decide_ne_zero _).2 hq
  have eb3 : opnd ((((σ.set n (Interp.binNat .mul w x y)).set (n + 1)
      (Interp.binNat .ne w x 0)).set (n + 1 + 1)
      (Interp.binNat .udiv w (Interp.binNat .mul w x y) x))) rv = some y := by
    rw [opnd_set_below (hr.mono (by omega)), opnd_set_below hr1, opnd_set_below hr]; exact eb
  exact ⟨_, reach_bin ea eb (reach_bin (by rw [opnd_set_below hl]; exact ea) rfl
    (reach_ite (by rw [opnd_set_self]) (by
      rw [ite_eq_left hnz, List.append_nil]
      exact reach_bin (by rw [opnd_set_below (show Below (n + 1) (.local n) from
          Nat.lt_succ_self n), opnd_set_self]) (by rw [opnd_set_below hl1, opnd_set_below hl]; exact ea)
        (reach_bin (opnd_set_self _ _ _) eb3 (reach_check_fire (opnd_set_self _ _ _) hc)))))⟩

theorem runs_of_some {α : Type} {k : M (Option α)} {ctx : Ctx} {s : St} {P : α → St → Prop}
    (r : α × St) (hr : (k.run ctx).run s = .ok (some r.1, r.2)) (hp : P r.1 r.2) :
    ∃ a s', (k.run ctx).run s = .ok (some a, s') ∧ P a s' := ⟨r.1, r.2, hr, hp⟩

/-- `binScheme` is sound for every operator `CoreSem` describes. -/
theorem binScheme_sound (op : Core.BinOp) (hop : uOp op = true) (t : Ty) (w : W)
    (ht : scalarW? t = some w) (lv rv : Operand) (ctx : Ctx) (s : St) (hg : s.ghost = false) :
    ∃ res s', ((binScheme op w lv rv).run ctx).run s = .ok (res, s') ∧ ∃ cs, Grew s s' cs ∧
      Below s'.locals.size res ∧ SchemeOk op t lv rv res s.locals.size cs := by
  by_cases h1 : ∃ op', flowOp op = some op'
  · obtain ⟨op', h1⟩ := h1
    rw [binScheme_one op op' h1]
    refine runs_of _ (bin_run _ _ _ _ _ _ _) ?_
    refine ⟨[.bin s.locals.size op' w lv rv], ⟨by simp, by simp, rfl, rfl, rfl, rfl⟩,
      by simp [Below], ?_⟩
    intro call σ a b ha hb hl hr ea eb
    exact ⟨fun v he => ⟨_, reach_bin ea eb reach_nil,
        by rw [opnd_set_self, one_val op op' h1 t w ht a b v ha hb he], Same.set (Nat.le_refl _)⟩,
      fun he => absurd he (one_noTrap op op' h1 a b)⟩
  · cases op <;> simp [uOp] at hop <;> simp [flowOp] at h1
    case addChecked =>
      refine runs_of _ (by simp only [binScheme, run_bind, bin_run, run_pure, trapIf_run, hg]; rfl) ?_
      simp only [Array.size_push]
      refine ⟨_, ⟨by simp only [Array.toList_push, List.append_assoc, List.cons_append,
        List.nil_append]; rfl, by simp only [Array.size_push]; omega, rfl, rfl,
        by simp [hg], rfl⟩, by simp only [Below]; omega, ?_⟩
      intro call σ a b ha hb hl hr ea eb
      rcases uint_args ht ha hb with ⟨cw, x, y, rfl, rfl, rfl, rfl, hx, hy⟩ | ⟨x, y, rfl, rfl, rfl, rfl⟩
      · rw [wOf_modulus] at hx hy
        simp only [Kernel.CoreSem.evalBin, width_bne_self, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro v he
          split at he
          · cases he
            obtain ⟨σ', h1, h2, h3⟩ := addChecked_ok call σ s.locals.size s.sites.size (wOf cw) lv rv x y
              (by rw [wOf_modulus]; exact hx) (by rw [wOf_modulus]; exact hy)
              (by rw [wOf_modulus]; assumption) hl ea eb
            exact ⟨σ', h1, h2, h3⟩
          · cases he
        · intro he
          split at he
          · cases he
          · exact addChecked_trap call σ s.locals.size s.sites.size (wOf cw) lv rv x y
              (by rw [wOf_modulus]; exact hx) (by rw [wOf_modulus]; exact hy)
              (by rw [wOf_modulus]; assumption) hl ea eb
      · simp [Kernel.CoreSem.evalBin]
    case subChecked =>
      refine runs_of _ (by simp only [binScheme, run_bind, bin_run, trapIf_run, hg]; rfl) ?_
      simp only [Array.size_push]
      refine ⟨_, ⟨by simp only [Array.toList_push, List.append_assoc, List.cons_append,
        List.nil_append]; rfl, by simp only [Array.size_push]; omega, rfl, rfl,
        by simp [hg], rfl⟩, by simp only [Below]; omega, ?_⟩
      intro call σ a b ha hb hl hr ea eb
      rcases uint_args ht ha hb with ⟨cw, x, y, rfl, rfl, rfl, rfl, hx, hy⟩ | ⟨x, y, rfl, rfl, rfl, rfl⟩
      · simp only [Kernel.CoreSem.evalBin, width_bne_self, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro v he
          split at he
          · cases he
            exact subChecked_ok call σ s.locals.size s.sites.size (wOf cw) lv rv x y hx hy
              (by assumption) hl hr ea eb
          · cases he
        · intro he
          split at he
          · cases he
          · exact subChecked_trap call σ s.locals.size s.sites.size (wOf cw) lv rv x y
              (by assumption) ea eb
      · simp [Kernel.CoreSem.evalBin]
    case mulChecked =>
      by_cases hw : w = .w128
      · subst hw
        refine runs_of _ (by
          simp only [binScheme, run_bind, bin_run, run_pure, trapIf_run, hg, collect_run, emit_run,
            show (W.w128 == W.w128) = true from rfl, ↓reduceIte]; rfl) ?_
        simp only [Array.size_push]
        refine ⟨_, ⟨by simp only [Array.toList_push, List.append_assoc, List.cons_append,
          List.nil_append]; rfl,
          by simp only [Array.size_push]; omega, rfl, rfl, by simp [hg], rfl⟩,
          by simp only [Below]; omega, ?_⟩
        intro call σ a b ha hb hl hr ea eb
        rcases uint_args ht ha hb with ⟨cw, x, y, rfl, hw, rfl, rfl, hx, hy⟩ | ⟨x, y, rfl, hw, rfl, rfl⟩
        · have hc : cw = .w128 := by cases cw <;> first | rfl | cases hw
          subst hc
          simp only [Kernel.CoreSem.evalBin, width_bne_self, Bool.false_eq_true, ↓reduceIte]
          rw [← wOf_modulus] at *
          constructor
          · intro v he
            split at he
            · cases he
              exact mul128_ok call σ s.locals.size s.sites.size _ lv rv x y hy (by assumption)
                hl hr ea eb
            · cases he
          · intro he
            split at he
            · cases he
            · exact mul128_trap call σ s.locals.size s.sites.size _ lv rv x y hy (by assumption)
                hl hr ea eb
        · cases hw
      · refine runs_of _ (by
          simp only [binScheme, run_bind, bin_run, trapIf_run, hg, w_beq, hw,
            decide_false, Bool.false_eq_true, ↓reduceIte]; rfl) ?_
        simp only [Array.size_push]
        refine ⟨_, ⟨by simp only [Array.toList_push, List.append_assoc, List.cons_append,
          List.nil_append]; rfl, by simp only [Array.size_push]; omega, rfl, rfl,
          by simp [hg], rfl⟩, by simp only [Below]; omega, ?_⟩
        intro call σ a b ha hb hl hr ea eb
        rcases uint_args ht ha hb with ⟨cw, x, y, rfl, rfl, rfl, rfl, hx, hy⟩ | ⟨x, y, rfl, rfl, rfl, rfl⟩
        · simp only [Kernel.CoreSem.evalBin, width_bne_self, Bool.false_eq_true, ↓reduceIte]
          rw [← wOf_modulus] at *
          constructor
          · intro v he
            split at he
            · cases he
              exact mulChecked_ok call σ s.locals.size s.sites.size _ lv rv x y hx hy
                (by assumption) hl hr ea eb
            · cases he
          · intro he
            split at he
            · cases he
            · exact mulChecked_trap call σ s.locals.size s.sites.size _ lv rv x y hx hy
                (by assumption) ea eb
        · simp [Kernel.CoreSem.evalBin]
    all_goals
      have e1 : (Core.BinOp.udivChecked == .udivChecked) = true := rfl
      have e2 : (Core.BinOp.uremChecked == .udivChecked) = false := rfl
      have e3 : (Core.BinOp.shlChecked == .shlChecked) = true := rfl
      have e4 : (Core.BinOp.lshrChecked == .shlChecked) = false := rfl
      refine runs_of _ (by simp only [binScheme, run_bind, bin_run, trapIf_run, hg]; rfl) ?_
      simp only [Array.size_push, e1, e2, e3, e4, ↓reduceIte, Bool.false_eq_true]
      refine ⟨_, ⟨by simp only [Array.toList_push, List.append_assoc, List.cons_append,
        List.nil_append]; rfl, by simp only [Array.size_push]; omega, rfl, rfl,
        by simp [hg], rfl⟩, by simp only [Below]; omega, ?_⟩
      intro call σ a b ha hb hl hr ea eb
      rcases uint_args ht ha hb with ⟨cw, x, y, rfl, rfl, rfl, rfl, hx, hy⟩ | ⟨x, y, rfl, rfl, rfl, rfl⟩
      case inr => simp [Kernel.CoreSem.evalBin]
      have hk := wOf_bits cw
      have hm := wOf_modulus cw
      simp only [Kernel.CoreSem.evalBin, width_bne_self, Bool.false_eq_true, ↓reduceIte]
      simp only [fv] at ea eb ⊢
      constructor
      · intro v he
        split at he <;> cases he
        rename_i hcnd
        refine check_op_ok' call σ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl hr eb rfl ea eb ?_ ?_
        · apply (toNat_decide_eq_zero _).2; (try simp only [hk]); omega
        · simp only [Interp.binNat, hm, hk]
          split <;> first | omega | rfl
      · intro he
        split at he <;> cases he
        rename_i hcnd
        refine check_op_trap call σ _ _ _ _ _ _ _ _ _ _ _ _ eb rfl ?_
        apply (toNat_decide_ne_zero _).2; (try simp only [hk]); omega

/-! ## Unary operators -/

/-- `~x` / `!b`, as `CoreSem.eval` computes it. -/
def evalUnary : Core.UnOp → Value → Option Value
  | .bnot, .uint w x => some (.uint w (2 ^ w.bits - 1 - x))
  | .not, .bool b => some (.bool !b)
  | _, _ => none

theorem wOfTy_run (t : Ty) (w : W) (ht : scalarW? t = some w) (ctx : Ctx) (s : St) :
    ((wOfTy t).run ctx).run s = .ok (w, s) := by
  simp only [wOfTy, ht]; rfl

/-- `unaryScheme` computes the operator on the operand's value (a `U*` for `bnot`, a `Bool`
for `not`, of the expression's type `t`). -/
theorem unaryScheme_sound (t : Ty) (w : W) (ht : scalarW? t = some w) (op : Core.UnOp)
    (v : Operand) (ctx : Ctx) (s : St) :
    ∃ res s', ((unaryScheme t op v).run ctx).run s = .ok (some res, s') ∧ ∃ cs, Grew s s' cs ∧
      Below s'.locals.size res ∧
      ∀ (call : Oracle) (σ : State) (a r : Value), VRel t a → opnd σ v = some (fv a) →
        evalUnary op a = some r →
        ∃ σ', Reach call cs σ (.next σ') ∧ opnd σ' res = some (fv r) ∧ Same s.locals.size σ σ' := by
  have main : ∀ w' : W, (((unaryScheme t op v).run ctx).run s =
      .ok (some (.local s.locals.size), { s with
        locals := s.locals.push (Local.mk s.locals.size "t" (.bv w') false none)
        code := s.code.push (.not s.locals.size w' v) })) →
      (op = .bnot → w' = w) → (op = .not → w' = .w1) →
      ∃ res s', ((unaryScheme t op v).run ctx).run s = .ok (some res, s') ∧ ∃ cs, Grew s s' cs ∧
      Below s'.locals.size res ∧
      ∀ (call : Oracle) (σ : State) (a r : Value), VRel t a → opnd σ v = some (fv a) →
        evalUnary op a = some r →
        ∃ σ', Reach call cs σ (.next σ') ∧ opnd σ' res = some (fv r) ∧
          Same s.locals.size σ σ' := by
    intro w' hrun hb hn
    refine ⟨.local s.locals.size, _, hrun, [.not s.locals.size w' v],
      ⟨by simp, by simp, rfl, rfl, rfl, rfl⟩, by simp [Below], ?_⟩
    intro call σ a r ha ev he
    refine ⟨_, reach_not ev reach_nil, ?_, Same.set (Nat.le_refl _)⟩
    rw [opnd_set_self]
    cases op <;> cases a <;> simp only [evalUnary] at he <;> try cases he
    · -- `~x` on `U*`
      cases t <;> simp only [VRel] at ha
      obtain ⟨rfl, hx⟩ := ha
      simp only [scalarW?, Option.some.injEq] at ht
      rw [hb rfl, ← ht]
      simp only [fv, Interp.notNat, W.mask, wOf_modulus, Nat.mod_eq_of_lt hx]
    · -- `!b`
      rename_i b
      rw [hn rfl]
      cases b <;> rfl
  cases op
  · refine main w ?_ (fun _ => rfl) (fun h => by cases h)
    simp only [unaryScheme, run_bind, wOfTy_run t w ht, fresh_run, emit_run, run_pure]
  · refine main .w1 ?_ (fun h => by cases h) (fun _ => rfl)
    simp only [unaryScheme, run_bind, fresh_run, emit_run, run_pure]

/-! ## Conversions -/

theorem wOf_inj {a b : Width} (h : wOf a = wOf b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem wOf_ne_w1 (a : Width) : wOf a ≠ .w1 := by cases a <;> nofun

theorem mask_lt_iff (a b : W) : a.mask < b.mask ↔ a.bits < b.bits := by
  simp only [W.mask, W.modulus]
  constructor
  · intro h
    have h1 : 2 ^ a.bits < 2 ^ b.bits := by have := Nat.two_pow_pos a.bits; omega
    exact (Nat.pow_lt_pow_iff_right (by decide)).1 h1
  · intro h
    have := Nat.pow_lt_pow_right (show 1 < 2 by decide) h
    have := Nat.two_pow_pos a.bits
    omega

theorem modulus_le_of_bits {a b : W} (h : a.bits ≤ b.bits) : a.modulus ≤ b.modulus :=
  Nat.pow_le_pow_right (by decide) h

/-- What a cast does to a scheme's operand when `CoreSem.evalCast` describes it. -/
def CastOk (t aty : Ty) (k : Core.CastKind) (v res : Operand) (n : Nat) (cs : List Inst) : Prop :=
  ∀ (call : Oracle) (σ : State) (a : Value), VRel aty a → Below n v → opnd σ v = some (fv a) →
    (∀ r, Kernel.CoreSem.evalCast t k a = .ok r →
      ∃ σ', Reach call cs σ (.next σ') ∧ opnd σ' res = some (fv r) ∧ Same n σ σ') ∧
    (Kernel.CoreSem.evalCast t k a = .trap → ∃ σ', Reach call cs σ (.trap .overflow σ'))

/-- `castScheme` is sound for every conversion from a `Bool` or `U*` to a `U*`. -/
theorem castScheme_sound (cw : Width) (aty : Ty) (haty : aty = .bool ∨ ∃ cw', aty = .uint cw')
    (k : Core.CastKind) (fw : W) (hf : scalarW? aty = some fw) (v : Operand) (ctx : Ctx) (s : St)
    (hg : s.ghost = false) :
    ∃ res s', ((castScheme (.uint cw) aty k fw (wOf cw) v).run ctx).run s = .ok (some res, s') ∧
      ∃ cs, Grew s s' cs ∧ (Below s.locals.size v → Below s'.locals.size res) ∧
        CastOk (.uint cw) aty k v res s.locals.size cs := by
  have hk1 : (Core.CastKind.checked == .checked) = true := rfl
  have hk2 : (Core.CastKind.zext == .checked) = false := rfl
  have hk3 : (Core.CastKind.trunc == .checked) = false := rfl
  have hk4 : (Core.CastKind.boolToUInt == .checked) = false := rfl
  have hk5 : (Core.CastKind.sext == .checked) = false := rfl
  have hmc := wOf_modulus cw
  have hmask : (wOf cw).mask = 2 ^ cw.bits - 1 := by simp only [W.mask, hmc]
  rcases haty with rfl | ⟨cw', rfl⟩
  · -- from `Bool`: only `boolToUInt` is described
    simp only [scalarW?, Option.some.injEq] at hf; subst hf
    have hne : (W.w1 == wOf cw) = false := by
      rw [w_beq]; simp only [decide_eq_false_iff_not]; exact fun h => wOf_ne_w1 cw h.symm
    have hmk : ¬ (wOf cw).mask < W.w1.mask := by
      rw [mask_lt_iff]; cases cw <;> decide
    have hbk : ¬ (wOf cw).bits < W.w1.bits := by cases cw <;> decide
    cases k
    all_goals
      refine runs_of_some (_, _) (by
        simp only [castScheme, Ty.isSInt, Bool.false_eq_true, ↓reduceIte, hk1, hk2, hk3, hk4, hk5,
          hne, hmk, hbk, run_bind, run_pure, List.forIn_nil, fresh_run, emit_run]; rfl) ?_
      try simp only [Array.size_push]
      refine ⟨_, ⟨by simp only [Array.toList_push]; rfl, by simp, rfl, rfl, rfl, rfl⟩,
        fun _ => by simp [Below], ?_⟩
      intro call σ a ha hv ea
      cases a <;> simp only [VRel] at ha
      constructor
      · intro r h
        simp only [Kernel.CoreSem.evalCast] at h
        cases h <;> rename_i b <;>
          exact ⟨_, reach_zext ea reach_nil, by rw [opnd_set_self]; cases b <;> rfl,
            Same.set (Nat.le_refl _)⟩
      · intro h
        simp only [Kernel.CoreSem.evalCast] at h
        cases h
  · -- from `U*`
    simp only [scalarW?, Option.some.injEq] at hf; subst hf
    have hmc' := wOf_modulus cw'
    by_cases hm : (wOf cw).mask < (wOf cw').mask
    · have hne : (wOf cw' == wOf cw) = false := by
        rw [w_beq]; simp only [decide_eq_false_iff_not]; intro h; rw [h] at hm
        exact Nat.lt_irrefl _ hm
      have hb : (wOf cw).bits < (wOf cw').bits := (mask_lt_iff _ _).1 hm
      cases k
      all_goals
        refine runs_of_some (_, _) (by
          simp only [castScheme, Ty.isSInt, Bool.false_eq_true, ↓reduceIte, hk1, hk2, hk3, hk4, hk5,
            hne, hm, hb, run_bind, run_pure, bin_run, trapIf_run, hg, List.forIn_cons,
            List.forIn_nil, fresh_run, emit_run]; rfl) ?_
        try simp only [Array.size_push]
        refine ⟨_, ⟨by simp only [Array.toList_push, List.append_assoc, List.cons_append,
          List.nil_append]; rfl, by simp only [Array.size_push]; omega, rfl, rfl, by simp [hg], rfl⟩,
          fun _ => by simp only [Below]; omega, ?_⟩
        intro call σ a ha hv ea
        cases a <;> simp only [VRel] at ha
        obtain ⟨rfl, hx⟩ := ha
        simp only [fv] at ea ⊢
        constructor
        · intro r h
          simp only [Kernel.CoreSem.evalCast] at h
          (repeat' split at h) <;> cases h
          all_goals first
            | exact ⟨_, reach_zext ea reach_nil, by rw [opnd_set_self], Same.set (Nat.le_refl _)⟩
            | exact ⟨_, reach_trunc ea reach_nil,
                by rw [opnd_set_self]; simp only [FlowSem.truncNat, hmc],
                Same.set (Nat.le_refl _)⟩
            | refine ⟨_, reach_bin ea rfl (reach_check_pass ?_
                (reach_trunc (by rw [opnd_set_below hv]; exact ea) reach_nil)), ?_, ?_⟩
              · rw [opnd_set_self]; congr 1; apply (toNat_decide_eq_zero _).2
                rw [hmask]; omega
              · rw [opnd_set_self]; simp only [FlowSem.truncNat, hmc]
                congr 1; exact Nat.mod_eq_of_lt (by assumption)
              · exact (Same.set (Nat.le_refl _)).trans (Same.set (Nat.le_succ _))
        · intro h
          simp only [Kernel.CoreSem.evalCast] at h
          (repeat' split at h) <;> cases h
          all_goals
            refine ⟨_, reach_bin ea rfl (reach_check_fire (opnd_set_self _ _ _) ?_)⟩
            apply (toNat_decide_ne_zero _).2
            rw [hmask]
            rename_i hlt
            exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos) (Nat.not_lt.1 hlt)
    · -- the target is at least as wide: no test
      have hb : ¬ (wOf cw).bits < (wOf cw').bits := fun h => hm ((mask_lt_iff _ _).2 h)
      have hle : (wOf cw').modulus ≤ (wOf cw).modulus := modulus_le_of_bits (by omega)
      by_cases hfw : wOf cw' = wOf cw
      · have hbe : (wOf cw' == wOf cw) = true := by rw [w_beq, hfw]; simp
        cases k
        all_goals
          refine runs_of_some (_, _) (by
            simp only [castScheme, Ty.isSInt, Bool.false_eq_true, ↓reduceIte, hk1, hk2, hk3, hk4,
              hk5, hbe, hm, run_bind, run_pure, List.forIn_nil]; rfl) ?_
          refine ⟨[], ⟨by simp, by simp, rfl, rfl, rfl, rfl⟩, fun h => h, ?_⟩
          intro call σ a ha hv ea
          cases a <;> simp only [VRel] at ha
          obtain ⟨rfl, hx⟩ := ha
          simp only [fv] at ea ⊢
          have hx' := hx
          rw [← hmc', hfw, hmc] at hx'
          constructor
          · intro r h
            simp only [Kernel.CoreSem.evalCast] at h
            (repeat' split at h) <;> cases h
            all_goals refine ⟨σ, reach_nil, ?_, Same.refl _ _⟩
            all_goals simp only [ea]
            all_goals (try rw [Nat.mod_eq_of_lt hx'])
          · intro h
            simp only [Kernel.CoreSem.evalCast] at h
            (repeat' split at h) <;> cases h
            all_goals omega
      · have hbe : (wOf cw' == wOf cw) = false := by
          rw [w_beq]; simp only [decide_eq_false_iff_not]; exact hfw
        cases k
        all_goals
          refine runs_of_some (_, _) (by
            simp only [castScheme, Ty.isSInt, Bool.false_eq_true, ↓reduceIte, hk1, hk2, hk3, hk4,
              hk5, hbe, hm, hb, run_bind, run_pure, List.forIn_nil, fresh_run, emit_run]; rfl) ?_
          refine ⟨_, ⟨by simp only [Array.toList_push]; rfl, by simp, rfl, rfl, rfl, rfl⟩,
            fun _ => by simp [Below], ?_⟩
          intro call σ a ha hv ea
          cases a <;> simp only [VRel] at ha
          obtain ⟨rfl, hx⟩ := ha
          simp only [fv] at ea ⊢
          have hle' := hle
          rw [hmc', hmc] at hle'
          have hx' := Nat.lt_of_lt_of_le hx hle'
          constructor
          · intro r h
            simp only [Kernel.CoreSem.evalCast] at h
            (repeat' split at h) <;> cases h
            all_goals first
              | exact ⟨_, reach_zext ea reach_nil, by rw [opnd_set_self], Same.set (Nat.le_refl _)⟩
              | exact ⟨_, reach_trunc ea reach_nil,
                  by rw [opnd_set_self]; simp only [FlowSem.truncNat, hmc],
                  Same.set (Nat.le_refl _)⟩
          · intro h
            simp only [Kernel.CoreSem.evalCast] at h
            (repeat' split at h) <;> cases h
            all_goals omega

/-! ## The reference lowering of the scalar fragment

`Ref.lowerE` / `Ref.lowerSs` / `Ref.lowerFn` lower the scalar, branch, loop and call fragment
of Core the way `Lower.scalar` / `Lower.stmtLower` / `Lower.lowerFunc` do, calling the very
schemes above, but as total functions (by fuel) that reject everything outside the fragment
(and every program whose types do not line up). -/

namespace Ref

/-- The type of every variable in scope, innermost first. -/
abbrev TEnv := List (String × Ty)

/-- `Bool` or `U*`. -/
def sty : Ty → Bool
  | .bool | .uint _ => true
  | _ => false

/-- The same scalar (or `Unit`) type. -/
def sameTy : Ty → Ty → Bool
  | .bool, .bool => true
  | .uint a, .uint b => decide (a = b)
  | .unit, .unit => true
  | _, _ => false

/-- A value type of the fragment: `Bool`, `U*` or `Unit`. -/
def vty (t : Ty) : Bool := sty t || t.isUnit

/-- The type of `l op r` for operands of type `t` (when `op` is one `evalBin` describes). -/
def resTy (op : Core.BinOp) (t : Ty) : Ty := if op.isComparison then .bool else t

/-- Functions of the fragment: by-value scalar parameters with distinct names, a scalar or
`Unit` result, a body; not extern, not `suspend`, no `requires`, not recursive. -/
def okFn (f : Core.Func) : Bool :=
  !f.isExtern && !f.isSuspend && f.requires.isEmpty && f.recGroup.isEmpty &&
    f.params.all (fun q => q.mode == .own && sty q.ty) && vty f.ret &&
    decide (f.params.map (·.name)).Nodup

mutual

/-- An expression (`Lower.scalar`). -/
def lowerE (p : Core.Program) : Nat → TEnv → Core.Expr → M (Option Operand)
  | 0, _, _ => fail "reference lowering: out of fuel"
  | F + 1, Γ, e =>
    match e with
    | .lit t n => do
      unless t.isUInt do fail "lit"
      pure (some (.imm (← wOfTy t) n))
    | .boolLit t b => do
      unless sameTy t .bool do fail "boolLit"
      pure (some (.imm .w1 (if b then 1 else 0)))
    | .unit t => do
      unless t.isUnit do fail "unit"
      pure none
    | .var t x _ => do
      match Γ.lookup x with
      | some u =>
        unless sameTy u t && vty t do fail "var"
        match (← get).vars[x]? with
        | some (.val o) => pure o
        | some (.slot id _) => pure (some (.local id))
        | _ => fail "var binding"
      | none => fail "unbound"
    | .unary t op a => do
      unless sameTy a.ty t && (match op with | .bnot => t.isUInt | .not => sameTy t .bool) do
        fail "unary"
      let v ← need (← lowerE p F Γ a)
      unaryScheme t op v
    | .binary t _ op l r =>
      if op = .and ∨ op = .or then do
        unless sameTy t .bool && sameTy l.ty .bool && sameTy r.ty .bool do fail "and/or"
        let lv ← need (← lowerE p F Γ l)
        some <$> shortCircuit op lv (do need (← lowerE p F Γ r))
      else do
        unless uOp op && sty l.ty && sameTy r.ty l.ty && sameTy t (resTy op l.ty) do fail "binary"
        let lv ← need (← lowerE p F Γ l)
        let lv ← if pureE r then pure lv else stabilize lv
        let rv ← need (← lowerE p F Γ r)
        let w ← wOfTy l.ty
        let res ← binScheme op w lv rv
        pure (some res)
    | .cast t k a => do
      unless t.isUInt && sty a.ty do fail "cast"
      let v ← need (← lowerE p F Γ a)
      let tw ← wOfTy t
      let fw ← wOfTy a.ty
      castScheme t a.ty k fw tw v
    | .ite t c th el =>
      match c with
      | .boolLit ct b => do
        unless sameTy ct .bool && sameTy th.ty t && sameTy el.ty t && vty t do fail "ite"
        lowerE p F Γ (if b then th else el)
      | _ => do
        unless sameTy c.ty .bool && sameTy th.ty t && sameTy el.ty t && vty t do fail "ite"
        let cv ← need (← lowerE p F Γ c)
        iteScheme t cv (lowerE p F Γ th) (lowerE p F Γ el)
    | .block t ss r => do
      unless sameTy r.ty t && vty t do fail "block"
      let Γ' ← lowerSs p F Γ ss
      lowerE p F Γ' r
    | .call t _ g args => do
      let some f := p.findFunc? g | fail "unknown function"
      unless okFn f && sameTy f.ret t && f.params.length == args.length do fail "call"
      let ops ← lowerArgs p F Γ (f.params.zip args)
      if t.isUnit then
        emit (.call .direct [] g ops)
        pure none
      else
        let d ← fresh (← vtyOf t) "call"
        emit (.call .direct [d] g ops)
        pure (some (.local d))
    | _ => fail "outside the fragment"

/-- By-value scalar arguments (`Lower.callArgs`). -/
def lowerArgs (p : Core.Program) : Nat → TEnv → List (Core.Param × Core.CallArg) → M (List Operand)
  | 0, _, _ => fail "reference lowering: out of fuel"
  | _ + 1, _, [] => pure []
  | F + 1, Γ, (q, a) :: rest =>
    match a with
    | .val e => do
      unless sameTy e.ty q.ty && sty e.ty do fail "argument"
      let v ← need (← lowerE p F Γ e)
      let v ← if rest.all (fun (_, a) => argPure a) then pure v else stabilize v
      let ops ← lowerArgs p F Γ rest
      pure (v :: ops)
    | _ => fail "argument"

/-- Statements (`Lower.stmtLower`); the variables in scope after them. -/
def lowerSs (p : Core.Program) : Nat → TEnv → List Core.Stmt → M TEnv
  | 0, _, _ => fail "reference lowering: out of fuel"
  | _ + 1, Γ, [] => pure Γ
  | F + 1, Γ, s :: ss => do
    let Γ' ← lowerS p F Γ s
    lowerSs p F Γ' ss

def lowerS (p : Core.Program) : Nat → TEnv → Core.Stmt → M TEnv
  | 0, _, _ => fail "reference lowering: out of fuel"
  | F + 1, Γ, st =>
    match st with
    | .let _ x ty mutable init => do
      unless (Γ.lookup x).isNone && sty ty && sameTy init.ty ty do fail "let"
      let v ← need (← lowerE p F Γ init)
      letScheme x ty mutable v
      pure ((x, ty) :: Γ)
    | .assign _ (.var _ x _) v => do
      match Γ.lookup x with
      | some u =>
        unless sty u && sameTy v.ty u do fail "assign"
        match (← get).vars[x]? with
        | some (.slot id _) => do
          emit (.mov id (← need (← lowerE p F Γ v)))
          pure Γ
        | _ => fail "assign to a value"
      | none => fail "unbound"
    | .expr _ e => do
      unless vty e.ty do fail "expr"
      let _ ← lowerE p F Γ e
      pure Γ
    | .forRange _ x w lo hi body => do
      unless (Γ.lookup x).isNone && sameTy lo.ty (.uint w) && sameTy hi.ty (.uint w) &&
          !Core.ParOutline.isParBody body do fail "for"
      let lv ← need (← lowerE p F Γ lo)
      let lv ← if pureE hi then pure lv else stabilize lv
      let hv ← need (← lowerE p F Γ hi)
      let hv ← stabilize hv
      forScheme (wOf w) x lv hv fun _ => do let _ ← lowerSs p F ((x, .uint w) :: Γ) body
      pure Γ
    | .ret _ v => do
      unless vty v.ty do fail "ret"
      let o ← lowerE p F Γ v
      emit (.ret o.toList)
      pure Γ
    | _ => fail "outside the fragment"

end

/-- The parameters, then `return body` (`Lower.lowerFunc` of `Part.body`). -/
def lowerFnM (p : Core.Program) (F : Nat) (f : Core.Func) : M (List LocalId) := do
  unless okFn f do fail "function outside the fragment"
  let ps ← f.params.mapM fun q => do
    let id ← fresh (← vtyOf q.ty) q.name
    bindVar q.name (.val (some (.local id)))
    pure id
  let some b := f.body | fail "no body"
  unless sameTy b.ty f.ret do fail "body type"
  let o ← lowerE p F (f.params.map fun q => (q.name, q.ty)) b
  emit (.ret o.toList)
  pure ps

/-- The lowering context of `p` (only `fail` reads it). -/
def ctxOf (p : Core.Program) (name : String) : Ctx :=
  { env := p.recordEnv, funcs := {}, consts := {}, fname := name }

def lowerFn (p : Core.Program) (F : Nat) (f : Core.Func) : Except String Func := do
  let (ps, st) ← ((lowerFnM p F f).run (ctxOf p f.name)).run {}
  pure { name := f.name, params := ps, results := resultVTys f.ret, locals := st.locals.toList,
         body := st.code.toList }

/-- Every function of `p`, in order. -/
def lowerProg (p : Core.Program) (F : Nat) : Except String Module := do
  let fs ← p.funcs.mapM (lowerFn p F)
  pure { funcs := fs }

end Ref


/-! ## The reference lowering is sound on pure expressions

`lowerE_pure`: for every expression of the pure fragment (`Frag1`: literals, variables,
unary and binary operators, `&&`/`||`, conversions, `if`) that `Ref.lowerE` accepts, the code
it appends behaves as `CoreSem.eval` says. From any Flow state where every variable in scope
holds its value (`Inv`), when the expression evaluates to `v` the code falls through to a
state where the result operand holds `fv v` (no operand for `Unit`), every older local and
every variable keeps its value; when the expression traps, the code traps. -/

/-! ## Inverting runs of the lowering monad -/

theorem run_bind_inv {α β : Type} {k : M α} {f : α → M β} {ctx : Ctx} {s : St} {b : β} {s' : St}
    (h : ((k >>= f).run ctx).run s = .ok (b, s')) :
    ∃ a s1, (k.run ctx).run s = .ok (a, s1) ∧ ((f a).run ctx).run s1 = .ok (b, s') := by
  rw [run_bind] at h
  cases hk : (k.run ctx).run s with
  | error e => rw [hk] at h; cases h
  | ok p => rcases p with ⟨a, s1⟩; rw [hk] at h; exact ⟨a, s1, rfl, h⟩

theorem run_map_inv {α β : Type} {k : M α} {f : α → β} {ctx : Ctx} {s : St} {b : β} {s' : St}
    (h : ((f <$> k).run ctx).run s = .ok (b, s')) :
    ∃ a, (k.run ctx).run s = .ok (a, s') ∧ b = f a := by
  have : ((f <$> k).run ctx).run s = ((k >>= fun a => pure (f a)).run ctx).run s := rfl
  rw [this] at h
  obtain ⟨a, s1, h1, h2⟩ := run_bind_inv h
  simp only [run_pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact ⟨a, h1, rfl⟩

theorem run_fail_inv {α : Type} {msg : String} {ctx : Ctx} {s : St} {a : α} {s' : St}
    (h : (((fail msg : M α)).run ctx).run s = .ok (a, s')) : False := by
  simp [fail, bind, ReaderT.bind, StateT.bind, ReaderT.run, StateT.run, read, readThe,
    MonadReaderOf.read, ReaderT.read, throw, throwThe, MonadExceptOf.throw,
    StateT.lift, liftM, monadLift, MonadLift.monadLift, Except.bind, pure, StateT.pure,
    Except.pure] at h

theorem run_det {α : Type} {k : M α} {ctx : Ctx} {s : St} {a b : α} {s1 s2 : St}
    (h1 : (k.run ctx).run s = .ok (a, s1)) (h2 : (k.run ctx).run s = .ok (b, s2)) :
    a = b ∧ s1 = s2 := by
  rw [h1] at h2; injection h2 with h2; injection h2 with h2 h3; exact ⟨h2, h3⟩

theorem need_inv {o : Option Operand} {ctx : Ctx} {s : St} {a : Operand} {s' : St}
    (h : ((need o).run ctx).run s = .ok (a, s')) : o = some a ∧ s = s' := by
  cases o with
  | none => exact (run_fail_inv h).elim
  | some o =>
    have : ((need (some o)).run ctx).run s = .ok (o, s) := rfl
    obtain ⟨h1, h2⟩ := run_det h this
    exact ⟨by rw [h1], h2.symm⟩

theorem wOfTy_inv {t : Ty} {ctx : Ctx} {s : St} {w : W} {s' : St}
    (h : ((wOfTy t).run ctx).run s = .ok (w, s')) : scalarW? t = some w ∧ s = s' := by
  unfold wOfTy at h
  cases ht : scalarW? t with
  | none => rw [ht] at h; exact (run_fail_inv h).elim
  | some w' =>
    rw [ht] at h
    have : ((pure w' : M W).run ctx).run s = .ok (w', s) := rfl
    obtain ⟨h1, h2⟩ := run_det h this
    exact ⟨by rw [h1], h2.symm⟩

theorem Grew.refl (s : St) : Grew s s [] := ⟨by simp, Nat.le_refl _, rfl, rfl, rfl, rfl⟩

theorem Grew.trans {s1 s2 s3 : St} {c1 c2 : List Inst} (h1 : Grew s1 s2 c1) (h2 : Grew s2 s3 c2) :
    Grew s1 s3 (c1 ++ c2) :=
  ⟨by rw [h2.code, h1.code, List.append_assoc], Nat.le_trans h1.size h2.size,
    h2.vars.trans h1.vars, h2.varSlots.trans h1.varSlots, h2.ghost.trans h1.ghost,
    h2.labels.trans h1.labels⟩

theorem run_get_bind {α : Type} (f : St → M α) (ctx : Ctx) (s : St) :
    ((get >>= f).run ctx).run s = ((f s).run ctx).run s := rfl

theorem localTy_inv {id : LocalId} {ctx : Ctx} {s : St} {ty : VTy} {s' : St}
    (h : ((localTy id).run ctx).run s = .ok (ty, s')) : s' = s := by
  unfold localTy at h
  rw [run_get_bind] at h
  cases hl : s.locals[id]? with
  | none => rw [hl] at h; exact (run_fail_inv h).elim
  | some l =>
    rw [hl] at h
    have : ((pure l.ty : M VTy).run ctx).run s = .ok (l.ty, s) := rfl
    exact (run_det h this).2

/-- `stabilize` keeps the value: an immediate or a temp unchanged, a slot copied. -/
theorem stabilize_spec {o o' : Operand} {ctx : Ctx} {s s' : St}
    (h : ((stabilize o).run ctx).run s = .ok (o', s')) :
    ∃ cs, Grew s s' cs ∧ (Below s.locals.size o → Below s'.locals.size o' ∧
      ∀ (call : Oracle) (σ : State) (x : Nat), opnd σ o = some x →
        ∃ σ', Reach call cs σ (.next σ') ∧ opnd σ' o' = some x ∧ Same s.locals.size σ σ') := by
  cases o with
  | imm w n =>
    have : ((stabilize (.imm w n)).run ctx).run s = .ok (.imm w n, s) := rfl
    obtain ⟨rfl, rfl⟩ := run_det h this
    exact ⟨[], Grew.refl _, fun _ => ⟨trivial, fun call σ x hx => ⟨σ, reach_nil, hx, Same.refl _ _⟩⟩⟩
  | «local» id =>
    unfold stabilize at h
    rw [run_get_bind] at h
    have h2 := h
    by_cases hc : s.varSlots.contains id
    · simp only [hc, ↓reduceIte] at h2
      obtain ⟨ty, s2, h3, h4⟩ := run_bind_inv h2
      rw [localTy_inv h3, run_bind, fresh_run] at h4
      simp only at h4
      rw [run_bind, emit_run] at h4
      simp only at h4
      rw [run_pure] at h4
      injection h4 with h4; injection h4 with h4 h4'; subst h4 h4'
      refine ⟨[.mov s.locals.size (.local id)], ⟨by simp, by simp, rfl, rfl, rfl, rfl⟩,
        fun _ => ⟨by simp [Below], ?_⟩⟩
      intro call σ x hx
      exact ⟨_, reach_mov hx reach_nil, opnd_set_self _ _ _, Same.set (Nat.le_refl _)⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h2
      have : ((pure (Operand.local id) : M Operand).run ctx).run s = .ok (.local id, s) := rfl
      obtain ⟨rfl, rfl⟩ := run_det h2 this
      exact ⟨[], Grew.refl _, fun hb => ⟨hb, fun call σ x hx => ⟨σ, reach_nil, hx, Same.refl _ _⟩⟩⟩

/-- Leaving a scope (`CoreSem.restore`): a variable of the outer scope has its new value. -/
theorem restore_lookup (saved ρ : Kernel.CoreSem.VEnv) (x : String) :
    (Kernel.CoreSem.restore saved ρ).lookup x =
      (saved.lookup x).map fun v0 => (ρ.lookup x).getD v0 := by
  induction saved with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨y, v0⟩ := p
    simp only [Kernel.CoreSem.restore, List.map_cons, List.lookup_cons] at ih ⊢
    by_cases hxy : x == y
    · have := beq_iff_eq.1 hxy; subst this; simp
    · simp only [hxy]; exact ih

/-! ## The pure fragment: expressions of literals, variables, operators, conversions, `if` -/

theorem sameTy_eq {a b : Ty} (h : Ref.sameTy a b = true) : a = b := by
  cases a <;> cases b <;> simp [Ref.sameTy] at h
  all_goals first | rfl | (subst h; rfl)

/-- The binding of a variable holds its value `v` of type `t`: a value operand (allocated,
not a slot) or a slot, holding `fv v`. -/
def BindOk (σ : State) (s : St) (t : Ty) (v : Value) : Binding → Prop
  | .val (some o) => VRel t v ∧ Below s.locals.size o ∧ opnd σ o = some (fv v)
  | .slot id _ => VRel t v ∧ id < s.locals.size ∧ σ.env[id]? = some (fv v)
  | _ => False

/-- Every variable in scope has a value, and its binding holds it. -/
def Inv (Γ : Ref.TEnv) (ρ : Kernel.CoreSem.VEnv) (s : St) (σ : State) : Prop :=
  ∀ x t, Γ.lookup x = some t → ∃ v b, ρ.lookup x = some v ∧ s.vars[x]? = some b ∧ BindOk σ s t v b

/-- The result of an expression of type `t`: an operand holding the value, or nothing for
`Unit`. -/
def ResOk (t : Ty) (o : Option Operand) (v : Value) (σ : State) (n : Nat) : Prop :=
  match o with
  | some op => VRel t v ∧ Below n op ∧ opnd σ op = some (fv v)
  | none => t.isUnit ∧ v = .unit

/-- Variables that keep their values (`lookup` agrees: `restore` may rebuild the list). -/
def SameEnv (ρ ρ' : Kernel.CoreSem.VEnv) : Prop := ∀ x, ρ'.lookup x = ρ.lookup x

theorem Inv.grow {Γ : Ref.TEnv} {ρ : Kernel.CoreSem.VEnv} {s s' : St} {σ σ' : State} {cs : List Inst}
    (h : Inv Γ ρ s σ) (hg : Grew s s' cs) (hs : Same s.locals.size σ σ') : Inv Γ ρ s' σ' := by
  intro x t hx
  obtain ⟨v, b, hv, hb, hok⟩ := h x t hx
  refine ⟨v, b, hv, by rw [hg.vars]; exact hb, ?_⟩
  cases b with
  | val o =>
    cases o with
    | none => exact hok.elim
    | some o =>
      obtain ⟨h1, h2, h3⟩ := hok
      exact ⟨h1, h2.mono hg.size, by rw [opnd_same h2 hs]; exact h3⟩
  | slot id w =>
    obtain ⟨h1, h2, h3⟩ := hok
    exact ⟨h1, Nat.lt_of_lt_of_le h2 hg.size, by rw [hs id h2]; exact h3⟩
  | _ => exact hok.elim

theorem Inv.env {Γ : Ref.TEnv} {ρ ρ' : Kernel.CoreSem.VEnv} {s : St} {σ : State}
    (h : Inv Γ ρ s σ) (he : SameEnv ρ ρ') : Inv Γ ρ' s σ := by
  intro x t hx
  obtain ⟨v, b, hv, hb, hok⟩ := h x t hx
  exact ⟨v, b, by rw [he x]; exact hv, hb, hok⟩

theorem ResOk.grow {t : Ty} {o : Option Operand} {v : Value} {σ σ' : State} {n n' : Nat}
    (h : ResOk t o v σ n) (hn : n ≤ n') (hs : Same n σ σ') : ResOk t o v σ' n' := by
  cases o with
  | none => exact h
  | some op =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, h2.mono hn, by rw [opnd_same h2 hs]; exact h3⟩

/-- The pure fragment. -/
def Frag1 : Core.Expr → Bool
  | .lit .. | .boolLit .. | .unit _ | .var .. => true
  | .unary _ _ a | .cast _ _ a => Frag1 a
  | .binary _ _ _ a b => Frag1 a && Frag1 b
  | .ite _ c a b => Frag1 c && Frag1 a && Frag1 b
  | _ => false

/-- The value of an operator has the operator's result type. -/
theorem evalBin_vrel (op : Core.BinOp) (t : Ty) (a b v : Value) (ha : VRel t a) (hb : VRel t b)
    (he : Kernel.CoreSem.evalBin op a b = .ok v) : VRel (Ref.resTy op t) v := by
  cases t with
  | uint cw =>
    have hm : 0 < 2 ^ cw.bits := Nat.two_pow_pos _
    cases a <;> cases b <;> simp only [VRel] at ha hb
    obtain ⟨rfl, hx⟩ := ha
    obtain ⟨rfl, hy⟩ := hb
    cases op <;>
      simp only [Kernel.CoreSem.evalBin, width_bne_self, Bool.false_eq_true, ↓reduceIte] at he <;>
      (repeat' split at he) <;> cases he <;>
      simp only [Ref.resTy, Core.BinOp.isComparison, Bool.false_eq_true, ↓reduceIte, VRel,
        true_and]
    all_goals first
      | omega
      | exact Nat.mod_lt _ hm
      | exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
      | exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx
      | exact Nat.lt_of_le_of_lt Nat.and_le_left hx
      | exact Nat.or_lt_two_pow hx hy
      | exact Nat.xor_lt_two_pow hx hy
      | exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hx
      | trivial
  | bool =>
    cases a <;> cases b <;> simp only [VRel] at ha hb
    cases op <;> simp only [Kernel.CoreSem.evalBin] at he <;> cases he <;>
      simp [Ref.resTy, Core.BinOp.isComparison, VRel]
  | _ => simp [VRel] at ha

theorem evalCast_vrel (cw : Width) (k : Core.CastKind) (a r : Value)
    (he : Kernel.CoreSem.evalCast (.uint cw) k a = .ok r) : VRel (.uint cw) r := by
  have hm : 0 < 2 ^ cw.bits := Nat.two_pow_pos _
  cases k <;> cases a <;> simp only [Kernel.CoreSem.evalCast] at he <;>
    (repeat' split at he) <;> cases he <;> simp only [VRel, true_and]
  all_goals first
    | assumption
    | exact Nat.mod_lt _ hm
    | (rename_i b; cases b <;> simp <;> cases cw <;> decide)

theorem evalUnary_vrel (t : Ty) (op : Core.UnOp) (a r : Value) (ha : VRel t a)
    (he : evalUnary op a = some r) : VRel t r := by
  cases op <;> cases a <;> simp only [evalUnary] at he <;> cases he
  · cases t <;> simp only [VRel] at ha ⊢
    obtain ⟨rfl, hx⟩ := ha
    exact ⟨rfl, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)⟩
  · cases t <;> simp only [VRel] at ha ⊢

theorem fail_bind_inv {α β : Type} {msg : String} {f : α → M β} {ctx : Ctx} {s : St} {b : β}
    {s' : St} (h : (((fail msg : M α) >>= f).run ctx).run s = .ok (b, s')) : False := by
  obtain ⟨a, s1, h1, _⟩ := run_bind_inv h
  exact run_fail_inv h1

/-- `unless c do fail ..; k`: `c` holds and `k` ran. -/
theorem unless_inv {α : Type} {c : Bool} {k : M α} {msg : String} {f : Unit → M α}
    {ctx : Ctx} {s : St} {a : α} {s' : St}
    (h : ((if c = true then k else ((fail msg : M Unit) >>= f)).run ctx).run s = .ok (a, s')) :
    c = true ∧ (k.run ctx).run s = .ok (a, s') := by
  by_cases hc : c = true
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; exact (fail_bind_inv h).elim

theorem pure_inv {α : Type} {a b : α} {ctx : Ctx} {s s' : St}
    (h : ((pure a : M α).run ctx).run s = .ok (b, s')) : a = b ∧ s = s' := by
  rw [run_pure] at h; injection h with h; injection h with h1 h2; exact ⟨h1, h2⟩

theorem emit_inv {i : Inst} {ctx : Ctx} {s s' : St} {u : Unit}
    (h : ((emit i).run ctx).run s = .ok (u, s')) : s' = { s with code := s.code.push i } := by
  rw [emit_run] at h; injection h with h; injection h with h1 h2; exact h2.symm

theorem collect_inv {α : Type} {k : M α} {ctx : Ctx} {s s' : St} {a : α} {body : List Inst}
    (h : ((collect k).run ctx).run s = .ok ((a, body), s')) :
    ∃ s1, (k.run ctx).run { s with code := #[] } = .ok (a, s1) ∧ body = s1.code.toList ∧
      s' = { s1 with code := s.code, cowFacts := s.cowFacts.filter s1.cowFacts.contains } := by
  rw [collect_run] at h
  cases hk : (k.run ctx).run { s with code := #[] } with
  | error e => rw [hk] at h; cases h
  | ok p =>
    rcases p with ⟨a1, s1⟩
    rw [hk] at h
    injection h with h; injection h with h1 h2; injection h1 with h1 h3
    subst h1 h3 h2
    exact ⟨s1, rfl, rfl, rfl⟩

theorem R_bind_ok {α β : Type} {x : Kernel.CoreSem.R α} {f : α → Kernel.CoreSem.R β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | trap => cases h
  | err => cases h

theorem R_bind_trap {α β : Type} {x : Kernel.CoreSem.R α} {f : α → Kernel.CoreSem.R β}
    (h : (x >>= f) = .trap) : x = .trap ∨ ∃ a, x = .ok a ∧ f a = .trap := by
  cases x with
  | ok a => exact Or.inr ⟨a, rfl, h⟩
  | trap => exact Or.inl rfl
  | err => cases h

theorem Inv.mono {Γ : Ref.TEnv} {ρ : Kernel.CoreSem.VEnv} {s s' : St} {σ σ' : State}
    (h : Inv Γ ρ s σ) (hv : s'.vars = s.vars) (hn : s.locals.size ≤ s'.locals.size)
    (hs : Same s.locals.size σ σ') : Inv Γ ρ s' σ' := by
  intro x t hx
  obtain ⟨v, b, hv', hb, hok⟩ := h x t hx
  refine ⟨v, b, hv', by rw [hv]; exact hb, ?_⟩
  cases b with
  | val o =>
    cases o with
    | none => exact hok.elim
    | some o =>
      obtain ⟨h1, h2, h3⟩ := hok
      exact ⟨h1, h2.mono hn, by rw [opnd_same h2 hs]; exact h3⟩
  | slot id w =>
    obtain ⟨h1, h2, h3⟩ := hok
    exact ⟨h1, Nat.lt_of_lt_of_le h2 hn, by rw [hs id h2]; exact h3⟩
  | _ => exact hok.elim

theorem Grew.cs_eq {s s' : St} {c1 c2 : List Inst} (h1 : Grew s s' c1) (h2 : Grew s s' c2) :
    c1 = c2 := by
  have := h1.code.symm.trans h2.code
  exact List.append_cancel_left this

theorem SameEnv.refl (ρ : Kernel.CoreSem.VEnv) : SameEnv ρ ρ := fun _ => rfl

theorem SameEnv.trans {ρ1 ρ2 ρ3 : Kernel.CoreSem.VEnv} (h1 : SameEnv ρ1 ρ2) (h2 : SameEnv ρ2 ρ3) :
    SameEnv ρ1 ρ3 := fun x => (h2 x).trans (h1 x)

theorem SameEnv.restore {ρ ρ1 ρ2 : Kernel.CoreSem.VEnv} (h1 : SameEnv ρ ρ1) (h2 : SameEnv ρ1 ρ2) :
    SameEnv ρ (Kernel.CoreSem.restore ρ1 ρ2) := by
  intro x
  rw [restore_lookup, h2 x, h1 x]
  cases ρ.lookup x <;> rfl

/-- The statement for one expression: what lowering it does to the state (always), and
what its code does when `CoreSem` evaluates the expression to a value or a trap. -/
def PureOk (p : Core.Program) (call : Oracle) (n : Nat) (Γ : Ref.TEnv) (e : Core.Expr)
    (s : St) (o : Option Operand) (s' : St) : Prop :=
  ∃ cs, Grew s s' cs ∧
    ∀ (ρ : Kernel.CoreSem.VEnv) (σ : State), Inv Γ ρ s σ →
      (∀ v ρ', Kernel.CoreSem.eval n p ρ e = .ok (v, ρ') →
        SameEnv ρ ρ' ∧ ∃ σ', Reach call cs σ (.next σ') ∧ ResOk e.ty o v σ' s'.locals.size ∧
          Same s.locals.size σ σ') ∧
      (Kernel.CoreSem.eval n p ρ e = .trap → ∃ r σ', Reach call cs σ (.trap r σ'))

/-- An expression whose code is empty. -/
theorem pureOk_const (p : Core.Program) (call : Oracle) (n : Nat) (Γ : Ref.TEnv) (e : Core.Expr)
    (s : St) (o : Option Operand)
    (hv : ∀ ρ σ v ρ', Inv Γ ρ s σ → Kernel.CoreSem.eval n p ρ e = .ok (v, ρ') →
      SameEnv ρ ρ' ∧ ResOk e.ty o v σ s.locals.size)
    (ht : ∀ ρ, Kernel.CoreSem.eval n p ρ e ≠ .trap) : PureOk p call n Γ e s o s := by
  refine ⟨[], Grew.refl s, fun ρ σ hi => ⟨fun v ρ' he => ?_, fun he => absurd he (ht ρ)⟩⟩
  obtain ⟨h1, h2⟩ := hv ρ σ v ρ' hi he
  exact ⟨h1, σ, reach_nil, h2, Same.refl _ _⟩

theorem eval_zero {p : Core.Program} {ρ : Kernel.CoreSem.VEnv} {e : Core.Expr} :
    Kernel.CoreSem.eval 0 p ρ e = .err := by simp [Kernel.CoreSem.eval]

/-- A non-short-circuit operator: both operands, left to right, then `evalBin`. -/
theorem eval_binary (n : Nat) (p : Core.Program) (ρ : Kernel.CoreSem.VEnv) (t : Ty) (pos : Pos)
    (op : Core.BinOp) (l r : Core.Expr) (h : ¬ (op = .and ∨ op = .or)) :
    Kernel.CoreSem.eval (n + 1) p ρ (.binary t pos op l r) =
      (Kernel.CoreSem.eval n p ρ l >>= fun (x, ρ1) =>
        Kernel.CoreSem.eval n p ρ1 r >>= fun (y, ρ2) =>
          Kernel.CoreSem.evalBin op x y >>= fun v => pure (v, ρ2)) := by
  cases op <;> simp at h <;> simp only [Kernel.CoreSem.eval]

theorem vtyOf_inv {t : Ty} {ctx : Ctx} {s : St} {vt : VTy} {s' : St}
    (h : ((vtyOf t).run ctx).run s = .ok (vt, s')) : valTy? t = some vt ∧ s = s' := by
  unfold vtyOf at h
  cases ht : valTy? t with
  | none => rw [ht] at h; exact (run_fail_inv h).elim
  | some v =>
    rw [ht] at h
    obtain ⟨h1, h2⟩ := pure_inv h
    exact ⟨by rw [h1], h2⟩

/-- One arm of a value `if`: the arm's code, then its value moved into the result slot `d`.
`S` is the state the arm is lowered from (inside `collect`, so its code is empty). -/
theorem arm_spec (p : Core.Program) (call : Oracle) (F : Nat)
    (ih : ∀ (n : Nat) (Γ : Ref.TEnv) (e : Core.Expr) (ctx : Ctx) (s : St) (o : Option Operand)
      (s' : St), Frag1 e = true → ((Ref.lowerE p F Γ e).run ctx).run s = .ok (o, s') →
      s.ghost = false → PureOk p call n Γ e s o s')
    (Γ : Ref.TEnv) (e : Core.Expr) (hf : Frag1 e = true) (d : LocalId) (ctx : Ctx) (S S' : St)
    (u : Unit)
    (h : ((do emit (.mov d (← need (← Ref.lowerE p F Γ e)))).run ctx).run S = .ok (u, S'))
    (hS : S.code = #[]) (hg : S.ghost = false) (_hd : d < S.locals.size) :
    ∃ ce ve S2, S' = { S2 with code := S2.code.push (.mov d ve) } ∧
      S2.code.toList = ce ∧ Grew S S2 ce ∧
      ∀ (n : Nat) (ρ : Kernel.CoreSem.VEnv) (σ : State), Inv Γ ρ S σ →
        (∀ v ρ', Kernel.CoreSem.eval n p ρ e = .ok (v, ρ') →
          SameEnv ρ ρ' ∧ VRel e.ty v ∧ ∃ σ', Reach call (ce ++ [.mov d ve]) σ (.next (σ'.set d (fv v))) ∧
            Same S.locals.size σ σ') ∧
        (Kernel.CoreSem.eval n p ρ e = .trap → ∃ r σ', Reach call (ce ++ [.mov d ve]) σ (.trap r σ')) := by
  obtain ⟨oe, S2, h3, h2⟩ := run_bind_inv h
  obtain ⟨ve, S1, h1, h4⟩ := run_bind_inv h2
  obtain ⟨rfl, rfl⟩ := need_inv h1
  have hS' := emit_inv h4
  obtain ⟨ce, ge, -⟩ := ih 0 Γ e ctx S (some ve) S2 hf h3 hg
  refine ⟨ce, ve, S2, hS', by rw [ge.code, hS]; rfl, ge, ?_⟩
  · intro n ρ σ hi
    obtain ⟨ce', ge', ke⟩ := ih n Γ e ctx S (some ve) S2 hf h3 hg
    rw [Grew.cs_eq ge' ge] at ke
    refine ⟨fun v ρ' he => ?_, fun he => ?_⟩
    · obtain ⟨henv, σ1, hr1, ⟨hv1, hb1, ho1⟩, hs1⟩ := (ke ρ σ hi).1 v ρ' he
      exact ⟨henv, hv1, σ1, reach_seq hr1 (reach_mov ho1 reach_nil), hs1⟩
    · obtain ⟨r, σ1, hr1⟩ := (ke ρ σ hi).2 he
      exact ⟨r, σ1, reach_stop hr1 trivial⟩

/-- One arm of a `Unit` `if`: the arm's code. -/
theorem uarm_spec (p : Core.Program) (call : Oracle) (F : Nat)
    (ih : ∀ (n : Nat) (Γ : Ref.TEnv) (e : Core.Expr) (ctx : Ctx) (s : St) (o : Option Operand)
      (s' : St), Frag1 e = true → ((Ref.lowerE p F Γ e).run ctx).run s = .ok (o, s') →
      s.ghost = false → PureOk p call n Γ e s o s')
    (Γ : Ref.TEnv) (e : Core.Expr) (hf : Frag1 e = true) (hu : e.ty.isUnit = true) (ctx : Ctx)
    (S S' : St) (u : Unit)
    (h : ((do let _ ← Ref.lowerE p F Γ e).run ctx).run S = .ok (u, S'))
    (hS : S.code = #[]) (hg : S.ghost = false) :
    ∃ ce, S'.code.toList = ce ∧ Grew S S' ce ∧
      ∀ (n : Nat) (ρ : Kernel.CoreSem.VEnv) (σ : State), Inv Γ ρ S σ →
        (∀ v ρ', Kernel.CoreSem.eval n p ρ e = .ok (v, ρ') →
          SameEnv ρ ρ' ∧ v = .unit ∧ ∃ σ', Reach call ce σ (.next σ') ∧ Same S.locals.size σ σ') ∧
        (Kernel.CoreSem.eval n p ρ e = .trap → ∃ r σ', Reach call ce σ (.trap r σ')) := by
  obtain ⟨oe, S2, h3, h2⟩ := run_bind_inv h
  obtain ⟨rfl, rfl⟩ := pure_inv h2
  obtain ⟨ce, ge, -⟩ := ih 0 Γ e ctx S oe S2 hf h3 hg
  refine ⟨ce, by rw [ge.code, hS]; rfl, ge, ?_⟩
  intro n ρ σ hi
  obtain ⟨ce', ge', ke⟩ := ih n Γ e ctx S oe S2 hf h3 hg
  rw [Grew.cs_eq ge' ge] at ke
  refine ⟨fun v ρ' he => ?_, fun he => (ke ρ σ hi).2 he⟩
  obtain ⟨henv, σ1, hr1, hres, hs1⟩ := (ke ρ σ hi).1 v ρ' he
  refine ⟨henv, ?_, σ1, hr1, hs1⟩
  cases oe with
  | none => exact hres.2
  | some op =>
    obtain ⟨hv, -, -⟩ := hres
    cases hty : e.ty <;> rw [hty] at hu hv <;> simp [Ty.isUnit, VRel] at hu hv

/-- A value `if` whose condition is not a literal. -/
theorem ite_value (p : Core.Program) (call : Oracle) (F : Nat)
    (ih : ∀ (n : Nat) (Γ : Ref.TEnv) (e : Core.Expr) (ctx : Ctx) (s : St) (o : Option Operand)
      (s' : St), Frag1 e = true → ((Ref.lowerE p F Γ e).run ctx).run s = .ok (o, s') →
      s.ghost = false → PureOk p call n Γ e s o s')
    (n : Nat) (Γ : Ref.TEnv) (t : Ty) (c th el : Core.Expr) (hfc : Frag1 c = true)
    (hft : Frag1 th = true) (hfe : Frag1 el = true) (hcb : c.ty = .bool) (htt : th.ty = t)
    (het : el.ty = t) (hun : t.isUnit = false) (ctx : Ctx) (s : St) (o : Option Operand) (s' : St)
    (hg : s.ghost = false)
    (h : ((Ref.lowerE p F Γ c >>= fun oc => need oc >>= fun cv =>
      iteScheme t cv (Ref.lowerE p F Γ th) (Ref.lowerE p F Γ el)).run ctx).run s = .ok (o, s')) :
    PureOk p call n Γ (.ite t c th el) s o s' := by
  obtain ⟨oc, s1, h1, h2⟩ := run_bind_inv h
  obtain ⟨cv, s2, h3, h4⟩ := run_bind_inv h2
  obtain ⟨rfl, rfl⟩ := need_inv h3
  simp only [iteScheme, hun, Bool.false_eq_true, ↓reduceIte] at h4
  obtain ⟨vt, s3, h5, h6⟩ := run_bind_inv h4
  obtain ⟨-, rfl⟩ := vtyOf_inv h5
  rw [run_bind, fresh_run] at h6
  simp only at h6
  obtain ⟨cc, gc, -⟩ := ih 0 Γ c ctx s (some cv) s1 hfc h1 hg
  have hg1 : s1.ghost = false := gc.ghost.trans hg
  obtain ⟨⟨u1, tb⟩, S2, h7, h8⟩ := run_bind_inv h6
  obtain ⟨T1, hT1, htb, hS2⟩ := collect_inv h7
  obtain ⟨cth, vth, T2, hT2, hT2c, gth, kth⟩ := arm_spec p call F ih Γ th hft s1.locals.size ctx _
    T1 u1 hT1 rfl hg1 (by simp)
  obtain ⟨⟨u2, eb⟩, S3, h9, h10⟩ := run_bind_inv h8
  obtain ⟨E1, hE1, heb, hS3⟩ := collect_inv h9
  have hS2g : S2.ghost = false := by rw [hS2, hT2]; exact gth.ghost.trans hg1
  have hS2s : s1.locals.size < S2.locals.size := by
    rw [hS2, hT2]; have := gth.size; simp only [Array.size_push] at this ⊢; omega
  obtain ⟨cel, vel, E2, hE2, hE2c, gel, kel⟩ := arm_spec p call F ih Γ el hfe s1.locals.size ctx _
    E1 u2 hE1 rfl hS2g hS2s
  obtain ⟨u3, S4, h11, h12⟩ := run_bind_inv h10
  have hS4 := emit_inv h11
  obtain ⟨rfl, rfl⟩ := pure_inv h12
  have htb' : tb = cth ++ [.mov s1.locals.size vth] := by
    rw [htb, hT2, Array.toList_push, hT2c]
  have heb' : eb = cel ++ [.mov s1.locals.size vel] := by
    rw [heb, hE2, Array.toList_push, hE2c]
  subst htb' heb'
  -- what the lowering did to the state
  have hsz : s1.locals.size < S4.locals.size := by
    rw [hS4, hS3, hE2]; have := gel.size; simp only at this ⊢; omega
  have gall : Grew s S4 (cc ++ [.ite cv (cth ++ [.mov s1.locals.size vth])
      (cel ++ [.mov s1.locals.size vel])]) := by
    refine ⟨?_, Nat.le_trans gc.size (Nat.le_of_lt hsz), ?_, ?_, ?_, ?_⟩
    · rw [hS4, hS3, hS2]; simp only [Array.toList_push, gc.code, List.append_assoc]
    · rw [hS4, hS3, hE2, gel.vars, hS2, hT2, gth.vars, gc.vars]
    · rw [hS4, hS3, hE2, gel.varSlots, hS2, hT2, gth.varSlots, gc.varSlots]
    · rw [hS4, hS3, hE2, gel.ghost, hS2, hT2, gth.ghost, gc.ghost]
    · rw [hS4, hS3, hE2, gel.labels, hS2, hT2, gth.labels, gc.labels]
  refine ⟨_, gall, fun ρ σ hi => ?_⟩
  cases n with
  | zero => exact ⟨fun v ρ' he => by simp [eval_zero] at he, fun he => by simp [eval_zero] at he⟩
  | succ n =>
  obtain ⟨cc', gc', kc⟩ := ih n Γ c ctx s (some cv) s1 hfc h1 hg
  rw [Grew.cs_eq gc' gc] at kc
  have arms : ∀ v ρ1, Kernel.CoreSem.eval n p ρ c = .ok (v, ρ1) →
      ∃ σ1, Reach call cc σ (.next σ1) ∧ SameEnv ρ ρ1 ∧ opnd σ1 cv = some (fv v) ∧
        VRel .bool v ∧ Same s.locals.size σ σ1 ∧ Inv Γ ρ1 s1 σ1 := by
    intro v ρ1 hec
    obtain ⟨henv1, σ1, hr1, ⟨hv1, hb1, ho1⟩, hs1⟩ := (kc ρ σ hi).1 v ρ1 hec
    rw [hcb] at hv1
    exact ⟨σ1, hr1, henv1, ho1, hv1, hs1, (hi.env henv1).mono gc.vars gc.size hs1⟩
  refine ⟨fun v ρ' he => ?_, fun he => ?_⟩
  · simp only [Kernel.CoreSem.eval] at he
    obtain ⟨⟨vc, ρ1⟩, hec, hm⟩ := R_bind_ok he
    obtain ⟨σ1, hr1, henv1, ho1, hv1, hs1, hi1⟩ := arms vc ρ1 hec
    cases vc <;> simp only [VRel] at hv1
    rename_i b
    cases b
    · dsimp only at hm
      obtain ⟨⟨r, ρ2⟩, her, hm2⟩ := R_bind_ok hm
      simp only [Kernel.CoreSem.pure_ok] at hm2
      injection hm2 with hm2; injection hm2 with e1 e2; subst e1 e2
      obtain ⟨henv2, hvr, σ2, hr2, hs2⟩ := (kel n ρ1 σ1 (hi1.mono (by rw [hS2, hT2, gth.vars])
        (Nat.le_of_lt hS2s) (Same.refl _ _))).1 r ρ2 her
      refine ⟨SameEnv.restore henv1 henv2, σ2.set s1.locals.size (fv r), reach_seq hr1 (reach_ite ho1 ?_),
        ⟨by rw [← het]; exact hvr, hsz, opnd_set_self _ _ _⟩, ?_⟩
      · simp only [fv, Bool.toNat_false, ne_eq, not_true_eq_false, ↓reduceIte, List.append_nil]
        exact hr2
      · exact (hs1.trans (hs2.mono (Nat.le_trans gc.size (Nat.le_of_lt hS2s)))).trans
          (Same.set gc.size)
    · dsimp only at hm
      obtain ⟨⟨r, ρ2⟩, her, hm2⟩ := R_bind_ok hm
      simp only [Kernel.CoreSem.pure_ok] at hm2
      injection hm2 with hm2; injection hm2 with e1 e2; subst e1 e2
      obtain ⟨henv2, hvr, σ2, hr2, hs2⟩ := (kth n ρ1 σ1 (hi1.mono rfl (by simp)
        (Same.refl _ _))).1 r ρ2 her
      refine ⟨SameEnv.restore henv1 henv2, σ2.set s1.locals.size (fv r), reach_seq hr1 (reach_ite ho1 ?_),
        ⟨by rw [← htt]; exact hvr, hsz, opnd_set_self _ _ _⟩, ?_⟩
      · simp only [fv, Bool.toNat_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte,
          List.append_nil]
        exact hr2
      · exact (hs1.trans (hs2.mono (Nat.le_trans gc.size (by simp)))).trans (Same.set gc.size)
  · simp only [Kernel.CoreSem.eval] at he
    rcases R_bind_trap he with hec | ⟨⟨vc, ρ1⟩, hec, hm⟩
    · obtain ⟨r, σ1, hr1⟩ := (kc ρ σ hi).2 hec
      exact ⟨r, σ1, reach_stop hr1 trivial⟩
    obtain ⟨σ1, hr1, henv1, ho1, hv1, hs1, hi1⟩ := arms vc ρ1 hec
    cases vc <;> simp only [VRel] at hv1
    rename_i b
    cases b
    · dsimp only at hm
      rcases R_bind_trap hm with her | ⟨⟨r, ρ2⟩, her, hm2⟩
      · obtain ⟨rr, σ2, hr2⟩ := (kel n ρ1 σ1 (hi1.mono (by rw [hS2, hT2, gth.vars])
          (Nat.le_of_lt hS2s) (Same.refl _ _))).2 her
        refine ⟨rr, σ2, reach_seq hr1 (reach_ite ho1 ?_)⟩
        simp only [fv, Bool.toNat_false, ne_eq, not_true_eq_false, ↓reduceIte, List.append_nil]
        exact hr2
      · simp only [Kernel.CoreSem.pure_ok] at hm2; cases hm2
    · dsimp only at hm
      rcases R_bind_trap hm with her | ⟨⟨r, ρ2⟩, her, hm2⟩
      · obtain ⟨rr, σ2, hr2⟩ := (kth n ρ1 σ1 (hi1.mono rfl (by simp) (Same.refl _ _))).2 her
        refine ⟨rr, σ2, reach_seq hr1 (reach_ite ho1 ?_)⟩
        simp only [fv, Bool.toNat_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte,
          List.append_nil]
        exact hr2
      · simp only [Kernel.CoreSem.pure_ok] at hm2; cases hm2

/-- A `Unit` `if` whose condition is not a literal. -/
theorem ite_unit (p : Core.Program) (call : Oracle) (F : Nat)
    (ih : ∀ (n : Nat) (Γ : Ref.TEnv) (e : Core.Expr) (ctx : Ctx) (s : St) (o : Option Operand)
      (s' : St), Frag1 e = true → ((Ref.lowerE p F Γ e).run ctx).run s = .ok (o, s') →
      s.ghost = false → PureOk p call n Γ e s o s')
    (n : Nat) (Γ : Ref.TEnv) (t : Ty) (c th el : Core.Expr) (hfc : Frag1 c = true)
    (hft : Frag1 th = true) (hfe : Frag1 el = true) (hcb : c.ty = .bool) (htt : th.ty = t)
    (het : el.ty = t) (hun : t.isUnit = true) (ctx : Ctx) (s : St) (o : Option Operand) (s' : St)
    (hg : s.ghost = false)
    (h : ((Ref.lowerE p F Γ c >>= fun oc => need oc >>= fun cv =>
      iteScheme t cv (Ref.lowerE p F Γ th) (Ref.lowerE p F Γ el)).run ctx).run s = .ok (o, s')) :
    PureOk p call n Γ (.ite t c th el) s o s' := by
  obtain ⟨oc, s1, h1, h2⟩ := run_bind_inv h
  obtain ⟨cv, s2, h3, h4⟩ := run_bind_inv h2
  obtain ⟨rfl, rfl⟩ := need_inv h3
  simp only [iteScheme, hun, ↓reduceIte] at h4
  obtain ⟨cc, gc, -⟩ := ih 0 Γ c ctx s (some cv) s1 hfc h1 hg
  have hg1 : s1.ghost = false := gc.ghost.trans hg
  obtain ⟨⟨u1, tb⟩, S2, h7, h8⟩ := run_bind_inv h4
  obtain ⟨T1, hT1, htb, hS2⟩ := collect_inv h7
  obtain ⟨cth, hT1c, gth, kth⟩ := uarm_spec p call F ih Γ th hft (by rw [htt]; exact hun) ctx _
    T1 u1 hT1 rfl hg1
  obtain ⟨⟨u2, eb⟩, S3, h9, h10⟩ := run_bind_inv h8
  obtain ⟨E1, hE1, heb, hS3⟩ := collect_inv h9
  have hS2g : S2.ghost = false := by rw [hS2]; exact gth.ghost.trans hg1
  obtain ⟨cel, hE1c, gel, kel⟩ := uarm_spec p call F ih Γ el hfe (by rw [het]; exact hun) ctx _
    E1 u2 hE1 rfl hS2g
  obtain ⟨u3, S4, h11, h12⟩ := run_bind_inv h10
  have hS4 := emit_inv h11
  obtain ⟨rfl, rfl⟩ := pure_inv h12
  rw [hT1c] at htb
  rw [hE1c] at heb
  subst tb; subst eb
  have gall : Grew s S4 (cc ++ [.ite cv cth cel]) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hS4, hS3, hS2]; simp only [Array.toList_push, gc.code, List.append_assoc]
    · rw [hS4, hS3]; have := gel.size; have := gth.size; have := gc.size; rw [hS2] at *; simp only at *; omega
    · rw [hS4, hS3, gel.vars, hS2, gth.vars, gc.vars]
    · rw [hS4, hS3, gel.varSlots, hS2, gth.varSlots, gc.varSlots]
    · rw [hS4, hS3, gel.ghost, hS2, gth.ghost, gc.ghost]
    · rw [hS4, hS3, gel.labels, hS2, gth.labels, gc.labels]
  refine ⟨_, gall, fun ρ σ hi => ?_⟩
  cases n with
  | zero => exact ⟨fun v ρ' he => by simp [eval_zero] at he, fun he => by simp [eval_zero] at he⟩
  | succ n =>
  obtain ⟨cc', gc', kc⟩ := ih n Γ c ctx s (some cv) s1 hfc h1 hg
  rw [Grew.cs_eq gc' gc] at kc
  have arms : ∀ v ρ1, Kernel.CoreSem.eval n p ρ c = .ok (v, ρ1) →
      ∃ σ1, Reach call cc σ (.next σ1) ∧ SameEnv ρ ρ1 ∧ opnd σ1 cv = some (fv v) ∧
        VRel .bool v ∧ Same s.locals.size σ σ1 ∧ Inv Γ ρ1 s1 σ1 := by
    intro v ρ1 hec
    obtain ⟨henv1, σ1, hr1, ⟨hv1, hb1, ho1⟩, hs1⟩ := (kc ρ σ hi).1 v ρ1 hec
    rw [hcb] at hv1
    exact ⟨σ1, hr1, henv1, ho1, hv1, hs1, (hi.env henv1).mono gc.vars gc.size hs1⟩
  have hiT : ∀ ρ1 σ1, Inv Γ ρ1 s1 σ1 → Inv Γ ρ1 { s1 with code := #[] } σ1 :=
    fun ρ1 σ1 hi1 => hi1.mono rfl (Nat.le_refl _) (Same.refl _ _)
  have hiE : ∀ ρ1 σ1, Inv Γ ρ1 s1 σ1 → Inv Γ ρ1 { S2 with code := #[] } σ1 :=
    fun ρ1 σ1 hi1 => hi1.mono (by rw [hS2, gth.vars]) (by rw [hS2]; exact gth.size)
      (Same.refl _ _)
  refine ⟨fun v ρ' he => ?_, fun he => ?_⟩
  · simp only [Kernel.CoreSem.eval] at he
    obtain ⟨⟨vc, ρ1⟩, hec, hm⟩ := R_bind_ok he
    obtain ⟨σ1, hr1, henv1, ho1, hv1, hs1, hi1⟩ := arms vc ρ1 hec
    cases vc <;> simp only [VRel] at hv1
    rename_i b
    cases b
    · dsimp only at hm
      obtain ⟨⟨r, ρ2⟩, her, hm2⟩ := R_bind_ok hm
      simp only [Kernel.CoreSem.pure_ok] at hm2
      injection hm2 with hm2; injection hm2 with e1 e2; subst e1 e2
      obtain ⟨henv2, hvr, σ2, hr2, hs2⟩ := (kel n ρ1 σ1 (hiE ρ1 σ1 hi1)).1 r ρ2 her
      refine ⟨SameEnv.restore henv1 henv2, σ2, reach_seq hr1 (reach_ite ho1 ?_), ⟨hun, hvr⟩,
        hs1.trans (hs2.mono (by rw [hS2]; exact Nat.le_trans gc.size gth.size))⟩
      simp only [fv, Bool.toNat_false, ne_eq, not_true_eq_false, ↓reduceIte, List.append_nil]
      exact hr2
    · dsimp only at hm
      obtain ⟨⟨r, ρ2⟩, her, hm2⟩ := R_bind_ok hm
      simp only [Kernel.CoreSem.pure_ok] at hm2
      injection hm2 with hm2; injection hm2 with e1 e2; subst e1 e2
      obtain ⟨henv2, hvr, σ2, hr2, hs2⟩ := (kth n ρ1 σ1 (hiT ρ1 σ1 hi1)).1 r ρ2 her
      refine ⟨SameEnv.restore henv1 henv2, σ2, reach_seq hr1 (reach_ite ho1 ?_), ⟨hun, hvr⟩,
        hs1.trans (hs2.mono gc.size)⟩
      simp only [fv, Bool.toNat_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte,
        List.append_nil]
      exact hr2
  · simp only [Kernel.CoreSem.eval] at he
    rcases R_bind_trap he with hec | ⟨⟨vc, ρ1⟩, hec, hm⟩
    · obtain ⟨r, σ1, hr1⟩ := (kc ρ σ hi).2 hec
      exact ⟨r, σ1, reach_stop hr1 trivial⟩
    obtain ⟨σ1, hr1, henv1, ho1, hv1, hs1, hi1⟩ := arms vc ρ1 hec
    cases vc <;> simp only [VRel] at hv1
    rename_i b
    cases b
    · dsimp only at hm
      rcases R_bind_trap hm with her | ⟨⟨r, ρ2⟩, her, hm2⟩
      · obtain ⟨rr, σ2, hr2⟩ := (kel n ρ1 σ1 (hiE ρ1 σ1 hi1)).2 her
        refine ⟨rr, σ2, reach_seq hr1 (reach_ite ho1 ?_)⟩
        simp only [fv, Bool.toNat_false, ne_eq, not_true_eq_false, ↓reduceIte, List.append_nil]
        exact hr2
      · simp only [Kernel.CoreSem.pure_ok] at hm2; cases hm2
    · dsimp only at hm
      rcases R_bind_trap hm with her | ⟨⟨r, ρ2⟩, her, hm2⟩
      · obtain ⟨rr, σ2, hr2⟩ := (kth n ρ1 σ1 (hiT ρ1 σ1 hi1)).2 her
        refine ⟨rr, σ2, reach_seq hr1 (reach_ite ho1 ?_)⟩
        simp only [fv, Bool.toNat_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte,
          List.append_nil]
        exact hr2
      · simp only [Kernel.CoreSem.pure_ok] at hm2; cases hm2

theorem lowerE_pure (p : Core.Program) (call : Oracle) :
    ∀ (F n : Nat) (Γ : Ref.TEnv) (e : Core.Expr) (ctx : Ctx) (s : St) (o : Option Operand)
      (s' : St), Frag1 e = true → ((Ref.lowerE p F Γ e).run ctx).run s = .ok (o, s') →
      s.ghost = false → PureOk p call n Γ e s o s' := by
  intro F
  induction F with
  | zero =>
    intro n Γ e ctx s o s' _ h
    simp only [Ref.lowerE] at h
    exact (run_fail_inv h).elim
  | succ F ih =>
    intro n Γ e ctx s o s' hf h hg
    cases e with
    | lit t k =>
      simp only [Ref.lowerE] at h
      obtain ⟨ht, h⟩ := unless_inv h
      obtain ⟨w, s1, h1, h2⟩ := run_bind_inv h
      obtain ⟨hw, rfl⟩ := wOfTy_inv h1
      obtain ⟨rfl, rfl⟩ := pure_inv h2
      cases t <;> simp only [Ty.isUInt, Bool.false_eq_true] at ht
      rename_i cw
      simp only [scalarW?, Option.some.injEq] at hw; subst hw
      refine pureOk_const p call n Γ _ s _ ?_ ?_
      · intro ρ σ v ρ' _ he
        cases n with
        | zero => simp [eval_zero] at he
        | succ n =>
          simp only [Kernel.CoreSem.eval] at he
          split at he <;> cases he
          exact ⟨fun _ => rfl, ⟨rfl, by assumption⟩, trivial, rfl⟩
      · intro ρ he
        cases n with
        | zero => simp [eval_zero] at he
        | succ n => simp only [Kernel.CoreSem.eval] at he; split at he <;> cases he
    | boolLit t b =>
      simp only [Ref.lowerE] at h
      obtain ⟨ht, h⟩ := unless_inv h
      obtain ⟨rfl, rfl⟩ := pure_inv h
      have := sameTy_eq ht; subst this
      refine pureOk_const p call n Γ _ s _ ?_ ?_
      · intro ρ σ v ρ' _ he
        cases n with
        | zero => simp [eval_zero] at he
        | succ n =>
          simp only [Kernel.CoreSem.eval] at he; cases he
          exact ⟨fun _ => rfl, trivial, trivial, by cases b <;> rfl⟩
      · intro ρ he
        cases n with
        | zero => simp [eval_zero] at he
        | succ n => simp only [Kernel.CoreSem.eval] at he; cases he
    | unit t =>
      simp only [Ref.lowerE] at h
      obtain ⟨ht, h⟩ := unless_inv h
      obtain ⟨rfl, rfl⟩ := pure_inv h
      refine pureOk_const p call n Γ _ s _ ?_ ?_
      · intro ρ σ v ρ' _ he
        cases n with
        | zero => simp [eval_zero] at he
        | succ n =>
          simp only [Kernel.CoreSem.eval] at he; cases he
          exact ⟨fun _ => rfl, ht, rfl⟩
      · intro ρ he
        cases n with
        | zero => simp [eval_zero] at he
        | succ n => simp only [Kernel.CoreSem.eval] at he; cases he
    | var t x m =>
      simp only [Ref.lowerE] at h
      cases hx : Γ.lookup x with
      | none => rw [hx] at h; exact (run_fail_inv h).elim
      | some u =>
        rw [hx] at h
        simp only at h
        obtain ⟨hu, h0⟩ := unless_inv h
        clear h
        simp only [Bool.and_eq_true] at hu
        have hut := sameTy_eq hu.1; subst hut
        rw [run_get_bind] at h0
        have key : ∀ ob : Option Operand, (∀ ρ σ v b, Inv Γ ρ s σ → ρ.lookup x = some v →
            s.vars[x]? = some b → BindOk σ s u v b → ResOk u ob v σ s.locals.size) →
            o = ob → s = s' → PureOk p call n Γ (.var u x m) s o s' := by
          rintro ob hob rfl rfl
          refine pureOk_const p call n Γ _ s _ ?_ ?_
          · intro ρ σ v ρ' hi he
            cases n with
            | zero => simp [eval_zero] at he
            | succ n =>
              simp only [Kernel.CoreSem.eval] at he
              obtain ⟨v1, b, hv1, hb, hok⟩ := hi x u hx
              rw [hv1] at he; cases he
              exact ⟨fun _ => rfl, hob ρ σ v b hi hv1 hb hok⟩
          · intro ρ he
            cases n with
            | zero => simp [eval_zero] at he
            | succ n =>
              simp only [Kernel.CoreSem.eval] at he
              split at he <;> cases he
        cases hb : s.vars[x]? with
        | none => rw [hb] at h0; exact (run_fail_inv h0).elim
        | some b =>
          rw [hb] at h0
          cases b with
          | val ob =>
            obtain ⟨h1, h2⟩ := pure_inv h0
            refine key ob (fun ρ σ v b hi hv hb' hok => ?_) h1.symm h2
            rw [hb] at hb'; cases hb'
            cases ob with
            | none => exact hok.elim
            | some o => exact hok
          | slot id w =>
            obtain ⟨h1, h2⟩ := pure_inv h0
            refine key (some (.local id)) (fun ρ σ v b hi hv hb' hok => ?_) h1.symm h2
            rw [hb] at hb'; cases hb'
            obtain ⟨k1, k2, k3⟩ := hok
            exact ⟨k1, k2, k3⟩
          | mem q => exact (run_fail_inv h0).elim
          | slice q l => exact (run_fail_inv h0).elim
    | unary t op a =>
      simp only [Ref.lowerE] at h
      obtain ⟨hc, h0⟩ := unless_inv h
      clear h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hat, hop⟩ := hc
      have hat := sameTy_eq hat
      have hfa : Frag1 a = true := by simpa [Frag1] using hf
      obtain ⟨oa, s1, h1, h2⟩ := run_bind_inv h0
      obtain ⟨v, s2, h3, h4⟩ := run_bind_inv h2
      obtain ⟨rfl, rfl⟩ := need_inv h3
      obtain ⟨w, hw⟩ : ∃ w, scalarW? t = some w := by
        cases op <;> cases t <;> simp_all [Ty.isUInt, Ref.sameTy, scalarW?]
      obtain ⟨res, s3, hr, cu, gu, bu, ku⟩ := unaryScheme_sound t w hw op v ctx s1
      obtain ⟨rfl, rfl⟩ := run_det h4 hr
      obtain ⟨ca, ga, -⟩ := ih 0 Γ a ctx s (some v) s1 hfa h1 hg
      refine ⟨ca ++ cu, ga.trans gu, fun ρ σ hi => ⟨fun r ρ' he => ?_, fun he => ?_⟩⟩
      · cases n with
        | zero => simp [eval_zero] at he
        | succ n =>
          obtain ⟨ca', ga', ka⟩ := ih n Γ a ctx s (some v) s1 hfa h1 hg
          rw [Grew.cs_eq ga' ga] at ka
          simp only [Kernel.CoreSem.eval] at he
          obtain ⟨⟨va, ρ1⟩, hea, hm⟩ := R_bind_ok he
          have hu : evalUnary op va = some r ∧ ρ' = ρ1 := by
            cases op <;> cases va <;> dsimp only at hm <;>
              (try simp only [Kernel.CoreSem.pure_ok] at hm) <;> cases hm <;> exact ⟨rfl, rfl⟩
          obtain ⟨hu, rfl⟩ := hu
          obtain ⟨henv, σ1, hr1, ⟨hv1, hb1, ho1⟩, hs1⟩ := (ka ρ σ hi).1 va ρ' hea
          rw [hat] at hv1
          obtain ⟨σ2, hr2, ho2, hs2⟩ := ku call σ1 va r hv1 ho1 hu
          exact ⟨henv, σ2, reach_seq hr1 hr2, ⟨evalUnary_vrel t op va r hv1 hu, bu, ho2⟩,
            hs1.trans (hs2.mono ga.size)⟩
      · cases n with
        | zero => simp [eval_zero] at he
        | succ n =>
          obtain ⟨ca', ga', ka⟩ := ih n Γ a ctx s (some v) s1 hfa h1 hg
          rw [Grew.cs_eq ga' ga] at ka
          simp only [Kernel.CoreSem.eval] at he
          rcases R_bind_trap he with hea | ⟨⟨va, ρ1⟩, hea, hm⟩
          · obtain ⟨r, σ1, hr1⟩ := (ka ρ σ hi).2 hea
            exact ⟨r, σ1, reach_stop hr1 trivial⟩
          · cases op <;> cases va <;> simp at hm
    | cast t k a =>
      simp only [Ref.lowerE] at h
      obtain ⟨hc, h0⟩ := unless_inv h
      clear h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨htu, hsa⟩ := hc
      have hfa : Frag1 a = true := by simpa [Frag1] using hf
      obtain ⟨oa, s1, h1, h2⟩ := run_bind_inv h0
      obtain ⟨v, s2, h3, h4⟩ := run_bind_inv h2
      obtain ⟨rfl, rfl⟩ := need_inv h3
      obtain ⟨tw, s3, h5, h6⟩ := run_bind_inv h4
      obtain ⟨htw, rfl⟩ := wOfTy_inv h5
      obtain ⟨fw, s4, h7, h8⟩ := run_bind_inv h6
      obtain ⟨hfw, rfl⟩ := wOfTy_inv h7
      cases t <;> simp only [Ty.isUInt, Bool.false_eq_true] at htu
      rename_i cw
      simp only [scalarW?, Option.some.injEq] at htw; subst htw
      have haty : a.ty = .bool ∨ ∃ cw', a.ty = .uint cw' := by
        revert hsa; cases a.ty <;> simp [Ref.sty]
      obtain ⟨ca, ga, -⟩ := ih 0 Γ a ctx s (some v) s1 hfa h1 hg
      have hg1 : s1.ghost = false := ga.ghost.trans hg
      obtain ⟨res, s5, hr, cu, gu, bu, ku⟩ := castScheme_sound cw a.ty haty k fw hfw v ctx s1 hg1
      obtain ⟨rfl, rfl⟩ := run_det h8 hr
      refine ⟨ca ++ cu, ga.trans gu, fun ρ σ hi => ⟨fun r ρ' he => ?_, fun he => ?_⟩⟩
      · cases n with
        | zero => simp [eval_zero] at he
        | succ n =>
          obtain ⟨ca', ga', ka⟩ := ih n Γ a ctx s (some v) s1 hfa h1 hg
          rw [Grew.cs_eq ga' ga] at ka
          simp only [Kernel.CoreSem.eval] at he
          obtain ⟨⟨va, ρ1⟩, hea, hm⟩ := R_bind_ok he
          obtain ⟨r1, hc1, hm2⟩ := R_bind_ok hm
          simp only [Kernel.CoreSem.pure_ok] at hm2; injection hm2 with hm2; injection hm2 with e1 e2; subst e1 e2
          obtain ⟨henv, σ1, hr1, ⟨hv1, hb1, ho1⟩, hs1⟩ := (ka ρ σ hi).1 va ρ1 hea
          obtain ⟨σ2, hr2, ho2, hs2⟩ := (ku call σ1 va hv1 hb1 ho1).1 r1 hc1
          exact ⟨henv, σ2, reach_seq hr1 hr2, ⟨evalCast_vrel cw k va r1 hc1, bu hb1, ho2⟩,
            hs1.trans (hs2.mono ga.size)⟩
      · cases n with
        | zero => simp [eval_zero] at he
        | succ n =>
          obtain ⟨ca', ga', ka⟩ := ih n Γ a ctx s (some v) s1 hfa h1 hg
          rw [Grew.cs_eq ga' ga] at ka
          simp only [Kernel.CoreSem.eval] at he
          rcases R_bind_trap he with hea | ⟨⟨va, ρ1⟩, hea, hm⟩
          · obtain ⟨r, σ1, hr1⟩ := (ka ρ σ hi).2 hea
            exact ⟨r, σ1, reach_stop hr1 trivial⟩
          · rcases R_bind_trap hm with hc1 | ⟨r1, hc1, hm2⟩
            · obtain ⟨henv, σ1, hr1, ⟨hv1, hb1, ho1⟩, hs1⟩ := (ka ρ σ hi).1 va ρ1 hea
              obtain ⟨σ2, hr2⟩ := (ku call σ1 va hv1 hb1 ho1).2 hc1
              exact ⟨_, σ2, reach_seq hr1 hr2⟩
            · simp only [Kernel.CoreSem.pure_ok] at hm2; cases hm2
    | binary t pos op l r =>
      simp only [Frag1, Bool.and_eq_true] at hf
      obtain ⟨hfl, hfr⟩ := hf
      simp only [Ref.lowerE] at h
      by_cases hsc : op = .and ∨ op = .or
      · simp only [hsc, ↓reduceIte] at h
        obtain ⟨hc, h0⟩ := unless_inv h
        clear h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨htb, hlb⟩, hrb⟩ := hc
        have htb := sameTy_eq htb
        have hlb := sameTy_eq hlb
        have hrb := sameTy_eq hrb
        obtain ⟨ol, s1, h1, h2⟩ := run_bind_inv h0
        obtain ⟨lv, s2, h3, h4⟩ := run_bind_inv h2
        obtain ⟨rfl, rfl⟩ := need_inv h3
        obtain ⟨ro, h5, rfl⟩ := run_map_inv h4
        unfold shortCircuit at h5
        rw [run_bind, fresh_run] at h5
        simp only at h5
        obtain ⟨⟨u, rb⟩, s6, h6, h7⟩ := run_bind_inv h5
        obtain ⟨s7, h8, hbody, hs6⟩ := collect_inv h6
        obtain ⟨ro', s8, h9, h10⟩ := run_bind_inv h8
        have hs7 := emit_inv h10
        obtain ⟨orr, s9, h11, h12⟩ := run_bind_inv h9
        obtain ⟨rfl, rfl⟩ := need_inv h12
        obtain ⟨cl, gl, -⟩ := ih 0 Γ l ctx s (some lv) s1 hfl h1 hg
        have hg1 : s1.ghost = false := gl.ghost.trans hg
        obtain ⟨cr, gr, -⟩ := ih 0 Γ r ctx _ (some ro') s9 hfr h11 hg1
        subst hs7 hs6
        simp only at hbody
        -- the code of the right operand, then the move into the result slot
        have hrb' : rb = cr ++ [.mov s1.locals.size ro'] := by
          rw [hbody, Array.toList_push, gr.code]; rfl
        subst hrb'
        have hgr := gr
        obtain ⟨-, grs, grv, grsl, grg, grl⟩ := hgr
        simp only [Array.size_push] at grs
        -- the code: the left operand, then one branch
        have key : ∀ (X : Inst) (s10 : St), s10.code = s1.code.push X →
            s10.locals = s9.locals → s10.vars = s9.vars → s10.varSlots = s9.varSlots →
            s10.ghost = s9.ghost → s10.labels = s9.labels → Grew s s10 (cl ++ [X]) := by
          intro X s10 e1 e2 e3 e4 e5 e6
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [e1]; simp only [Array.toList_push, gl.code, List.append_assoc]
          · rw [e2]; have := gl.size; omega
          · rw [e3, grv, gl.vars]
          · rw [e4, grsl, gl.varSlots]
          · rw [e5, grg, gl.ghost]
          · rw [e6, grl, gl.labels]
        rcases hsc with rfl | rfl
        · -- `l && r`
          simp only [show (Core.BinOp.and == .and) = true from rfl, ↓reduceIte] at h7
          obtain ⟨u2, s10, h13, h14⟩ := run_bind_inv h7
          have hs10 := emit_inv h13
          obtain ⟨rfl, rfl⟩ := pure_inv h14
          refine ⟨_, key (.ite lv (cr ++ [.mov s1.locals.size ro']) [.mov s1.locals.size .false_])
            _ (by rw [hs10]) (by rw [hs10]) (by rw [hs10]) (by rw [hs10]) (by rw [hs10])
            (by rw [hs10]), fun ρ σ hi => ?_⟩
          have hsz : s1.locals.size < s10.locals.size := by
            rw [hs10]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) grs
          cases n with
          | zero => exact ⟨fun v ρ' he => by simp [eval_zero] at he, fun he => by simp [eval_zero] at he⟩
          | succ n =>
          obtain ⟨cl', gl', kl⟩ := ih n Γ l ctx s (some lv) s1 hfl h1 hg
          rw [Grew.cs_eq gl' gl] at kl
          obtain ⟨cr', gr', kr⟩ := ih n Γ r ctx _ (some ro') s9 hfr h11 hg1
          rw [Grew.cs_eq gr' gr] at kr
          refine ⟨fun v ρ' he => ?_, fun he => ?_⟩
          · simp only [Kernel.CoreSem.eval] at he
            obtain ⟨⟨vl, ρ1⟩, hel, hm⟩ := R_bind_ok he
            obtain ⟨henv1, σ1, hr1, ⟨hv1, hbl, ho1⟩, hs1⟩ := (kl ρ σ hi).1 vl ρ1 hel
            rw [hlb] at hv1
            cases vl <;> simp only [VRel] at hv1
            rename_i b
            cases b
            · dsimp only at hm
              simp only [Kernel.CoreSem.pure_ok] at hm
              injection hm with hm; injection hm with e1 e2; subst e1 e2
              refine ⟨henv1, _, reach_seq hr1 (reach_ite ho1 ?_), ⟨by rw [htb]; trivial,
                hsz, opnd_set_self _ _ _⟩, hs1.trans (Same.set gl.size)⟩
              simp only [fv, Bool.toNat_false, ne_eq, not_true_eq_false, ↓reduceIte,
                List.append_nil]
              exact reach_mov rfl reach_nil
            · dsimp only at hm
              obtain ⟨⟨vr, ρ2⟩, her, hm2⟩ := R_bind_ok hm
              have hi1 := (hi.env henv1).mono gl.vars gl.size hs1
              obtain ⟨henv2, σ2, hr2, ⟨hv2, hbr, ho2⟩, hs2⟩ := (kr ρ1 σ1 (hi1.mono rfl (by simp) (Same.refl _ _))).1 vr ρ2 her
              rw [hrb] at hv2
              cases vr <;> simp only [VRel] at hv2
              rename_i c
              simp only [Kernel.CoreSem.pure_ok] at hm2
              injection hm2 with hm2; injection hm2 with e1 e2; subst e1 e2
              refine ⟨SameEnv.restore henv1 henv2, σ2.set s1.locals.size (fv (.bool c)), reach_seq hr1 (reach_ite ho1 ?_),
                ⟨by rw [htb]; trivial, hsz, opnd_set_self _ _ _⟩, ?_⟩
              · simp only [fv, Bool.toNat_true, ne_eq, Nat.one_ne_zero, not_false_eq_true,
                  ↓reduceIte, List.append_nil]
                exact reach_seq hr2 (reach_mov ho2 reach_nil)
              · exact (hs1.trans ((hs2.mono (by simp; have := gl.size; omega)))).trans
                  (Same.set gl.size)
          · simp only [Kernel.CoreSem.eval] at he
            rcases R_bind_trap he with hel | ⟨⟨vl, ρ1⟩, hel, hm⟩
            · obtain ⟨rr, σ1, hr1⟩ := (kl ρ σ hi).2 hel
              exact ⟨rr, σ1, reach_stop hr1 trivial⟩
            obtain ⟨henv1, σ1, hr1, ⟨hv1, hbl, ho1⟩, hs1⟩ := (kl ρ σ hi).1 vl ρ1 hel
            rw [hlb] at hv1
            cases vl <;> simp only [VRel] at hv1
            rename_i b
            cases b
            · dsimp only at hm; simp only [Kernel.CoreSem.pure_ok] at hm; cases hm
            · dsimp only at hm
              have hi1 := (hi.env henv1).mono gl.vars gl.size hs1
              rcases R_bind_trap hm with her | ⟨⟨vr, ρ2⟩, her, hm2⟩
              · obtain ⟨rr, σ2, hr2⟩ := (kr ρ1 σ1 (hi1.mono rfl (by simp) (Same.refl _ _))).2 her
                refine ⟨rr, σ2, reach_seq hr1 (reach_ite ho1 ?_)⟩
                simp only [fv, Bool.toNat_true, ne_eq, Nat.one_ne_zero, not_false_eq_true,
                  ↓reduceIte, List.append_nil]
                exact reach_stop hr2 trivial
              · cases vr <;> simp at hm2
        · -- `l || r`
          simp only [show (Core.BinOp.or == .and) = false from rfl, Bool.false_eq_true,
            ↓reduceIte] at h7
          obtain ⟨u2, s10, h13, h14⟩ := run_bind_inv h7
          have hs10 := emit_inv h13
          obtain ⟨rfl, rfl⟩ := pure_inv h14
          refine ⟨_, key (.ite lv [.mov s1.locals.size .true_] (cr ++ [.mov s1.locals.size ro']))
            _ (by rw [hs10]) (by rw [hs10]) (by rw [hs10]) (by rw [hs10]) (by rw [hs10])
            (by rw [hs10]), fun ρ σ hi => ?_⟩
          have hsz : s1.locals.size < s10.locals.size := by
            rw [hs10]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) grs
          cases n with
          | zero => exact ⟨fun v ρ' he => by simp [eval_zero] at he, fun he => by simp [eval_zero] at he⟩
          | succ n =>
          obtain ⟨cl', gl', kl⟩ := ih n Γ l ctx s (some lv) s1 hfl h1 hg
          rw [Grew.cs_eq gl' gl] at kl
          obtain ⟨cr', gr', kr⟩ := ih n Γ r ctx _ (some ro') s9 hfr h11 hg1
          rw [Grew.cs_eq gr' gr] at kr
          refine ⟨fun v ρ' he => ?_, fun he => ?_⟩
          · simp only [Kernel.CoreSem.eval] at he
            obtain ⟨⟨vl, ρ1⟩, hel, hm⟩ := R_bind_ok he
            obtain ⟨henv1, σ1, hr1, ⟨hv1, hbl, ho1⟩, hs1⟩ := (kl ρ σ hi).1 vl ρ1 hel
            rw [hlb] at hv1
            cases vl <;> simp only [VRel] at hv1
            rename_i b
            cases b
            · dsimp only at hm
              obtain ⟨⟨vr, ρ2⟩, her, hm2⟩ := R_bind_ok hm
              have hi1 := (hi.env henv1).mono gl.vars gl.size hs1
              obtain ⟨henv2, σ2, hr2, ⟨hv2, hbr, ho2⟩, hs2⟩ :=
                (kr ρ1 σ1 (hi1.mono rfl (by simp) (Same.refl _ _))).1 vr ρ2 her
              rw [hrb] at hv2
              cases vr <;> simp only [VRel] at hv2
              rename_i c
              simp only [Kernel.CoreSem.pure_ok] at hm2
              injection hm2 with hm2; injection hm2 with e1 e2; subst e1 e2
              refine ⟨SameEnv.restore henv1 henv2, σ2.set s1.locals.size (fv (.bool c)),
                reach_seq hr1 (reach_ite ho1 ?_), ⟨by rw [htb]; trivial, hsz, opnd_set_self _ _ _⟩, ?_⟩
              · simp only [fv, Bool.toNat_false, ne_eq, not_true_eq_false, ↓reduceIte,
                  List.append_nil]
                exact reach_seq hr2 (reach_mov ho2 reach_nil)
              · exact (hs1.trans ((hs2.mono (by simp; have := gl.size; omega)))).trans
                  (Same.set gl.size)
            · dsimp only at hm
              simp only [Kernel.CoreSem.pure_ok] at hm
              injection hm with hm; injection hm with e1 e2; subst e1 e2
              refine ⟨henv1, _, reach_seq hr1 (reach_ite ho1 ?_), ⟨by rw [htb]; trivial,
                hsz, opnd_set_self _ _ _⟩, hs1.trans (Same.set gl.size)⟩
              simp only [fv, Bool.toNat_true, ne_eq, Nat.one_ne_zero, not_false_eq_true,
                ↓reduceIte, List.append_nil]
              exact reach_mov rfl reach_nil
          · simp only [Kernel.CoreSem.eval] at he
            rcases R_bind_trap he with hel | ⟨⟨vl, ρ1⟩, hel, hm⟩
            · obtain ⟨rr, σ1, hr1⟩ := (kl ρ σ hi).2 hel
              exact ⟨rr, σ1, reach_stop hr1 trivial⟩
            obtain ⟨henv1, σ1, hr1, ⟨hv1, hbl, ho1⟩, hs1⟩ := (kl ρ σ hi).1 vl ρ1 hel
            rw [hlb] at hv1
            cases vl <;> simp only [VRel] at hv1
            rename_i b
            cases b
            · dsimp only at hm
              have hi1 := (hi.env henv1).mono gl.vars gl.size hs1
              rcases R_bind_trap hm with her | ⟨⟨vr, ρ2⟩, her, hm2⟩
              · obtain ⟨rr, σ2, hr2⟩ := (kr ρ1 σ1 (hi1.mono rfl (by simp) (Same.refl _ _))).2 her
                refine ⟨rr, σ2, reach_seq hr1 (reach_ite ho1 ?_)⟩
                simp only [fv, Bool.toNat_false, ne_eq, not_true_eq_false, ↓reduceIte,
                  List.append_nil]
                exact reach_stop hr2 trivial
              · cases vr <;> simp at hm2
            · dsimp only at hm; simp only [Kernel.CoreSem.pure_ok] at hm; cases hm
      · simp only [hsc, ↓reduceIte] at h
        obtain ⟨hc, h0⟩ := unless_inv h
        clear h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨⟨hu, hsl⟩, hrl⟩, htr⟩ := hc
        have hrl := sameTy_eq hrl
        have htr := sameTy_eq htr
        obtain ⟨ol, s1, h1, h2⟩ := run_bind_inv h0
        obtain ⟨lv, s2, h3, h4⟩ := run_bind_inv h2
        obtain ⟨rfl, rfl⟩ := need_inv h3
        have hsplit : ∃ lv' s3, (∃ cs, Grew s1 s3 cs ∧ (Below s1.locals.size lv →
            Below s3.locals.size lv' ∧ ∀ (call : Oracle) (σ : State) (x : Nat),
              opnd σ lv = some x → ∃ σ', Reach call cs σ (.next σ') ∧ opnd σ' lv' = some x ∧
                Same s1.locals.size σ σ')) ∧
            (((Ref.lowerE p F Γ r >>= fun o => need o >>= fun rv => wOfTy l.ty >>= fun w =>
              binScheme op w lv' rv >>= fun res => pure (some res)).run ctx).run s3 =
              .ok (o, s')) := by
          by_cases hp : pureE r = true
          · simp only [hp, ↓reduceIte] at h4
            obtain ⟨lv', s3, h5, h6⟩ := run_bind_inv h4
            obtain ⟨rfl, rfl⟩ := pure_inv h5
            exact ⟨lv, s1, ⟨[], Grew.refl _, fun hb => ⟨hb, fun _ σ x hx =>
              ⟨σ, reach_nil, hx, Same.refl _ _⟩⟩⟩, h6⟩
          · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h4
            obtain ⟨lv', s3, h5, h6⟩ := run_bind_inv h4
            exact ⟨lv', s3, stabilize_spec h5, h6⟩
        obtain ⟨lv', s3, ⟨cst, gst, kst⟩, h6⟩ := hsplit
        obtain ⟨orr, s4, h7, h8⟩ := run_bind_inv h6
        obtain ⟨rv, s5, h9, h10⟩ := run_bind_inv h8
        obtain ⟨rfl, rfl⟩ := need_inv h9
        obtain ⟨w, s6, h11, h12⟩ := run_bind_inv h10
        obtain ⟨hw, rfl⟩ := wOfTy_inv h11
        obtain ⟨res, s7, h13, h14⟩ := run_bind_inv h12
        obtain ⟨rfl, rfl⟩ := pure_inv h14
        obtain ⟨cl, gl, -⟩ := ih 0 Γ l ctx s (some lv) s1 hfl h1 hg
        have hg3 : s3.ghost = false := gst.ghost.trans (gl.ghost.trans hg)
        obtain ⟨cr, gr, -⟩ := ih 0 Γ r ctx s3 (some rv) s4 hfr h7 hg3
        have hg4 : s4.ghost = false := gr.ghost.trans hg3
        obtain ⟨res', s8, hb1, cb, gb, bb, kb⟩ := binScheme_sound op hu l.ty w hw lv' rv ctx s4 hg4
        obtain ⟨rfl, rfl⟩ := run_det h13 hb1
        have gall := ((gl.trans gst).trans gr).trans gb
        rw [List.append_assoc, List.append_assoc] at gall
        refine ⟨cl ++ (cst ++ (cr ++ cb)), gall,
          fun ρ σ hi => ⟨fun v ρ' he => ?_, fun he => ?_⟩⟩
        · cases n with
          | zero => simp [eval_zero] at he
          | succ n =>
            obtain ⟨cl', gl', kl⟩ := ih n Γ l ctx s (some lv) s1 hfl h1 hg
            rw [Grew.cs_eq gl' gl] at kl
            obtain ⟨cr', gr', kr⟩ := ih n Γ r ctx s3 (some rv) s4 hfr h7 hg3
            rw [Grew.cs_eq gr' gr] at kr
            rw [eval_binary n p ρ t pos op l r hsc] at he
            obtain ⟨⟨x, ρ1⟩, hel, he2⟩ := R_bind_ok he
            obtain ⟨⟨y, ρ2⟩, her, he3⟩ := R_bind_ok he2
            obtain ⟨v1, hb, he4⟩ := R_bind_ok he3
            simp only [Kernel.CoreSem.pure_ok] at he4
            injection he4 with he4; injection he4 with e1 e2; subst e1 e2
            obtain ⟨henv1, σ1, hr1, ⟨hv1, hbl, ho1⟩, hs1⟩ := (kl ρ σ hi).1 x ρ1 hel
            obtain ⟨hb3, kst'⟩ := kst hbl
            obtain ⟨σ2, hr2, ho2, hs2⟩ := kst' call σ1 (fv x) ho1
            have hi2 : Inv Γ ρ1 s3 σ2 :=
              ((hi.env henv1).mono gl.vars gl.size hs1).mono gst.vars gst.size hs2
            obtain ⟨henv2, σ3, hr3, ⟨hv3, hbr, ho3⟩, hs3⟩ := (kr ρ1 σ2 hi2).1 y ρ2 her
            rw [hrl] at hv3
            have ho2' : opnd σ3 lv' = some (fv x) := by rw [opnd_same hb3 hs3]; exact ho2
            obtain ⟨σ4, hr4, ho4, hs4⟩ := ((kb call σ3 x y hv1 hv3 (hb3.mono gr.size) hbr ho2' ho3).1
              v1 hb)
            refine ⟨henv1.trans henv2, σ4, reach_seq hr1 (reach_seq hr2 (reach_seq hr3 hr4)), ?_, ?_⟩
            · rw [htr]
              exact ⟨evalBin_vrel op l.ty x y v1 hv1 hv3 hb, bb, ho4⟩
            · exact ((hs1.trans (hs2.mono gl.size)).trans (hs3.mono (Nat.le_trans gl.size gst.size))).trans
                (hs4.mono (Nat.le_trans (Nat.le_trans gl.size gst.size) gr.size))
        · cases n with
          | zero => simp [eval_zero] at he
          | succ n =>
            obtain ⟨cl', gl', kl⟩ := ih n Γ l ctx s (some lv) s1 hfl h1 hg
            rw [Grew.cs_eq gl' gl] at kl
            obtain ⟨cr', gr', kr⟩ := ih n Γ r ctx s3 (some rv) s4 hfr h7 hg3
            rw [Grew.cs_eq gr' gr] at kr
            rw [eval_binary n p ρ t pos op l r hsc] at he
            rcases R_bind_trap he with hel | ⟨⟨x, ρ1⟩, hel, he2⟩
            · obtain ⟨rr, σ1, hr1⟩ := (kl ρ σ hi).2 hel
              exact ⟨rr, σ1, reach_stop hr1 trivial⟩
            obtain ⟨henv1, σ1, hr1, ⟨hv1, hbl, ho1⟩, hs1⟩ := (kl ρ σ hi).1 x ρ1 hel
            obtain ⟨hb3, kst'⟩ := kst hbl
            obtain ⟨σ2, hr2, ho2, hs2⟩ := kst' call σ1 (fv x) ho1
            have hi2 : Inv Γ ρ1 s3 σ2 :=
              ((hi.env henv1).mono gl.vars gl.size hs1).mono gst.vars gst.size hs2
            rcases R_bind_trap he2 with her | ⟨⟨y, ρ2⟩, her, he3⟩
            · obtain ⟨rr, σ3, hr3⟩ := (kr ρ1 σ2 hi2).2 her
              exact ⟨rr, σ3, reach_seq hr1 (reach_seq hr2 (reach_stop hr3 trivial))⟩
            obtain ⟨henv2, σ3, hr3, ⟨hv3, hbr, ho3⟩, hs3⟩ := (kr ρ1 σ2 hi2).1 y ρ2 her
            rw [hrl] at hv3
            have ho2' : opnd σ3 lv' = some (fv x) := by rw [opnd_same hb3 hs3]; exact ho2
            rcases R_bind_trap he3 with hb | ⟨v1, hb, he4⟩
            · obtain ⟨σ4, hr4⟩ := (kb call σ3 x y hv1 hv3 (hb3.mono gr.size) hbr ho2' ho3).2 hb
              exact ⟨_, σ4, reach_seq hr1 (reach_seq hr2 (reach_seq hr3 hr4))⟩
            · simp only [Kernel.CoreSem.pure_ok] at he4; cases he4
    | ite t c th el =>
      simp only [Frag1, Bool.and_eq_true] at hf
      obtain ⟨⟨hfc, hft⟩, hfe⟩ := hf
      cases c with
      | boolLit ct b =>
        -- a literal condition: only the arm it picks is lowered (as `Lower.scalar` does)
        simp only [Ref.lowerE] at h
        obtain ⟨hc, h0⟩ := unless_inv h
        clear h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨⟨-, htt⟩, het⟩, -⟩ := hc
        have htt := sameTy_eq htt
        have het := sameTy_eq het
        have key : ∀ (a : Core.Expr), Frag1 a = true → a.ty = t →
            ((Ref.lowerE p F Γ a).run ctx).run s = .ok (o, s') →
            (∀ m ρ, Kernel.CoreSem.eval (m + 1) p ρ (.ite t (.boolLit ct b) th el) =
              (Kernel.CoreSem.eval m p ρ a >>= fun (r, ρ2) =>
                pure (r, Kernel.CoreSem.restore ρ ρ2))) →
            PureOk p call n Γ (.ite t (.boolLit ct b) th el) s o s' := by
          intro a hfa hat h0 heq
          obtain ⟨ca, ga, -⟩ := ih 0 Γ a ctx s o s' hfa h0 hg
          refine ⟨ca, ga, fun ρ σ hi => ?_⟩
          cases n with
          | zero => exact ⟨fun v ρ' he => by simp [eval_zero] at he, fun he => by simp [eval_zero] at he⟩
          | succ n =>
          obtain ⟨ca', ga', ka⟩ := ih n Γ a ctx s o s' hfa h0 hg
          rw [Grew.cs_eq ga' ga] at ka
          rw [heq] at ⊢
          refine ⟨fun v ρ' he => ?_, fun he => ?_⟩
          · obtain ⟨⟨r, ρ2⟩, hea, hm⟩ := R_bind_ok he
            simp only [Kernel.CoreSem.pure_ok] at hm
            injection hm with hm; injection hm with e1 e2; subst e1 e2
            obtain ⟨henv, σ1, hr1, hres, hs1⟩ := (ka ρ σ hi).1 r ρ2 hea
            refine ⟨SameEnv.restore (SameEnv.refl ρ) henv, σ1, hr1, ?_, hs1⟩
            show ResOk t o r σ1 s'.locals.size
            rw [← hat]; exact hres
          · rcases R_bind_trap he with hea | ⟨⟨r, ρ2⟩, hea, hm⟩
            · exact (ka ρ σ hi).2 hea
            · simp only [Kernel.CoreSem.pure_ok] at hm; cases hm
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at h0
          refine key el hfe het h0 (fun m ρ => ?_)
          cases m with
          | zero => simp [Kernel.CoreSem.eval]
          | succ m => simp only [Kernel.CoreSem.eval]; rfl
        · simp only [↓reduceIte] at h0
          refine key th hft htt h0 (fun m ρ => ?_)
          cases m with
          | zero => simp [Kernel.CoreSem.eval]
          | succ m => simp only [Kernel.CoreSem.eval]; rfl
      | _ =>
        first
          | (exfalso; simp [Frag1] at hfc; done)
          | (simp only [Ref.lowerE] at h
             obtain ⟨hc, h0⟩ := unless_inv h
             clear h
             simp only [Bool.and_eq_true] at hc
             obtain ⟨⟨⟨hcb, htt⟩, het⟩, -⟩ := hc
             have hcb := sameTy_eq hcb
             have htt := sameTy_eq htt
             have het := sameTy_eq het
             cases hu : t.isUnit
             · exact ite_value p call F ih n Γ t _ th el hfc hft hfe hcb htt het hu ctx s o s' hg h0
             · exact ite_unit p call F ih n Γ t _ th el hfc hft hfe hcb htt het hu ctx s o s' hg h0)
    | _ => simp [Frag1] at hf


/-! ## Statements, blocks, loops and calls

The statement fragment (`FragE`, `FragS`): calls, blocks and `if`s whose arms are blocks
appear where a statement consumes a value (`let`, an assignment, an expression statement, an
arm of an `if`, the result of a block, a function body); operands of operators, conditions,
loop bounds and call arguments are pure (`Frag1`), so `lowerE_pure` covers them. -/

mutual
def FragE : Core.Expr → Bool
  | .block _ ss r => FragSs ss && FragE r
  | .ite _ c th el => Frag1 c && FragE th && FragE el
  | .call _ _ _ args => args.all fun a => match a with
    | .val e => Frag1 e
    | _ => false
  | e => Frag1 e

def FragSs : List Core.Stmt → Bool
  | [] => true
  | s :: ss => FragS s && FragSs ss

def FragS : Core.Stmt → Bool
  | .let _ _ _ _ init => FragE init
  | .assign _ (.var ..) v => FragE v
  | .expr _ e => FragE e
  | .forRange _ _ _ lo hi body => Frag1 lo && Frag1 hi && FragSs body
  | _ => false
end

theorem FragSs.mem : ∀ {ss : List Core.Stmt} {st : Core.Stmt}, FragSs ss = true → st ∈ ss → FragS st = true
  | s :: ss, st, h, hm => by
    simp only [FragSs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h.1
    · exact FragSs.mem h.2 hm

theorem FragE.brkArm {e : Core.Expr} (h : FragE e = true) : Kernel.CoreSem.brkArm? e = none := by
  unfold Kernel.CoreSem.brkArm?
  split
  · rename_i ss _
    split
    · rename_i hl
      simp only [FragE, Bool.and_eq_true] at h
      have := FragSs.mem h.1 (List.mem_of_getLast? hl)
      simp [FragS] at this
    · rfl
  · rfl

/-- The fragment has no `break`: its loops are `CoreSem.loop`. -/
theorem FragSs.brkTail {body : List Core.Stmt} (h : FragSs body = true) :
    Kernel.CoreSem.brkTail? body = none := by
  unfold Kernel.CoreSem.brkTail?
  split <;> try rfl
  all_goals
    rename_i hl
    have := FragSs.mem h (List.mem_of_getLast? hl)
    simp only [FragS, FragE, Bool.and_eq_true] at this
    simp [FragE.brkArm this.1.2]

/-- A value operand that is not a variable's slot (so an assignment cannot change it). -/
def NotSlot (s : St) : Operand → Prop
  | .local i => s.varSlots.contains i = false
  | .imm .. => True

/-- What the bindings of the variables in scope are, whatever their values: each is a value
operand that is allocated and not a slot, or a slot of its own. -/
structure Bound (Γ : Ref.TEnv) (s : St) : Prop where
  bind : ∀ x t, Γ.lookup x = some t → ∃ b, s.vars[x]? = some b ∧
    match b with
    | .val (some o) => Below s.locals.size o ∧ NotSlot s o
    | .slot id _ => id < s.locals.size ∧ s.varSlots.contains id = true
    | _ => False
  distinct : ∀ x y t u i j wi wj, Γ.lookup x = some t → Γ.lookup y = some u →
    s.vars[x]? = some (.slot i wi) → s.vars[y]? = some (.slot j wj) → i = j → x = y
  slotsLt : ∀ i, s.varSlots.contains i = true → i < s.locals.size

/-- Code that writes only locals allocated after `s` or slots of `s`. -/
def Frame (s : St) (σ σ' : State) : Prop :=
  ∀ i, i < s.locals.size → s.varSlots.contains i = false → σ'.env[i]? = σ.env[i]?

theorem Frame.of_same {s : St} {σ σ' : State} (h : Same s.locals.size σ σ') : Frame s σ σ' :=
  fun i hi _ => h i hi

theorem setVar_lookup (ρ : Kernel.CoreSem.VEnv) (x y : String) (v : Value) :
    (Kernel.CoreSem.setVar ρ x v).lookup y = if y = x then some v else ρ.lookup y := by
  unfold Kernel.CoreSem.setVar
  by_cases h : y = x
  · subst h; simp
  · simp only [List.lookup_cons, h, ↓reduceIte]
    have hb : (y == x) = false := by simp [h]
    rw [hb]
    simp only
    induction ρ with
    | nil => rfl
    | cons p rest ih =>
      obtain ⟨z, w⟩ := p
      by_cases hz : z = x
      · subst hz; simp [List.lookup_cons, ih, hb]
      · simp only [List.filter_cons, bne_iff_ne, ne_eq, hz, not_false_eq_true, ↓reduceIte,
          List.lookup_cons]
        split <;> simp_all

theorem vars_insert (m : Std.HashMap String Binding) (x y : String) (b : Binding) :
    (m.insert x b)[y]? = if y = x then some b else m[y]? := by
  rw [Std.HashMap.getElem?_insert]
  by_cases h : y = x
  · subst h; simp
  · have : (x == y) = false := by simp [Ne.symm h]
    simp [this, h]

theorem slots_insert (m : Std.HashSet LocalId) (i j : LocalId) :
    (m.insert i).contains j = (i == j || m.contains j) := Std.HashSet.contains_insert

theorem reach_mono {N N' : Nat} (h : N ≤ N') (m : Module) {cs : List Inst} {σ : State} {o : Out}
    (hr : Reach (runM N m) cs σ o) : Reach (runM N' m) cs σ o := by
  obtain ⟨k, hk, ho⟩ := hr
  exact ⟨k + 0, by rw [exec_mono (runM_mono' h m) k 0 cs σ (by rw [hk]; exact ho), hk], ho⟩

/-- What lowering code in scope `Γ` did to the state: appended `cs`, allocated locals, kept
the bindings of `Γ`, added slots only among the new locals, kept the ghost flag. -/
structure Ext (Γ : Ref.TEnv) (s s' : St) (cs : List Inst) : Prop where
  code : s'.code.toList = s.code.toList ++ cs
  size : s.locals.size ≤ s'.locals.size
  vars : ∀ x t, Γ.lookup x = some t → s'.vars[x]? = s.vars[x]?
  slotsOld : ∀ i, s.varSlots.contains i = true → s'.varSlots.contains i = true
  slotsNew : ∀ i, s'.varSlots.contains i = true →
    s.varSlots.contains i = true ∨ (s.locals.size ≤ i ∧ i < s'.locals.size)
  ghost : s'.ghost = s.ghost

theorem Ext.of_grew {Γ : Ref.TEnv} {s s' : St} {cs : List Inst} (h : Grew s s' cs) :
    Ext Γ s s' cs :=
  ⟨h.code, h.size, fun x _ _ => by rw [h.vars], fun i hi => by rw [h.varSlots]; exact hi,
    fun i hi => Or.inl (by rw [← h.varSlots]; exact hi), h.ghost⟩

theorem Ext.refl (Γ : Ref.TEnv) (s : St) : Ext Γ s s [] :=
  Ext.of_grew (Grew.refl s)

theorem Ext.trans {Γ : Ref.TEnv} {s1 s2 s3 : St} {c1 c2 : List Inst} (h1 : Ext Γ s1 s2 c1)
    (h2 : Ext Γ s2 s3 c2) : Ext Γ s1 s3 (c1 ++ c2) := by
  refine ⟨by rw [h2.code, h1.code, List.append_assoc], Nat.le_trans h1.size h2.size,
    fun x t hx => (h2.vars x t hx).trans (h1.vars x t hx),
    fun i hi => h2.slotsOld i (h1.slotsOld i hi), fun i hi => ?_, h2.ghost.trans h1.ghost⟩
  rcases h2.slotsNew i hi with h | ⟨h3, h4⟩
  · rcases h1.slotsNew i h with h | ⟨h5, h6⟩
    · exact Or.inl h
    · exact Or.inr ⟨h5, Nat.lt_of_lt_of_le h6 h2.size⟩
  · exact Or.inr ⟨Nat.le_trans h1.size h3, h4⟩

theorem Ext.cs_eq {Γ Γ' : Ref.TEnv} {s s' : St} {c1 c2 : List Inst} (h1 : Ext Γ s s' c1)
    (h2 : Ext Γ' s s' c2) : c1 = c2 :=
  List.append_cancel_left (h1.code.symm.trans h2.code)

/-- `Ext` for a smaller scope. -/
theorem Ext.sub {Γ Γ' : Ref.TEnv} {s s' : St} {cs : List Inst} (h : Ext Γ' s s' cs)
    (hΓ : ∀ x t, Γ.lookup x = some t → Γ'.lookup x = some t) : Ext Γ s s' cs :=
  ⟨h.code, h.size, fun x t hx => h.vars x t (hΓ x t hx), h.slotsOld, h.slotsNew, h.ghost⟩

theorem Bound.ext {Γ : Ref.TEnv} {s s' : St} {cs : List Inst} (hb : Bound Γ s)
    (h : Ext Γ s s' cs) : Bound Γ s' := by
  refine ⟨fun x t hx => ?_, fun x y t u i j wi wj hx hy hi hj hij => ?_, fun i hi => ?_⟩
  · obtain ⟨b, hb1, hb2⟩ := hb.bind x t hx
    refine ⟨b, by rw [h.vars x t hx]; exact hb1, ?_⟩
    match b, hb2 with
    | .val (some o), ⟨k1, k2⟩ =>
      refine ⟨k1.mono h.size, ?_⟩
      cases o with
      | imm => trivial
      | «local» i =>
        simp only [NotSlot] at k2 ⊢
        cases hc : s'.varSlots.contains i
        · rfl
        · rcases h.slotsNew i hc with h1 | ⟨h1, _⟩
          · rw [k2] at h1; cases h1
          · simp only [Below] at k1; omega
    | .slot id _, ⟨k1, k2⟩ => exact ⟨Nat.lt_of_lt_of_le k1 h.size, h.slotsOld id k2⟩
  · rw [h.vars x t hx] at hi; rw [h.vars y u hy] at hj
    exact hb.distinct x y t u i j wi wj hx hy hi hj hij
  · rcases h.slotsNew i hi with h1 | ⟨_, h2⟩
    · exact Nat.lt_of_lt_of_le (hb.slotsLt i h1) h.size
    · exact h2

theorem Inv.ext {Γ : Ref.TEnv} {ρ : Kernel.CoreSem.VEnv} {s s' : St} {cs : List Inst}
    {σ σ' : State} (hi : Inv Γ ρ s σ) (h : Ext Γ s s' cs) (hs : Same s.locals.size σ σ') :
    Inv Γ ρ s' σ' := by
  intro x t hx
  obtain ⟨v, b, hv, hb, hok⟩ := hi x t hx
  refine ⟨v, b, hv, by rw [h.vars x t hx]; exact hb, ?_⟩
  match b, hok with
  | .val (some o), ⟨k1, k2, k3⟩ => exact ⟨k1, k2.mono h.size, by rw [opnd_same k2 hs]; exact k3⟩
  | .slot id _, ⟨k1, k2, k3⟩ => exact ⟨k1, Nat.lt_of_lt_of_le k2 h.size, by rw [hs id k2]; exact k3⟩

theorem Frame.trans {s s' : St} {σ1 σ2 σ3 : State} {Γ : Ref.TEnv} {cs : List Inst}
    (h1 : Frame s σ1 σ2) (hx : Ext Γ s s' cs) (h2 : Frame s' σ2 σ3) : Frame s σ1 σ3 := by
  intro i hi hc
  have hc' : s'.varSlots.contains i = false := by
    cases h : s'.varSlots.contains i
    · rfl
    · rcases hx.slotsNew i h with h' | ⟨h', _⟩
      · rw [hc] at h'; cases h'
      · omega
  rw [h2 i (Nat.lt_of_lt_of_le hi hx.size) hc', h1 i hi hc]

/-- The statement for one expression of the statement fragment. -/
def ExprOk (p : Core.Program) (m : Module) (n : Nat) (Γ : Ref.TEnv) (e : Core.Expr) (s : St)
    (o : Option Operand) (s' : St) : Prop :=
  ∃ cs, Ext Γ s s' cs ∧
    ∀ (ρ : Kernel.CoreSem.VEnv) (σ : State), Bound Γ s → Inv Γ ρ s σ →
      (∀ v ρ', Kernel.CoreSem.eval n p ρ e = .ok (v, ρ') →
        ∃ N σ', Reach (runM N m) cs σ (.next σ') ∧ Inv Γ ρ' s' σ' ∧
          ResOk e.ty o v σ' s'.locals.size ∧ Frame s σ σ') ∧
      (Kernel.CoreSem.eval n p ρ e = .trap → ∃ N r σ', Reach (runM N m) cs σ (.trap r σ'))

/-- A pure expression (`lowerE_pure`) in the statement fragment's terms. -/
theorem exprOk_of_pure (p : Core.Program) (m : Module) (n : Nat) (Γ : Ref.TEnv) (e : Core.Expr)
    (s : St) (o : Option Operand) (s' : St) (h : PureOk p (runM 0 m) n Γ e s o s') :
    ExprOk p m n Γ e s o s' := by
  obtain ⟨cs, g, k⟩ := h
  refine ⟨cs, Ext.of_grew g, fun ρ σ _ hi => ⟨fun v ρ' he => ?_, fun he => ?_⟩⟩
  · obtain ⟨henv, σ', hr, hres, hs⟩ := (k ρ σ hi).1 v ρ' he
    exact ⟨0, σ', hr, (hi.env henv).ext (Ext.of_grew g) hs, hres, Frame.of_same hs⟩
  · obtain ⟨r, σ', hr⟩ := (k ρ σ hi).2 he
    exact ⟨0, r, σ', hr⟩

/-- The statement for one statement: the scope after it, what lowering it did to the state,
and what its code does when `CoreSem.exec` runs it to an environment or a trap. -/
def StmtOk (p : Core.Program) (m : Module) (n : Nat) (Γ : Ref.TEnv) (st : Core.Stmt) (s : St)
    (Γ' : Ref.TEnv) (s' : St) : Prop :=
  (∀ x t, Γ.lookup x = some t → Γ'.lookup x = some t) ∧
  ∃ cs, Ext Γ s s' cs ∧
    ∀ (ρ : Kernel.CoreSem.VEnv) (σ : State), Bound Γ s → Inv Γ ρ s σ →
      (∀ ρ', Kernel.CoreSem.exec n p ρ st = .ok ρ' →
        ∃ N σ', Reach (runM N m) cs σ (.next σ') ∧ Bound Γ' s' ∧ Inv Γ' ρ' s' σ' ∧
          Frame s σ σ') ∧
      (Kernel.CoreSem.exec n p ρ st = .trap → ∃ N r σ', Reach (runM N m) cs σ (.trap r σ'))

/-- The same for a list of statements (`CoreSem.execs`). -/
def StmtsOk (p : Core.Program) (m : Module) (n : Nat) (Γ : Ref.TEnv) (ss : List Core.Stmt)
    (s : St) (Γ' : Ref.TEnv) (s' : St) : Prop :=
  (∀ x t, Γ.lookup x = some t → Γ'.lookup x = some t) ∧
  ∃ cs, Ext Γ s s' cs ∧
    ∀ (ρ : Kernel.CoreSem.VEnv) (σ : State), Bound Γ s → Inv Γ ρ s σ →
      (∀ ρ', Kernel.CoreSem.execs n p ρ ss = .ok ρ' →
        ∃ N σ', Reach (runM N m) cs σ (.next σ') ∧ Bound Γ' s' ∧ Inv Γ' ρ' s' σ' ∧
          Frame s σ σ') ∧
      (Kernel.CoreSem.execs n p ρ ss = .trap → ∃ N r σ', Reach (runM N m) cs σ (.trap r σ'))

theorem bindVar_run (x : String) (b : Binding) (ctx : Ctx) (s : St) :
    ((bindVar x b).run ctx).run s =
      .ok ((), { s with vars := s.vars.insert x b, vcFields := s.vcFields.erase x }) := rfl

theorem exec_zero {p : Core.Program} {ρ : Kernel.CoreSem.VEnv} {st : Core.Stmt} :
    Kernel.CoreSem.exec 0 p ρ st = .err := by simp [Kernel.CoreSem.exec]

theorem execs_zero {p : Core.Program} {ρ : Kernel.CoreSem.VEnv} {ss : List Core.Stmt} :
    Kernel.CoreSem.execs 0 p ρ ss = .err := by simp [Kernel.CoreSem.execs]

/-- Two runs of `Reach` with different oracle fuels, at the larger. -/
theorem reach_seqN {m : Module} {N1 N2 : Nat} {c1 c2 : List Inst} {σ σ1 : State} {o : Out}
    (h1 : Reach (runM N1 m) c1 σ (.next σ1)) (h2 : Reach (runM N2 m) c2 σ1 o) :
    Reach (runM (max N1 N2) m) (c1 ++ c2) σ o :=
  reach_seq (reach_mono (Nat.le_max_left _ _) m h1) (reach_mono (Nat.le_max_right _ _) m h2)

theorem reach_stopN {m : Module} {N1 : Nat} {c1 c2 : List Inst} {σ : State} {o : Out}
    (h1 : Reach (runM N1 m) c1 σ o) (hs : Stops o) : Reach (runM N1 m) (c1 ++ c2) σ o :=
  reach_stop h1 hs

/-- An expression statement. -/
theorem stmt_expr (p : Core.Program) (m : Module) (N : Nat) (Γ : Ref.TEnv) (pos : Pos)
    (e : Core.Expr) (s : St) (o : Option Operand) (s1 : St)
    (hS : ExprOk p m 0 Γ e s o s1) (hT : ∀ n, N = n + 1 → ExprOk p m n Γ e s o s1) :
    StmtOk p m N Γ (.expr pos e) s Γ s1 := by
  obtain ⟨cs, ge, -⟩ := hS
  refine ⟨fun x t h => h, cs, ge, fun ρ σ hb hi => ?_⟩
  cases N with
  | zero => exact ⟨fun ρ' he => by simp [exec_zero] at he, fun he => by simp [exec_zero] at he⟩
  | succ n =>
  obtain ⟨cs', ge', ke⟩ := hT n rfl
  rw [Ext.cs_eq ge' ge] at ke
  refine ⟨fun ρ' he => ?_, fun he => ?_⟩
  · simp only [Kernel.CoreSem.exec] at he
    obtain ⟨⟨v, ρ1⟩, hev, hm⟩ := R_bind_ok he
    simp only [Kernel.CoreSem.pure_ok] at hm
    injection hm with hm; subst hm
    obtain ⟨N', σ', hr, hi', -, hf⟩ := (ke ρ σ hb hi).1 v ρ1 hev
    exact ⟨N', σ', hr, hb.ext ge, hi', hf⟩
  · simp only [Kernel.CoreSem.exec] at he
    rcases R_bind_trap he with hev | ⟨⟨v, ρ1⟩, hev, hm⟩
    · exact (ke ρ σ hb hi).2 hev
    · simp only [Kernel.CoreSem.pure_ok] at hm; cases hm

/-- No statements. -/
theorem stmts_nil (p : Core.Program) (m : Module) (N : Nat) (Γ : Ref.TEnv) (s : St) :
    StmtsOk p m N Γ [] s Γ s := by
  refine ⟨fun x t h => h, [], Ext.refl Γ s, fun ρ σ hb hi => ?_⟩
  cases N with
  | zero => exact ⟨fun ρ' he => by simp [execs_zero] at he, fun he => by simp [execs_zero] at he⟩
  | succ n =>
    refine ⟨fun ρ' he => ?_, fun he => ?_⟩
    · simp only [Kernel.CoreSem.execs] at he; cases he
      exact ⟨0, σ, reach_nil, hb, hi, fun _ _ _ => rfl⟩
    · simp only [Kernel.CoreSem.execs] at he; cases he

/-- A statement, then the rest. -/
theorem stmts_cons (p : Core.Program) (m : Module) (N : Nat) (Γ Γ1 Γ' : Ref.TEnv)
    (st : Core.Stmt) (ss : List Core.Stmt) (s s1 s2 : St)
    (hS1 : StmtOk p m 0 Γ st s Γ1 s1) (hS2 : StmtsOk p m 0 Γ1 ss s1 Γ' s2)
    (hT1 : ∀ n, N = n + 1 → StmtOk p m n Γ st s Γ1 s1)
    (hT2 : ∀ n, N = n + 1 → StmtsOk p m n Γ1 ss s1 Γ' s2) :
    StmtsOk p m N Γ (st :: ss) s Γ' s2 := by
  obtain ⟨hΓ1, c1, g1, -⟩ := hS1
  obtain ⟨hΓ2, c2, g2, -⟩ := hS2
  refine ⟨fun x t h => hΓ2 x t (hΓ1 x t h), c1 ++ c2, g1.trans (g2.sub hΓ1),
    fun ρ σ hb hi => ?_⟩
  cases N with
  | zero => exact ⟨fun ρ' he => by simp [execs_zero] at he, fun he => by simp [execs_zero] at he⟩
  | succ n =>
  obtain ⟨-, c1', g1', k1⟩ := hT1 n rfl
  rw [Ext.cs_eq g1' g1] at k1
  obtain ⟨-, c2', g2', k2⟩ := hT2 n rfl
  rw [Ext.cs_eq g2' g2] at k2
  refine ⟨fun ρ' he => ?_, fun he => ?_⟩
  · simp only [Kernel.CoreSem.execs] at he
    obtain ⟨ρ1, he1, he2⟩ := R_bind_ok he
    obtain ⟨N1, σ1, hr1, hb1, hi1, hf1⟩ := (k1 ρ σ hb hi).1 ρ1 he1
    obtain ⟨N2, σ2, hr2, hb2, hi2, hf2⟩ := (k2 ρ1 σ1 hb1 hi1).1 ρ' he2
    exact ⟨max N1 N2, σ2, reach_seqN hr1 hr2, hb2, hi2, hf1.trans g1 hf2⟩
  · simp only [Kernel.CoreSem.execs] at he
    rcases R_bind_trap he with he1 | ⟨ρ1, he1, he2⟩
    · obtain ⟨N1, r, σ1, hr1⟩ := (k1 ρ σ hb hi).2 he1
      exact ⟨N1, r, σ1, reach_stop hr1 trivial⟩
    · obtain ⟨N1, σ1, hr1, hb1, hi1, hf1⟩ := (k1 ρ σ hb hi).1 ρ1 he1
      obtain ⟨N2, r, σ2, hr2⟩ := (k2 ρ1 σ1 hb1 hi1).2 he2
      exact ⟨max N1 N2, r, σ2, reach_seqN hr1 hr2⟩

/-- Leaving a scope keeps the outer variables (`CoreSem.restore`). -/
theorem Inv.restore {Γ Γ' : Ref.TEnv} {ρ ρ2 : Kernel.CoreSem.VEnv} {s : St} {σ : State}
    (hΓ : ∀ x t, Γ.lookup x = some t → Γ'.lookup x = some t)
    (hdom : ∀ x t, Γ.lookup x = some t → (ρ.lookup x).isSome)
    (h : Inv Γ' ρ2 s σ) : Inv Γ (Kernel.CoreSem.restore ρ ρ2) s σ := by
  intro x t hx
  obtain ⟨v, b, hv, hb, hok⟩ := h x t (hΓ x t hx)
  refine ⟨v, b, ?_, hb, hok⟩
  rw [restore_lookup, hv]
  have := hdom x t hx
  cases hρ : ρ.lookup x with
  | none => rw [hρ] at this; cases this
  | some v0 => rfl

theorem Inv.dom {Γ : Ref.TEnv} {ρ : Kernel.CoreSem.VEnv} {s : St} {σ : State} (h : Inv Γ ρ s σ) :
    ∀ x t, Γ.lookup x = some t → (ρ.lookup x).isSome := by
  intro x t hx
  obtain ⟨v, b, hv, -⟩ := h x t hx
  rw [hv]; rfl

/-- A block: its statements, then its result; its bindings end with it. -/
theorem expr_block (p : Core.Program) (m : Module) (N : Nat) (Γ Γ' : Ref.TEnv) (t : Ty)
    (ss : List Core.Stmt) (r : Core.Expr) (s s1 s2 : St) (o : Option Operand) (hrt : r.ty = t)
    (hS1 : StmtsOk p m 0 Γ ss s Γ' s1) (hS2 : ExprOk p m 0 Γ' r s1 o s2)
    (hT1 : ∀ n, N = n + 1 → StmtsOk p m n Γ ss s Γ' s1)
    (hT2 : ∀ n, N = n + 1 → ExprOk p m n Γ' r s1 o s2) :
    ExprOk p m N Γ (.block t ss r) s o s2 := by
  obtain ⟨hΓ, c1, g1, -⟩ := hS1
  obtain ⟨c2, g2, -⟩ := hS2
  refine ⟨c1 ++ c2, g1.trans (g2.sub hΓ), fun ρ σ hb hi => ?_⟩
  cases N with
  | zero => exact ⟨fun v ρ' he => by simp [eval_zero] at he, fun he => by simp [eval_zero] at he⟩
  | succ n =>
  obtain ⟨-, c1', g1', k1⟩ := hT1 n rfl
  rw [Ext.cs_eq g1' g1] at k1
  obtain ⟨c2', g2', k2⟩ := hT2 n rfl
  rw [Ext.cs_eq g2' g2] at k2
  refine ⟨fun v ρ' he => ?_, fun he => ?_⟩
  · simp only [Kernel.CoreSem.eval] at he
    obtain ⟨ρ1, he1, he2⟩ := R_bind_ok he
    obtain ⟨⟨v2, ρ2⟩, he3, he4⟩ := R_bind_ok he2
    simp only [Kernel.CoreSem.pure_ok] at he4
    injection he4 with he4; injection he4 with e1 e2; subst e1 e2
    obtain ⟨N1, σ1, hr1, hb1, hi1, hf1⟩ := (k1 ρ σ hb hi).1 ρ1 he1
    obtain ⟨N2, σ2, hr2, hi2, hres, hf2⟩ := (k2 ρ1 σ1 hb1 hi1).1 v2 ρ2 he3
    refine ⟨max N1 N2, σ2, reach_seqN hr1 hr2, Inv.restore hΓ hi.dom hi2, ?_, hf1.trans g1 hf2⟩
    show ResOk t o v2 σ2 s2.locals.size
    rw [← hrt]; exact hres
  · simp only [Kernel.CoreSem.eval] at he
    rcases R_bind_trap he with he1 | ⟨ρ1, he1, he2⟩
    · obtain ⟨N1, rr, σ1, hr1⟩ := (k1 ρ σ hb hi).2 he1
      exact ⟨N1, rr, σ1, reach_stop hr1 trivial⟩
    obtain ⟨N1, σ1, hr1, hb1, hi1, hf1⟩ := (k1 ρ σ hb hi).1 ρ1 he1
    rcases R_bind_trap he2 with he3 | ⟨⟨v2, ρ2⟩, he3, he4⟩
    · obtain ⟨N2, rr, σ2, hr2⟩ := (k2 ρ1 σ1 hb1 hi1).2 he3
      exact ⟨max N1 N2, rr, σ2, reach_seqN hr1 hr2⟩
    · simp only [Kernel.CoreSem.pure_ok] at he4; cases he4

/-- A new variable `x` (not in scope) bound to `b`, holding `v`. -/
theorem Inv.cons {Γ : Ref.TEnv} {x : String} {ty : Ty} {ρ : Kernel.CoreSem.VEnv} {s s' : St}
    {σ σ' : State} {v : Value} {b : Binding} (h : Inv Γ ρ s σ) (hx : Γ.lookup x = none)
    (hvars : s'.vars = s.vars.insert x b) (hsz : s.locals.size ≤ s'.locals.size)
    (hs : Same s.locals.size σ σ') (hb : BindOk σ' s' ty v b) :
    Inv ((x, ty) :: Γ) (Kernel.CoreSem.setVar ρ x v) s' σ' := by
  intro y t hy
  by_cases hyx : y = x
  · subst hyx
    simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hy
    subst hy
    exact ⟨v, b, by rw [setVar_lookup]; simp, by rw [hvars, vars_insert]; simp, hb⟩
  · have hy' : Γ.lookup y = some t := by
      simp only [List.lookup_cons] at hy
      have : (y == x) = false := by simp [hyx]
      rw [this] at hy; exact hy
    obtain ⟨w, b', hw, hb', hok⟩ := h y t hy'
    refine ⟨w, b', by rw [setVar_lookup, ite_eq_right hyx]; exact hw,
      by rw [hvars, vars_insert, ite_eq_right hyx]; exact hb', ?_⟩
    match b', hok with
    | .val (some o), ⟨k1, k2, k3⟩ => exact ⟨k1, k2.mono hsz, by rw [opnd_same k2 hs]; exact k3⟩
    | .slot id _, ⟨k1, k2, k3⟩ => exact ⟨k1, Nat.lt_of_lt_of_le k2 hsz, by rw [hs id k2]; exact k3⟩

/-- A binding made in `s'` after `s`: a value operand, or a new slot. -/
def NewBind (s s' : St) : Binding → Prop
  | .val (some o) => Below s'.locals.size o ∧ NotSlot s' o
  | .slot id _ => id < s'.locals.size ∧ s'.varSlots.contains id = true ∧ s.locals.size ≤ id
  | _ => False

/-- The same for the bindings. -/
theorem Bound.cons {Γ : Ref.TEnv} {x : String} {ty : Ty} {s s' : St} {b : Binding}
    (h : Bound Γ s) (hx : Γ.lookup x = none)
    (hvars : s'.vars = s.vars.insert x b) (hsz : s.locals.size ≤ s'.locals.size)
    (hold : ∀ i, s.varSlots.contains i = true → s'.varSlots.contains i = true)
    (hnew : ∀ i, s'.varSlots.contains i = true →
      s.varSlots.contains i = true ∨ (s.locals.size ≤ i ∧ i < s'.locals.size))
    (hbx : NewBind s s' b) :
    Bound ((x, ty) :: Γ) s' := by
  have look : ∀ y t, ((x, ty) :: Γ).lookup y = some t → (y = x ∧ t = ty) ∨ (y ≠ x ∧ Γ.lookup y = some t) := by
    intro y t hy
    by_cases hyx : y = x
    · subst hyx; simp at hy; exact Or.inl ⟨rfl, hy.symm⟩
    · have : (y == x) = false := by simp [hyx]
      simp only [List.lookup_cons, this] at hy
      exact Or.inr ⟨hyx, hy⟩
  have notslot : ∀ i, i < s.locals.size → s.varSlots.contains i = false →
      s'.varSlots.contains i = false := by
    intro i hi hc
    cases h' : s'.varSlots.contains i
    · rfl
    · rcases hnew i h' with h1 | ⟨h1, _⟩
      · rw [hc] at h1; cases h1
      · omega
  refine ⟨fun y t hy => ?_, fun y z t u i j wi wj hy hz hi hj hij => ?_, fun i hi => ?_⟩
  · rcases look y t hy with ⟨rfl, rfl⟩ | ⟨hyx, hy'⟩
    · refine ⟨b, by rw [hvars, vars_insert]; simp, ?_⟩
      cases b with
      | val o =>
        cases o with
        | none => exact hbx.elim
        | some o => exact hbx
      | slot id w => exact ⟨hbx.1, hbx.2.1⟩
      | mem _ => exact hbx.elim
      | slice _ _ => exact hbx.elim
    · obtain ⟨b', hb', hk⟩ := h.bind y t hy'
      refine ⟨b', by rw [hvars, vars_insert, ite_eq_right hyx]; exact hb', ?_⟩
      match b', hk with
      | .val (some o), ⟨k1, k2⟩ =>
        refine ⟨k1.mono hsz, ?_⟩
        cases o with
        | imm => trivial
        | «local» i => exact notslot i k1 k2
      | .slot id _, ⟨k1, k2⟩ => exact ⟨Nat.lt_of_lt_of_le k1 hsz, hold id k2⟩
  · rcases look y t hy with ⟨rfl, rfl⟩ | ⟨hyx, hy'⟩ <;>
      rcases look z u hz with ⟨rfl, rfl⟩ | ⟨hzx, hz'⟩
    · rfl
    · -- `y` is the new variable, `z` an old one
      rw [hvars, vars_insert] at hi hj
      simp only [↓reduceIte] at hi
      rw [ite_eq_right hzx] at hj
      injection hi with hi
      subst hi
      obtain ⟨b', hb', hk⟩ := h.bind z u hz'
      rw [hj] at hb'; cases hb'
      obtain ⟨k1, -⟩ := hk
      obtain ⟨-, -, k3⟩ := hbx
      subst hij; exact absurd (Nat.lt_of_lt_of_le k1 k3) (Nat.lt_irrefl _)
    · rw [hvars, vars_insert] at hi hj
      simp only [↓reduceIte] at hj
      rw [ite_eq_right hyx] at hi
      injection hj with hj
      subst hj
      obtain ⟨b', hb', hk⟩ := h.bind y t hy'
      rw [hi] at hb'; cases hb'
      obtain ⟨k1, -⟩ := hk
      obtain ⟨-, -, k3⟩ := hbx
      subst hij; exact absurd (Nat.lt_of_lt_of_le k1 k3) (Nat.lt_irrefl _)
    · rw [hvars, vars_insert, ite_eq_right hyx] at hi
      rw [hvars, vars_insert, ite_eq_right hzx] at hj
      exact h.distinct y z t u i j wi wj hy' hz' hi hj hij
  · rcases hnew i hi with h1 | ⟨_, h2⟩
    · exact Nat.lt_of_lt_of_le (h.slotsLt i h1) hsz
    · exact h2

/-- `stabilize` gives an operand that is not a slot. -/
theorem stabilize_notSlot {o o' : Operand} {ctx : Ctx} {s s' : St}
    (h : ((stabilize o).run ctx).run s = .ok (o', s'))
    (hlt : ∀ i, s.varSlots.contains i = true → i < s.locals.size) : NotSlot s' o' := by
  cases o with
  | imm w n =>
    have : ((stabilize (.imm w n)).run ctx).run s = .ok (.imm w n, s) := rfl
    obtain ⟨rfl, rfl⟩ := run_det h this
    trivial
  | «local» id =>
    unfold stabilize at h
    rw [run_get_bind] at h
    by_cases hc : s.varSlots.contains id
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ty, s2, h3, h4⟩ := run_bind_inv h
      rw [localTy_inv h3, run_bind, fresh_run] at h4
      simp only at h4
      rw [run_bind, emit_run] at h4
      simp only at h4
      rw [run_pure] at h4
      injection h4 with h4; injection h4 with h4 h4'; subst h4 h4'
      simp only [NotSlot]
      cases h' : s.varSlots.contains s.locals.size
      · rfl
      · exact absurd (hlt _ h') (Nat.lt_irrefl _)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      have : ((pure (Operand.local id) : M Operand).run ctx).run s = .ok (.local id, s) := rfl
      obtain ⟨h1, h2⟩ := run_det h this
      rw [h1, h2]
      simp only [NotSlot]
      cases h' : s.varSlots.contains id
      · rfl
      · exact absurd h' hc

theorem modify_run (f : St → St) (ctx : Ctx) (s : St) :
    ((modify f : M Unit).run ctx).run s = .ok ((), f s) := rfl

theorem exec_let (n : Nat) (p : Core.Program) (ρ : Kernel.CoreSem.VEnv) (pos : Pos) (x : String)
    (ty : Ty) (mu : Bool) (init : Core.Expr) :
    Kernel.CoreSem.exec (n + 1) p ρ (.let pos x ty mu init) =
      (Kernel.CoreSem.eval n p ρ init >>= fun (v, ρ1) => pure (Kernel.CoreSem.setVar ρ1 x v)) := by
  simp only [Kernel.CoreSem.exec]

/-- `val x = init` / `var x = init`. -/
theorem stmt_let (p : Core.Program) (m : Module) (N : Nat) (Γ : Ref.TEnv) (pos : Pos)
    (x : String) (ty : Ty) (mu : Bool) (init : Core.Expr) (ctx : Ctx) (s s1 s2 : St) (v : Operand)
    (hx : Γ.lookup x = none) (hty : init.ty = ty)
    (hS : ExprOk p m 0 Γ init s (some v) s1) (hT : ∀ n, N = n + 1 → ExprOk p m n Γ init s (some v) s1)
    (hL : ((letScheme x ty mu v).run ctx).run s1 = .ok ((), s2)) :
    StmtOk p m N Γ (.let pos x ty mu init) s ((x, ty) :: Γ) s2 := by
  have hΓ : ∀ y t, Γ.lookup y = some t → ((x, ty) :: Γ).lookup y = some t := by
    intro y t hy
    have hyx : y ≠ x := by intro h; subst h; rw [hx] at hy; cases hy
    have : (y == x) = false := by simp [hyx]
    simp only [List.lookup_cons, this]; exact hy
  have hnx : ∀ y t, Γ.lookup y = some t → y ≠ x := by
    intro y t hy h; subst h; rw [hx] at hy; cases hy
  obtain ⟨ce, ge, -⟩ := hS
  -- what the scheme does: a slot (`var`), or the value, copied out of a slot (`val`)
  have scheme : ∃ cl, Ext Γ s1 s2 cl ∧ s2.vars = s1.vars.insert x (s2.vars[x]?.getD default) ∧
      (∀ (σ : State) (vv : Value), Bound Γ s1 → VRel ty vv → Below s1.locals.size v →
        opnd σ v = some (fv vv) →
        ∃ σ', Reach (runM 0 m) cl σ (.next σ') ∧ Same s1.locals.size σ σ' ∧
          BindOk σ' s2 ty vv (s2.vars[x]?.getD default) ∧
          NewBind s1 s2 (s2.vars[x]?.getD default)) := by
    cases mu with
    | true =>
      simp only [letScheme, ↓reduceIte] at hL
      obtain ⟨vt, s3, h1, h2⟩ := run_bind_inv hL
      obtain ⟨hvt, rfl⟩ := vtyOf_inv h1
      rw [run_bind, fresh_run] at h2; simp only at h2
      rw [run_bind, emit_run] at h2; simp only at h2
      rw [run_bind, modify_run] at h2; simp only at h2
      rw [bindVar_run] at h2
      injection h2 with h2; injection h2 with _h2a h2; subst h2
      refine ⟨[.mov s1.locals.size v], ⟨by simp, by simp, fun y t hy => ?_, fun i hi => ?_,
        fun i hi => ?_, rfl⟩, by simp, ?_⟩
      · simp only [vars_insert, hnx y t hy, ↓reduceIte]
      · simp only [slots_insert, hi, Bool.or_true]
      · simp only [slots_insert, Bool.or_eq_true, beq_iff_eq] at hi
        rcases hi with rfl | hi
        · exact Or.inr ⟨Nat.le_refl _, by simp⟩
        · exact Or.inl hi
      · intro σ vv _ hvv _ hv
        refine ⟨_, reach_mov hv reach_nil, Same.set (Nat.le_refl _), ?_, ?_⟩
        · simp only [vars_insert, ↓reduceIte, Option.getD_some]
          exact ⟨hvv, by simp, by simp [State.set]⟩
        · simp only [vars_insert, ↓reduceIte, Option.getD_some]
          exact ⟨by simp, by simp, Nat.le_refl _⟩
    | false =>
      simp only [letScheme, Bool.false_eq_true, ↓reduceIte] at hL
      obtain ⟨v', s3, h1, h2⟩ := run_bind_inv hL
      rw [bindVar_run] at h2
      injection h2 with h2; injection h2 with _h2a h2; subst h2
      obtain ⟨cst, gst, kst⟩ := stabilize_spec h1
      refine ⟨cst, ⟨gst.code, gst.size, fun y t hy => ?_, fun i hi => by rw [gst.varSlots]; exact hi,
        fun i hi => Or.inl (by rw [← gst.varSlots]; exact hi), gst.ghost⟩,
        by simp [gst.vars], ?_⟩
      · simp only [vars_insert, hnx y t hy, ↓reduceIte, gst.vars]
      · intro σ vv hb hvv hbv hv
        obtain ⟨hb', k⟩ := kst hbv
        obtain ⟨σ', hr, hv', hs⟩ := k (runM 0 m) σ (fv vv) hv
        have hns : NotSlot s3 v' := stabilize_notSlot h1 hb.slotsLt
        refine ⟨σ', hr, hs, ?_, ?_⟩
        · simp only [vars_insert, ↓reduceIte, Option.getD_some]
          exact ⟨hvv, hb', hv'⟩
        · simp only [vars_insert, ↓reduceIte, Option.getD_some]
          exact ⟨hb', hns⟩
  obtain ⟨cl, gl, hvars, kl⟩ := scheme
  refine ⟨hΓ, ce ++ cl, ge.trans gl, fun ρ σ hb hi => ?_⟩
  cases N with
  | zero => exact ⟨fun ρ' he => by simp [exec_zero] at he, fun he => by simp [exec_zero] at he⟩
  | succ n =>
  obtain ⟨ce', ge', ke⟩ := hT n rfl
  rw [Ext.cs_eq ge' ge] at ke
  refine ⟨fun ρ' he => ?_, fun he => ?_⟩
  · rw [exec_let] at he
    obtain ⟨⟨vv, ρ1⟩, hev, hm⟩ := R_bind_ok he
    simp only [Kernel.CoreSem.pure_ok] at hm
    injection hm with hm; subst hm
    obtain ⟨N1, σ1, hr1, hi1, ⟨hvv, hbv, hv⟩, hf1⟩ := (ke ρ σ hb hi).1 vv ρ1 hev
    rw [hty] at hvv
    have hb1 := hb.ext ge
    obtain ⟨σ2, hr2, hs2, hok, hbx⟩ := kl σ1 vv hb1 hvv hbv hv
    refine ⟨max N1 0, σ2, reach_seqN hr1 hr2, ?_, Inv.cons hi1 hx hvars gl.size hs2 hok, ?_⟩
    · exact Bound.cons hb1 hx hvars gl.size gl.slotsOld gl.slotsNew hbx
    · exact hf1.trans ge (Frame.of_same hs2)
  · rw [exec_let] at he
    rcases R_bind_trap he with hev | ⟨⟨vv, ρ1⟩, hev, hm⟩
    · obtain ⟨N1, r, σ1, hr1⟩ := (ke ρ σ hb hi).2 hev
      exact ⟨N1, r, σ1, reach_stop hr1 trivial⟩
    · simp only [Kernel.CoreSem.pure_ok] at hm; cases hm

theorem exec_assign (n : Nat) (p : Core.Program) (ρ : Kernel.CoreSem.VEnv) (pos : Pos) (t : Ty)
    (x : String) (md : Core.BorrowMode) (e : Core.Expr) :
    Kernel.CoreSem.exec (n + 1) p ρ (.assign pos (.var t x md) e) =
      (Kernel.CoreSem.eval n p ρ e >>= fun (v, ρ1) => pure (Kernel.CoreSem.setVar ρ1 x v)) := by
  simp only [Kernel.CoreSem.exec]

/-- `x = e` for a `var` `x`: its slot gets the value. -/
theorem stmt_assign (p : Core.Program) (m : Module) (N : Nat) (Γ : Ref.TEnv) (pos : Pos) (t : Ty)
    (x : String) (md : Core.BorrowMode) (e : Core.Expr) (u : Ty) (id : LocalId) (w : W)
    (s s1 : St) (v : Operand) (hx : Γ.lookup x = some u) (hut : e.ty = u)
    (hslot : s.vars[x]? = some (.slot id w))
    (hS : ExprOk p m 0 Γ e s (some v) s1) (hT : ∀ n, N = n + 1 → ExprOk p m n Γ e s (some v) s1) :
    StmtOk p m N Γ (.assign pos (.var t x md) e) s Γ { s1 with code := s1.code.push (.mov id v) } := by
  obtain ⟨ce, ge, -⟩ := hS
  have gm : Ext Γ s1 { s1 with code := s1.code.push (.mov id v) } [.mov id v] :=
    ⟨by simp, Nat.le_refl _, fun _ _ _ => rfl, fun _ h => h, fun _ h => Or.inl h, rfl⟩
  refine ⟨fun y t h => h, ce ++ [.mov id v], ge.trans gm, fun ρ σ hb hi => ?_⟩
  cases N with
  | zero => exact ⟨fun ρ' he => by simp [exec_zero] at he, fun he => by simp [exec_zero] at he⟩
  | succ n =>
  obtain ⟨ce', ge', ke⟩ := hT n rfl
  rw [Ext.cs_eq ge' ge] at ke
  -- the slot is a slot of `s` (an assignment target), distinct from every other binding
  obtain ⟨b0, hb0, hk0⟩ := hb.bind x u hx
  rw [hslot] at hb0; cases hb0
  obtain ⟨hid, hidc⟩ := hk0
  refine ⟨fun ρ' he => ?_, fun he => ?_⟩
  · rw [exec_assign] at he
    obtain ⟨⟨vv, ρ1⟩, hev, hm⟩ := R_bind_ok he
    simp only [Kernel.CoreSem.pure_ok] at hm
    injection hm with hm; subst hm
    obtain ⟨N1, σ1, hr1, hi1, ⟨hvv, hbv, hv⟩, hf1⟩ := (ke ρ σ hb hi).1 vv ρ1 hev
    rw [hut] at hvv
    have hb1 := hb.ext ge
    refine ⟨N1, σ1.set id (fv vv), reach_seq hr1 (reach_mov hv reach_nil), hb1.ext gm, ?_, ?_⟩
    · intro y ty hy
      obtain ⟨w', b, hw, hb', hok⟩ := hi1 y ty hy
      by_cases hyx : y = x
      · subst hyx
        rw [hx] at hy; cases hy
        rw [ge.vars y u hx, hslot] at hb'; cases hb'
        refine ⟨vv, .slot id w, by rw [setVar_lookup]; simp, by rw [ge.vars y u hx, hslot], ?_⟩
        exact ⟨hvv, Nat.lt_of_lt_of_le hid ge.size, by simp [State.set]⟩
      · refine ⟨w', b, by rw [setVar_lookup, ite_eq_right hyx]; exact hw, hb', ?_⟩
        match b, hok with
        | .val (some o), ⟨k1, k2, k3⟩ =>
          refine ⟨k1, k2, ?_⟩
          cases o with
          | imm => exact k3
          | «local» j =>
            have hj : j ≠ id := by
              intro hji; subst hji
              obtain ⟨b2, hb2, hk2⟩ := hb1.bind y ty hy
              rw [hb'] at hb2; cases hb2
              obtain ⟨-, hns⟩ := hk2
              simp only [NotSlot] at hns
              rw [ge.slotsOld _ hidc] at hns; cases hns
            simp only [opnd, State.set, Std.TreeMap.getElem?_insert, Nat.compare_eq_eq]
            rw [ite_eq_right (Ne.symm hj)]; exact k3
        | .slot j _, ⟨k1, k2, k3⟩ =>
          refine ⟨k1, k2, ?_⟩
          have hj : j ≠ id := by
            intro hji; subst hji
            exact hyx (hb1.distinct y x ty u _ _ _ _ hy hx hb' (by rw [ge.vars x u hx]; exact hslot) rfl)
          simp only [State.set, Std.TreeMap.getElem?_insert, Nat.compare_eq_eq]
          rw [ite_eq_right (Ne.symm hj)]; exact k3
    · intro i hi hc
      have hne : i ≠ id := by intro h; subst h; rw [hidc] at hc; cases hc
      have := hf1 i hi hc
      simp only [State.set, Std.TreeMap.getElem?_insert, Nat.compare_eq_eq]
      rw [ite_eq_right (Ne.symm hne)]; exact this
  · rw [exec_assign] at he
    rcases R_bind_trap he with hev | ⟨⟨vv, ρ1⟩, hev, hm⟩
    · obtain ⟨N1, r, σ1, hr1⟩ := (ke ρ σ hb hi).2 hev
      exact ⟨N1, r, σ1, reach_stop hr1 trivial⟩
    · simp only [Kernel.CoreSem.pure_ok] at hm; cases hm

theorem Bound.mono {Γ : Ref.TEnv} {s s' : St} (h : Bound Γ s) (hv : s'.vars = s.vars)
    (hsl : s'.varSlots = s.varSlots) (hn : s.locals.size ≤ s'.locals.size) : Bound Γ s' := by
  refine ⟨fun x t hx => ?_, fun x y t u i j wi wj hx hy hi hj hij => ?_, fun i hi => ?_⟩
  · obtain ⟨b, hb, hk⟩ := h.bind x t hx
    refine ⟨b, by rw [hv]; exact hb, ?_⟩
    match b, hk with
    | .val (some o), ⟨k1, k2⟩ =>
      refine ⟨k1.mono hn, ?_⟩
      cases o with
      | imm => trivial
      | «local» i => simp only [NotSlot] at k2 ⊢; rw [hsl]; exact k2
    | .slot id _, ⟨k1, k2⟩ => exact ⟨Nat.lt_of_lt_of_le k1 hn, by rw [hsl]; exact k2⟩
  · rw [hv] at hi hj; exact h.distinct x y t u i j wi wj hx hy hi hj hij
  · rw [hsl] at hi; exact Nat.lt_of_lt_of_le (h.slotsLt i hi) hn

theorem Frame.mono {s s' : St} {σ σ' : State} (h : Frame s' σ σ') (hsl : s'.varSlots = s.varSlots)
    (hn : s.locals.size ≤ s'.locals.size) : Frame s σ σ' :=
  fun i hi hc => h i (Nat.lt_of_lt_of_le hi hn) (by rw [hsl]; exact hc)

/-- Setting a local allocated after the bindings of `Γ` (in `s0`) keeps them. -/
theorem Inv.set_out {Γ : Ref.TEnv} {ρ : Kernel.CoreSem.VEnv} {s s0 : St} {σ : State} {d x0 : Nat}
    (h : Inv Γ ρ s σ) (hb : Bound Γ s0) (hv : ∀ x t, Γ.lookup x = some t → s.vars[x]? = s0.vars[x]?)
    (hd : s0.locals.size ≤ d) : Inv Γ ρ s (σ.set d x0) := by
  intro x t hx
  obtain ⟨v, b, hvx, hbx, hok⟩ := h x t hx
  refine ⟨v, b, hvx, hbx, ?_⟩
  obtain ⟨b0, hb0, hk0⟩ := hb.bind x t hx
  rw [← hv x t hx, hbx] at hb0; cases hb0
  match b, hok, hk0 with
  | .val (some o), ⟨k1, k2, k3⟩, ⟨k4, _⟩ =>
    exact ⟨k1, k2, by rw [opnd_set_below (k4.mono hd)]; exact k3⟩
  | .slot id _, ⟨k1, k2, k3⟩, ⟨k4, _⟩ =>
    refine ⟨k1, k2, ?_⟩
    have hne : ¬ d = id := Nat.ne_of_gt (Nat.lt_of_lt_of_le k4 hd)
    simp only [State.set, Std.TreeMap.getElem?_insert, Nat.compare_eq_eq, hne, ↓reduceIte]
    exact k3

/-- `Ext` without the code: what lowering into a separate buffer (`collect`) keeps. -/
structure ExtNC (Γ : Ref.TEnv) (s s' : St) : Prop where
  size : s.locals.size ≤ s'.locals.size
  vars : ∀ x t, Γ.lookup x = some t → s'.vars[x]? = s.vars[x]?
  slotsOld : ∀ i, s.varSlots.contains i = true → s'.varSlots.contains i = true
  slotsNew : ∀ i, s'.varSlots.contains i = true →
    s.varSlots.contains i = true ∨ (s.locals.size ≤ i ∧ i < s'.locals.size)
  ghost : s'.ghost = s.ghost

theorem Ext.nc {Γ : Ref.TEnv} {s s' : St} {cs : List Inst} (h : Ext Γ s s' cs) : ExtNC Γ s s' :=
  ⟨h.size, h.vars, h.slotsOld, h.slotsNew, h.ghost⟩

theorem ExtNC.trans {Γ : Ref.TEnv} {s1 s2 s3 : St} (h1 : ExtNC Γ s1 s2) (h2 : ExtNC Γ s2 s3) :
    ExtNC Γ s1 s3 := by
  refine ⟨Nat.le_trans h1.size h2.size, fun x t hx => (h2.vars x t hx).trans (h1.vars x t hx),
    fun i hi => h2.slotsOld i (h1.slotsOld i hi), fun i hi => ?_, h2.ghost.trans h1.ghost⟩
  rcases h2.slotsNew i hi with h | ⟨h3, h4⟩
  · rcases h1.slotsNew i h with h | ⟨h5, h6⟩
    · exact Or.inl h
    · exact Or.inr ⟨h5, Nat.lt_of_lt_of_le h6 h2.size⟩
  · exact Or.inr ⟨Nat.le_trans h1.size h3, h4⟩

/-- Two states that agree on everything `ExtNC` reads. -/
theorem ExtNC.same {Γ : Ref.TEnv} {s s' : St} (hl : s.locals.size ≤ s'.locals.size)
    (hv : s'.vars = s.vars) (hs : s'.varSlots = s.varSlots) (hg : s'.ghost = s.ghost) :
    ExtNC Γ s s' :=
  ⟨hl, fun _ _ _ => by rw [hv], fun i h => by rw [hs]; exact h,
    fun i h => Or.inl (by rw [← hs]; exact h), hg⟩

theorem ExtNC.ext {Γ : Ref.TEnv} {s s' : St} {cs : List Inst} (h : ExtNC Γ s s')
    (hc : s'.code.toList = s.code.toList ++ cs) : Ext Γ s s' cs :=
  ⟨hc, h.size, h.vars, h.slotsOld, h.slotsNew, h.ghost⟩

theorem Bound.extNC {Γ : Ref.TEnv} {s s' : St} (hb : Bound Γ s) (h : ExtNC Γ s s') :
    Bound Γ s' := by
  have e : Ext Γ s { s' with code := s.code } [] :=
    ⟨by simp, h.size, h.vars, h.slotsOld, h.slotsNew, h.ghost⟩
  have := hb.ext e
  exact ⟨this.bind, this.distinct, this.slotsLt⟩

theorem Inv.extNC {Γ : Ref.TEnv} {ρ : Kernel.CoreSem.VEnv} {s s' : St} {σ σ' : State}
    (hi : Inv Γ ρ s σ) (h : ExtNC Γ s s') (hs : Same s.locals.size σ σ') : Inv Γ ρ s' σ' := by
  have e : Ext Γ s { s' with code := s.code } [] :=
    ⟨by simp, h.size, h.vars, h.slotsOld, h.slotsNew, h.ghost⟩
  have := hi.ext e hs
  intro x t hx
  exact this x t hx

theorem Frame.extNC {Γ : Ref.TEnv} {s s' : St} {σ σ' : State} (hf : Frame s' σ σ')
    (h : ExtNC Γ s s') : Frame s σ σ' := by
  intro i hi hc
  apply hf i (Nat.lt_of_lt_of_le hi h.size)
  cases hc' : s'.varSlots.contains i
  · rfl
  · rcases h.slotsNew i hc' with h1 | ⟨h1, _⟩
    · rw [hc] at h1; cases h1
    · omega

theorem Frame.comp {s : St} {σ1 σ2 σ3 : State} (h1 : Frame s σ1 σ2) (h2 : Frame s σ2 σ3) :
    Frame s σ1 σ3 := fun i hi hc => (h2 i hi hc).trans (h1 i hi hc)

/-- `Inv` over a state whose bindings of `Γ` are those of `s`. -/
theorem Inv.vars {Γ : Ref.TEnv} {ρ : Kernel.CoreSem.VEnv} {s s' : St} {σ : State}
    (hi : Inv Γ ρ s σ) (hv : ∀ x t, Γ.lookup x = some t → s'.vars[x]? = s.vars[x]?)
    (hn : s.locals.size ≤ s'.locals.size) : Inv Γ ρ s' σ := by
  intro x t hx
  obtain ⟨v, b, h1, h2, h3⟩ := hi x t hx
  refine ⟨v, b, h1, by rw [hv x t hx]; exact h2, ?_⟩
  match b, h3 with
  | .val (some o), ⟨k1, k2, k3⟩ => exact ⟨k1, k2.mono hn, k3⟩
  | .slot id _, ⟨k1, k2, k3⟩ => exact ⟨k1, Nat.lt_of_lt_of_le k2 hn, k3⟩

/-- What the induction gives for the lowering of one subexpression from any state. -/
def SubOk (p : Core.Program) (m : Module) (F N : Nat) (Γ : Ref.TEnv) (e : Core.Expr) (ctx : Ctx) :
    Prop :=
  ∀ S o S', ((Ref.lowerE p F Γ e).run ctx).run S = .ok (o, S') → S.ghost = false →
    ExprOk p m 0 Γ e S o S' ∧ ∀ n, N = n + 1 → ExprOk p m n Γ e S o S'


theorem nc_push (Γ : Ref.TEnv) (s : St) (l : Local) :
    ExtNC Γ s { { s with locals := s.locals.push l } with code := #[] } :=
  ExtNC.same (by simp) rfl rfl rfl

theorem push_size (s : St) (l : Local) :
    ({ { s with locals := s.locals.push l } with code := #[] } : St).locals.size =
      s.locals.size + 1 := by simp

theorem nc_code (Γ : Ref.TEnv) (s : St) (c : Array Inst) (f : List CowKey) :
    ExtNC Γ s { s with code := c, cowFacts := f } := ExtNC.same (Nat.le_refl _) rfl rfl rfl

theorem nc_code' (Γ : Ref.TEnv) (s : St) (c : Array Inst) :
    ExtNC Γ s { s with code := c } := ExtNC.same (Nat.le_refl _) rfl rfl rfl

/-- A value arm of an `if`, lowered into an empty buffer from `A`: the arm, then its value
moved into the result slot `d`. -/
theorem armV (p : Core.Program) (m : Module) (F N : Nat) (Γ : Ref.TEnv) (e : Core.Expr)
    (ctx : Ctx) (he : SubOk p m F N Γ e ctx) (d : LocalId) (A A' : St) (u : Unit)
    (h : ((do emit (.mov d (← need (← Ref.lowerE p F Γ e)))).run ctx).run A = .ok (u, A'))
    (hA : A.code = #[]) (hgA : A.ghost = false) :
    ∃ ce ve Ae, ((Ref.lowerE p F Γ e).run ctx).run A = .ok (some ve, Ae) ∧ Ext Γ A Ae ce ∧
      A'.code.toList = ce ++ [.mov d ve] ∧ ExtNC Γ Ae A' := by
  obtain ⟨oe, Ae, h5, h6⟩ := run_bind_inv h
  obtain ⟨ve, Ae2, h7, h8⟩ := run_bind_inv h6
  obtain ⟨rfl, rfl⟩ := need_inv h7
  have h9 := emit_inv h8
  obtain ⟨⟨ce, ge, -⟩, -⟩ := he A (some ve) Ae h5 hgA
  subst h9
  exact ⟨ce, ve, Ae, h5, ge, by simp [ge.code, hA], nc_code' Γ _ _⟩

/-- A `Unit` arm. -/
theorem armU (p : Core.Program) (m : Module) (F N : Nat) (Γ : Ref.TEnv) (e : Core.Expr)
    (ctx : Ctx) (he : SubOk p m F N Γ e ctx) (A A' : St) (u : Unit)
    (h : ((do let _ ← Ref.lowerE p F Γ e).run ctx).run A = .ok (u, A'))
    (hA : A.code = #[]) (hgA : A.ghost = false) :
    ∃ ce oe, ((Ref.lowerE p F Γ e).run ctx).run A = .ok (oe, A') ∧ Ext Γ A A' ce ∧
      A'.code.toList = ce := by
  obtain ⟨oe, Ae, h5, h6⟩ := run_bind_inv h
  obtain ⟨rfl, rfl⟩ := pure_inv h6
  obtain ⟨⟨ce, ge, -⟩, -⟩ := he A oe Ae h5 hgA
  exact ⟨ce, oe, h5, ge, by rw [ge.code, hA]; simp⟩

/-- An arm run from the state after the condition. -/
theorem armRun (p : Core.Program) (m : Module) (F N : Nat) (Γ : Ref.TEnv) (e : Core.Expr) (t : Ty)
    (ctx : Ctx) (he : SubOk p m F N Γ e ctx) (hty : e.ty = t) (s1 A : St) (oe : Option Operand)
    (Ae : St) (ce : List Inst) (hr : ((Ref.lowerE p F Γ e).run ctx).run A = .ok (oe, Ae))
    (ge : Ext Γ A Ae ce) (hgA : A.ghost = false) (hA : ExtNC Γ s1 A) (n : Nat) (hn : N = n + 1)
    (ρ1 : Kernel.CoreSem.VEnv) (σ1 : State) (hb1 : Bound Γ s1) (hi1 : Inv Γ ρ1 s1 σ1) :
    (∀ r ρ2, Kernel.CoreSem.eval n p ρ1 e = .ok (r, ρ2) →
      ∃ N2 σ2, Reach (runM N2 m) ce σ1 (.next σ2) ∧ Inv Γ ρ2 Ae σ2 ∧
        ResOk t oe r σ2 Ae.locals.size ∧ Frame s1 σ1 σ2) ∧
    (Kernel.CoreSem.eval n p ρ1 e = .trap → ∃ N2 rr σ2, Reach (runM N2 m) ce σ1 (.trap rr σ2)) := by
  obtain ⟨-, Te⟩ := he A oe Ae hr hgA
  obtain ⟨ce', ge', ke⟩ := Te n hn
  rw [Ext.cs_eq ge' ge] at ke
  have k := ke ρ1 σ1 (hb1.extNC hA) (hi1.extNC hA (Same.refl _ _))
  refine ⟨fun r ρ2 her => ?_, k.2⟩
  obtain ⟨N2, σ2, hr2, hi2, hres, hf2⟩ := k.1 r ρ2 her
  exact ⟨N2, σ2, hr2, hi2, by rw [← hty]; exact hres, hf2.extNC hA⟩

/-- An `if` of the statement fragment: arms are any expressions of it. -/
theorem expr_ite (p : Core.Program) (m : Module) (F N : Nat) (Γ : Ref.TEnv) (t : Ty)
    (c th el : Core.Expr) (ctx : Ctx) (s : St) (o : Option Operand) (s' : St)
    (hcb : c.ty = .bool) (htt : th.ty = t) (het : el.ty = t) (hg : s.ghost = false)
    (hc : SubOk p m F N Γ c ctx) (hth : SubOk p m F N Γ th ctx) (hel : SubOk p m F N Γ el ctx)
    (h : ((Ref.lowerE p F Γ c >>= fun oc => need oc >>= fun cv =>
      iteScheme t cv (Ref.lowerE p F Γ th) (Ref.lowerE p F Γ el)).run ctx).run s = .ok (o, s')) :
    ExprOk p m N Γ (.ite t c th el) s o s' := by
  obtain ⟨oc, s1, h1, h2⟩ := run_bind_inv h
  obtain ⟨cv, s2, h3, h4⟩ := run_bind_inv h2
  obtain ⟨rfl, rfl⟩ := need_inv h3
  obtain ⟨⟨cc, gc, -⟩, Tc⟩ := hc s (some cv) s1 h1 hg
  have hg1 : s1.ghost = false := gc.ghost.trans hg
  -- the condition, run
  have tcv : ∀ (ρ : Kernel.CoreSem.VEnv) (σ : State), Bound Γ s → Inv Γ ρ s σ → ∀ n, N = n + 1 →
      ∀ v ρ1, Kernel.CoreSem.eval n p ρ c = .ok (v, ρ1) →
        ∃ N1 σ1 b, Reach (runM N1 m) cc σ (.next σ1) ∧ v = .bool b ∧ opnd σ1 cv = some b.toNat ∧
          Inv Γ ρ1 s1 σ1 ∧ Frame s σ σ1 := by
    intro ρ σ hb hi n hn v ρ1 hev
    obtain ⟨cc', gc', kc⟩ := Tc n hn
    rw [Ext.cs_eq gc' gc] at kc
    obtain ⟨N1, σ1, hr1, hi1, ⟨hv1, -, ho1⟩, hf1⟩ := (kc ρ σ hb hi).1 v ρ1 hev
    rw [hcb] at hv1
    cases v <;> simp only [VRel] at hv1
    rename_i b
    exact ⟨N1, σ1, b, hr1, rfl, ho1, hi1, hf1⟩
  have tct : ∀ (ρ : Kernel.CoreSem.VEnv) (σ : State), Bound Γ s → Inv Γ ρ s σ → ∀ n, N = n + 1 →
      Kernel.CoreSem.eval n p ρ c = .trap → ∃ N1 rr σ1, Reach (runM N1 m) cc σ (.trap rr σ1) := by
    intro ρ σ hb hi n hn hev
    obtain ⟨cc', gc', kc⟩ := Tc n hn
    rw [Ext.cs_eq gc' gc] at kc
    exact (kc ρ σ hb hi).2 hev
  -- one arm taken: from `σ1` (after the condition) with `ρ1`; `fin` finishes the arm's state
  have taken : ∀ (e : Core.Expr) (he : SubOk p m F N Γ e ctx) (hty : e.ty = t) (A : St)
      (oe : Option Operand) (Ae Sf : St) (ce : List Inst) (fin : List Inst) (fσ : State → Value → State)
      (hr : ((Ref.lowerE p F Γ e).run ctx).run A = .ok (oe, Ae)) (ge : Ext Γ A Ae ce)
      (hgA : A.ghost = false) (hA : ExtNC Γ s1 A) (hAf : ExtNC Γ Ae Sf)
      (hfin : ∀ (N2 : Nat) (σ2 : State) (r : Value), ResOk t oe r σ2 Ae.locals.size →
        Reach (runM N2 m) fin σ2 (.next (fσ σ2 r)) ∧ ResOk t o r (fσ σ2 r) Sf.locals.size ∧
        Frame s σ2 (fσ σ2 r) ∧ ∀ ρ2, Inv Γ ρ2 Sf σ2 → Inv Γ ρ2 Sf (fσ σ2 r))
      (n : Nat) (hn : N = n + 1) (ρ1 : Kernel.CoreSem.VEnv) (σ1 : State) (hb1 : Bound Γ s1)
      (hi1 : Inv Γ ρ1 s1 σ1),
      (∀ r ρ2, Kernel.CoreSem.eval n p ρ1 e = .ok (r, ρ2) →
        ∃ N2 σ3, Reach (runM N2 m) (ce ++ fin) σ1 (.next σ3) ∧
          Inv Γ (Kernel.CoreSem.restore ρ1 ρ2) Sf σ3 ∧ ResOk t o r σ3 Sf.locals.size ∧
          Frame s σ1 σ3) ∧
      (Kernel.CoreSem.eval n p ρ1 e = .trap →
        ∃ N2 rr σ2, Reach (runM N2 m) (ce ++ fin) σ1 (.trap rr σ2)) := by
    intro e he hty A oe Ae Sf ce fin fσ hr ge hgA hA hAf hfin n hn ρ1 σ1 hb1 hi1
    have k := armRun p m F N Γ e t ctx he hty s1 A oe Ae ce hr ge hgA hA n hn ρ1 σ1 hb1 hi1
    refine ⟨fun r ρ2 her => ?_, fun her => ?_⟩
    · obtain ⟨N2, σ2, hr2, hi2, hres, hf2⟩ := k.1 r ρ2 her
      obtain ⟨hr3, hres3, hf3, hi3⟩ := hfin N2 σ2 r hres
      refine ⟨N2, fσ σ2 r, reach_seq hr2 hr3, ?_, hres3, ?_⟩
      · exact hi3 _ (Inv.restore (fun _ _ h => h) hi1.dom (hi2.vars (fun x t hx => hAf.vars x t hx)
          hAf.size))
      · exact (hf2.extNC gc.nc).comp hf3
    · obtain ⟨N2, rr, σ2, hr2⟩ := k.2 her
      exact ⟨N2, rr, σ2, reach_stop hr2 trivial⟩
  -- the whole `if`, once both arms are lowered: which arm runs is the condition's value
  have whole : ∀ (tb eb : List Inst) (Sf : St)
      (thenOk : ∀ n, N = n + 1 → ∀ ρ1 σ1, Bound Γ s1 → Inv Γ ρ1 s1 σ1 →
        (∀ r ρ2, Kernel.CoreSem.eval n p ρ1 th = .ok (r, ρ2) →
          ∃ N2 σ3, Reach (runM N2 m) tb σ1 (.next σ3) ∧
            Inv Γ (Kernel.CoreSem.restore ρ1 ρ2) Sf σ3 ∧ ResOk t o r σ3 Sf.locals.size ∧
            Frame s σ1 σ3) ∧
        (Kernel.CoreSem.eval n p ρ1 th = .trap → ∃ N2 rr σ2, Reach (runM N2 m) tb σ1 (.trap rr σ2)))
      (elseOk : ∀ n, N = n + 1 → ∀ ρ1 σ1, Bound Γ s1 → Inv Γ ρ1 s1 σ1 →
        (∀ r ρ2, Kernel.CoreSem.eval n p ρ1 el = .ok (r, ρ2) →
          ∃ N2 σ3, Reach (runM N2 m) eb σ1 (.next σ3) ∧
            Inv Γ (Kernel.CoreSem.restore ρ1 ρ2) Sf σ3 ∧ ResOk t o r σ3 Sf.locals.size ∧
            Frame s σ1 σ3) ∧
        (Kernel.CoreSem.eval n p ρ1 el = .trap → ∃ N2 rr σ2, Reach (runM N2 m) eb σ1 (.trap rr σ2)))
      (gall : Ext Γ s Sf (cc ++ [.ite cv tb eb])), ExprOk p m N Γ (.ite t c th el) s o Sf := by
    intro tb eb Sf thenOk elseOk gall
    refine ⟨_, gall, fun ρ σ hb hi => ?_⟩
    cases N with
    | zero => exact ⟨fun v ρ' he => by simp [eval_zero] at he, fun he => by simp [eval_zero] at he⟩
    | succ n =>
    have hb1 : Bound Γ s1 := hb.ext gc
    refine ⟨fun v ρ' he => ?_, fun he => ?_⟩
    · simp only [Kernel.CoreSem.eval] at he
      obtain ⟨⟨vc, ρ1⟩, hec, hm⟩ := R_bind_ok he
      obtain ⟨N1, σ1, b, hr1, rfl, ho1, hi1, hf1⟩ := tcv ρ σ hb hi n rfl vc ρ1 hec
      cases b
      · dsimp only at hm
        obtain ⟨⟨r, ρ2⟩, her, hm2⟩ := R_bind_ok hm
        simp only [Kernel.CoreSem.pure_ok] at hm2
        injection hm2 with hm2; injection hm2 with e1 e2; subst e1 e2
        obtain ⟨N2, σ3, hr3, hi3, hres, hf3⟩ := (elseOk n rfl ρ1 σ1 hb1 hi1).1 r ρ2 her
        refine ⟨max N1 N2, σ3, reach_seqN hr1 (reach_ite ho1 ?_), hi3, hres, hf1.comp hf3⟩
        simp only [Bool.toNat_false, ne_eq, not_true_eq_false, ↓reduceIte, List.append_nil]
        exact hr3
      · dsimp only at hm
        obtain ⟨⟨r, ρ2⟩, her, hm2⟩ := R_bind_ok hm
        simp only [Kernel.CoreSem.pure_ok] at hm2
        injection hm2 with hm2; injection hm2 with e1 e2; subst e1 e2
        obtain ⟨N2, σ3, hr3, hi3, hres, hf3⟩ := (thenOk n rfl ρ1 σ1 hb1 hi1).1 r ρ2 her
        refine ⟨max N1 N2, σ3, reach_seqN hr1 (reach_ite ho1 ?_), hi3, hres, hf1.comp hf3⟩
        simp only [Bool.toNat_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte,
          List.append_nil]
        exact hr3
    · simp only [Kernel.CoreSem.eval] at he
      rcases R_bind_trap he with hec | ⟨⟨vc, ρ1⟩, hec, hm⟩
      · obtain ⟨N1, rr, σ1, hr1⟩ := tct ρ σ hb hi n rfl hec
        exact ⟨N1, rr, σ1, reach_stop hr1 trivial⟩
      obtain ⟨N1, σ1, b, hr1, rfl, ho1, hi1, hf1⟩ := tcv ρ σ hb hi n rfl vc ρ1 hec
      cases b
      · dsimp only at hm
        rcases R_bind_trap hm with her | ⟨⟨r, ρ2⟩, her, hm2⟩
        · obtain ⟨N2, rr, σ2, hr2⟩ := (elseOk n rfl ρ1 σ1 hb1 hi1).2 her
          refine ⟨max N1 N2, rr, σ2, reach_seqN hr1 (reach_ite ho1 ?_)⟩
          simp only [Bool.toNat_false, ne_eq, not_true_eq_false, ↓reduceIte, List.append_nil]
          exact hr2
        · simp only [Kernel.CoreSem.pure_ok] at hm2; cases hm2
      · dsimp only at hm
        rcases R_bind_trap hm with her | ⟨⟨r, ρ2⟩, her, hm2⟩
        · obtain ⟨N2, rr, σ2, hr2⟩ := (thenOk n rfl ρ1 σ1 hb1 hi1).2 her
          refine ⟨max N1 N2, rr, σ2, reach_seqN hr1 (reach_ite ho1 ?_)⟩
          simp only [Bool.toNat_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte,
            List.append_nil]
          exact hr2
        · simp only [Kernel.CoreSem.pure_ok] at hm2; cases hm2
  cases hu : t.isUnit
  · -- a value `if`: both arms move their value into the slot `d`
    simp only [iteScheme, hu, Bool.false_eq_true, ↓reduceIte] at h4
    obtain ⟨vt, s3, h5, h6⟩ := run_bind_inv h4
    obtain ⟨-, rfl⟩ := vtyOf_inv h5
    rw [run_bind, fresh_run] at h6; simp only at h6
    obtain ⟨⟨u1, tb⟩, S2, h7, h8⟩ := run_bind_inv h6
    obtain ⟨A', hA', htb, hS2⟩ := collect_inv h7
    have nA := nc_push Γ s1 (Local.mk s1.locals.size "ite" vt true none)
    have hA1 := push_size s1 (Local.mk s1.locals.size "ite" vt true none)
    obtain ⟨ct, vth, At, hAt, gt, hA'c, nAA'⟩ := armV p m F N Γ th ctx hth _ _ A' u1 hA' rfl hg1
    obtain ⟨⟨u2, eb⟩, S3, h9, h10⟩ := run_bind_inv h8
    obtain ⟨B', hB', heb, hS3⟩ := collect_inv h9
    have nS2 : ExtNC Γ A' S2 := by rw [hS2]; exact nc_code Γ _ _ _
    have nB := nc_code' Γ S2 #[]
    have hgB : S2.ghost = false := (nAA'.trans nS2).ghost.trans (gt.ghost.trans hg1)
    obtain ⟨ce, vel, Be, hBe, ge, hB'c, nBB'⟩ := armV p m F N Γ el ctx hel _ _ B' u2 hB' rfl hgB
    obtain ⟨u3, S4, h11, h12⟩ := run_bind_inv h10
    have hS4 := emit_inv h11
    obtain ⟨rfl, rfl⟩ := pure_inv h12
    have nS4 : ExtNC Γ B' S4 := by
      rw [hS4, hS3]; exact (nc_code Γ _ _ _).trans (nc_code' Γ _ _)
    have nAtS4 : ExtNC Γ At S4 := ((((nAA'.trans nS2).trans nB).trans ge.nc).trans nBB').trans nS4
    have nBeS4 : ExtNC Γ Be S4 := nBB'.trans nS4
    have hd : s1.locals.size < S4.locals.size := by
      have := (gt.nc.trans nAtS4).size; rw [hA1] at this; omega
    have gall : Ext Γ s S4 (cc ++ [.ite cv (ct ++ [.mov s1.locals.size vth])
        (ce ++ [.mov s1.locals.size vel])]) := by
      refine (gc.nc.trans ((nA.trans gt.nc).trans nAtS4)).ext ?_
      rw [hS4, hS3, hS2]; simp only [Array.toList_push, gc.code, List.append_assoc, htb, heb,
        hA'c, hB'c]
    -- an arm's value, moved into the slot
    have fin : ∀ (ve : Operand) (Ae : St), ExtNC Γ Ae S4 → Bound Γ s1 →
        (∀ x t, Γ.lookup x = some t → S4.vars[x]? = s1.vars[x]?) →
        ∀ (N2 : Nat) (σ2 : State) (r : Value), ResOk t (some ve) r σ2 Ae.locals.size →
        Reach (runM N2 m) [.mov s1.locals.size ve] σ2 (.next (σ2.set s1.locals.size (fv r))) ∧
        ResOk t (some (.local s1.locals.size)) r (σ2.set s1.locals.size (fv r)) S4.locals.size ∧
        Frame s σ2 (σ2.set s1.locals.size (fv r)) ∧
        ∀ ρ2, Inv Γ ρ2 S4 σ2 → Inv Γ ρ2 S4 (σ2.set s1.locals.size (fv r)) := by
      intro ve Ae _ hb1 hv N2 σ2 r ⟨hvr, _, hor⟩
      exact ⟨reach_mov hor reach_nil, ⟨hvr, hd, opnd_set_self _ _ _⟩,
        Frame.of_same (Same.set gc.size), fun ρ2 hi2 => hi2.set_out hb1 hv (Nat.le_refl _)⟩
    refine whole _ _ S4 (fun n hn ρ1 σ1 hb1 hi1 => ?_) (fun n hn ρ1 σ1 hb1 hi1 => ?_) gall
    · have hv : ∀ x t, Γ.lookup x = some t → S4.vars[x]? = s1.vars[x]? := fun x t hx =>
        ((nA.trans gt.nc).trans nAtS4).vars x t hx
      exact taken th hth htt _ (some vth) At S4 ct [.mov s1.locals.size vth]
        (fun σ2 r => σ2.set s1.locals.size (fv r)) hAt gt hg1 nA nAtS4
        (fin vth At nAtS4 hb1 hv) n hn ρ1 σ1 hb1 hi1
    · have nB1 : ExtNC Γ s1 { S2 with code := #[] } :=
        ((nA.trans gt.nc).trans nAA').trans nS2 |>.trans nB
      have hv : ∀ x t, Γ.lookup x = some t → S4.vars[x]? = s1.vars[x]? := fun x t hx =>
        ((nB1.trans ge.nc).trans nBeS4).vars x t hx
      exact taken el hel het _ (some vel) Be S4 ce [.mov s1.locals.size vel]
        (fun σ2 r => σ2.set s1.locals.size (fv r)) hBe ge hgB nB1 nBeS4
        (fin vel Be nBeS4 hb1 hv) n hn ρ1 σ1 hb1 hi1
  · -- a `Unit` `if`
    simp only [iteScheme, hu, ↓reduceIte] at h4
    obtain ⟨⟨u1, tb⟩, S2, h7, h8⟩ := run_bind_inv h4
    obtain ⟨A', hA', htb, hS2⟩ := collect_inv h7
    obtain ⟨ct, ot, hAt, gt, hA'c⟩ := armU p m F N Γ th ctx hth _ A' u1 hA' rfl hg1
    obtain ⟨⟨u2, eb⟩, S3, h9, h10⟩ := run_bind_inv h8
    obtain ⟨B', hB', heb, hS3⟩ := collect_inv h9
    have nA := nc_code' Γ s1 #[]
    have nS2 : ExtNC Γ A' S2 := by rw [hS2]; exact nc_code Γ _ _ _
    have nB := nc_code' Γ S2 #[]
    have hgB : S2.ghost = false := nS2.ghost.trans (gt.ghost.trans hg1)
    obtain ⟨ce, oe, hBe, ge, hB'c⟩ := armU p m F N Γ el ctx hel _ B' u2 hB' rfl hgB
    obtain ⟨u3, S4, h11, h12⟩ := run_bind_inv h10
    have hS4 := emit_inv h11
    obtain ⟨rfl, rfl⟩ := pure_inv h12
    have nS4 : ExtNC Γ B' S4 := by
      rw [hS4, hS3]; exact (nc_code Γ _ _ _).trans (nc_code' Γ _ _)
    have nAtS4 : ExtNC Γ A' S4 := (((nS2.trans nB).trans ge.nc)).trans nS4
    have gall : Ext Γ s S4 (cc ++ [.ite cv ct ce]) := by
      refine (gc.nc.trans ((nA.trans gt.nc).trans nAtS4)).ext ?_
      rw [hS4, hS3, hS2]; simp only [Array.toList_push, gc.code, List.append_assoc, htb, heb,
        hA'c, hB'c]
    have fin : ∀ (oe : Option Operand) (Ae : St) (N2 : Nat) (σ2 : State) (r : Value),
        ResOk t oe r σ2 Ae.locals.size →
        Reach (runM N2 m) [] σ2 (.next σ2) ∧ ResOk t none r σ2 S4.locals.size ∧
        Frame s σ2 σ2 ∧ ∀ ρ2, Inv Γ ρ2 S4 σ2 → Inv Γ ρ2 S4 σ2 := by
      intro oe Ae N2 σ2 r hres
      refine ⟨reach_nil, ?_, fun _ _ _ => rfl, fun _ h => h⟩
      cases oe with
      | none => exact hres
      | some op =>
        obtain ⟨hv, -, -⟩ := hres
        cases t <;> simp [Ty.isUnit] at hu <;> simp [VRel] at hv
    refine whole _ _ S4 (fun n hn ρ1 σ1 hb1 hi1 => ?_) (fun n hn ρ1 σ1 hb1 hi1 => ?_) gall
    · have := taken th hth htt _ ot A' S4 ct [] (fun σ2 _ => σ2) hAt gt hg1 nA nAtS4
        (fin ot A') n hn ρ1 σ1 hb1 hi1
      simpa using this
    · have nB1 : ExtNC Γ s1 { S2 with code := #[] } := ((nA.trans gt.nc).trans nS2).trans nB
      have := taken el hel het _ oe B' S4 ce [] (fun σ2 _ => σ2) hBe ge hgB nB1 nS4
        (fin oe B') n hn ρ1 σ1 hb1 hi1
      simpa using this


/-! ## Blocks and loops in Flow -/

section Loops
variable {call : Oracle}

theorem reach_block {l : String} {B rest : List Inst} {σ σ' : State} {o : Out}
    (h1 : Reach call B σ (.br l σ')) (h2 : Reach call rest σ' o) :
    Reach call (.block l B :: rest) σ o := by
  obtain ⟨n1, e1, -⟩ := h1
  obtain ⟨n2, e2, ho⟩ := h2
  refine ⟨n1 + n2 + 1, ?_, ho⟩
  simp only [exec]
  rw [exec_mono (OLe.refl call) n1 n2 B σ (by rw [e1]; simp), e1]
  simp only [↓reduceIte]
  rw [Nat.add_comm, exec_mono (OLe.refl call) n2 n1 rest σ' (by rw [e2]; exact ho), e2]

theorem reach_block_stop {l : String} {B rest : List Inst} {σ : State} {o : Out}
    (h1 : Reach call B σ o) (hs : ∀ l' σ', o = .br l' σ' → l' ≠ l) (hn : ∀ σ', o ≠ .next σ') :
    Reach call (.block l B :: rest) σ o := by
  obtain ⟨n1, e1, ho⟩ := h1
  refine ⟨n1 + 1, ?_, ho⟩
  simp only [exec, e1]
  cases o with
  | next σ' => exact absurd rfl (hn σ')
  | br l' σ' => simp [hs l' σ' rfl]
  | _ => rfl

theorem reach_loop_again {l : String} {B rest : List Inst} {σ σ' : State} {o : Out}
    (h1 : Reach call B σ (.br l σ')) (h2 : Reach call (.loop l B :: rest) σ' o) :
    Reach call (.loop l B :: rest) σ o := by
  obtain ⟨n1, e1, -⟩ := h1
  obtain ⟨n2, e2, ho⟩ := h2
  refine ⟨n1 + n2 + 1, ?_, ho⟩
  simp only [exec]
  rw [exec_mono (OLe.refl call) n1 n2 B σ (by rw [e1]; simp), e1]
  simp only [↓reduceIte]
  rw [Nat.add_comm, exec_mono (OLe.refl call) n2 n1 _ σ' (by rw [e2]; exact ho), e2]

theorem reach_loop_stop {l : String} {B rest : List Inst} {σ : State} {o : Out}
    (h1 : Reach call B σ o) (hs : ∀ l' σ', o = .br l' σ' → l' ≠ l) (hn : ∀ σ', o ≠ .next σ') :
    Reach call (.loop l B :: rest) σ o := by
  obtain ⟨n1, e1, ho⟩ := h1
  refine ⟨n1 + 1, ?_, ho⟩
  show (match exec call n1 B σ with
    | .next σ' => exec call n1 rest σ'
    | .br l' σ' => if l' = l then exec call n1 (.loop l B :: rest) σ' else .br l' σ'
    | o => o) = o
  rw [e1]
  cases o with
  | next σ' => exact absurd rfl (hn σ')
  | br l' σ' => simp [hs l' σ' rfl]
  | _ => rfl

end Loops

/-- The exit label and the loop label of a `for` differ. -/
theorem for_labels_ne (k : Nat) : s!"for_end{k}" ≠ s!"for{k + 1}" := by
  intro h
  have h2 := congrArg String.toList h
  simp only [String.toList_append] at h2
  have e1 : (toString "for_end").toList = ['f', 'o', 'r', '_', 'e', 'n', 'd'] := rfl
  have e2 : (toString "for").toList = ['f', 'o', 'r'] := rfl
  simp only [e1, e2, List.cons_append, List.cons.injEq, true_and, List.nil_append] at h2
  have : '_' ∈ (toString (k + 1)).toList := by rw [← h2]; simp
  rw [show toString (k + 1) = Nat.repr (k + 1) from rfl, Nat.toList_repr] at this
  exact Nat.underscore_not_in_toDigits this

theorem Inv.shrink {Γ : Ref.TEnv} {ρ : Kernel.CoreSem.VEnv} {s s0 : St} {σ : State}
    (hi : Inv Γ ρ s σ) (hb : Bound Γ s0)
    (hv : ∀ x t, Γ.lookup x = some t → s.vars[x]? = s0.vars[x]?) : Inv Γ ρ s0 σ := by
  intro x t hx
  obtain ⟨v, b, h1, h2, h3⟩ := hi x t hx
  refine ⟨v, b, h1, by rw [← hv x t hx]; exact h2, ?_⟩
  obtain ⟨b0, hb0, hk⟩ := hb.bind x t hx
  rw [← hv x t hx, h2] at hb0; cases hb0
  match b, h3, hk with
  | .val (some o), ⟨k1, _, k3⟩, ⟨k4, _⟩ => exact ⟨k1, k4, k3⟩
  | .slot id _, ⟨k1, _, k3⟩, ⟨k4, _⟩ => exact ⟨k1, k4, k3⟩

theorem Inv.restrict {Γ Γ' : Ref.TEnv} {ρ : Kernel.CoreSem.VEnv} {s : St} {σ : State}
    (hΓ : ∀ x t, Γ.lookup x = some t → Γ'.lookup x = some t) (hi : Inv Γ' ρ s σ) :
    Inv Γ ρ s σ := fun x t hx => hi x t (hΓ x t hx)

theorem newLabel_run (pfx : String) (ctx : Ctx) (s : St) :
    ((newLabel pfx).run ctx).run s =
      .ok (s!"{pfx}{s.labels}", { s with labels := s.labels + 1 }) := rfl

theorem frag1_pure : (e : Core.Expr) → Frag1 e = true → pureE e = true
  | .lit .., _ => by simp [pureE]
  | .boolLit .., _ => by simp [pureE]
  | .unit _, _ => by simp [pureE]
  | .var .., _ => by simp [pureE]
  | .unary _ _ a, h => by
    simp only [Frag1] at h; simp only [pureE]; exact frag1_pure a h
  | .cast _ _ a, h => by
    simp only [Frag1] at h; simp only [pureE]; exact frag1_pure a h
  | .binary _ _ _ a b, h => by
    simp only [Frag1, Bool.and_eq_true] at h
    simp only [pureE, Bool.and_eq_true]; exact ⟨frag1_pure a h.1, frag1_pure b h.2⟩
  | .ite _ c a b, h => by
    simp only [Frag1, Bool.and_eq_true] at h
    simp only [pureE, Bool.and_eq_true]
    exact ⟨⟨frag1_pure c h.1.1, frag1_pure a h.1.2⟩, frag1_pure b h.2⟩
  | .const .., h | .intrinsic .., h | .call .., h | .field .., h | .index .., h
  | .record .., h | .arrayLit .., h | .arrayRepeat .., h | .block .., h | .unreachable .., h
  | .prim .., h | .tuple .., h | .ofPlace .., h | .sliceOp .., h | .construct .., h
  | .cases .., h | .variantField .., h | .unwrapFail .., h => by simp [Frag1] at h

theorem bin_run' (op : BinOp) (w : W) (a b : Operand) (ctx : Ctx) (s : St) :
    ((bin op w a b).run ctx).run s =
      .ok (.local s.locals.size, { s with
        locals := s.locals.push (Local.mk s.locals.size "t" (if op.isComparison then .bv .w1 else .bv w) false none)
        code := s.code.push (.bin s.locals.size op w a b) }) := rfl

/-- `for (x in lo until hi) body`, `lo` and `hi` pure. -/
theorem stmt_for (p : Core.Program) (m : Module) (F N : Nat) (Γ : Ref.TEnv) (pos : Pos)
    (x : String) (w : Width) (lo hi : Core.Expr) (body : List Core.Stmt) (ctx : Ctx)
    (s s1 s2 s3 s4 : St) (lv hv hv' : Operand) (hx : Γ.lookup x = none)
    (hlo : lo.ty = .uint w) (hhi : hi.ty = .uint w) (hg : s.ghost = false)
    (hP1 : ∀ n, PureOk p (runM 0 m) n Γ lo s (some lv) s1)
    (hP2 : ∀ n, PureOk p (runM 0 m) n Γ hi s1 (some hv) s2)
    (hst : ((stabilize hv).run ctx).run s2 = .ok (hv', s3))
    (hfs : ((forScheme (wOf w) x lv hv' fun _ => do
      let _ ← Ref.lowerSs p F ((x, .uint w) :: Γ) body).run ctx).run s3 = .ok ((), s4))
    (hnb : Kernel.CoreSem.brkTail? body = none)
    (hB : ∀ S Γb S', ((Ref.lowerSs p F ((x, .uint w) :: Γ) body).run ctx).run S = .ok (Γb, S') →
      S.ghost = false → StmtsOk p m 0 ((x, .uint w) :: Γ) body S Γb S' ∧
        ∀ n', n' < N → StmtsOk p m n' ((x, .uint w) :: Γ) body S Γb S') :
    StmtOk p m N Γ (.forRange pos x w lo hi body) s Γ s4 := by
  unfold forScheme at hfs
  rw [run_bind, fresh_run] at hfs; simp only at hfs
  rw [run_bind, emit_run] at hfs; simp only at hfs
  rw [run_bind, newLabel_run] at hfs; simp only at hfs
  rw [run_bind, newLabel_run] at hfs; simp only at hfs
  obtain ⟨⟨u, b⟩, Sw, h1, h2⟩ := run_bind_inv hfs
  have hs4 := emit_inv h2
  obtain ⟨Sz, hz, hb, hSw⟩ := collect_inv h1
  rw [run_bind, bin_run'] at hz; simp only at hz
  rw [run_bind, emit_run] at hz; simp only at hz
  rw [run_bind, bindVar_run] at hz; simp only at hz
  obtain ⟨u2, Sy, h3, h4⟩ := run_bind_inv hz
  obtain ⟨Γb, Sy', h5, h6⟩ := run_bind_inv h3
  obtain ⟨rfl, rfl⟩ := pure_inv h6
  rw [run_bind, emit_run] at h4; simp only at h4
  rw [emit_run] at h4
  injection h4 with h4; injection h4 with _ h4
  -- names: the counter `i`, the test temp `i + 1`, the labels
  have hlabels := for_labels_ne s3.labels
  obtain ⟨Sx, hSx5, hSxv, hSxs, hSxl, hSxg, hSxc⟩ : ∃ Sx : St,
      ((Ref.lowerSs p F ((x, .uint w) :: Γ) body).run ctx).run Sx = .ok (Γb, Sy') ∧
      Sx.vars = s3.vars.insert x (.val (some (.local s3.locals.size))) ∧
      Sx.varSlots = s3.varSlots ∧ Sx.locals.size = s3.locals.size + 2 ∧ Sx.ghost = s3.ghost ∧
      Sx.code.toList = [.bin (s3.locals.size + 1) .uge (wOf w) (.local s3.locals.size) hv',
        .brIf (.local (s3.locals.size + 1)) s!"for_end{s3.labels}"] :=
    ⟨_, h5, rfl, rfl, by simp, rfl, by simp⟩
  clear h5
  -- what the bounds and the copy of `hi` did
  obtain ⟨c1, g1, -⟩ := hP1 0
  obtain ⟨c2, g2, -⟩ := hP2 0
  obtain ⟨c3, g3, k3⟩ := stabilize_spec hst
  have g13 : Ext Γ s s3 (c1 ++ c2 ++ c3) :=
    ((Ext.of_grew g1).trans (Ext.of_grew g2)).trans (Ext.of_grew g3)
  have hg3 : s3.ghost = false := g13.ghost.trans hg
  have hgx : Sx.ghost = false := hSxg.trans hg3
  obtain ⟨hΓb, cb, gb, -⟩ := (hB Sx Γb Sy' hSx5 hgx).1
  have hΓx : ∀ y t, Γ.lookup y = some t → ((x, Ty.uint w) :: Γ).lookup y = some t := by
    intro y t hy
    have hyx : y ≠ x := by intro h; subst h; rw [hx] at hy; cases hy
    have : (y == x) = false := by simp [hyx]
    simp only [List.lookup_cons, this]; exact hy
  have hnx : ∀ y t, Γ.lookup y = some t → y ≠ x := by
    intro y t hy h; subst h; rw [hx] at hy; cases hy
  -- the loop body
  have hcode : Sz.code.toList = [.bin (s3.locals.size + 1) .uge (wOf w) (.local s3.locals.size) hv',
      .brIf (.local (s3.locals.size + 1)) s!"for_end{s3.labels}"] ++ cb ++
      [.bin s3.locals.size .add (wOf w) (.local s3.locals.size) (.imm (wOf w) 1),
       .br s!"for{s3.labels + 1}"] := by
    rw [← h4]; simp only [Array.toList_push, gb.code, hSxc, List.append_assoc]; rfl
  -- the state after the loop
  have nx : ExtNC Γ s3 Sx := ⟨by rw [hSxl]; omega, fun y t hy => by
      rw [hSxv, vars_insert, ite_eq_right (hnx y t hy)], fun i hi => by rw [hSxs]; exact hi,
      fun i hi => Or.inl (by rw [← hSxs]; exact hi), hSxg⟩
  have ny : ExtNC Γ Sx Sy' := (gb.sub hΓx).nc
  have nz : ExtNC Γ Sy' s4 := by
    rw [hs4, hSw, ← h4]; exact ExtNC.same (Nat.le_refl _) rfl rfl rfl
  have g34 : ExtNC Γ s3 s4 := (nx.trans ny).trans nz
  have hcs4 : s4.code.toList = s3.code.toList ++ [.mov s3.locals.size lv,
      .block s!"for_end{s3.labels}" [.loop s!"for{s3.labels + 1}" (Sz.code.toList)]] := by
    rw [hs4, hSw]; simp only [Array.toList_push, List.append_assoc, hb]; rfl
  have gall : Ext Γ s s4 (c1 ++ c2 ++ c3 ++ [.mov s3.locals.size lv,
      .block s!"for_end{s3.labels}" [.loop s!"for{s3.labels + 1}" (Sz.code.toList)]]) :=
    g13.trans (g34.ext hcs4)
  refine ⟨fun y t h => h, _, gall, fun ρ σ hbd hinv => ?_⟩
  cases N with
  | zero => exact ⟨fun ρ' he => by simp [exec_zero] at he, fun he => by simp [exec_zero] at he⟩
  | succ n =>
  have hb3 : Bound Γ s3 := hbd.ext g13
  have nsx : ExtNC Γ s Sx := g13.nc.trans nx
  have hi_ne : ¬ s3.locals.size + 1 = s3.locals.size := Nat.succ_ne_self _
  have i_free : s3.varSlots.contains s3.locals.size = false := by
    cases h : s3.varSlots.contains s3.locals.size
    · rfl
    · exact absurd (hb3.slotsLt _ h) (Nat.lt_irrefl _)
  -- the counter read in a state where it was last set
  have get_set : ∀ (σ : State) (j v : Nat), (σ.set j v).env[j]? = some v := by
    intro σ j v; simp [State.set]
  have get_other : ∀ (σ : State) (j k v : Nat), j ≠ k → (σ.set k v).env[j]? = σ.env[j]? := by
    intro σ j k v hjk
    simp only [State.set, Std.TreeMap.getElem?_insert, Nat.compare_eq_eq]
    rw [ite_eq_right (Ne.symm hjk)]
  -- the iterations, by the fuel of `CoreSem.loop`
  have iter : ∀ (hbv : Nat), hbv < 2 ^ w.bits → Below s3.locals.size hv' → NotSlot s3 hv' →
      ∀ k, k ≤ n → ∀ (a : Nat) (ρ : Kernel.CoreSem.VEnv) (σ : State), a < 2 ^ w.bits →
      σ.env[s3.locals.size]? = some a → opnd σ hv' = some hbv → Inv Γ ρ s3 σ →
      (∀ ρ3, Kernel.CoreSem.loop k p ρ x w body a hbv = .ok ρ3 →
        ∃ N' σ', Reach (runM N' m) [.loop s!"for{s3.labels + 1}" Sz.code.toList] σ
          (.br s!"for_end{s3.labels}" σ') ∧ Inv Γ ρ3 s3 σ' ∧ Frame s σ σ') ∧
      (Kernel.CoreSem.loop k p ρ x w body a hbv = .trap →
        ∃ N' r σ', Reach (runM N' m) [.loop s!"for{s3.labels + 1}" Sz.code.toList] σ
          (.trap r σ')) := by
    intro hbv hbw hvb hvn k
    induction k with
    | zero =>
      intro _ a ρ σ _ _ _ _
      exact ⟨fun ρ3 h => by simp [Kernel.CoreSem.loop] at h,
        fun h => by simp [Kernel.CoreSem.loop] at h⟩
    | succ k ihk =>
      intro hk a ρ σ ha hia hhv hiv
      have hca : ∀ v, opnd (σ.set (s3.locals.size + 1) v) (.local s3.locals.size) = some a := by
        intro v; simp only [opnd]; rw [get_other _ _ _ _ (Ne.symm hi_ne)]; exact hia
      by_cases hlt : a < hbv
      · -- one pass: the test fails, the body, the increment, back to the top
        obtain ⟨-, cb', gb', kb⟩ := (hB Sx Γb Sy' hSx5 hgx).2 k (by omega)
        rw [Ext.cs_eq gb' gb] at kb
        have hc0 : Interp.binNat .uge (wOf w) a hbv = 0 :=
          (toNat_decide_eq_zero _).2 (by omega)
        let σ1 := σ.set (s3.locals.size + 1) (Interp.binNat .uge (wOf w) a hbv)
        have hbx : Bound ((x, .uint w) :: Γ) Sx :=
          Bound.cons hb3 hx hSxv (by rw [hSxl]; omega) (fun i h => by rw [hSxs]; exact h)
            (fun i h => Or.inl (by rw [← hSxs]; exact h))
            ⟨by simp only [Below]; rw [hSxl]; omega, by simp only [NotSlot]; rw [hSxs]; exact i_free⟩
        have hix : Inv ((x, .uint w) :: Γ) (Kernel.CoreSem.setVar ρ x (.uint w a)) Sx σ1 :=
          Inv.cons hiv hx hSxv (by rw [hSxl]; omega) (Same.set (by omega))
            ⟨⟨rfl, ha⟩, by simp only [Below]; rw [hSxl]; omega, hca _⟩
        have kb' := kb _ σ1 hbx hix
        refine ⟨fun ρ3 hl => ?_, fun hl => ?_⟩
        · simp only [Kernel.CoreSem.loop, hlt, ↓reduceIte] at hl
          obtain ⟨ρ1, he1, he2⟩ := R_bind_ok hl
          obtain ⟨N1, σ2, hr2, hbB, hiB, hfB⟩ := kb'.1 ρ1 he1
          have hi2 : σ2.env[s3.locals.size]? = some a := by
            rw [hfB s3.locals.size (by rw [hSxl]; omega) (by rw [hSxs]; exact i_free)]
            rw [get_other _ _ _ _ (Ne.symm hi_ne)]; exact hia
          have hv2 : opnd σ2 hv' = some hbv := by
            cases hv' with
            | imm => exact hhv
            | «local» j =>
              simp only [opnd]
              rw [hfB j (by simp only [Below] at hvb; rw [hSxl]; omega)
                (by simp only [NotSlot] at hvn; rw [hSxs]; exact hvn)]
              rw [get_other _ _ _ _ (by simp only [Below] at hvb; omega)]; exact hhv
          have hadd : Interp.binNat .add (wOf w) a 1 = a + 1 := by
            simp only [Interp.binNat, wOf_modulus]; exact Nat.mod_eq_of_lt (by omega)
          let σ3 := σ2.set s3.locals.size (Interp.binNat .add (wOf w) a 1)
          have hi3 : Inv Γ ρ1 s3 σ3 := by
            refine Inv.set_out (((hiB.restrict (fun y t hy => hΓb y t (hΓx y t hy))).shrink hb3
              ?_)) hb3 (fun _ _ _ => rfl) (Nat.le_refl _)
            intro y t hy
            rw [gb.vars y t (hΓx y t hy), hSxv, vars_insert, ite_eq_right (hnx y t hy)]
          have hv3 : opnd σ3 hv' = some hbv := by
            cases hv' with
            | imm => exact hhv
            | «local» j =>
              simp only [opnd]
              rw [get_other _ _ _ _ (by simp only [Below] at hvb; omega)]
              simp only [opnd] at hv2; exact hv2
          obtain ⟨N2, σ4, hr4, hi4, hf4⟩ := (ihk (by omega) (a + 1) ρ1 σ3 (by omega)
            (by simp only [σ3]; rw [get_set, hadd]) hv3 hi3).1 ρ3 he2
          have hpass : Reach (runM N1 m) Sz.code.toList σ (.br s!"for{s3.labels + 1}" σ3) := by
            rw [hcode]
            simp only [List.cons_append, List.nil_append]
            refine reach_bin (by simp only [opnd]; exact hia) hhv (reach_brIf_no ?_ ?_)
            · show opnd σ1 _ = _; simp only [σ1, opnd]; rw [get_set, hc0]
            · refine reach_seq hr2 (reach_bin (by simp only [opnd]; exact hi2) rfl reach_br)
          refine ⟨max N1 N2, σ4, reach_loop_again (reach_mono (Nat.le_max_left _ _) m hpass)
            (reach_mono (Nat.le_max_right _ _) m hr4), hi4, ?_⟩
          have f1 : Frame s σ σ1 := Frame.of_same (Same.set (by have := g13.size; omega))
          have f2 : Frame s σ1 σ2 := hfB.extNC nsx
          have f3 : Frame s σ2 σ3 := Frame.of_same (Same.set g13.size)
          exact ((f1.comp f2).comp f3).comp hf4
        · simp only [Kernel.CoreSem.loop, hlt, ↓reduceIte] at hl
          rcases R_bind_trap hl with he1 | ⟨ρ1, he1, he2⟩
          · obtain ⟨N1, r, σ2, hr2⟩ := kb'.2 he1
            refine ⟨N1, r, σ2, reach_loop_stop ?_ (by intro l' σ' h; cases h) (by intro σ' h; cases h)⟩
            rw [hcode]
            simp only [List.cons_append, List.nil_append]
            refine reach_bin (by simp only [opnd]; exact hia) hhv (reach_brIf_no ?_ ?_)
            · show opnd σ1 _ = _; simp only [σ1, opnd]; rw [get_set, hc0]
            · exact reach_stop hr2 trivial
          · obtain ⟨N1, σ2, hr2, hbB, hiB, hfB⟩ := kb'.1 ρ1 he1
            have hi2 : σ2.env[s3.locals.size]? = some a := by
              rw [hfB s3.locals.size (by rw [hSxl]; omega) (by rw [hSxs]; exact i_free)]
              rw [get_other _ _ _ _ (Ne.symm hi_ne)]; exact hia
            have hv2 : opnd σ2 hv' = some hbv := by
              cases hv' with
              | imm => exact hhv
              | «local» j =>
                simp only [opnd]
                rw [hfB j (by simp only [Below] at hvb; rw [hSxl]; omega)
                  (by simp only [NotSlot] at hvn; rw [hSxs]; exact hvn)]
                rw [get_other _ _ _ _ (by simp only [Below] at hvb; omega)]; exact hhv
            have hadd : Interp.binNat .add (wOf w) a 1 = a + 1 := by
              simp only [Interp.binNat, wOf_modulus]; exact Nat.mod_eq_of_lt (by omega)
            let σ3 := σ2.set s3.locals.size (Interp.binNat .add (wOf w) a 1)
            have hi3 : Inv Γ ρ1 s3 σ3 := by
              refine Inv.set_out (((hiB.restrict (fun y t hy => hΓb y t (hΓx y t hy))).shrink hb3
                ?_)) hb3 (fun _ _ _ => rfl) (Nat.le_refl _)
              intro y t hy
              rw [gb.vars y t (hΓx y t hy), hSxv, vars_insert, ite_eq_right (hnx y t hy)]
            have hv3 : opnd σ3 hv' = some hbv := by
              cases hv' with
              | imm => exact hhv
              | «local» j =>
                simp only [opnd]
                rw [get_other _ _ _ _ (by simp only [Below] at hvb; omega)]
                simp only [opnd] at hv2; exact hv2
            obtain ⟨N2, r, σ4, hr4⟩ := (ihk (by omega) (a + 1) ρ1 σ3 (by omega)
              (by simp only [σ3]; rw [get_set, hadd]) hv3 hi3).2 he2
            have hpass : Reach (runM N1 m) Sz.code.toList σ (.br s!"for{s3.labels + 1}" σ3) := by
              rw [hcode]
              simp only [List.cons_append, List.nil_append]
              refine reach_bin (by simp only [opnd]; exact hia) hhv (reach_brIf_no ?_ ?_)
              · show opnd σ1 _ = _; simp only [σ1, opnd]; rw [get_set, hc0]
              · refine reach_seq hr2 (reach_bin (by simp only [opnd]; exact hi2) rfl reach_br)
            exact ⟨max N1 N2, r, σ4, reach_loop_again (reach_mono (Nat.le_max_left _ _) m hpass)
              (reach_mono (Nat.le_max_right _ _) m hr4)⟩
      · -- the test holds: leave the loop
        have hc1 : Interp.binNat .uge (wOf w) a hbv ≠ 0 :=
          (toNat_decide_ne_zero _).2 (by omega)
        let σ1 := σ.set (s3.locals.size + 1) (Interp.binNat .uge (wOf w) a hbv)
        refine ⟨fun ρ3 hl => ?_, fun hl => ?_⟩
        · simp only [Kernel.CoreSem.loop, hlt, ↓reduceIte] at hl
          cases hl
          refine ⟨0, σ1, reach_loop_stop ?_ (fun l' σ' h => ?_) (by intro σ' h; cases h), ?_, ?_⟩
          · rw [hcode]
            simp only [List.cons_append, List.nil_append]
            exact reach_bin (by simp only [opnd]; exact hia) hhv
              (reach_brIf_yes (by simp only [opnd]; rw [get_set]) hc1)
          · injection h with h; rw [← h]; exact hlabels
          · exact Inv.set_out hiv hb3 (fun _ _ _ => rfl) (by omega)
          · exact Frame.of_same (Same.set (by have := g13.size; omega))
        · simp only [Kernel.CoreSem.loop, hlt, ↓reduceIte] at hl; cases hl
  -- the statement: the bounds, the copy of `hi`, the counter, the loop
  obtain ⟨c1', g1', k1⟩ := hP1 n
  rw [Grew.cs_eq g1' g1] at k1
  obtain ⟨c2', g2', k2⟩ := hP2 n
  rw [Grew.cs_eq g2' g2] at k2
  have hb2 : Bound Γ s2 := hbd.ext ((Ext.of_grew g1).trans (Ext.of_grew g2))
  -- both bounds evaluated: the loop runs from the counter set to `lo`
  have bounds : ∀ l ρ1 h ρ2, Kernel.CoreSem.eval n p ρ lo = .ok (l, ρ1) →
      Kernel.CoreSem.eval n p ρ1 hi = .ok (h, ρ2) →
      ∃ a hbv σ3, l = .uint w a ∧ h = .uint w hbv ∧ a < 2 ^ w.bits ∧ hbv < 2 ^ w.bits ∧
        Reach (runM 0 m) (c1 ++ c2 ++ c3) σ (.next σ3) ∧ opnd σ3 lv = some a ∧
        opnd σ3 hv' = some hbv ∧ Below s3.locals.size hv' ∧ NotSlot s3 hv' ∧
        Inv Γ ρ2 s3 σ3 ∧ Same s.locals.size σ σ3 := by
    intro l ρ1 h ρ2 hel heh
    obtain ⟨henv1, σ1, hr1, ⟨hvl, hbl, hol⟩, hs1⟩ := (k1 ρ σ hinv).1 l ρ1 hel
    have hi1 : Inv Γ ρ1 s1 σ1 := (hinv.env henv1).ext (Ext.of_grew g1) hs1
    obtain ⟨henv2, σ2, hr2, ⟨hvh, hbh, hoh⟩, hs2⟩ := (k2 ρ1 σ1 hi1).1 h ρ2 heh
    rw [hlo] at hvl; rw [hhi] at hvh
    cases l <;> simp only [VRel] at hvl
    cases h <;> simp only [VRel] at hvh
    rename_i wl a wh hbv
    obtain ⟨hwl, ha⟩ := hvl
    obtain ⟨hwh, hbw⟩ := hvh
    subst hwl hwh
    obtain ⟨hb3v, k3'⟩ := k3 hbh
    obtain ⟨σ3, hr3, ho3, hs3⟩ := k3' (runM 0 m) σ2 hbv hoh
    refine ⟨a, hbv, σ3, rfl, rfl, ha, hbw, reach_seq (reach_seq hr1 hr2) hr3, ?_, ho3, hb3v,
      stabilize_notSlot hst hb2.slotsLt, ?_, ?_⟩
    · rw [opnd_same (hbl.mono g2.size) hs3, opnd_same hbl hs2]; exact hol
    · exact ((hi1.env henv2).ext (Ext.of_grew g2) hs2).ext (Ext.of_grew g3) hs3
    · exact (hs1.trans (hs2.mono g1.size)).trans (hs3.mono (Nat.le_trans g1.size g2.size))
  refine ⟨fun ρ' he => ?_, fun he => ?_⟩
  · simp only [Kernel.CoreSem.exec] at he
    obtain ⟨⟨l, ρ1⟩, hel, he2⟩ := R_bind_ok he
    obtain ⟨⟨h, ρ2⟩, heh, he3⟩ := R_bind_ok he2
    obtain ⟨a, hbv, σ3, rfl, rfl, ha, hbw, hr3, hol, ho3, hb3v, hns, hi3, hs3⟩ :=
      bounds _ _ _ _ hel heh
    simp only [and_self, ↓reduceIte, hnb] at he3
    obtain ⟨ρ3, hloop, he4⟩ := R_bind_ok he3
    simp only [Kernel.CoreSem.pure_ok] at he4; cases he4
    have hi4 : Inv Γ ρ2 s3 (σ3.set s3.locals.size a) :=
      hi3.set_out hb3 (fun _ _ _ => rfl) (Nat.le_refl _)
    have hv4 : opnd (σ3.set s3.locals.size a) hv' = some hbv := by
      rw [opnd_set_below hb3v]; exact ho3
    obtain ⟨N5, σ5, hr5, hi5, hf5⟩ := (iter hbv hbw hb3v hns n (Nat.le_refl _) a ρ2
      (σ3.set s3.locals.size a) ha (get_set _ _ _) hv4 hi4).1 ρ3 hloop
    refine ⟨max 0 N5, σ5, reach_seqN hr3 (reach_mov hol (reach_block hr5 reach_nil)),
      hbd.ext gall, ?_, ?_⟩
    · exact (Inv.restore (fun _ _ h => h) hi3.dom hi5).vars (fun y t hy => g34.vars y t hy) g34.size
    · exact ((Frame.of_same hs3).comp (Frame.of_same (Same.set g13.size))).comp hf5
  · simp only [Kernel.CoreSem.exec] at he
    rcases R_bind_trap he with hel | ⟨⟨l, ρ1⟩, hel, he2⟩
    · obtain ⟨r, σ1, hr1⟩ := (k1 ρ σ hinv).2 hel
      exact ⟨0, r, σ1, reach_stop (reach_stop (reach_stop hr1 trivial) trivial) trivial⟩
    rcases R_bind_trap he2 with heh | ⟨⟨h, ρ2⟩, heh, he3⟩
    · obtain ⟨henv1, σ1, hr1, -, hs1⟩ := (k1 ρ σ hinv).1 l ρ1 hel
      have hi1 : Inv Γ ρ1 s1 σ1 := (hinv.env henv1).ext (Ext.of_grew g1) hs1
      obtain ⟨r, σ2, hr2⟩ := (k2 ρ1 σ1 hi1).2 heh
      exact ⟨0, r, σ2, reach_stop (reach_stop (reach_seq hr1 hr2) trivial) trivial⟩
    obtain ⟨a, hbv, σ3, rfl, rfl, ha, hbw, hr3, hol, ho3, hb3v, hns, hi3, hs3⟩ :=
      bounds _ _ _ _ hel heh
    simp only [and_self, ↓reduceIte, hnb] at he3
    rcases R_bind_trap he3 with hloop | ⟨ρ3, hloop, he4⟩
    · have hi4 : Inv Γ ρ2 s3 (σ3.set s3.locals.size a) :=
        hi3.set_out hb3 (fun _ _ _ => rfl) (Nat.le_refl _)
      have hv4 : opnd (σ3.set s3.locals.size a) hv' = some hbv := by
        rw [opnd_set_below hb3v]; exact ho3
      obtain ⟨N5, r, σ5, hr5⟩ := (iter hbv hbw hb3v hns n (Nat.le_refl _) a ρ2
        (σ3.set s3.locals.size a) ha (get_set _ _ _) hv4 hi4).2 hloop
      exact ⟨max 0 N5, r, σ5, reach_seqN hr3 (reach_mov hol (reach_block_stop hr5
        (by intro l' σ' h; cases h) (by intro σ' h; cases h)))⟩
    · simp only [Kernel.CoreSem.pure_ok] at he4; cases he4


/-! ### Calls -/

section Calls
variable {call : Oracle}

theorem reach_call {ds : List LocalId} {g : String} {args : List Operand} {σ : State}
    {xs vs : List Nat} {rest : List Inst} {o : Out} (hargs : args.mapM (opnd σ) = some xs)
    (hc : call g xs = some (.ret vs)) (hl : vs.length = ds.length)
    (h : Reach call rest (setMany σ ds vs) o) :
    Reach call (.call .direct ds g args :: rest) σ o :=
  reach_step (fun n => by simp only [exec, hargs, hc, hl, ↓reduceIte]) h

theorem reach_call_trap {ds : List LocalId} {g : String} {args : List Operand} {σ : State}
    {xs : List Nat} {r : TrapReason} {rest : List Inst} (hargs : args.mapM (opnd σ) = some xs)
    (hc : call g xs = some (.trap r)) :
    Reach call (.call .direct ds g args :: rest) σ (.trap r σ) :=
  ⟨1, by simp only [exec, hargs, hc], by simp⟩

end Calls

/-- Arguments that are pure expressions passed by value. -/
def PureArgs (as : List Core.CallArg) : Bool :=
  as.all fun a => match a with
    | .val e => Frag1 e
    | _ => false

theorem pureArgs_argPure {qa : List (Core.Param × Core.CallArg)} (h : PureArgs (qa.map (·.2)) = true) :
    qa.all (fun (_, a) => argPure a) = true := by
  induction qa with
  | nil => rfl
  | cons qa rest ih =>
    obtain ⟨q, a⟩ := qa
    simp only [PureArgs, List.map_cons, List.all_cons, Bool.and_eq_true] at h ⊢
    refine ⟨?_, ih h.2⟩
    cases a <;> simp at h
    simp only [argPure]; exact frag1_pure _ h.1

theorem evalArgs_zero {p : Core.Program} {ρ : Kernel.CoreSem.VEnv} {as : List Core.CallArg} :
    Kernel.CoreSem.evalArgs 0 p ρ as = .err := by simp [Kernel.CoreSem.evalArgs]

/-- The arguments of a call: each lowered to an operand that holds its value when the call
instruction runs. -/
theorem args_spec (p : Core.Program) (m : Module) :
    ∀ (F : Nat) (Γ : Ref.TEnv) (qa : List (Core.Param × Core.CallArg)) (ctx : Ctx) (s : St)
      (ops : List Operand) (s' : St), PureArgs (qa.map (·.2)) = true →
      ((Ref.lowerArgs p F Γ qa).run ctx).run s = .ok (ops, s') → s.ghost = false →
      ∃ cs, Grew s s' cs ∧ ∀ (n : Nat) (ρ : Kernel.CoreSem.VEnv) (σ : State), Inv Γ ρ s σ →
        (∀ vs ρ', Kernel.CoreSem.evalArgs n p ρ (qa.map (·.2)) = .ok (vs, ρ') →
          SameEnv ρ ρ' ∧ ∃ σ', Reach (runM 0 m) cs σ (.next σ') ∧
            ops.mapM (opnd σ') = some (vs.map fv) ∧ vs.length = qa.length ∧
            (∀ (j : Nat) (q : Core.Param) (v : Value), (qa.map (·.1))[j]? = some q → vs[j]? = some v →
              VRel q.ty v) ∧
            Same s.locals.size σ σ') ∧
        (Kernel.CoreSem.evalArgs n p ρ (qa.map (·.2)) = .trap →
          ∃ r σ', Reach (runM 0 m) cs σ (.trap r σ')) := by
  intro F
  induction F with
  | zero =>
    intro Γ qa ctx s ops s' _ h
    simp only [Ref.lowerArgs] at h; exact (run_fail_inv h).elim
  | succ F ih =>
    intro Γ qa ctx s ops s' hpa h hg
    cases qa with
    | nil =>
      simp only [Ref.lowerArgs] at h
      obtain ⟨rfl, rfl⟩ := pure_inv h
      refine ⟨[], Grew.refl _, fun n ρ σ hi => ⟨fun vs ρ' he => ?_, fun he => ?_⟩⟩
      · cases n with
        | zero => simp [evalArgs_zero] at he
        | succ n =>
          simp only [List.map_nil, Kernel.CoreSem.evalArgs] at he; cases he
          exact ⟨fun _ => rfl, σ, reach_nil, rfl, rfl, fun j q v hq _ => by simp at hq,
            Same.refl _ _⟩
      · cases n with
        | zero => simp [evalArgs_zero] at he
        | succ n => simp only [List.map_nil, Kernel.CoreSem.evalArgs] at he; cases he
    | cons qa1 rest =>
      obtain ⟨q, a⟩ := qa1
      have hpa' := hpa
      simp only [PureArgs, List.map_cons, List.all_cons, Bool.and_eq_true] at hpa'
      obtain ⟨ha, hrest⟩ := hpa'
      cases a with
      | val e =>
        simp only at ha
        simp only [Ref.lowerArgs] at h
        obtain ⟨hc, h0⟩ := unless_inv h
        clear h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hty, -⟩ := hc
        have hty := sameTy_eq hty
        have hrp : rest.all (fun (_, a) => argPure a) = true :=
          pureArgs_argPure (by simpa [PureArgs] using hrest)
        obtain ⟨oe, s1, h1, h2⟩ := run_bind_inv h0
        obtain ⟨v, s2, h3, h4⟩ := run_bind_inv h2
        obtain ⟨rfl, rfl⟩ := need_inv h3
        simp only [hrp, ↓reduceIte] at h4
        obtain ⟨v', s3, h5, h6⟩ := run_bind_inv h4
        obtain ⟨rfl, rfl⟩ := pure_inv h5
        obtain ⟨ops', s4, h7, h8⟩ := run_bind_inv h6
        obtain ⟨rfl, rfl⟩ := pure_inv h8
        obtain ⟨ce, ge, -⟩ := lowerE_pure p (runM 0 m) F 0 Γ e ctx s (some v) s1 ha h1 hg
        have hg1 : s1.ghost = false := ge.ghost.trans hg
        have hrest' : PureArgs (rest.map (·.2)) = true := by simpa [PureArgs] using hrest
        obtain ⟨cr, gr, kr⟩ := ih Γ rest ctx s1 ops' s4 hrest' h7 hg1
        refine ⟨ce ++ cr, ge.trans gr, fun n ρ σ hi => ⟨fun vs ρ' he => ?_, fun he => ?_⟩⟩
        · cases n with
          | zero => simp [evalArgs_zero] at he
          | succ n =>
          simp only [List.map_cons, Kernel.CoreSem.evalArgs] at he
          obtain ⟨⟨x1, ρ1⟩, he1, he2⟩ := R_bind_ok he
          obtain ⟨⟨xs, ρ2⟩, he3, he4⟩ := R_bind_ok he2
          simp only [Kernel.CoreSem.pure_ok] at he4
          injection he4 with he4; injection he4 with e1 e2; subst e1 e2
          cases n with
          | zero => simp [Kernel.CoreSem.evalArg] at he1
          | succ n =>
          simp only [Kernel.CoreSem.evalArg] at he1
          obtain ⟨ce', ge', ke⟩ := lowerE_pure p (runM 0 m) F n Γ e ctx s (some v) s1 ha h1 hg
          rw [Grew.cs_eq ge' ge] at ke
          obtain ⟨henv1, σ1, hr1, ⟨hv1, hb1, ho1⟩, hs1⟩ := (ke ρ σ hi).1 x1 ρ1 he1
          have hi1 : Inv Γ ρ1 s1 σ1 := (hi.env henv1).ext (Ext.of_grew ge) hs1
          obtain ⟨henv2, σ2, hr2, hops, hlen, htys, hs2⟩ := (kr (n + 1) ρ1 σ1 hi1).1 xs ρ2 he3
          refine ⟨henv1.trans henv2, σ2, reach_seq hr1 hr2, ?_, by simp [hlen], ?_,
            hs1.trans (hs2.mono ge.size)⟩
          · simp only [List.mapM_cons, List.map_cons, hops]
            rw [opnd_same hb1 hs2, ho1]; rfl
          · intro j q' v' hq hv
            cases j with
            | zero =>
              simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hq hv
              subst hq hv; rw [hty] at hv1; exact hv1
            | succ j =>
              simp only [List.map_cons, List.getElem?_cons_succ] at hq hv
              exact htys j q' v' hq hv
        · cases n with
          | zero => simp [evalArgs_zero] at he
          | succ n =>
          simp only [List.map_cons, Kernel.CoreSem.evalArgs] at he
          cases n with
          | zero =>
            rcases R_bind_trap he with he1 | ⟨⟨x1, ρ1⟩, he1, he2⟩
            · simp [Kernel.CoreSem.evalArg] at he1
            · simp [Kernel.CoreSem.evalArg] at he1
          | succ n =>
          obtain ⟨ce', ge', ke⟩ := lowerE_pure p (runM 0 m) F n Γ e ctx s (some v) s1 ha h1 hg
          rw [Grew.cs_eq ge' ge] at ke
          rcases R_bind_trap he with he1 | ⟨⟨x1, ρ1⟩, he1, he2⟩
          · simp only [Kernel.CoreSem.evalArg] at he1
            obtain ⟨r, σ1, hr1⟩ := (ke ρ σ hi).2 he1
            exact ⟨r, σ1, reach_stop hr1 trivial⟩
          · simp only [Kernel.CoreSem.evalArg] at he1
            obtain ⟨henv1, σ1, hr1, -, hs1⟩ := (ke ρ σ hi).1 x1 ρ1 he1
            have hi1 : Inv Γ ρ1 s1 σ1 := (hi.env henv1).ext (Ext.of_grew ge) hs1
            rcases R_bind_trap he2 with he3 | ⟨⟨xs, ρ2⟩, he3, he4⟩
            · obtain ⟨r, σ2, hr2⟩ := (kr (n + 1) ρ1 σ1 hi1).2 he3
              exact ⟨r, σ2, reach_seq hr1 hr2⟩
            · simp only [Kernel.CoreSem.pure_ok] at he4; cases he4
      | _ => simp at ha

/-- What a Flow function returns for a Core value: nothing for `Unit`. -/
def rvals : Value → List Nat
  | .unit => []
  | v => [fv v]

/-- A result of type `t`. -/
def RetOk (t : Ty) (r : Value) : Prop := VRel t r ∨ (t.isUnit = true ∧ r = .unit)

/-- The arguments have the parameters' types. -/
def ArgsTy (f : Core.Func) (vs : List Value) : Prop :=
  vs.length = f.params.length ∧ ∀ (j : Nat) (q : Core.Param) (v : Value),
    f.params[j]? = some q → vs[j]? = some v → VRel q.ty v

/-- Every call at fuel `n` of a function of the fragment behaves in the module `m` as in
Core: the same result, or a trap. -/
def CallOk (p : Core.Program) (m : Module) (n : Nat) : Prop :=
  ∀ (g : String) (vs : List Value) (f : Core.Func), p.findFunc? g = some f → Ref.okFn f = true →
    ArgsTy f vs →
    (∀ r, Kernel.CoreSem.callFn n p g vs = .ok r →
      RetOk f.ret r ∧ ∃ N, runM N m g (vs.map fv) = some (.ret (rvals r))) ∧
    (Kernel.CoreSem.callFn n p g vs = .trap → ∃ N rr, runM N m g (vs.map fv) = some (.trap rr))

theorem setMany_one (σ : State) (d v : Nat) : setMany σ [d] [v] = σ.set d v := rfl

theorem zip_map_snd {α β : Type} (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    (xs.zip ys).map (·.2) = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih => cases ys <;> simp_all

theorem zip_map_fst {α β : Type} (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    (xs.zip ys).map (·.1) = xs := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => cases ys <;> simp_all

/-- A call `g(args)` with pure by-value arguments. -/
theorem expr_call (p : Core.Program) (m : Module) (F N : Nat) (Γ : Ref.TEnv) (t : Ty) (pos : Pos)
    (g : String) (args : List Core.CallArg) (ctx : Ctx) (s s1 : St) (ops : List Operand)
    (o : Option Operand) (s' : St) (f : Core.Func) (hf : p.findFunc? g = some f)
    (hok : Ref.okFn f = true) (hret : f.ret = t) (hlen : f.params.length = args.length)
    (hpa : PureArgs args = true) (hg : s.ghost = false)
    (ha : ((Ref.lowerArgs p F Γ (f.params.zip args)).run ctx).run s = .ok (ops, s1))
    (h2 : ((if t.isUnit then (do emit (.call .direct [] g ops); pure none)
      else (do
        let d ← fresh (← vtyOf t) "call"
        emit (.call .direct [d] g ops)
        pure (some (Operand.local d)))).run ctx).run s1 = .ok (o, s'))
    (hcall : ∀ n, N = n + 1 → CallOk p m n) :
    ExprOk p m N Γ (.call t pos g args) s o s' := by
  have hpa' : PureArgs ((f.params.zip args).map (·.2)) = true := by
    rw [zip_map_snd _ _ hlen]; exact hpa
  obtain ⟨ca, ga, ka⟩ := args_spec p m F Γ (f.params.zip args) ctx s ops s1 hpa' ha hg
  rw [zip_map_snd _ _ hlen] at ka
  -- the call instruction, and where its result goes
  have tail : ∃ (ds : List LocalId), ExtNC Γ s1 s' ∧
      s'.code.toList = s1.code.toList ++ [.call .direct ds g ops] ∧
      ∀ (r : Value), RetOk t r →
        (rvals r).length = ds.length ∧
        (∀ σ1 : State, ResOk t o r (setMany σ1 ds (rvals r)) s'.locals.size ∧
          Same s1.locals.size σ1 (setMany σ1 ds (rvals r))) := by
    cases hu : t.isUnit
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at h2
      obtain ⟨vt, s2, h3, h4⟩ := run_bind_inv h2
      obtain ⟨-, rfl⟩ := vtyOf_inv h3
      rw [run_bind, fresh_run] at h4; simp only at h4
      rw [run_bind, emit_run] at h4; simp only at h4
      obtain ⟨rfl, rfl⟩ := pure_inv h4
      refine ⟨[s1.locals.size], ExtNC.same (by simp) rfl rfl rfl, by simp, fun r hr => ?_⟩
      rcases hr with hr | ⟨hu', _⟩
      · have hrv : rvals r = [fv r] := by
          cases r <;> first | rfl | (cases t <;> simp [VRel] at hr)
        rw [hrv]
        exact ⟨rfl, fun σ1 => ⟨⟨hr, by simp [Below], by
          rw [setMany_one]; exact opnd_set_self _ _ _⟩, by rw [setMany_one]; exact Same.set (Nat.le_refl _)⟩⟩
      · rw [hu] at hu'; cases hu'
    · simp only [hu, ↓reduceIte] at h2
      rw [run_bind, emit_run] at h2; simp only at h2
      obtain ⟨rfl, rfl⟩ := pure_inv h2
      refine ⟨[], ExtNC.same (Nat.le_refl _) rfl rfl rfl, by simp, fun r hr => ?_⟩
      rcases hr with hr | ⟨_, rfl⟩
      · cases t <;> simp [Ty.isUnit] at hu <;> simp [VRel] at hr
      · exact ⟨rfl, fun σ1 => ⟨⟨hu, rfl⟩, Same.refl _ _⟩⟩
  obtain ⟨ds, nt, hcode, kt⟩ := tail
  refine ⟨ca ++ [.call .direct ds g ops], (Ext.of_grew ga).trans (nt.ext hcode),
    fun ρ σ hb hi => ⟨fun v ρ' he => ?_, fun he => ?_⟩⟩
  · cases N with
    | zero => simp [eval_zero] at he
    | succ n =>
    simp only [Kernel.CoreSem.eval] at he
    obtain ⟨⟨vs, ρ1⟩, hea, he2⟩ := R_bind_ok he
    obtain ⟨r, hcf, he3⟩ := R_bind_ok he2
    simp only [Kernel.CoreSem.pure_ok] at he3
    injection he3 with he3; injection he3 with e1 e2; subst e1 e2
    obtain ⟨henv, σ1, hr1, hops, hvl, htys, hs1⟩ := (ka n ρ σ hi).1 vs ρ1 hea
    have hat : ArgsTy f vs := ⟨by rw [hvl, List.length_zip, hlen, Nat.min_self],
      fun j q v hq hv => htys j q v (by rw [zip_map_fst _ _ hlen]; exact hq) hv⟩
    obtain ⟨hro, Nc, hrun⟩ := (hcall n rfl g vs f hf hok hat).1 r hcf
    rw [hret] at hro
    obtain ⟨hlr, kr⟩ := kt r hro
    obtain ⟨hres, hs2⟩ := kr σ1
    refine ⟨max 0 Nc, setMany σ1 ds (rvals r), reach_seqN hr1 (reach_call hops hrun hlr reach_nil),
      ?_, hres, ?_⟩
    · exact ((hi.env henv).ext (Ext.of_grew ga) hs1).ext (nt.ext hcode) hs2
    · exact Frame.of_same (hs1.trans (hs2.mono ga.size))
  · cases N with
    | zero => simp [eval_zero] at he
    | succ n =>
    simp only [Kernel.CoreSem.eval] at he
    rcases R_bind_trap he with hea | ⟨⟨vs, ρ1⟩, hea, he2⟩
    · obtain ⟨r, σ1, hr1⟩ := (ka n ρ σ hi).2 hea
      exact ⟨0, r, σ1, reach_stop hr1 trivial⟩
    · obtain ⟨henv, σ1, hr1, hops, hvl, htys, hs1⟩ := (ka n ρ σ hi).1 vs ρ1 hea
      have hat : ArgsTy f vs := ⟨by rw [hvl, List.length_zip, hlen, Nat.min_self],
        fun j q v hq hv => htys j q v (by rw [zip_map_fst _ _ hlen]; exact hq) hv⟩
      rcases R_bind_trap he2 with hcf | ⟨r, hcf, he3⟩
      · obtain ⟨Nc, rr, hrun⟩ := (hcall n rfl g vs f hf hok hat).2 hcf
        exact ⟨max 0 Nc, rr, σ1, reach_seqN hr1 (reach_call_trap hops hrun)⟩
      · simp only [Kernel.CoreSem.pure_ok] at he3; cases he3

theorem frag1_fragE : (e : Core.Expr) → Frag1 e = true → FragE e = true
  | .ite _ c a b, h => by
    simp only [Frag1, Bool.and_eq_true] at h
    simp only [FragE, Bool.and_eq_true]
    exact ⟨⟨h.1.1, frag1_fragE a h.1.2⟩, frag1_fragE b h.2⟩
  | .block .., h | .call .., h => by simp [Frag1] at h
  | .lit .., h | .boolLit .., h | .unit _, h | .var .., h | .unary .., h | .cast .., h
  | .binary .., h => by simpa [FragE] using h
  | .const .., h | .intrinsic .., h | .field .., h | .index .., h
  | .record .., h | .arrayLit .., h | .arrayRepeat .., h | .unreachable .., h
  | .prim .., h | .tuple .., h | .ofPlace .., h | .sliceOp .., h | .construct .., h
  | .cases .., h | .variantField .., h | .unwrapFail .., h => by simp [Frag1] at h

/-- An `if` whose condition is a literal: only the arm it picks is lowered. -/
theorem expr_ite_lit (p : Core.Program) (m : Module) (N : Nat) (Γ : Ref.TEnv) (t ct : Ty)
    (b : Bool) (th el : Core.Expr) (s : St) (o : Option Operand) (s' : St)
    (htt : th.ty = t) (het : el.ty = t)
    (hS : ExprOk p m 0 Γ (if b then th else el) s o s')
    (hT : ∀ n, N = n + 1 → ExprOk p m n Γ (if b then th else el) s o s') :
    ExprOk p m N Γ (.ite t (.boolLit ct b) th el) s o s' := by
  obtain ⟨cs, gs, -⟩ := hS
  refine ⟨cs, gs, fun ρ σ hb hi => ?_⟩
  cases N with
  | zero => exact ⟨fun v ρ' he => by simp [eval_zero] at he, fun he => by simp [eval_zero] at he⟩
  | succ n =>
  obtain ⟨cs', gs', ka⟩ := hT n rfl
  rw [Ext.cs_eq gs' gs] at ka
  have hat : (if b then th else el).ty = t := by cases b <;> simpa
  have heval : ∀ ρ, Kernel.CoreSem.eval (n + 1) p ρ (.ite t (.boolLit ct b) th el) =
      (Kernel.CoreSem.eval n p ρ (.boolLit ct b) >>= fun (v, ρ1) => match v with
        | .bool true => Kernel.CoreSem.eval n p ρ1 th >>= fun (r, ρ2) =>
            pure (r, Kernel.CoreSem.restore ρ1 ρ2)
        | .bool false => Kernel.CoreSem.eval n p ρ1 el >>= fun (r, ρ2) =>
            pure (r, Kernel.CoreSem.restore ρ1 ρ2)
        | _ => .err) := fun ρ => rfl
  cases n with
  | zero =>
    refine ⟨fun v ρ' he => ?_, fun he => ?_⟩ <;>
      rw [heval, eval_zero] at he <;> cases he
  | succ n =>
  have hlit : Kernel.CoreSem.eval (n + 1) p ρ (.boolLit ct b) = .ok (.bool b, ρ) := rfl
  refine ⟨fun v ρ' he => ?_, fun he => ?_⟩
  · rw [heval, hlit, Kernel.CoreSem.ok_bind] at he
    cases b
    · dsimp only at he
      obtain ⟨⟨r, ρ2⟩, her, hm⟩ := R_bind_ok he
      simp only [Kernel.CoreSem.pure_ok] at hm
      injection hm with hm; injection hm with e1 e2; subst e1 e2
      obtain ⟨N2, σ2, hr2, hi2, hres, hf2⟩ := (ka ρ σ hb hi).1 r ρ2 her
      exact ⟨N2, σ2, hr2, Inv.restore (fun _ _ h => h) hi.dom hi2,
        by show ResOk t o r σ2 s'.locals.size; rw [← hat]; exact hres, hf2⟩
    · dsimp only at he
      obtain ⟨⟨r, ρ2⟩, her, hm⟩ := R_bind_ok he
      simp only [Kernel.CoreSem.pure_ok] at hm
      injection hm with hm; injection hm with e1 e2; subst e1 e2
      obtain ⟨N2, σ2, hr2, hi2, hres, hf2⟩ := (ka ρ σ hb hi).1 r ρ2 her
      exact ⟨N2, σ2, hr2, Inv.restore (fun _ _ h => h) hi.dom hi2,
        by show ResOk t o r σ2 s'.locals.size; rw [← hat]; exact hres, hf2⟩
  · rw [heval, hlit, Kernel.CoreSem.ok_bind] at he
    cases b
    · dsimp only at he
      rcases R_bind_trap he with her | ⟨⟨r, ρ2⟩, her, hm⟩
      · exact (ka ρ σ hb hi).2 her
      · simp only [Kernel.CoreSem.pure_ok] at hm; cases hm
    · dsimp only at he
      rcases R_bind_trap he with her | ⟨⟨r, ρ2⟩, her, hm⟩
      · exact (ka ρ σ hb hi).2 her
      · simp only [Kernel.CoreSem.pure_ok] at hm; cases hm

theorem ExprOk.ghost {p : Core.Program} {m : Module} {n : Nat} {Γ : Ref.TEnv} {e : Core.Expr}
    {s : St} {o : Option Operand} {s' : St} (h : ExprOk p m n Γ e s o s') : s'.ghost = s.ghost := by
  obtain ⟨_, he, -⟩ := h; exact he.ghost

theorem StmtOk.ghost {p : Core.Program} {m : Module} {n : Nat} {Γ : Ref.TEnv} {st : Core.Stmt}
    {s : St} {Γ' : Ref.TEnv} {s' : St} (h : StmtOk p m n Γ st s Γ' s') : s'.ghost = s.ghost := by
  obtain ⟨-, _, he, -⟩ := h; exact he.ghost

theorem StmtsOk.ghost {p : Core.Program} {m : Module} {n : Nat} {Γ : Ref.TEnv}
    {ss : List Core.Stmt} {s : St} {Γ' : Ref.TEnv} {s' : St} (h : StmtsOk p m n Γ ss s Γ' s') :
    s'.ghost = s.ghost := by
  obtain ⟨-, _, he, -⟩ := h; exact he.ghost

/-- At fuel `F` of the reference lowering, every expression, statement list and statement of
the fragment that lowers is simulated at Core fuel `N` by the code it lowers to. -/
def LowerOk (p : Core.Program) (m : Module) (N F : Nat) : Prop :=
  (∀ Γ e ctx s o s', FragE e = true → ((Ref.lowerE p F Γ e).run ctx).run s = .ok (o, s') →
      s.ghost = false → ExprOk p m N Γ e s o s') ∧
  (∀ Γ ss ctx s Γ' s', FragSs ss = true →
      ((Ref.lowerSs p F Γ ss).run ctx).run s = .ok (Γ', s') →
      s.ghost = false → StmtsOk p m N Γ ss s Γ' s') ∧
  (∀ Γ st ctx s Γ' s', FragS st = true → ((Ref.lowerS p F Γ st).run ctx).run s = .ok (Γ', s') →
      s.ghost = false → StmtOk p m N Γ st s Γ' s')

/-- The statement fragment is lowered soundly, at every Core fuel `N` at which the calls it
makes are (`CallOk` below `N`). -/
theorem lower_ok (p : Core.Program) (m : Module) :
    ∀ F N, (∀ n, n < N → CallOk p m n) → LowerOk p m N F := by
  intro F
  induction F with
  | zero =>
    intro N _
    refine ⟨fun Γ e ctx s o s' _ h _ => ?_, fun Γ ss ctx s Γ' s' _ h _ => ?_,
      fun Γ st ctx s Γ' s' _ h _ => ?_⟩
    · simp only [Ref.lowerE] at h; exact (run_fail_inv h).elim
    · simp only [Ref.lowerSs] at h; exact (run_fail_inv h).elim
    · simp only [Ref.lowerS] at h; exact (run_fail_inv h).elim
  | succ F ih =>
  intro N hN
  have h0 : LowerOk p m 0 F := ih 0 (fun n hn => absurd hn (Nat.not_lt_zero n))
  have hT : ∀ n, N = n + 1 → LowerOk p m n F := fun n hn => ih n (fun k hk => hN k (by omega))
  have hC : ∀ n, N = n + 1 → CallOk p m n := fun n hn => hN n (by omega)
  have sub : ∀ Γ e ctx, FragE e = true → SubOk p m F N Γ e ctx :=
    fun Γ e ctx he S o S' hl hgS => ⟨h0.1 Γ e ctx S o S' he hl hgS,
      fun n hn => (hT n hn).1 Γ e ctx S o S' he hl hgS⟩
  refine ⟨?_, ?_, ?_⟩
  · intro Γ e ctx s o s' hf h hg
    by_cases h1 : Frag1 e = true
    · exact exprOk_of_pure p m N Γ e s o s'
        (lowerE_pure p (runM 0 m) (F + 1) N Γ e ctx s o s' h1 h hg)
    cases e with
    | block t ss r =>
      simp only [FragE, Bool.and_eq_true] at hf
      obtain ⟨hss, hr⟩ := hf
      simp only [Ref.lowerE] at h
      obtain ⟨hc, h2⟩ := unless_inv h
      clear h
      simp only [Bool.and_eq_true] at hc
      have hrt := sameTy_eq hc.1
      obtain ⟨Γ', s1, h3, h4⟩ := run_bind_inv h2
      have k1 := h0.2.1 Γ ss ctx s Γ' s1 hss h3 hg
      have hg1 : s1.ghost = false := k1.ghost.trans hg
      exact expr_block p m N Γ Γ' t ss r s s1 s' o hrt k1 (h0.1 Γ' r ctx s1 o s' hr h4 hg1)
        (fun n hn => (hT n hn).2.1 Γ ss ctx s Γ' s1 hss h3 hg)
        (fun n hn => (hT n hn).1 Γ' r ctx s1 o s' hr h4 hg1)
    | ite t c th el =>
      simp only [FragE, Bool.and_eq_true] at hf
      obtain ⟨⟨hfc, hft⟩, hfe⟩ := hf
      cases c with
      | boolLit ct b =>
        simp only [Ref.lowerE] at h
        obtain ⟨hc, h2⟩ := unless_inv h
        clear h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨⟨-, htt⟩, het⟩, -⟩ := hc
        have htt := sameTy_eq htt
        have het := sameTy_eq het
        have hfa : FragE (if b then th else el) = true := by cases b <;> simpa
        exact expr_ite_lit p m N Γ t ct b th el s o s' htt het (h0.1 Γ _ ctx s o s' hfa h2 hg)
          (fun n hn => (hT n hn).1 Γ _ ctx s o s' hfa h2 hg)
      | _ =>
        first
          | (exfalso; simp [Frag1] at hfc; done)
          | (simp only [Ref.lowerE] at h
             obtain ⟨hc, h2⟩ := unless_inv h
             clear h
             simp only [Bool.and_eq_true] at hc
             obtain ⟨⟨⟨hcb, htt⟩, het⟩, -⟩ := hc
             exact expr_ite p m F N Γ t _ th el ctx s o s' (sameTy_eq hcb) (sameTy_eq htt)
               (sameTy_eq het) hg (sub Γ _ ctx (frag1_fragE _ hfc)) (sub Γ th ctx hft)
               (sub Γ el ctx hfe) h2)
    | call t pos g args =>
      have hpa : PureArgs args = true := by
        simp only [FragE, List.all_eq_true] at hf
        simp only [PureArgs, List.all_eq_true]
        intro a ha
        have := hf a ha
        cases a <;> exact this
      simp only [Ref.lowerE] at h
      cases hfind : p.findFunc? g with
      | none => rw [hfind] at h; exact (run_fail_inv h).elim
      | some f =>
        rw [hfind] at h
        obtain ⟨hc, h2⟩ := unless_inv h
        clear h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨hok, hret⟩, hlen⟩ := hc
        obtain ⟨ops, s1, h3, h4⟩ := run_bind_inv h2
        exact expr_call p m F N Γ t pos g args ctx s s1 ops o s' f hfind hok (sameTy_eq hret)
          hlen hpa hg h3 h4 hC
    | _ => exact absurd (by simpa [FragE] using hf) h1
  · intro Γ ss ctx s Γ' s' hf h hg
    cases ss with
    | nil =>
      simp only [Ref.lowerSs] at h
      obtain ⟨rfl, rfl⟩ := pure_inv h
      exact stmts_nil p m N Γ s
    | cons st ss =>
      simp only [FragSs, Bool.and_eq_true] at hf
      simp only [Ref.lowerSs] at h
      obtain ⟨Γ1, s1, h1, h2⟩ := run_bind_inv h
      have k1 := h0.2.2 Γ st ctx s Γ1 s1 hf.1 h1 hg
      have hg1 : s1.ghost = false := k1.ghost.trans hg
      exact stmts_cons p m N Γ Γ1 Γ' st ss s s1 s' k1 (h0.2.1 Γ1 ss ctx s1 Γ' s' hf.2 h2 hg1)
        (fun n hn => (hT n hn).2.2 Γ st ctx s Γ1 s1 hf.1 h1 hg)
        (fun n hn => (hT n hn).2.1 Γ1 ss ctx s1 Γ' s' hf.2 h2 hg1)
  · intro Γ st ctx s Γ' s' hf h hg
    cases st with
    | «let» pos x ty mu init =>
      simp only [FragS] at hf
      simp only [Ref.lowerS] at h
      obtain ⟨hc, h2⟩ := unless_inv h
      clear h
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
      obtain ⟨⟨hx, -⟩, hty⟩ := hc
      obtain ⟨oe, s1, h3, h4⟩ := run_bind_inv h2
      obtain ⟨v, s2, h5, h6⟩ := run_bind_inv h4
      obtain ⟨rfl, rfl⟩ := need_inv h5
      obtain ⟨u, s3, h7, h8⟩ := run_bind_inv h6
      obtain ⟨rfl, rfl⟩ := pure_inv h8
      exact stmt_let p m N Γ pos x ty mu init ctx s s1 s3 v hx (sameTy_eq hty)
        (h0.1 Γ init ctx s (some v) s1 hf h3 hg)
        (fun n hn => (hT n hn).1 Γ init ctx s (some v) s1 hf h3 hg) h7
    | assign pos pl e =>
      cases pl with
      | var t x md =>
        simp only [FragS] at hf
        simp only [Ref.lowerS] at h
        cases hl : Γ.lookup x with
        | none => rw [hl] at h; exact (run_fail_inv h).elim
        | some u =>
          rw [hl] at h
          obtain ⟨hc, h2⟩ := unless_inv h
          clear h
          simp only [Bool.and_eq_true] at hc
          rw [run_get_bind] at h2
          cases hv : s.vars[x]? with
          | none => rw [hv] at h2; exact (run_fail_inv h2).elim
          | some b =>
            cases b with
            | slot id w =>
              rw [hv] at h2
              obtain ⟨oe, s1, h3, h4⟩ := run_bind_inv h2
              obtain ⟨v, s2, h5, h6⟩ := run_bind_inv h4
              obtain ⟨rfl, rfl⟩ := need_inv h5
              obtain ⟨u1, s3, h7, h8⟩ := run_bind_inv h6
              have h9 := emit_inv h7
              subst h9
              obtain ⟨rfl, rfl⟩ := pure_inv h8
              exact stmt_assign p m N Γ pos t x md e u id w s s1 v hl (sameTy_eq hc.2) hv
                (h0.1 Γ e ctx s (some v) s1 hf h3 hg)
                (fun n hn => (hT n hn).1 Γ e ctx s (some v) s1 hf h3 hg)
            | _ => rw [hv] at h2; exact (run_fail_inv h2).elim
      | _ => simp [FragS] at hf
    | expr pos e =>
      simp only [FragS] at hf
      simp only [Ref.lowerS] at h
      obtain ⟨-, h2⟩ := unless_inv h
      clear h
      obtain ⟨oe, s1, h3, h4⟩ := run_bind_inv h2
      obtain ⟨rfl, rfl⟩ := pure_inv h4
      exact stmt_expr p m N Γ pos e s oe s1 (h0.1 Γ e ctx s oe s1 hf h3 hg)
        (fun n hn => (hT n hn).1 Γ e ctx s oe s1 hf h3 hg)
    | forRange pos x w lo hi body =>
      simp only [FragS, Bool.and_eq_true] at hf
      obtain ⟨⟨hflo, hfhi⟩, hfb⟩ := hf
      simp only [Ref.lowerS] at h
      obtain ⟨hc, h2⟩ := unless_inv h
      clear h
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
      obtain ⟨⟨⟨hx, hlo⟩, hhi⟩, -⟩ := hc
      have hph : pureE hi = true := frag1_pure hi hfhi
      obtain ⟨ol, s1, h3, h4⟩ := run_bind_inv h2
      obtain ⟨lv, s2, h5, h6⟩ := run_bind_inv h4
      obtain ⟨rfl, rfl⟩ := need_inv h5
      simp only [hph, ↓reduceIte] at h6
      obtain ⟨lv', s3, h7, h8⟩ := run_bind_inv h6
      obtain ⟨rfl, rfl⟩ := pure_inv h7
      obtain ⟨oh, s4, h9, h10⟩ := run_bind_inv h8
      obtain ⟨hv, s5, h11, h12⟩ := run_bind_inv h10
      obtain ⟨rfl, rfl⟩ := need_inv h11
      obtain ⟨hv', s6, h13, h14⟩ := run_bind_inv h12
      obtain ⟨u, s7, h15, h16⟩ := run_bind_inv h14
      obtain ⟨rfl, rfl⟩ := pure_inv h16
      obtain ⟨c1, g1, -⟩ := lowerE_pure p (runM 0 m) F 0 Γ lo ctx s (some lv) s1 hflo h3 hg
      have hg1 : s1.ghost = false := g1.ghost.trans hg
      exact stmt_for p m F N Γ pos x w lo hi body ctx s s1 s4 s6 s7 lv hv hv' hx (sameTy_eq hlo)
        (sameTy_eq hhi) hg
        (fun n => lowerE_pure p (runM 0 m) F n Γ lo ctx s (some lv) s1 hflo h3 hg)
        (fun n => lowerE_pure p (runM 0 m) F n Γ hi ctx s1 (some hv) s4 hfhi h9 hg1)
        h13 h15 (FragSs.brkTail hfb)
        (fun S Γb S' hl hgS => ⟨h0.2.1 _ body ctx S Γb S' hfb hl hgS,
          fun n' hn' => (ih n' (fun k hk => hN k (by omega))).2.1 _ body ctx S Γb S' hfb hl hgS⟩)
    | _ => simp [FragS] at hf

end Clever.Flow.LowerSound
