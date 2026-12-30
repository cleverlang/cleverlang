import NatIR.Trace

namespace NatIR

private theorem eval_commutative (op : Bin) (h : op.commutative = true)
    (w : Width) (x y : Word) : op.eval w x y = op.eval w y x := by
  cases op <;> simp [Bin.commutative] at h <;>
    simp [Bin.eval, BitVec.add_comm, BitVec.mul_comm, BitVec.and_comm, BitVec.or_comm,
      BitVec.xor_comm, Int.mul_comm]
  rw [Nat.mul_comm (BitVec.toNat x % 2 ^ w) (BitVec.toNat y % 2 ^ w)]

private theorem eval_swap (op : Cmp) (w : Width) (x y : Word) :
    op.swap.eval w y x = op.eval w x y := by
  cases op <;> simp [Cmp.swap, Cmp.eval, BEq.comm, bne]

theorem Expr.eq_lit_of_literal {e : Expr α} {x : Word} (h : e.literal = some x) :
    e = .lit x := by
  cases e <;> simp [Expr.literal] at h
  subst_vars
  rfl

private theorem eval_normBinRight (input : Inputs) (vars : α → Word)
    (op : Bin) (w : Width) (a : Expr α) (b : Word) :
    (normBinRight op w a b).eval input vars = op.eval w (a.eval input vars) b := by
  simp only [normBinRight]
  split
  · rename_i h
    obtain ⟨rfl, inRange⟩ := h
    simp only [Expr.eval, Bin.eval]
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    congr 2
    apply BitVec.eq_of_toNat_eq
    have hpow := Nat.pow_lt_pow_right (a := 2) (by decide) inRange
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_twoPow]
    have hpow' : 2 ^ (b.toNat % 2 ^ w) < 2 ^ 64 := by
      simpa only [BitVec.toNat_setWidth] using hpow
    rw [Nat.mod_eq_of_lt hpow']
  · split
    · rename_i h
      obtain ⟨rfl, positive, small, width⟩ := h
      let k := (b.setWidth w).toNat
      have hk : k < w := small
      have hp : 0 < k := positive
      have left : w - k < w := Nat.sub_lt (Nat.lt_trans hp hk) hp
      have h64 : w - k < 2^64 := Nat.lt_of_lt_of_le left (Nat.le_trans width (by decide))
      have hw : w - k < 2^w := Nat.lt_trans left (Nat.lt_two_pow_self (n := w))
      have complement : ((BitVec.ofNat 64 (w - k)).setWidth w).toNat = w - k := by
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64,
          Nat.mod_eq_of_lt hw]
      let argument := (a.eval input vars).setWidth w
      change (argument.rotateLeft ((BitVec.ofNat 64 (w - k)).setWidth w).toNat).setWidth 64 =
        (argument.rotateRight k).setWidth 64
      have restored : w - (w - k) = k := Nat.sub_sub_self (Nat.le_of_lt hk)
      rw [complement, BitVec.rotateLeft_def, BitVec.rotateRight_def,
        Nat.mod_eq_of_lt left, Nat.mod_eq_of_lt hk, restored]
      rw [BitVec.or_comm]
    · split
      · rename_i h
        obtain ⟨rfl, h⟩ := h
        rcases h with ⟨(rfl | rfl | rfl | rfl), rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [Bin.eval]
      · rfl

private theorem eval_normBin (input : Inputs) (vars : α → Word)
    (op : Bin) (w : Width) (a b : Expr α) :
    (normBin op w a b).eval input vars = op.eval w (a.eval input vars) (b.eval input vars) := by
  unfold normBin
  split
  · rename_i x y ha hb
    rw [Expr.eq_lit_of_literal ha, Expr.eq_lit_of_literal hb]
    rfl
  · rename_i y _ hb
    rw [Expr.eq_lit_of_literal hb, eval_normBinRight]
    rfl
  · rename_i x ha _
    rw [Expr.eq_lit_of_literal ha]
    split
    · rename_i h
      rw [eval_normBinRight, eval_commutative op h]
      rfl
    · rfl
  · rfl

private theorem eval_normCmp (input : Inputs) (vars : α → Word)
    (op : Cmp) (w : Width) (a b : Expr α) :
    (normCmp op w a b).eval input vars = op.eval w (a.eval input vars) (b.eval input vars) := by
  unfold normCmp
  split
  · rename_i x y ha hb
    rw [Expr.eq_lit_of_literal ha, Expr.eq_lit_of_literal hb]
    rfl
  · rename_i x ha _
    rw [Expr.eq_lit_of_literal ha]
    exact eval_swap op w x (b.eval input vars)
  · rfl

theorem eval_normCast (input : Inputs) (vars : α → Word)
    (kind : Cast) (src dst : Width) (a : Expr α) :
    (normCast kind src dst a).eval input vars = kind.eval src dst (a.eval input vars) := by
  unfold normCast
  split
  · rename_i x h
    rw [Expr.eq_lit_of_literal h]
    rfl
  · rfl

private theorem eval_normSelect (input : Inputs) (vars : α → Word) (c y n : Expr α) :
    (normSelect c y n).eval input vars =
      (if c.eval input vars != 0 then y.eval input vars else n.eval input vars) := by
  unfold normSelect
  split
  · rename_i x h
    rw [Expr.eq_lit_of_literal h]
    split <;> simp_all [Expr.eval]
  · rfl

theorem Expr.eval_subst (e : Expr α) (input : Inputs) (vars : β → Word)
    (env : α → Expr β) :
    (e.subst env).eval input vars = e.eval input (fun r => (env r).eval input vars) := by
  induction e <;>
    simp [Expr.subst, Expr.eval, eval_normBin, eval_normCmp, eval_normCast, eval_normSelect, *]

theorem SymExpr.eval_lift (e : SymExpr) (input : Inputs) (incoming : Regs)
    (loaded : LoadValues) (value : Word) :
    (SymExpr.lift e).eval input (Symbol.eval incoming (loaded.push value)) =
      e.eval input (Symbol.eval incoming loaded) := by
  induction e with
  | var id => cases id <;> rfl
  | _ => simp [SymExpr.lift, Expr.eval, *]

private theorem Exit.run_symbolize (term : Exit Reg) (input : Inputs) (incoming : Regs)
    (loaded : LoadValues) (localRegs outgoing : Regs) (mem : Memory) (env : Subst)
    (agree : ∀ r, (env r).eval input (Symbol.eval incoming loaded) = localRegs r) :
    (term.symbolize env).run input (Symbol.eval incoming loaded) outgoing mem =
      term.run input localRegs outgoing mem := by
  cases term <;> simp [Exit.symbolize, Exit.run, Expr.eval_subst, List.map_map, Function.comp_def, agree]

private theorem Trace.run_keep (input : Inputs) (incoming : Regs) (loaded : LoadValues)
    (outgoing : Regs) (mem : Memory) (carry : List Reg) (id : Reg) (value : SymExpr)
    (next : Trace) :
    (Trace.keep carry id value next).run input incoming loaded outgoing mem =
      next.run input incoming loaded
        (outgoing.publish carry id (value.eval input (Symbol.eval incoming loaded))) mem := by
  unfold Trace.keep Regs.publish
  split <;> rfl

private theorem Trace.run_check (input : Inputs) (incoming : Regs) (loaded : LoadValues)
    (outgoing : Regs) (mem : Memory) (cond : SymExpr) (fault : Fault) (next : Trace) :
    (Trace.check cond fault next).run input incoming loaded outgoing mem =
      (Trace.guard cond fault next).run input incoming loaded outgoing mem := by
  unfold Trace.check
  split
  · rename_i h
    rw [Expr.eq_lit_of_literal (eq_of_beq h)]
    simp [Trace.run, Expr.eval]
  · rfl

theorem Code.run_symbolize (code : Code) (input : Inputs) (carry : List Reg)
    (incoming localRegs outgoing : Regs) (loaded : LoadValues) (mem : Memory)
    (env : Subst)
    (agree : ∀ r, (env r).eval input (Symbol.eval incoming loaded) = localRegs r) :
    (code.symbolize carry env).run input incoming loaded outgoing mem =
      code.run input carry localRegs outgoing mem := by
  induction code generalizing localRegs outgoing loaded mem env with
  | exit term =>
    exact term.run_symbolize input incoming loaded localRegs outgoing mem env agree
  | assign dst rhs next ih =>
    simp only [Code.symbolize, Trace.run_keep, Code.run, Expr.eval_subst, agree]
    apply ih
    intro r
    simp only [Subst.set, Regs.set]
    split <;> simp [Expr.eval_subst, agree]
  | load dst w addr next ih =>
    simp only [Code.symbolize, Trace.run, Code.run, Expr.eval_subst, funext agree]
    cases h : mem.load w (addr.eval input localRegs) with
    | some value =>
      simp only [Trace.run_keep, Expr.eval, Symbol.eval, LoadValues.push]
      apply ih
      intro r
      simp only [Subst.set, Regs.set]
      split
      · rfl
      · rw [SymExpr.eval_lift, agree]
    | none => rfl
  | store w addr value next ih =>
    simp only [Code.symbolize, Trace.run, Code.run, Expr.eval_subst, funext agree]
    cases h : mem.store w (addr.eval input localRegs) (value.eval input localRegs) with
    | some mem' => exact ih localRegs outgoing loaded mem' env agree
    | none => rfl
  | guard cond fault next ih =>
    simp only [Code.symbolize, Trace.run_check, Trace.run, Code.run, Expr.eval_subst, funext agree]
    split
    · rfl
    · exact ih _ _ _ _ _ agree

theorem runCFG_map (blocks : List (Label × (List Phi × α))) (compile : α → β)
    (source : α → Regs → Memory → Step) (target : β → Regs → Memory → Step)
    (agree : ∀ body regs mem, target (compile body) regs mem = source body regs mem)
    (fuel : Nat) (entry : Label) (pred : Option Label) (regs : Regs) (mem : Memory) :
    runCFG (blocks.map fun (label, phis, body) => (label, phis, compile body)) target
        fuel entry pred regs mem =
      runCFG blocks source fuel entry pred regs mem := by
  induction fuel generalizing entry pred regs mem with
  | zero => rfl
  | succ _ ih =>
    simp only [runCFG, List.find?_map, Function.comp_def]
    cases h : blocks.find? (fun x => x.1 == entry) with
    | none => rfl
    | some block =>
      obtain ⟨label, phis, body⟩ := block
      simp only [Option.map_some]
      split
      · rfl
      · rw [agree]
        split
        · rfl
        · apply ih

theorem Function.run_symbolic (f : Function) (fuel : Nat) (input : Inputs) (mem : Memory) :
    f.runSymbolic fuel input mem = f.run fuel input mem := by
  unfold Function.runSymbolic Function.run Function.symbolicBlocks
  have h := runCFG_map (f.blocks.map fun (label, block) => (label, block.phis, block.code))
    (fun code => code.symbolize f.carry fun id => .var (.incoming id))
    (fun code regs mem => code.run input f.carry regs regs mem)
    (fun trace regs mem => trace.run input regs (fun _ => 0) regs mem)
    (fun code regs mem => code.run_symbolize input f.carry regs regs regs (fun _ => 0) mem
      (fun id => .var (.incoming id)) (fun _ => rfl))
    fuel f.entry none (fun _ => 0) mem
  simpa only [List.map_map, Function.comp_def] using h

theorem validate_blocks_prefix {pre post : Function} (accepted : validateBlocks pre post = true) :
    PrefixEquiv pre post := by
  obtain ⟨signature, entry, blocks⟩ := of_decide_eq_true accepted
  refine ⟨signature, fun fuel input mem => ?_⟩
  rw [← pre.run_symbolic, ← post.run_symbolic]
  unfold Function.runSymbolic
  rw [entry, blocks]

end NatIR
