import Clever.Kernel.Rec.Sound

/-! Proof objects handed to the data kernel directly (SPEC-v3 §9.3 K1): it must refuse every
wrong one, whatever the untrusted tactics produced. Run by tests/kernel/run.sh (no output
allowed). The signature is a list of bytes with its length. -/

open Clever.Kernel.Rec

def listT : Ty := .data 0
def u8 : Ty := .bv 8
def u64 : Ty := .bv 64
def n64 (n : Nat) : Tm := .bvLit 64 n
def nil : Tm := .op1 (.tag 0 0) (.lit .unit)
def cons (h t : Tm) : Tm := .op1 (.tag 0 1) (.op2 .pair h t)
def len (t : Tm) : Tm := .call 0 t
def add (a b : Tm) : Tm := .op2 (.bin .add) a b

/-- `len(xs) = if xs is Nil then 0 else 1 +% len(tail)`. -/
def lenBody : Tm :=
  .ite (.op1 (.isTag 0) (.var 0)) (n64 0)
    (add (n64 1) (.call 0 (.op1 .snd (.op1 (.untag 1) (.var 0)))))

def S : Sig := { datas := [[.unit, .pair u8 listT]], fns := [{ arg := listT, ret := u64, body := lenBody }] }

def ok? (Δ : List Law) (Γ : List Ty) (c : Tm) (p : Proof) : Bool :=
  checkLaw S Δ { tys := Γ, claim := c } p

#guard S.ok
-- a signature whose body has another type than declared is not checked
#guard !({ S with fns := [{ arg := listT, ret := u8, body := lenBody }] } : Sig).ok

-- eval: closed and true only; the fuel must suffice
#guard ok? [] [] (.eq (len (cons (.bvLit 8 7) nil)) (n64 1)) (.eval 5)
#guard !ok? [] [] (.eq (len (cons (.bvLit 8 7) nil)) (n64 2)) (.eval 5)
#guard !ok? [] [] (.eq (len (cons (.bvLit 8 7) nil)) (n64 1)) (.eval 1)
#guard !ok? [] [listT] (.eq (len (.var 0)) (len (.var 0))) (.eval 5)

-- hyp: there is none in a law without hypotheses
#guard !ok? [] [u8] (.eq (.var 0) (.var 0)) (.hyp 0)

-- simpleDef: a well-typed term without calls evaluates; a call is not shown to, an ill-typed
-- term neither, a payload read neither
#guard ok? [] [u8] (Tm.defined (.var 0)) .simpleDef
#guard ok? [] [u8, listT] (Tm.defined (cons (.var 0) (.var 1))) .simpleDef
#guard !ok? [] [listT] (Tm.defined (len (.var 0))) .simpleDef
#guard !ok? [] [u8] (Tm.defined (cons (.var 0) (.var 0))) .simpleDef
#guard !ok? [] [listT] (Tm.defined (.op1 (.untag 1) (.var 0))) .simpleDef
#guard !ok? [] [u8] (.eq (.var 0) (.bvLit 8 0)) .simpleDef

-- norm: claims with one normal form; `x == y` is not `true`
#guard ok? [] [u8, u8] (.eq (.op1 .fst (.op2 .pair (.var 0) (.var 1))) (.var 0)) (.norm .tt (.eval 0))
#guard !ok? [] [u8, u8] (.eq (.var 0) (.var 1)) (.norm .tt (.eval 0))
-- the second component is dropped only when it is a value: a call may trap
#guard !ok? [] [u8, listT] (.eq (.op1 .fst (.op2 .pair (.var 0) (len (.var 1)))) (.var 0))
  (.norm .tt (.eval 0))

-- unfold: the body at the argument, nothing else; the argument must be shown to evaluate
#guard ok? [] [] (.eq (len nil) (n64 0))
  (.unfold false (.eq (.var 9) (n64 0)) 9 0 nil .simpleDef (.norm .tt (.eval 0)))
#guard !ok? [] [] (.eq (len nil) (n64 1))
  (.unfold false (.eq (.var 9) (n64 1)) 9 0 nil .simpleDef (.norm .tt (.eval 0)))
#guard !ok? [] [listT] (.eq (len (.op1 (.untag 1) (.var 0))) (n64 0))
  (.unfold false (.eq (.var 9) (n64 0)) 9 0 (.op1 (.untag 1) (.var 0)) .simpleDef (.eval 0))
-- no function 3
#guard !ok? [] [] (.eq (.call 3 nil) (n64 0))
  (.unfold false (.eq (.var 9) (n64 0)) 9 3 nil .simpleDef (.norm .tt (.eval 0)))

-- inst: a lemma at well-typed arguments shown to evaluate; its claim, not another
def refl8 : Law := { tys := [u8], claim := .eq (.var 0) (.var 0) }
#guard ok? [refl8] [u8] (.eq (.var 0) (.var 0)) (.inst 0 [.var 0] [.simpleDef] [])
#guard !ok? [refl8] [u8, u8] (.eq (.var 0) (.var 1)) (.inst 0 [.var 0] [.simpleDef] [])
-- an argument of another type
#guard !ok? [refl8] [listT] (.eq (.var 0) (.var 0)) (.inst 0 [.var 0] [.simpleDef] [])
-- an argument not shown to evaluate
#guard !ok? [{ tys := [u64], claim := .eq (.var 0) (.var 0) }] [listT]
  (.eq (len (.var 0)) (len (.var 0))) (.inst 0 [len (.var 0)] [.simpleDef] [])
-- no lemma 1; too few arguments
#guard !ok? [refl8] [u8] (.eq (.var 0) (.var 0)) (.inst 1 [.var 0] [.simpleDef] [])
#guard !ok? [refl8] [u8] (.eq (.var 0) (.var 0)) (.inst 0 [] [] [])
-- a lemma with a rigid variable is not a law (`checkLaw` refuses the context)
#guard !ok? [{ refl8 with rigid := [0] }] [u8] (.eq (.var 0) (.var 0)) (.inst 0 [.var 0] [.simpleDef] [])

-- rw: only with a proved equation
#guard !ok? [] [u8, u8] (.eq (.var 0) (.var 1))
  (.rw false (.eq (.var 9) (.var 1)) 9 (.var 0) (.var 1) (.hyp 0) .simpleDef)

-- cases: both cases are needed, on a term shown to be a Boolean
#guard ok? [] [.bool] (.eq (.var 0) (.var 0)) (.cases (.var 0) .simpleDef .simpleDef .simpleDef)
#guard !ok? [] [.bool] (.eq (.var 0) (.var 0)) (.cases (.var 0) .simpleDef .simpleDef (.hyp 7))
#guard !ok? [] [u8] (.eq (.var 0) (.var 0)) (.cases (.var 0) .simpleDef .simpleDef .simpleDef)

-- induction: one proof per constructor, on a variable of a datatype, generalizing it
#guard ok? [] [listT] (.eq (.var 0) (.var 0)) (.induct 0 [0] [.simpleDef, .simpleDef])
#guard !ok? [] [listT] (.eq (.var 0) (.var 0)) (.induct 0 [0] [.simpleDef])
#guard !ok? [] [listT] (.eq (.var 0) (.var 0)) (.induct 0 [] [.simpleDef, .simpleDef])
#guard !ok? [] [u8] (.eq (.var 0) (.var 0)) (.induct 0 [0] [.simpleDef, .simpleDef])
-- the induction hypothesis is the claim at the tail (variable 2 of the second case), not at
-- any list: `len(xs) == 0` is false, and its "proof" by the hypothesis at the whole list fails
#guard !ok? [] [listT] (.eq (len (.var 0)) (n64 0))
  (.induct 0 [0] [.unfold false (.eq (.var 9) (n64 0)) 9 0 nil .simpleDef (.norm .tt (.eval 0)),
    .inst 0 [cons (.var 1) (.var 2), .var 1, .var 2] [.simpleDef, .simpleDef, .simpleDef] []])

-- measure: well-founded induction on a word measure shown to evaluate, of the declared width
#guard ok? [] [u8] (.eq (.var 0) (.var 0)) (.measure (.var 0) 8 [0] .simpleDef .simpleDef)
#guard !ok? [] [u8] (.eq (.var 0) (.var 0)) (.measure (.var 0) 16 [0] .simpleDef .simpleDef)
#guard !ok? [] [listT] (.eq (.var 0) (.var 0)) (.measure (len (.var 0)) 64 [0] .simpleDef .simpleDef)
-- the hypothesis is the claim below the measure only: `x == 0` "by" the claim at `x` itself
-- needs `x < x`, and the case has `x == z`, not that
#guard !ok? [] [u8] (.eq (.var 0) (.bvLit 8 0))
  (.measure (.var 0) 8 [0] .simpleDef (.inst 0 [.var 0, .var 1] [.simpleDef, .simpleDef] [.hyp 0]))
-- a variable not generalized stays fixed in the hypothesis
#guard !ok? [] [u8] (.eq (.var 0) (.bvLit 8 0))
  (.measure (.var 0) 8 [] .simpleDef
    (.inst 0 [.bvLit 8 0, .var 1] [.simpleDef, .simpleDef] [.hyp 0]))

-- measure under hypotheses (2026-11-15, loop invariants): the goal's hypotheses stay
-- hypotheses of the case, and the induction hypothesis holds only where they hold
def okH? (Δ : List Law) (Γ : List Ty) (H : List Tm) (c : Tm) (p : Proof) : Bool :=
  checkLaw S Δ { tys := Γ, hyps := H, claim := c } p
def lt10 : Tm := .op2 (.cmp .ult) (.var 0) (.bvLit 8 10)
#guard okH? [] [u8] [lt10] lt10 (.measure (.var 0) 8 [0] .simpleDef (.hyp 0))
-- the hypothesis `m == z` comes after the goal's own
#guard !okH? [] [u8] [lt10] lt10 (.measure (.var 0) 8 [0] .simpleDef (.hyp 1))
-- the induction hypothesis at the variables needs the goal's hypotheses there too
#guard !okH? [] [u8] [lt10] (.eq (.var 0) (.bvLit 8 0))
  (.measure (.var 0) 8 [0] .simpleDef (.inst 0 [.var 0, .var 1] [.simpleDef, .simpleDef] [.hyp 0]))
#guard !okH? [] [u8] [lt10] (.eq (.var 0) (.bvLit 8 0))
  (.measure (.var 0) 8 [0] .simpleDef (.inst 0 [.var 0, .var 1] [.simpleDef, .simpleDef] [.hyp 0, .hyp 0]))
-- a hypothesis over a variable the goal does not have is refused
#guard !okH? [] [u8] [.op2 (.cmp .ult) (.var 1) (.bvLit 8 10)] (.eq (.var 0) (.var 0))
  (.measure (.var 0) 8 [0] .simpleDef .simpleDef)

-- ecases: one case per constructor of a term of a datatype, with `e == C(fields)`
def isNil (t : Tm) : Tm := .op1 (.isTag 0) t
def isCons (t : Tm) : Tm := .op1 (.isTag 1) t
def byCaseHyp (c : Tm) (k : Nat) (pay : Tm) : Proof :=
  .rw false (c.subst1 0 (.var 9)) 9 (.var 0) (.op1 (.tag 0 k) pay) (.hyp 0) (.norm .tt (.eval 0))
#guard ok? [] [listT] (.bor (isNil (.var 0)) (isCons (.var 0)))
  (.ecases (.var 0) .simpleDef [byCaseHyp (.bor (isNil (.var 0)) (isCons (.var 0))) 0 (.lit .unit),
    byCaseHyp (.bor (isNil (.var 0)) (isCons (.var 0))) 1 (.op2 .pair (.var 1) (.var 2))])
#guard !ok? [] [listT] (.bor (isNil (.var 0)) (isCons (.var 0)))
  (.ecases (.var 0) .simpleDef [byCaseHyp (.bor (isNil (.var 0)) (isCons (.var 0))) 0 (.lit .unit)])
-- false: a list is not always empty
#guard !ok? [] [listT] (isNil (.var 0))
  (.ecases (.var 0) .simpleDef [byCaseHyp (isNil (.var 0)) 0 (.lit .unit),
    byCaseHyp (isNil (.var 0)) 1 (.op2 .pair (.var 1) (.var 2))])
-- not a term of a datatype (no case at all would prove anything)
#guard !ok? [] [u8] .ff (.ecases (.var 0) .simpleDef [])
-- a term not shown to evaluate
#guard !ok? [] [listT] .ff (.ecases (.op1 (.untag 1) (.var 0)) .simpleDef [])

-- norm moves a test into the branches of an `if`; the condition must still be a Boolean
#guard ok? [] [.bool] (isNil (.ite (.var 0) nil nil)) (.norm (.ite (.var 0) .tt .tt) .simpleDef)
#guard !ok? [] [u8] (isNil (.ite (.var 0) nil nil)) (.norm .tt (.eval 0))
#guard !ok? [] [.bool] (isNil (.ite (.var 0) nil (cons (.bvLit 8 1) nil))) (.norm .tt (.eval 0))

-- minduct: a tree whose children are a forest, and the forest
def tree : Ty := .data 0
def forest : Ty := .data 1
def S2 : Sig := { datas := [[.pair u8 forest], [.unit, .pair tree forest]] }
def ok2? (Γ : List Ty) (c : Tm) (p : Proof) : Bool := checkLaw S2 [] { tys := Γ, claim := c } p
def refl0 : Tm := .eq (.var 0) (.var 0)
#guard ok2? [tree] refl0 (.minduct 0 [0] [(0, refl0), (1, refl0)] [.simpleDef, .simpleDef, .simpleDef])
-- every constructor of every member needs its case
#guard !ok2? [tree] refl0 (.minduct 0 [0] [(0, refl0), (1, refl0)] [.simpleDef, .simpleDef])
-- the goal's claim must be a member, the variable of its datatype, and generalized
#guard !ok2? [tree] refl0 (.minduct 0 [0] [(0, .tt), (1, refl0)] [.eval 0, .simpleDef, .simpleDef])
#guard !ok2? [forest] refl0 (.minduct 0 [0] [(0, refl0)] [.simpleDef])
#guard !ok2? [tree] refl0 (.minduct 0 [] [(0, refl0), (1, refl0)] [.simpleDef, .simpleDef, .simpleDef])
-- false: a forest is not always empty; the hypothesis at the rest of a forest (lemma 1 of the
-- case `Cons`) is about the rest, not about the forest itself
#guard !ok2? [forest] (isNil (.var 0))
  (.minduct 0 [0] [(1, isNil (.var 0)), (0, .tt)]
    [.norm .tt (.eval 0), .inst 1 [.var 1, .var 1, .var 2] [.simpleDef, .simpleDef, .simpleDef] [],
     .eval 0])

-- bv: a certificate is checked; the claim must be over flat data (words, Booleans, records,
-- tuples, and bounded non-recursive enums), never recursive datatypes
#guard !ok? [] [u8] (.eq (.var 0) (.var 0)) (.bv "")
#guard !ok? [] [listT] (.eq (.var 0) (.var 0)) (.bv "")

-- flat product & bounded non-recursive enum flattening (`Clever/Kernel/Rec/Word.lean`)
-- routeT: 3-variant C-like enum (tagWidth = 2, 3 < 4 so tag-bounds constraint applies)
-- msgT: 2-variant payload enum (Go(routeT) | Reset)
-- stateT: flat record (u8, (bool, routeT))
def routeT : Ty := .data 0
def msgT : Ty := .data 1
def stateT : Ty := .pair u8 (.pair .bool routeT)
def emptyEnumT : Ty := .data 2
def Sflat : Sig := {
  datas := [
    [.unit, .unit, .unit],        -- 0: Route (3 variants)
    [routeT, .unit],              -- 1: Msg (Go(Route) | Reset)
    []                            -- 2: Empty (0 variants — rejected as non-flat)
  ]
}
#guard Sflat.ok
#guard Ty.flat Sflat u8
#guard Ty.flat Sflat .bool
#guard Ty.flat Sflat .unit
#guard Ty.flat Sflat routeT
#guard Ty.flat Sflat msgT
#guard Ty.flat Sflat stateT
#guard !Ty.flat Sflat emptyEnumT
#guard !Ty.flat Sflat (.pair u8 emptyEnumT)
#guard !Ty.flat S listT
#guard !Ty.flat S (.pair u8 listT)
#guard !Ty.flat S2 tree
#guard !Ty.flat S2 forest

-- `toWord` accepts flat records, nested projections, bounded enums, and guarded `untag`;
-- rejects recursive datatypes, empty datatypes, and calls
#guard (toWord Sflat [stateT] (.eq (.var 0) (.var 0))).isSome
#guard (toWord Sflat [stateT] (.eq (.op1 .fst (.var 0)) (.op1 .fst (.var 0)))).isSome
#guard (toWord Sflat [msgT]
  (.ite (.op1 (.isTag 0) (.var 0))
    (.eq (.op1 (.untag 0) (.var 0)) (.op1 (.untag 0) (.var 0)))
    .tt)).isSome
#guard (toWord S [listT] (.eq (.var 0) (.var 0))).isNone
#guard (toWord S [.pair u8 listT] (.eq (.op1 .fst (.var 0)) (.bvLit 8 0))).isNone
#guard (toWord Sflat [emptyEnumT] (.eq (.var 0) (.var 0))).isNone
#guard (toWord S [listT] (.eq (len (.var 0)) (n64 0))).isNone

-- flat record / enum proofs still require a valid LRAT certificate
#guard !checkLaw Sflat [] { tys := [stateT], claim := .eq (.var 0) (.var 0) } (.bv "")
#guard !checkLaw Sflat [] { tys := [routeT], claim := .op1 (.isTag 0) (.var 0) } (.bv "")
#guard !ok? [] [.pair u8 listT] (.eq (.op1 .fst (.var 0)) (.op1 .fst (.var 0))) (.bv "")

-- `packCtx` / `unpackCtx` roundtrip on flat nested record + payload enum, and out-of-range tag rejection
def sampleState : Val := .pair (.bv 8 42#8) (.pair (.bool true) (.tag 0 2 .unit))
def sampleMsg : Val := .tag 1 0 (.tag 0 1 .unit)
def packedSample : List ((w : Nat) × BitVec w) :=
  (packCtx Sflat [stateT, msgT] (fun | 0 => sampleState | 1 => sampleMsg | _ => .unit)).map
    fun ⟨x⟩ => ⟨_, x⟩
#guard flatWidths Sflat [stateT, msgT] == packedSample.map (·.1)
#guard unpackCtx Sflat [stateT, msgT] packedSample == some [sampleState, sampleMsg]
-- tag = 3 is out of range for 3-variant `routeT` (`unpackCtx` must return `none`)
#guard (unpackCtx Sflat [routeT] [⟨2, 3#2⟩]).isNone

-- absurd needs a proof of `false`; nothing proves the closed claim `false`
#guard !ok? [] [] .ff (.eval 0)
#guard !ok? [] [] .ff (.absurd (.eval 0))
#guard !ok? [] [] .ff (.norm .tt (.eval 0))
#guard !ok? [] [] .ff .simpleDef
