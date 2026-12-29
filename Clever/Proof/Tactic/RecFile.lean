import Clever.Proof.Tactic.Rec
import Clever.Proof.Cache

/-!
# Clever.Proof.Tactic.RecFile — proof objects of the data kernel as text

A search of `Tactic.Rec` can take seconds; what it finds is a proof object the data kernel checks
in milliseconds. `encode` writes a proof object for the proof cache, `decode` reads it back.
Nothing here is trusted: a decoded object is only ever given to `Rec.checkLaw` (SPEC-v3 §9.3 K3),
so a stale, damaged or forged file is refused and the search runs.

A proof names functions and lemmas by position. The text names them by name, and `decode` puts
in the positions they have now, so a proof survives functions and lemmas being added around it.
Lemmas past the context (induction hypotheses) are positions after its end. Datatypes keep their
numbers: the key a file is stored under holds the datatypes of the signature.

Format: a line per node, its arguments the numbers of earlier lines (equal nodes are one line);
then a line per string.
-/

namespace Clever.Proof.Tactic.Rec

open Clever.Kernel.Rec
open Clever.Kernel (BOp COp)
open Clever.Proof (keyOf)

namespace RecFile

/-! ## Certificates of the linear rule: `|` ends a branch, `;` is between its steps -/

def stepText : Clever.Flow.Linear.Step → String
  | .hyp k => s!"h {k}"
  | .comb a s b t => s!"c {a} {s} {b} {t}"
  | .tighten s g => s!"t {s} {g}"

def stepOf? (x : String) : Option Clever.Flow.Linear.Step :=
  match x.splitOn " " with
  | ["h", k] => return .hyp (← k.toNat?)
  | ["c", a, s, b, t] => return .comb (← a.toInt?) (← s.toNat?) (← b.toInt?) (← t.toNat?)
  | ["t", s, g] => return .tighten (← s.toNat?) (← g.toInt?)
  | _ => none

/-- (A mark ends every branch, so that no branch and one empty branch differ.) -/
def certText (c : Clever.Kernel.LinearCert) : String :=
  String.join (c.map fun b => ";".intercalate (b.map stepText) ++ "|")

def certOf? (x : String) : Option Clever.Kernel.LinearCert :=
  let bs := x.splitOn "|"
  if bs.getLast? != some "" then none else
  bs.dropLast.mapM fun b => if b == "" then some [] else (b.splitOn ";").mapM stepOf?

/-! ## Writing -/

structure Enc where
  fns    : Array String
  lemmas : Array String
  nodes  : Array String := #[]
  index  : Std.HashMap String Nat := {}
  strs   : Array String := #[]
  strIx  : Std.HashMap String Nat := {}
  /-- Nodes visited: a shared term is walked once per occurrence. -/
  steps  : Nat := 0
  /-- What the proof has the kernel look at (`Reads`). -/
  bodies : Std.HashSet String := {}
  named  : Std.HashSet String := {}
  used   : Std.HashSet String := {}
  runs   : Bool := false

abbrev EncM := StateT Enc Option

def maxSteps : Nat := 3000000

def node (tag : String) (args : List Nat) : EncM Nat := do
  let s ← get
  if s.steps > maxSteps then failure
  let line := " ".intercalate (tag :: args.map toString)
  match s.index[line]? with
  | some i => set { s with steps := s.steps + 1 }; return i
  | none =>
    let i := s.nodes.size
    set { s with nodes := s.nodes.push line, index := s.index.insert line i, steps := s.steps + 1 }
    return i

def string (x : String) : EncM Nat := do
  let s ← get
  match s.strIx[x]? with
  | some i => return i
  | none =>
    let i := s.strs.size
    set { s with strs := s.strs.push x, strIx := s.strIx.insert x i }
    return i

def fnRef (f : Nat) : EncM Nat := do
  match (← get).fns[f]? with
  | some n =>
    modify fun s => { s with named := s.named.insert n }
    string n
  | none => failure

/-- `fnRef` where the kernel's rule reads the function's body. -/
def bodyRef (f : Nat) : EncM Nat := do
  if let some n := (← get).fns[f]? then modify fun s => { s with bodies := s.bodies.insert n }
  fnRef f

/-- A lemma: 0 and its name, or 1 and how far past the context it is. -/
def lemmaRef (k : Nat) : EncM (List Nat) := do
  let ls := (← get).lemmas
  match ls[k]? with
  | some n =>
    modify fun s => { s with used := s.used.insert n }
    return [0, ← string n]
  | none => return [1, k - ls.size]

def encTy : Ty → EncM Nat
  | .bool => node "tb" []
  | .bv w => node "tw" [w]
  | .unit => node "tu" []
  | .pair a b => do node "tp" [← encTy a, ← encTy b]
  | .data d => node "td" [d]

def encVal : Val → EncM Nat
  | .bool b => node "vb" [if b then 1 else 0]
  | .bv w x => node "vw" [w, x.toNat]
  | .unit => node "vu" []
  | .pair a b => do node "vp" [← encVal a, ← encVal b]
  | .tag d k v => do node "vt" [d, k, ← encVal v]

def arrRules : List ArrRule := [.inb, .setDef, .setLen, .rowSame, .rowOther]

def frameRules : List Frame.Rule := [.empty, .refl, .write, .read, .symm, .defined]

def bops : List BOp := [.and, .or, .xor, .add, .sub, .mul, .udiv, .urem, .shl, .lshr]
def cops : List COp := [.eq, .ult, .ule]

def encOp1 : Op1 → List Nat
  | .not => [0] | .bnot => [1] | .cast v => [2, v] | .extract lo len => [3, lo, len]
  | .fst => [4] | .snd => [5] | .tag d k => [6, d, k] | .isTag k => [7, k] | .untag k => [8, k]

def encOp2 : Op2 → List Nat
  | .bin op => [0, bops.idxOf op] | .cmp op => [1, cops.idxOf op] | .eq => [2] | .pair => [3]

partial def encTm : Tm → EncM Nat
  | .var i => node "v" [i]
  | .lit v => do node "l" [← encVal v]
  | .trap T => do node "x" [← encTy T]
  | .op1 o a => do node "o" ((← encTm a) :: encOp1 o)
  | .op2 o a b => do node "q" ((← encTm a) :: (← encTm b) :: encOp2 o)
  | .ite c a b => do node "i" [← encTm c, ← encTm a, ← encTm b]
  | .call f a => do node "c" [← fnRef f, ← encTm a]

/-- A list: its length and its elements. -/
def lst (xs : List Nat) : List Nat := xs.length :: xs

def bit (b : Bool) : Nat := if b then 1 else 0

partial def encPf : Proof → EncM Nat
  | .hyp i => node "hyp" [i]
  | .cut a p q => do node "cut" [← encTm a, ← encPf p, ← encPf q]
  | .eval fuel => do
    -- (without fuel no call has a value: `run S 0`)
    if fuel != 0 then modify fun s => { s with runs := true }
    node "eval" [fuel]
  | .simpleDef => node "simpleDef" []
  | .defSub P y p => do node "defSub" [← encTm P, y, ← encPf p]
  | .cases b pd pt pf => do node "cases" [← encTm b, ← encPf pd, ← encPf pt, ← encPf pf]
  | .intro pd p => do node "intro" [← encPf pd, ← encPf p]
  | .mp h p q => do node "mp" [← encTm h, ← encPf p, ← encPf q]
  | .absurd p => do node "absurd" [← encPf p]
  | .inst k σ pds phs => do
    node "inst" ((← lemmaRef k) ++ lst (← σ.mapM encTm) ++ lst (← pds.mapM encPf) ++ lst (← phs.mapM encPf))
  | .rw rev P y s t p q => do
    node "rw" [bit rev, ← encTm P, y, ← encTm s, ← encTm t, ← encPf p, ← encPf q]
  | .rwLaw rev P y k σ pds phs q => do
    node "rwLaw" ([bit rev, ← encTm P, y] ++ (← lemmaRef k) ++ lst (← σ.mapM encTm) ++
      lst (← pds.mapM encPf) ++ lst (← phs.mapM encPf) ++ [← encPf q])
  | .rwBool rev val P y b p q => do
    node "rwBool" [bit rev, bit val, ← encTm P, y, ← encTm b, ← encPf p, ← encPf q]
  | .unfold rev P y f a pd q => do
    node "unfold" [bit rev, ← encTm P, y, ← bodyRef f, ← encTm a, ← encPf pd, ← encPf q]
  | .norm c p => do node "norm" [← encTm c, ← encPf p]
  | .gen P T s pd p => do node "gen" [← encTm P, ← encTy T, ← encTm s, ← encPf pd, ← encPf p]
  | .gnorm P ss pds p => do
    node "gnorm" ((← encTm P) :: lst (← ss.mapM encTm) ++ lst (← pds.mapM encPf) ++ [← encPf p])
  | .bv cert => do node "bv" [← string cert]
  | .linear cert => do node "linear" [← string (certText cert)]
  | .induct x G ps => do node "induct" (x :: lst G ++ lst (← ps.mapM encPf))
  | .measure m w G pd p => do node "measure" ([← encTm m, w] ++ lst G ++ [← encPf pd, ← encPf p])
  | .minduct x G fam ps => do
    node "minduct" (x :: lst G ++ lst (fam.map (·.1)) ++ lst (← fam.mapM fun (_, t) => encTm t) ++
      lst (← ps.mapM encPf))
  | .ecases e pd ps => do node "ecases" ([← encTm e, ← encPf pd] ++ lst (← ps.mapM encPf))
  | .arr h r σ pds phs => do
    node "arr" ([h.d, ← encTy h.E, ← bodyRef h.g, ← bodyRef h.s, ← bodyRef h.l, arrRules.idxOf r] ++
      lst (← σ.mapM encTm) ++ lst (← pds.mapM encPf) ++ lst (← phs.mapM encPf))
  | .frame h f r σ pds phs => do
    node "frame" ([h.d, ← encTy h.E, ← bodyRef h.g, ← bodyRef h.s, ← bodyRef h.l, ← bodyRef f, frameRules.idxOf r] ++
      lst (← σ.mapM encTm) ++ lst (← pds.mapM encPf) ++ lst (← phs.mapM encPf))
  | .ext h pa pb pel => do
    node "ext" [h.d, ← encTy h.E, ← bodyRef h.g, ← bodyRef h.s, ← bodyRef h.l, ← encPf pa, ← encPf pb,
      ← encPf pel]

end RecFile

/-- What a proof object has the kernel look at besides its own text and the types of the
functions it names. The rules of `Rec.check` that read a function's body are `unfold`, those of
arrays (`arr`, `ext`: the three operations; `frame`: the comparison too) and `eval` with fuel,
which runs the claim. -/
structure Reads where
  /-- The functions whose bodies it reads. -/
  bodies : List String := []
  /-- The other functions it names. -/
  named  : List String := []
  /-- The lemmas it uses. -/
  lemmas : List String := []
  /-- It runs a claim, and so may read any body. -/
  runs   : Bool := false

def Reads.text (r : Reads) : String :=
  "\n".intercalate (r.bodies.map ("b " ++ ·) ++ r.named.map ("n " ++ ·) ++ r.lemmas.map ("l " ++ ·) ++
    [if r.runs then "runs" else "end"])

/-- `none`: not such a text. (What it says is untrusted: it only chooses the key to look under.) -/
def Reads.of? (text : String) : Option Reads := do
  let mut r : Reads := {}
  let ls := text.splitOn "\n"
  guard (ls.getLast? == some "end")
  for l in ls.dropLast do
    let x := (l.drop 2).toString
    if l.startsWith "b " then r := { r with bodies := x :: r.bodies }
    else if l.startsWith "n " then r := { r with named := x :: r.named }
    else if l.startsWith "l " then r := { r with lemmas := x :: r.lemmas }
    else none
  return r

open RecFile in
/-- A proof object as text (`none`: too large to be worth it, or it names a function the
signature does not have), and what it reads. -/
def encodeProof (fns lemmas : List String) (p : Proof) : Option (String × Reads) := do
  let (root, s) ← (encPf p).run { fns := fns.toArray, lemmas := lemmas.toArray }
  -- strings on lines of their own (a certificate has newlines)
  guard (s.strs.all fun x => !x.any (· == '\r'))
  let sorted (xs : Std.HashSet String) := xs.toList.mergeSort (· ≤ ·)
  let reads : Reads := { bodies := sorted s.bodies, named := sorted (s.named.filter (!s.bodies.contains ·))
                         lemmas := sorted s.used, runs := s.runs }
  return ("\n".intercalate (s!"clever-rec-proof-v1 {root} {s.nodes.size} {s.strs.size}" ::
    s.nodes.toList ++ (s.strs.toList.map fun x => x.map fun c => if c == '\n' then '\r' else c)) ++ "\n", reads)

open RecFile in
/-- The canonical text of a function's body, for a key (functions by name). -/
def encodeTm (fns : List String) (t : Tm) : Option String := do
  let (root, s) ← (encTm t).run { fns := fns.toArray, lemmas := #[] }
  return "\n".intercalate (toString root :: s.nodes.toList ++ s.strs.toList)

namespace RecFile

/-! ## Reading -/

inductive Obj where
  | ty (T : Ty)
  | val (v : Val)
  | tm (t : Tm)
  | pf (p : Proof)
  deriving Inhabited

structure Dec where
  objs   : Array Obj := #[]
  strs   : Array String
  fns    : Std.HashMap String Nat
  lemmas : Std.HashMap String Nat
  ctx    : Nat

abbrev R (α : Type) := ReaderT Dec (StateT (List Nat) Option) α

def num : R Nat := fun _ st => match st with
  | n :: rest => some (n, rest)
  | [] => none

def str : R String := do
  match (← read).strs[← num]? with
  | some x => return x
  | none => failure

def obj : R Obj := do
  match (← read).objs[← num]? with
  | some o => return o
  | none => failure

def rTy : R Ty := do
  match ← obj with
  | .ty x => return x
  | _ => failure
def rVal : R Val := do
  match ← obj with
  | .val x => return x
  | _ => failure
def rTm : R Tm := do
  match ← obj with
  | .tm x => return x
  | _ => failure
def rPf : R Proof := do
  match ← obj with
  | .pf x => return x
  | _ => failure

def rMany {α : Type} (x : R α) : R (List α) := do
  let n ← num
  if n > (← get).length then failure
  (List.range n).mapM fun _ => x

def rBit : R Bool := do return (← num) != 0

def rFn : R Nat := do
  match (← read).fns[← str]? with
  | some f => return f
  | none => failure

def rLemma : R Nat := do
  if (← num) == 0 then
    match (← read).lemmas[← str]? with
    | some k => return k
    | none => failure
  else return (← read).ctx + (← num)

def rOp1 : R Op1 := do
  match ← num with
  | 0 => return .not
  | 1 => return .bnot
  | 2 => return .cast (← num)
  | 3 => return .extract (← num) (← num)
  | 4 => return .fst
  | 5 => return .snd
  | 6 => return .tag (← num) (← num)
  | 7 => return .isTag (← num)
  | 8 => return .untag (← num)
  | _ => failure

def rOp2 : R Op2 := do
  match ← num with
  | 0 => match bops[← num]? with
    | some o => return .bin o
    | none => failure
  | 1 => match cops[← num]? with
    | some o => return .cmp o
    | none => failure
  | 2 => return .eq
  | 3 => return .pair
  | _ => failure

def rNode (tag : String) : R Obj := do
  match tag with
  | "tb" => return .ty .bool
  | "tw" => return .ty (.bv (← num))
  | "tu" => return .ty .unit
  | "tp" => return .ty (.pair (← rTy) (← rTy))
  | "td" => return .ty (.data (← num))
  | "vb" => return .val (.bool (← rBit))
  | "vw" => do let w ← num; return .val (.bv w (BitVec.ofNat w (← num)))
  | "vu" => return .val .unit
  | "vp" => return .val (.pair (← rVal) (← rVal))
  | "vt" => return .val (.tag (← num) (← num) (← rVal))
  | "v" => return .tm (.var (← num))
  | "l" => return .tm (.lit (← rVal))
  | "x" => return .tm (.trap (← rTy))
  | "o" => do let a ← rTm; return .tm (.op1 (← rOp1) a)
  | "q" => do let a ← rTm; let b ← rTm; return .tm (.op2 (← rOp2) a b)
  | "i" => return .tm (.ite (← rTm) (← rTm) (← rTm))
  | "c" => return .tm (.call (← rFn) (← rTm))
  | "hyp" => return .pf (.hyp (← num))
  | "cut" => return .pf (.cut (← rTm) (← rPf) (← rPf))
  | "eval" => return .pf (.eval (← num))
  | "simpleDef" => return .pf .simpleDef
  | "defSub" => return .pf (.defSub (← rTm) (← num) (← rPf))
  | "cases" => return .pf (.cases (← rTm) (← rPf) (← rPf) (← rPf))
  | "intro" => return .pf (.intro (← rPf) (← rPf))
  | "mp" => return .pf (.mp (← rTm) (← rPf) (← rPf))
  | "absurd" => return .pf (.absurd (← rPf))
  | "inst" => return .pf (.inst (← rLemma) (← rMany rTm) (← rMany rPf) (← rMany rPf))
  | "rw" => return .pf (.rw (← rBit) (← rTm) (← num) (← rTm) (← rTm) (← rPf) (← rPf))
  | "rwLaw" =>
    return .pf (.rwLaw (← rBit) (← rTm) (← num) (← rLemma) (← rMany rTm) (← rMany rPf) (← rMany rPf) (← rPf))
  | "rwBool" => return .pf (.rwBool (← rBit) (← rBit) (← rTm) (← num) (← rTm) (← rPf) (← rPf))
  | "unfold" => return .pf (.unfold (← rBit) (← rTm) (← num) (← rFn) (← rTm) (← rPf) (← rPf))
  | "norm" => return .pf (.norm (← rTm) (← rPf))
  | "gen" => return .pf (.gen (← rTm) (← rTy) (← rTm) (← rPf) (← rPf))
  | "gnorm" => return .pf (.gnorm (← rTm) (← rMany rTm) (← rMany rPf) (← rPf))
  | "bv" => return .pf (.bv (← str))
  | "linear" => do
    let some cert := certOf? (← str) | failure
    return .pf (.linear cert)
  | "induct" => return .pf (.induct (← num) (← rMany num) (← rMany rPf))
  | "measure" => return .pf (.measure (← rTm) (← num) (← rMany num) (← rPf) (← rPf))
  | "minduct" => do
    let x ← num
    let G ← rMany num
    let ds ← rMany num
    let ts ← rMany rTm
    if ds.length != ts.length then failure
    return .pf (.minduct x G (ds.zip ts) (← rMany rPf))
  | "ecases" => return .pf (.ecases (← rTm) (← rPf) (← rMany rPf))
  | "arr" => do
    let h : ArrH := { d := ← num, E := ← rTy, g := ← rFn, s := ← rFn, l := ← rFn }
    let some r := arrRules[← num]? | failure
    return .pf (.arr h r (← rMany rTm) (← rMany rPf) (← rMany rPf))
  | "frame" => do
    let h : ArrH := { d := ← num, E := ← rTy, g := ← rFn, s := ← rFn, l := ← rFn }
    let f ← rFn
    let some r := frameRules[← num]? | failure
    return .pf (.frame h f r (← rMany rTm) (← rMany rPf) (← rMany rPf))
  | "ext" => do
    let h : ArrH := { d := ← num, E := ← rTy, g := ← rFn, s := ← rFn, l := ← rFn }
    return .pf (.ext h (← rPf) (← rPf) (← rPf))
  | _ => failure

end RecFile

open RecFile in
/-- Read a proof object, with the functions and lemmas at the positions they have now. -/
def decodeProof (fns lemmas : List String) (text : String) : Option Proof := do
  let lines := (text.splitOn "\n").toArray
  let head := ((lines[0]?).getD "").splitOn " "
  let ["clever-rec-proof-v1", root, n, m] := head | none
  let root ← root.toNat?
  let n ← n.toNat?
  let m ← m.toNat?
  guard (lines.size == 1 + n + m + 1)
  let strs := (lines.extract (1 + n) (1 + n + m)).map fun x => x.map fun c => if c == '\r' then '\n' else c
  -- the first of equal names, as `List.idxOf?` would find
  let table (xs : List String) : Std.HashMap String Nat :=
    xs.zipIdx.foldl (fun t (x, i) => if t.contains x then t else t.insert x i) {}
  let mut d : Dec := { strs, fns := table fns, lemmas := table lemmas, ctx := lemmas.length }
  for i in [0:n] do
    let tag :: args := lines[1 + i]!.splitOn " " | none
    let nums ← args.mapM (·.toNat?)
    let (o, rest) ← ((rNode tag).run d).run nums
    guard rest.isEmpty
    d := { d with objs := d.objs.push o }
  match d.objs[root]? with
  | some (.pf p) => return p
  | _ => none

/-! ## Keys

A proof object is stored under the **full key** of what it proves: the statement, the script and,
for every function the statement reaches, its text in the signature and its *interface* in Core
(`DepKey.interfaceKey`: types, secrecy labels, clauses, effects, capabilities, attributes). An
edit of the body of any of them leaves that key behind, though many proofs never look at it:
`simp [lower_bound_spec]` rewrites a call of `lowerBound` by its law and does not open the loop.

So each proof is also found by its **contract key**, which has the bodies the proof reads and,
of the other functions, the interface alone. What a proof reads is known only from the proof,
so it takes two steps: `<statementKey>.reads` says what the last proof of the statement read, and
`<contractKey>.contract` names the full key its text is under. The contract key holds:

* the statement, the script with the statements of the laws it names, the datatypes, and the program's limits and capabilities;
* the text **and** the interface of each function whose body the proof reads (`Reads.bodies`);
* the interface of each other function it, its statement, the lemmas it uses or those bodies
  name. A function made by the translation (a loop) has no interface: its text, and that of all
  it reaches, stands for it;
* the statements of the lemmas it uses, that is, the contracts the proof rests on.

A proof that runs its claim (`eval`) may read every body and has no contract key.

**Nothing is believed because of a key.** What is found is an untrusted proof object like any
other: `Rec.checkLaw` checks it against the signature of the program as it is now, with lemmas
that were themselves decided for that program. If the callee's new body no longer has its
contract, the lemma is not there and the proof is refused; if the record of what a proof reads
is wrong or forged, the kernel's `unfold` meets the new body and refuses it. That an effect, a
label or a limit is in the key although no rule of the data kernel reads it is on purpose: two
bodies with the same values need not be the same to an attacker who has a clock. -/

/-- The functions of a signature, for the keys of proofs about it. -/
structure SigIndex where
  fns    : List String
  datas  : String
  /-- A function's own text (types and body, functions by name) and the functions it calls. -/
  texts  : Array String
  calls  : Array (List Nat)
  /-- Its types alone, with its interface in Core; `none` for one the translation made. -/
  ifaces : Array (Thunk (Option String))
  /-- The first function of a name. -/
  index  : Std.HashMap String Nat

/-- `iface`: the interface of the Core function of that name. `program`: what every proof is
stored with (the limits, the capability tables). -/
def sigIndex (S : Sig) (fnNames : List String) (iface : String → Option String := fun _ => none)
    (program : String := "") : SigIndex :=
  { fns := fnNames
    datas := keyOf ["clever-rec-datas-v2", toString (repr S.datas), program]
    texts := (S.fns.zipIdx.map fun (fn, i) =>
      keyOf ["fn", (fnNames[i]?).getD "", toString (repr fn.arg), toString (repr fn.ret),
        (encodeTm fnNames fn.body).getD "?"]).toArray
    calls := (S.fns.map fun fn => callees fn.body).toArray
    ifaces := (S.fns.zipIdx.map fun (fn, i) => Thunk.mk fun _ => do
      let n ← fnNames[i]?
      return keyOf ["interface", n, toString (repr fn.arg), toString (repr fn.ret), ← iface n]).toArray
    index := fnNames.zipIdx.foldl (fun t (x, i) => if t.contains x then t else t.insert x i) {} }

/-- The functions `fs` reach, themselves included. -/
private def SigIndex.reach (ix : SigIndex) (fs : List Nat) : List Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut todo := fs
  while !todo.isEmpty do
    let batch := todo
    todo := []
    for f in batch do
      unless seen.contains f do
        seen := seen.insert f
        todo := (ix.calls[f]?).getD [] ++ todo
  return seen.toList

private def SigIndex.iface? (ix : SigIndex) (f : Nat) : Option String :=
  (ix.ifaces[f]?).bind (·.get)

/-- A function with its body: its text and its interface. -/
private def SigIndex.whole (ix : SigIndex) (f : Nat) : String :=
  (ix.texts[f]?).getD "?" ++ " " ++ (ix.iface? f).getD "-"

private def SigIndex.lawText (ix : SigIndex) (L : Law) : List String :=
  let ts := L.claim :: L.hyps
  [toString (repr L.tys), toString (repr L.rigid), toString ts.length] ++
    ts.map fun t => (encodeTm ix.fns t).getD "?"

/-- The statement of `L`, functions by name. -/
def SigIndex.statementOf (ix : SigIndex) (L : Law) : String := keyOf (ix.lawText L)

/-- What a proof of `L` is stored under: its name, its statement, the datatypes and the
definitions of the functions the statement reaches, and `extra` (the script). Only a name for a
file: what is read from it is checked. -/
def SigIndex.key (ix : SigIndex) (name : String) (extra : List String) (L : Law) : String :=
  let fs := ((ix.reach ((L.claim :: L.hyps).flatMap callees)).map ix.whole).mergeSort (· ≤ ·)
  keyOf (["clever-rec-proof-v2", name, ix.datas, toString extra.length] ++ extra ++ ix.lawText L ++ fs)

/-- What the record of a proof's reads is stored under: the statement without any function's
definition. -/
def SigIndex.statementKey (ix : SigIndex) (name : String) (extra : List String) (L : Law) : String :=
  keyOf (["clever-rec-statement-v1", name, ix.datas, toString extra.length] ++ extra ++ ix.lawText L)

/-- The contract key of a proof of `L` that reads `r`, with the functions known by their
interfaces alone. `none`: the proof has none, there is no such function, or a function or lemma
it names is not there any more. -/
def SigIndex.contractKey (ix : SigIndex) (name : String) (extra : List String)
    (Δ : List (String × Law)) (L : Law) (r : Reads) : Option (String × List String) := do
  guard !r.runs
  let bodies ← r.bodies.mapM (ix.index[·]?)
  let named ← r.named.mapM (ix.index[·]?)
  let lemmas ← r.lemmas.mapM fun n => (Δ.lookup n).map ((n, ·))
  let isRead : Std.HashSet Nat := bodies.foldl (·.insert ·) {}
  let terms (L : Law) := L.claim :: L.hyps
  let others := ((named ++ (terms L).flatMap callees ++
      lemmas.flatMap (fun (_, M) => (terms M).flatMap callees) ++
      bodies.flatMap fun f => (ix.calls[f]?).getD []).foldl
    (fun (s : Std.HashSet Nat) f => if isRead.contains f then s else s.insert f) {}).toList
  let (opaques, made) := others.partition fun f => (ix.iface? f).isSome
  guard !opaques.isEmpty
  let sort (xs : List String) := xs.mergeSort (· ≤ ·)
  let part (xs : List String) : List String := toString xs.length :: sort xs
  let key := keyOf (["clever-rec-contract-v1", ix.statementKey name extra L] ++
    part (bodies.map ix.whole) ++ part (opaques.map fun f => (ix.iface? f).getD "?") ++
    part ((ix.reach made).map ix.whole) ++
    lemmas.flatMap fun (n, M) => n :: ix.lawText M)
  return (key, sort (opaques.map fun f => (ix.fns[f]?).getD "?"))

end Clever.Proof.Tactic.Rec
