# Gate 0: metatheory of the fragments and of acceleration

A record of the 2026-11 check. `DESIGN.md` and `ROADMAP.md`, cited below by section, were merged
into [docs/VISION.md](../VISION.md) on 2026-12-03; the originals are in git at
`c8cbad41:docs/vision/DESIGN.md` and `c8cbad41:docs/vision/ROADMAP.md`.

ROADMAP Gate 0 asks for two checks before anything depends on them:

1. the fragment rules of DESIGN.md §4: logic fragment against program fragment, programs may
   call logic but logic never calls programs, and `&mut` capabilities elaborated to state
   passing;
2. define / accelerate / represent (DESIGN.md §3): an accelerated evaluator with an agreement
   proof leaves the consistency proof unchanged.

Its kill criterion: *if acceleration requires changing the kernel's consistency argument,
stop and redesign §3* (fallback: a minimal, separately proven kernel extension for machine
words only).

This document gives the argument on paper, against `bendtt.lean`, and points to the Lean
model that checks it mechanically (`proofs/gate0/`, checked by `proofs/gate0/check.sh`, which
`proofs/check.sh` and `tests/run.sh` run). It ends with the kernel design for Gate 1.

## Verdict

**The kill criterion does not fire.** Acceleration does not change the consistency argument
of the kernel. It adds one lemma per accelerated operation (the agreement lemma) and one new
case in the soundness proof of the checker's *evaluator*; the consistency proof itself is
reused as it is. In the Lean model this is literal: `consistent_acc` is the theorem
`consistent` applied to the accelerated evaluator, and `check_acc_eq_ref` shows that the
accelerated kernel accepts exactly the proofs the reference kernel accepts.

One precision to DESIGN.md §3 is needed, and none of it touches the consistency argument:

* **Bytes, and U64 defined as 64 bits,** need nothing beyond the agreement lemmas. Their
  values are ordinary closed terms of small size: a list of bytes (each at most 255 `succ`s),
  a tuple of 64 bit labels. The kernel may hold them in a fast representation (buffer, machine
  word) because that representation decodes to the term. If U64 is instead defined as a nat
  below 2^64 (as in the model), its values are `Nat` literals and go through the next point.
* **Binary `Nat` literals over a unary `Nat`.** If `Nat` stays the unary inductive in the
  logic, as §3 says, the number 2^64 has no small term at all: `succ^(2^64) 0` cannot even be
  shared as a DAG. A literal therefore needs its own term former `Lit n`, which reduces like
  the unary term it abbreviates (`Lit (n+1)` behaves as `succ (Lit n)` under a match). This is
  what Lean 4's kernel does with `Nat.lit`. It is a syntax extension, and its soundness is an
  *erasure* lemma: replace every `Lit n` by its unary term; typing and reduction are preserved
  (`erase_reduces` in the model), so a proof of `False` in the extended system erases to one
  in the base system, whose consistency theorem is used as it is. That lemma is new work for
  Gate 1, stated below; it is not a change to the consistency proof.

So §3's sentence "the consistency proof is unchanged because the logic is unchanged" holds,
read as: the declarative theory and its consistency proof do not change; the checker gains an
evaluator case per accelerated operation, each discharged by an agreement lemma, plus one
erasure lemma for literals. The fallback design (a separately proven kernel extension for
machine words) is not needed.

## What was checked, and where

All files are under `proofs/gate0/Gate0/`. Everything is core Lean 4.34 (no Mathlib), has no
`sorry`, and uses only `propext`, `Classical.choice`, `Quot.sound` (the audit in
`proofs/gate0/audit.lean` checks every one of the model's 300-odd theorems). Eight mutants
(one-token bugs in three accelerators, the binary adder, three kernel rules and the in-place
update) each break a proof.

| Claim | Theorem | File |
|---|---|---|
| Typing is sound: a well-typed term denotes a value of its type | `infer_sound` | `Core.lean` |
| The kernel is sound, for every evaluator that is sound | `check_sound` | `Kernel.lean` |
| No proof of `False` (nor of `0 = 1`), for every sound evaluator | `consistent`, `no_zero_eq_one` | `Kernel.lean` |
| The reference (unary) evaluator is sound | `evRef_sound`, `consistent_ref` | `Kernel.lean` |
| Binary naturals are correct | `Bin.val_add`, `Bin.val_mul`, `Bin.val_ofNat` | `Std.lean` |
| U64 / Bytes / Nat operations are *defined* in the logic, with closed forms | `den_u64AddBody`, `den_bytesAppendBody`, ... | `Std.lean` |
| Each accelerator agrees with its definition | the `agree` field of `natAddAcc`, `natMulAcc`, `u64AddAcc`, `u64MulAcc`, `bytesAppendAcc`, `bytesLengthAcc` | `Accel.lean` |
| The accelerated evaluator computes the reference meaning | `decode_denA`, `decode_fnsA` | `Accel.lean` |
| The two evaluators are equal, so the two kernels are equal | `evAcc_eq_evRef`, `check_acc_eq_ref` | `Accel.lean` |
| Consistency of the accelerated kernel: the same theorem | `consistent_acc` | `Accel.lean` |
| The kernel at work: `u64.add (2^64-1) 1 = 0`, `nat.mul 2^64 2^64 = 2^128`, a Bytes law, a ∀-law by induction | `u64_wrap_acc`, `nat_big_acc`, `bytes_acc`, `canon_checks` | `Examples.lean` |
| Programs compute what the logic says: kernel laws hold of program runs | `runP_logic`, `law_holds_in_programs` | `Fragments.lean` |
| A diverging program and its vacuous contract | `loop_diverges`, `loop_contract` | `Fragments.lean` |
| Logic calling program is inconsistent: the unchanged checker proves `False` from a book that admits `loop = loop + 1`; `Book.wf` rejects that book | `bad_book_proves_false`, `badBook_not_wf` | `Fragments.lean` |
| `&mut` state passing is correct when parameters do not alias | `elab_correct` | `StatePassing.lean` |
| ... and wrong when they do | `aliasing_breaks_elab` | `StatePassing.lean` |
| A law proved about the elaborated (pure) function holds of the in-place code | `transfer_conserves`, `transfer_conserves_exec` | `StatePassing.lean` |
| Agreement in the form a syntactic kernel needs: the unary definition *reduces* to the accelerated result | `natAdd_reduces`, `erase_reduces`, `steps_sound` | `Reduction.lean` |

## The model

The model is small and says so. It is not BendTT; the next section compares the two.

**Logic.** A first-order, simply typed language (`Tm`): naturals (`lit n`, `succ`), booleans,
unit, pairs, lists, primitive recursion (`natRec`, `listRec`) as the only recursion, and calls
`call k a b` of the definitions of a *book*. A definition may call only definitions that are
older than itself (`Book.wf`), so there is no recursion between definitions. `den` is the
semantics, a total Lean function from terms and environments to values. A numeral `lit n` is
primitive and means `n`; in a semantic model that needs no further argument (the syntactic
side, erasure to `succ^n`, is in `Reduction.lean`).

**Laws and proofs.** Formulas are equations, `False`, implication and `∀` over a type. A proof
is a term (`Prf`) with rules for hypotheses, equality (reflexivity, symmetry, transitivity,
rewriting under a context), unfolding a definition, the two `natRec` reductions, injectivity of
`succ`, implication, `∀`, induction on naturals, ex falso, and two rules that use evaluation:
`compute a b` proves `a = b` when the evaluator gives both the same value, `discr p` derives
`False` from `p : a = b` when it gives different values. `check` is the kernel; its evaluator
is a parameter.

**Consistency.** `check_sound` is proved by induction on the proof, against `den`, for every
evaluator `ev` with `EvSound`: whatever value `ev` returns for a term is the term's meaning.
`consistent` follows. This is the semantic route: the logic has a set model (`den`), and every
rule is valid in it. The only places the evaluator enters are `compute` and `discr`, and there
only through `EvSound`.

**Define.** `Std.lean` defines, from `natRec` and `listRec` only: `nat.add`, `nat.mul`,
`u64.add`, `u64.mul` (the nat result reduced mod 2^64 by a counting loop), `bytes.append`,
`bytes.length`. No type or operation is added to the kernel. Run directly, `den` is the
*reference evaluator* and it is unary: `u64.add (2^64-1) 1` takes more than 2^64 steps. That is
the wall the zebend port hit (`2^16` overflowing Bend's checker).

**Accelerate.** `Accel.lean` gives the evaluator a fast representation of values, `AVal`:
naturals in binary (`Bin`, with ripple-carry addition and shift-and-add multiplication proved
correct), U64 values as machine words (`UInt64`, i.e. `BitVec 64`), byte strings as
`ByteArray` buffers. `AVal.decode` maps each representation to the value it stands for. An
`Accelerator` names a definition *body* (the key; in the real kernel, the hash of the
elaborated Core), a fast function, and its agreement proof:

```lean
structure Accelerator where
  name : String
  body : Tm
  fast : AVal → AVal → AVal
  agree : ∀ (F : Fns) (a b : AVal), (fast a b).decode = den F body (env2 a.decode b.decode)
```

Keying by body matters: a user definition named `u64.add` with a different body is evaluated
from its body, never by the machine add. `decode_denA` proves that the accelerated evaluator
computes the reference meaning for *any* table of accelerators; so `evAcc` equals `evRef` as a
function, and `consistent_acc` is `consistent` applied to it. The `Examples.lean` theorems run
the accelerated kernel inside Lean's kernel (`decide`): `u64.add (2^64-1) 1 = 0` checks in
milliseconds; the same `check` call with the reference evaluator is the same function, but
running it would take 2^64 steps.

**Represent.** Out of scope for the model, which is about the kernel; the compiler's
representations (`U128` as a legalized pair, copy-on-write `Bytes`) are separate refinement
proofs (`Clever/Flow/LegalizeProofs.lean` is one).

**What the model does not cover.** (1) Dependent types, `Type : Type` and the live/dead wall
of BendTT: the model's logic has a set model, BendTT's does not. (2) Conversion of *open*
terms: the model evaluates only closed terms and proves open laws by induction and rewriting;
BendTT's checker normalizes open terms (`wnf`). (3) Higher-order functions. (4) `suspend`.
These are why the comparison with `bendtt.lean` below is done on paper, and why
`Reduction.lean` checks the agreement lemma in the syntactic form BendTT needs.

## Against `bendtt.lean`

Compared with `zecathon/bend-fork/bend2/bendtt.lean` (4016 lines,
md5 `7af0435b…`, the copy most zecathon forks carry). The copy in
`bend/bend2/bendtt.lean` (4043 lines, md5 `645c7115…`) adds a
rigid first pass to `fits` and a `Book.nil`; the chain the argument below follows
(`wnf_pars` → `conv_sound` → `fits_sound` → `chk` → `book_check` → `consistent`) is the same
in both. Line numbers are for the first file. Rechecked for this report with Lean 4.34.0
(`lean bendtt.lean`, 10 s): no errors, and `consistent` and `adequate` depend only on
`propext`, `Classical.choice`, `Quot.sound`.

BendTT's consistency argument (`Claim.consistent`, proved at l.3996) is syntactic:
Takahashi confluence of parallel reduction (S2), subject reduction (S6), progress (S7) and an
untyped termination measure for live evaluation (S8); `Type : Type` is harmless because no
type is ever normalized and dead parts are never run. Conversion is *joinability* under `Pars`
(l.1550), not a model.

Where the checker's evaluator appears:

* `Term.wnf` / `run` / `fire` / `val` (l.872–955) compute weak head normal forms with fuel.
* `wnf_pars` (l.2098) proves every result of `wnf` is a `Pars`-reduct of its input.
* `conv_sound` (l.2170) and `fits_sound` (l.2266) lift that to the checker's conversion.
* `chk` (l.2384) and `book_check` (l.2467, `Claim.sound`) use those to show a checked book is
  `WellTyped` and `Live`.
* `consistent` (l.3996) uses `book_check` once, and from then on only the declarative theory:
  `halts`, `progress`, `empty`, `pars_sr`. None of S2, S4, S6, S7, S8, S9 mentions `wnf`.

An accelerated `wnf` adds one case: when the head is `Ref k`, `k`'s body is an accelerated
body, and the arguments are literal values, return the fast result. To keep `wnf_pars` true,
that case needs exactly one fact per accelerated operation, **reduction agreement**:

    Pars bk (spine (Ref k) [lit a, lit b]) (lit (fast a b))

and nothing else changes: `conv_sound`, `fits_sound`, `chk` and `book_check` are proved from
`wnf_pars` alone, and the consistency proof never sees the evaluator. Fuel is irrelevant:
acceleration only makes `wnf` reach a result sooner, and `conv_sound` never relies on fuel.
`Eval` (the live evaluation of S7/S8) is not accelerated: acceleration is a property of the
checker's conversion, not of the semantics.

Reduction agreement is a statement about the *definition*, provable by induction on the
literal, with no reference to the metatheory: `natAdd_reduces` proves
`nat.add (lit a) (lit b) ⟶* lit (a + b)` for all `a`, `b` this way in the model, and
`steps_sound` confirms the reduction steps used are sound. This is the per-operation
obligation Gate 1 inherits. It is stronger than the model's semantic `agree` (a reduction
implies equal meanings, not conversely), which is why it is checked separately.

The one place where BendTT itself would change is the literal. BendTT has no number literal:
`Nat = Σt:<Z, S> → Nat.arms t` (l.37), so `2^64` has no term of reasonable size. A `Lit n`
term former, reducing to `(.S, Lit (n-1))` when matched, must be added to `Term`, `Par`,
`Typed` and `Eval`. Its soundness is not a new consistency argument but a translation: erase
every `Lit n` to the unary tuple it abbreviates. Erasure maps each `Lit` reduction to a
reduction sequence of the base system (`erase_reduces` is the model's version), maps typing
to typing (`Lit n : Nat` erases to a closed `Nat` value), and keeps a book `Live` provided the
live check treats `Lit n` exactly as its erased tuple (an erased literal is `Data`: labels and
pairs, no λ, no call, so affinity is untouched; for call descent, `Lit n` must compare as the
tuple it abbreviates, or conservatively as never smaller than a parameter). A checked book with literals then erases to a base book that is `WellTyped` and
`Live`, and the base `consistent` applies as it stands; the step from `Book.check` to
`WellTyped ∧ Live` goes through `book_check`, which gains the `Lit` cases.

## The fragment rules

**Logic and program.** The logic fragment is what the kernel's book contains: total
definitions (in the model: primitive recursion and calls to older definitions; in BendTT: the
live check, `Term.live` l.1382, i.e. calls to earlier definitions and structurally smaller
self-calls). Every logic term has a meaning (`den` is total). The program fragment adds
general recursion and `abort` (`PTm`, `runP` in `Fragments.lean`); its semantics is partial,
and `loop = loop + 1` is a legal program that never returns (`loop_diverges`).

**Programs may call logic.** A logic term inside a program evaluates to its logic meaning
(`runP_logic`); hence every law the kernel proves holds of the values programs compute
(`law_holds_in_programs`). In the compiler this is free: a logic function is compiled once and
called from both fragments, and the law is about that Core.

**Logic never calls programs.** Enforced by construction: program definitions are never
entered into the kernel's book, so a logic term naming one does not type (`infer` finds no
signature; in BendTT `Typed.ref`, l.1570, needs `Book.get bk k = some d`). The rule is
load-bearing, not cosmetic: `bad_book_proves_false` builds a book that admits `loop` with its
recursive equation and shows that the *unchanged* checker accepts a proof of `False` from it
(unfold `loop` to `loop + 1`, then `n ≠ n + 1` by induction). `Book.wf` rejects that book
(`badBook_not_wf`). The program's contract (`ensures result + 1 == result`) is valid as a
partial-correctness statement (`loop_contract`), which is why the logic may see a program only
through its contract, as a hypothesis about a result that exists, never as an equation on a
term.

**Effects in types.** `partial` keeps a function in the program fragment. `abort` elaborates
to `Except` (as v0's Lean model already does: checked operations return `Except Trap α`), so
an aborting function can be logic. `suspend` is not covered here; it needs CPS elaboration and
is left for when it is designed.

**State passing for `&mut`.** A body over `&mut` parameters (`Stmt` in `StatePassing.lean`)
has two semantics: in place, on a heap of cells at the addresses passed (how compiled code
runs), and elaborated, as a pure logic term `State → State` over the tuple of parameter values.
`elab_correct`: when the addresses are distinct, reading the cells after the in-place run
gives exactly the elaborated term's value. `aliasing_breaks_elab`: with one cell passed for two
parameters (`p := 1; q := 2`), the in-place code leaves `p = 2` and the elaborated term says
`p = 1`. So the ownership checker's rule "no two `&mut` arguments alias" is precisely the side
condition of state passing; in Core it is the kernel's affine check (a `q=1` binder in BendTT is
used at most once), which is DESIGN.md §6's claim. `transfer_conserves_exec` shows the payoff:
conservation is proved about the pure elaborated function and holds of the in-place code.

## Found along the way

* **Function extensionality as an axiom (DESIGN.md §10) does not fit BendTT's consistency
  route.** BendTT's proof needs progress: a closed, live, typed term is a value or steps. An
  axiom constant is neither, and `Rwt` evaluates its equality proof live (`Eval.rwt`), so an
  axiom used to rewrite in a live position is a stuck term, and `progress` and `adequate` fail.
  BendTT's own way to assume something is an opaque definition with a model (its body), and
  funext has no model there: conversion is joinability, and `λx. f x` and `λx. g x` with
  pointwise-equal but different bodies do not join.
  Options for Gate 1: restrict axioms to dead positions (q=0) with a separate argument, adopt
  an observational equality where funext is provable, or drop funext from §10. This is a
  design decision for the kernel, not a Gate 0 failure.
* **Accelerators must be keyed by the definition's hash, not its name** (see `Accelerator`).
* **The agreement proof must quantify over all inputs, including ill-typed ones**, unless the
  evaluator carries typing invariants: the model defines every standard body so that its result
  is canonical (e.g. `nat.add` returns a nat even on a non-nat input), which keeps each
  agreement proof a two-line closed form. A typed kernel can instead restrict agreement to
  well-typed inputs, at the cost of threading typing through the evaluator's soundness proof.

## Kernel design for Gate 1

What a later stream implements as Clever's own small kernel. The fast checker (Gate 1) produces
elaborated Core and proof terms; this kernel rechecks them; its metatheory stays in Lean.

**Core calculus.** BendTT's, unchanged in shape, because its consistency proof exists and is
in Lean: terms `Var Ref Ann Let Typ Min All Lam App Sig Tup Prj Enu Lab Mat Efq Eql Rfl Rwt`,
quantities `0 1 2` on every binder, application and pair; datatypes as Σ over an enum of
labels; `Type : Type` guarded by the live/dead wall. Two additions:

* `Lit n` (n a binary natural): a closed `Nat` value; matched, it unfolds one step to the
  `S`-tuple of `Lit (n-1)` (or the `Z` value for `n = 0`). Typing: `Lit n : Nat`. Data (may
  sit under a `q=2` binder).
* an **accelerator table**, part of the kernel: entries `(definition hash, arity, fast
  function, agreement theorem name)`. The fast function is Lean code in the kernel; its
  agreement theorem is a Lean theorem about that code (as in `Accel.lean`), so it adds no
  trusted code beyond the Lean runtime the kernel already runs on.

Machine types are *definitions*, not kernel types: `U64 := Nat` values below `2^64` with
operations reduced mod `2^64` (or a 64-bit vector of labels; the choice is a library question),
`U8` likewise, `Bytes := List U8`. A byte-string literal can get the same treatment as `Lit` if
list literals turn out too large in practice; that is a second erasure lemma of the same form.

**Judgments.**

| Judgment | Meaning | Checked by |
|---|---|---|
| `Γ ⊢ t ⇒ T`, `Γ ⊢ t ⇐ T` | bidirectional typing | `infer` / `check` (BendTT l.1070, l.1153) |
| `Γ ⊢ A ≡ B` | conversion: joinable after `wnf`, with accelerators | `conv` |
| `Γ ⊢ U ≤ T` | subsumption of kinds, enums and ∀s | `fits` |
| `⊢live d` | affinity of the live part, call order and descent | `Term.live`, `Term.tree` |
| `⊢ bk ok` | each definition checked against *earlier* logic definitions only, its hash recorded | `Book.check` |
| `⊢ p : φ` | a law's proof term has the law's statement | `check` against the statement |

**What is checked, per definition:** its type is a type; its body checks against it; its live
part passes the live check (so it is a logic definition); `q=2` binders have Data domains; its
hash is the hash of its elaborated Core, and laws refer to definitions by hash. **Per
accelerated step:** the head's hash is in the table and the arguments are literal values.
**Program definitions** are type-checked with the same `infer`/`check` but without the live
check, are never added to the kernel's book, and are therefore never unfolded by conversion;
the logic sees them only through their contracts, as hypotheses.

**Metatheory obligations (Lean, before Gate 1 relies on the kernel).**

1. Bring in BendTT's kernel and proof (Apache-2.0) as the base.
2. `Lit`: the new cases of `Par`, `Typed`, `Eval`, `Value`, the checker, and the erasure lemma
   (typing, reduction, `Live` and `Data` preserved), so that `consistent` for the extended
   system follows from the base one.
3. Per accelerator: reduction agreement `Pars (spine (Ref k) [Lit a, Lit b]) (Lit (f a b))`,
   proved by induction on the literals as `natAdd_reduces` does; then the one new case of
   `wnf_pars`.
4. Decide the funext question above before laws depend on it.
5. A Gate 0-style audit: the axioms of `consistent` for the extended kernel are `propext`,
   `Classical.choice`, `Quot.sound` and nothing else.

## Reproduce

```
export PATH=$HOME/.elan/bin:$PATH
proofs/gate0/check.sh              # lake build Gate0, axiom audit, 8 mutants (a few seconds
                                   # once Lean's core oleans are built)
proofs/gate0/check.sh --no-mutants
```
