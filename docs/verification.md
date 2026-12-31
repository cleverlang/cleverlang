# Verification

What is proven in this repository, about what, and how to check it again. The trusted base
(Lean's kernel, the unproven compiler passes, clang, the runtime) is listed in
[SECURITY.md](../SECURITY.md). The per-law ledger is [guides/PROOF_STATUS.md](guides/PROOF_STATUS.md).

## Two checkers

- **Lean** checks `proof by lean:` laws against the model `clever lean` emits from the
  elaborated Core of the source, and every hand-written proof under `proofs/`. Core Lean 4.34.0,
  no Mathlib. Audits accept only the axioms `propext`, `Classical.choice` and `Quot.sound`.
- **Clever's kernel** (`Clever/Kernel/`) checks `proof by bv` (bit-blasting, with an LRAT
  certificate checked by Lean's verified checker) and proof scripts (`simp`, `decide`, `cases`,
  `induction`, `rewrite`). Its soundness and consistency are Lean theorems
  (`lake env lean --run tests/kernel/audit.lean`). For laws over words and Booleans, the
  translation from Core is proven against `CoreSem`; `CoreSem` itself and the translation of
  laws over data are tested against the interpreter (`clever kernel diff`, `clever kernel rec-diff`).

`proof by bv` covers words, Booleans, `data` records, tuples, value classes and small fixed arrays:
an aggregate becomes one variable per scalar in it, a value class brings its `requires` along as an
assumption, and an index known only at run time keeps its bounds check. The kernel's terms have a
strict `let`, so a value that is used many times is translated and bit-blasted once; a chain of calls that
would be more than 4^10 nodes as a tree stays below 10,000 (`tests/kernel/let_dag.clvr`). The two work
together (`tests/kernel/aggregate_dag.clvr`), and the soundness proof covers both
(`Clever/Kernel/FromCoreSound.lean`). A trap in a value nobody uses still refutes the law.

Every proof about a program is about its model. That the model, the interpreter and the
generated C, wasm and JS agree is the compiler's job: the proofs below, translation validation,
and differential tests on every target.

## Cryptography

| What | Statement | Hypotheses and gaps | Details |
|---|---|---|---|
| X25519 (`lib/crypto/src/ec/x25519.clvr`) | the exported function is RFC 7748 X25519 for all inputs, and never traps | one hypothesis: safegcd's inversion is z^(p−2) (its 590-divstep bound is not formalized) | [proofs/curve25519](../proofs/curve25519/README.md) |
| Ed25519 (`lib/crypto/src/ec/ed25519.clvr`) | field arithmetic on the secret path, the complete addition law, the scalar-multiplication invariant | the verification path and [k]P are not stated | [proofs/curve25519](../proofs/curve25519/README.md) |
| ChaCha20-Poly1305 (`lib/crypto/src/aead/chacha20poly1305.clvr`) | seal and open are RFC 8439 §2.8, round trip, forgeries rejected, no traps | length bounds from the source's `requires` | [proofs/aead_sha256](../proofs/aead_sha256/README.md) |
| SHA-256 (`lib/crypto/src/hash/sha256.clvr`) | the one-shot export is FIPS 180-4 for every message below 2^61 bytes | the Arm SHA-256 instructions are assumed to compute their reference bodies (tested) | [proofs/aead_sha256](../proofs/aead_sha256/README.md) |
| Constant time (`Secret<T>`) | no secret-dependent branch, index, division or trap in the source; `clever secrets --verify-bin` checks the AArch64 code of a build | not a proof about clang or the CPU | [SECURITY.md](../SECURITY.md) |

Laws written in the sources (`lib/crypto`, `lib/std`, `examples`) are listed one by one, with
how each is discharged, in [PROOF_STATUS.md](guides/PROOF_STATUS.md).

## The compiler

| Part | Theorem | Audit | Not proven |
|---|---|---|---|
| Optimizer's translation validator (`Clever/Flow/Validate.lean`) | `checkFunc_sound`: an accepted output refines its input, for scalar code, branches and joins | `proofs/validate_audit.lean` | blocks, loops, memory, calls; those parts of the walker stay trusted |
| Scheduler's validator (`Clever/Flow/SchedCheck.lean`) | `checkFunc_sound`: an accepted schedule ends exactly as the original does | `proofs/sched_audit.lean` | that `SchedSem` matches the interpreter (by inspection, tested) |
| Range analysis in `Elab` | elided checks cannot fail and compute the same value | `proofs/range_audit.lean` | that the fragment relation transcribes `Eval.evalE` |
| Core → Flow lowering (`Clever/Flow/Lower.lean`) | the emission schemes and a fuel-bounded reference lowering are sound against `CoreSem` | `proofs/lower_audit.lean` | `Lower`'s own recursion, memory and aggregates |
| Limb legalization for wasm and 32-bit targets | `legInsts_sim`: the emitted code simulates the original | `proofs/legalize_audit.lean` | the division helper, the setup of the representation map, memory and vectors |
| Direct wasm emitter (`clever wasm --direct`) | stackification, local coalescing, peephole rewrites and instruction selection refine their input; `emitWasm_sound` end to end on its fragment | `proofs/wasm_audit.lean` | floats are not emitted on this route; the default `clever wasm` goes through clang |
| Clever's kernel | soundness and consistency of the word and data kernels | `tests/kernel/audit.lean` | the compiled kernel runs on Lean's compiler and runtime |

### Below Flow: the native backend

`lib/nat`, the backend that writes machine code without LLVM, is not proven correct. Four things check
parts of it, and they do not add up to one theorem:

| Part | What it shows | Not shown |
|---|---|---|
| Instruction encoders (`lib/isa`) | bit-vector laws about the ARM64 and x86-64 encodings | the laws are about the fields each one states, not about what the instruction does |
| Structure checkers (`lib/weave`: Weave Stage 2, CPC2) | control flow, stack discipline, register definedness and calls of the final bytes are well formed; on ARM64 and x86-64, a caller relies only on registers that the callee keeps | what the code computes; most single-bit changes that stay well formed are accepted |
| Validators for NatIR and machine code (`lib/nat-tv`, Lean) | the theorems below, about captured functions | they do not run in the compiler, and cover no program but their fixtures |
| Differential tests | the same results and traps as the interpreter on the repository's cases | everything not tested |

**`lib/nat-tv`** is a Lean package with its own audit: 5,778 declarations, no `sorry`, no
`native_decide`, no axiom beyond Lean's three. Its machines fetch, decode and execute bytes from memory
(`Machine.step`), and three theorems carry NatIR down to them:

- `X64.Machine.natir_pre_to_x64_machine_sound` (`NatIR/X64Bridge.lean`): when the validators accept the
  optimizer's change and the bytes, running the bytes returns to the caller with the results of the unoptimized
  source. RSP and the callee-saved registers are restored, and memory outside the 4 KiB frame is unchanged.
- `Arm64.Machine.control_machine_sound` (`NatIR/Arm64ControlBridge.lean`): the same for ARM64 code with
  `CMP`, `B`, `B.cond`, `CBZ`, `CBNZ` and `RET`. If the source does not end, the machine keeps
  running without a fault.
- `Cutpoint.cutpoint_sound` and `validate_cutpoints_sound` (`NatIR/Cutpoint.lean`): a loop is right for
  any number of iterations, without unrolling and without assuming that it ends, when each path
  between two cutpoints matches. The list of cutpoints and invariants is written by hand and is
  not trusted.

They are applied to **six small functions**: ChaCha20's `qrs2`, SHA-256's `smallSigma1` and `mix` on both
architectures, and on ARM64 also `invariantLoop`, Redis's `lower` and `countedLoop`, whose trip count is an
argument. Trusted or missing: the step semantics are written by hand from the vendor manuals and were not tested
against hardware; that the validators' decoders agree with the machine's is checked for each captured
slice, not proven for all bytes; the functions use no memory but their own stack frame; calls, relocation and
loading are outside; cutpoints are ARM64 only. So no whole program, SHA-256 included, is proven down to
machine code. Details: [lib/nat-tv](../lib/nat-tv/README.md) and its
[receipts](../lib/nat-tv/RECEIPTS.md).

[examples/verified-silicon](../examples/verified-silicon/README.md) shows the whole path for one
program, with what is proven, checked and tested kept apart.

**`lib/cleverc`**, the compiler written in CleverLang, is experimental and is tested, not proven: against
`clever` on the repository's cases, and by compiling itself to the same bytes twice
([COMPILE_SPEED_05.md](COMPILE_SPEED_05.md)).

## The audits

Each audit fails at elaboration time on a missing theorem, an extra axiom or a `partial`
definition among those it lists. The full statements and what each rests on are in the last
section of [PROOF_STATUS.md](guides/PROOF_STATUS.md).

## Checking it again

```sh
lake build                        # all of it: the audits import modules that `lake build clever` leaves out
proofs/check.sh                   # models, the PROOF_STATUS ledger, the compiler audits, planted mutants
proofs/check.sh --no-mutants      # the same without the mutant runs
lake env lean --run proofs/wasm_audit.lean
lake env lean --run tests/kernel/audit.lean   # 147 declarations; also run by tests/kernel/run.sh
tests/kernel/run.sh               # the kernel's rules, laws and refusals, and both sweeps against the interpreter
tests/proof/strict_witness.sh     # clever prove --strict, and the counterexamples of false laws
tests/leanmodel/check.sh          # the Lean model of hand-built programs, checked by Lean
lib/nat-tv/scripts/check.sh       # the NatIR and machine-code theorems; needs ripgrep
examples/verified-silicon/verify.sh   # SHA-256 from proofs to checked and tested executables
proofs/curve25519/check.sh        # about 1 minute
proofs/aead_sha256/check.sh       # about 6.5 minutes
```

`proofs/check.sh` fails if the model's `sorry` laws differ from the rows marked **sorry** in
PROOF_STATUS.md, if a row marked **kernel** is not `proven (clever kernel)`, if a law has no row,
or if a proved law depends on an axiom outside the allowed set. How to write a law, and what to
do when a proof gets stuck, is in [proofs/README.md](../proofs/README.md).
