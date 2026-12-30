# Contributing to Clever

Thank you for your interest in contributing to Clever. Clever is built around a simple
engineering rule: **one reference semantics (`Clever/Flow/Interp.lean`), differential testing
across every backend, and honest accounting of proofs and benchmarks.**

---

## 1. Prerequisites & Build

Required tools:
- **Lean 4.34.0** via [elan](https://github.com/leanprover/elan) (pinned in [`lean-toolchain`](lean-toolchain); core Lean only, no Mathlib)
- **clang** (Apple clang or LLVM; for `clever wasm`, a clang with the `wasm32` target + `wasm-ld`, discovered automatically or via `CLEVER_CC`)
- **Node.js 24+** (runs Wasm and JS differential tests)
- **Python 3.9+** (test harness, doc-tests, benchmark scripts)

Optional tools:
- **wabt** (`wasm-validate`, `wasm-objdump`) for Wasm validation checks
- **Rust** (only for running Rust competitor baselines under `bench/`)
- **Xcode Metal toolchain** (`xcrun metal`, macOS only) for `tests/metal/run.sh`

Build the compiler and test executables:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build                     # builds Clever library + .lake/build/bin/clever
```

Useful secondary Lean test binaries (declared in [`lakefile.toml`](lakefile.toml)):

```sh
lake build test-validate test-optimize test-sched test-linear test-native
```

---

## 2. Repository & Compiler Architecture

Clever compiles source through a clean multi-stage IR pipeline:

```text
Surface (.clvr)
  │  Clever/Syntax/          Lexer, Parser, AST
  ▼
Core
  │  Clever/Core/            Elab, Ownership, Moves, Effects, Secrecy, Caps,
  │                          Tasks, Traits, Derive, Mono, Native, MapGen
  ├─▶ Clever/Kernel/         Word & Data kernels (bv/LRAT, simp, induction)
  ├─▶ Clever/Proof/          `clever prove`, Lean model verification, axiom audit
  ├─▶ Clever/Backend/LeanModel.lean   Lean 4 model emitter
  ▼
Flow (Structured SSA)
  │  Clever/Flow/            Lower, Interp (reference), InterpFast, Optimize,
  │                          Linear, Validate (translation validation), Sched,
  │                          Legalize, NoAbort, GpuKernel
  ▼
Targets
     Clever/Backend/C.lean       Native C & freestanding wasm32 C
     Clever/Backend/WasmDirect.lean, WasmIsel.lean, WasmPasses/   Wasm 2.0 directly (`--direct`), proofs in WasmProofs/
     Clever/Backend/Js.lean      ES module JS (32-bit limbs)
     Clever/Backend/Metal.lean   Metal Shading Language (.metallib / source)
     Clever/Backend/Cuda.lean    CUDA C++
     Clever/Backend/WGSL.lean    WebGPU compute shaders
```

Top-level layout:

| Directory | Contents |
|---|---|
| [`Clever/`](Clever/) | Compiler implementation in Lean 4 (`Syntax`, `Core`, `Flow`, `Backend`, `Kernel`, `Proof`, `Trust`, `Pkg`, `Fmt`, `Lsp`, `Script`, `Cli`) |
| [`runtime/`](runtime/) | Minimal C/Objective-C runtime (`clever_heap*.h`, `clever_rt.c`, `clever_io.c`, `clever_metal.m`, `clever_prof.c`) |
| [`lib/std/`](lib/std/) | Standard library (strings, collections, JSON, Base64, HashMap, I/O, math, time, path, log) |
| [`lib/crypto/`](lib/crypto/) | Cryptographic primitives and curve kit (SHA-2/3, BLAKE2, ChaCha20-Poly1305, X25519/Ed25519, ML-KEM-768, curves, pairings) |
| [`examples/`](examples/) | Annotated starter programs (Goldilocks field, Poseidon2, parallel Merkle hashing) |
| [`tests/`](tests/) | Differential test cases (`.clvr` / `.expect` / `.err`), feature suites, and Python reference models |
| [`proofs/`](proofs/) | Proof verification scripts, Gate 0 metatheory (`proofs/gate0/`), and axiom audits |
| [`tools/`](tools/) | Differential test runner (`difftest.py`), fuzzer (`tools/fuzz/`), doc-tester (`check_docs.py`), profiler/asm helpers |
| [`docs/`](docs/README.md) | The book, the vision, what is verified, guides, internals notes, measurement notes and the implementer specifications |

### Package builds and caches

`clever build` builds a package or workspace (`clever.toml`); `clever test-pkg` builds and runs
its `[[test]]` entries. Profiles:

| Profile | C flags | Also |
|---|---|---|
| `--dev` (default for executables) | `-O1` | split C units compiled in parallel, all caches |
| `--release` | `-O3 -flto=thin` | translation validator `strict` |
| `--asan` | `-O1 -g -fsanitize=address,undefined` | split units |
| `--freestanding` | `-O2 -ffreestanding -fno-builtin`, one relocatable object | no traps, no undefined symbols |

`[profile.NAME]` in `clever.toml` may set only `opt-level`, `lto`, `debug`, `tv` and
`require-noabort`. A dependency's `caps = [...]` is a budget: the build fails if the dependency
uses a capability it was not given.

Three caches live in `$CLEVER_BUILD_CACHE` (else `$CLEVER_CACHE/build`, else
`~/.clever/build`): a whole-build key (compiler, C compiler, flags, every source), a
per-function Flow cache keyed by a Merkle hash over call-graph components (positions are not in
the key, so an edit that shifts lines still hits), and an object cache per C unit. An entry is
written only if decoding it reproduces what the optimizer returned. `--no-cache` reads and
writes none of them; `CLEVER_FLOW_SEQUENTIAL=1` forces the sequential optimizer order;
`CLEVER_BUILD_TIMING=1` prints the phases. `tests/buildsys/run.sh` checks that cached and
`--no-cache` builds write byte-identical C, also after edits that change a signature, an effect,
a generic or line positions.

`clever cache stats` prints the size of every cache; `clever cache gc [--max-mb N] [--dry-run]`
removes the entries used longest ago until at most N MB (default 512) are left. It keeps temporary
files somebody may be writing, the package store and the proof caches.

On a 2,001-function program, a one-line `--dev` edit rebuilds in about 2.5 s (62.8 s before
the caches; 2026-11-28, M5 Max under load). The whole program is still elaborated on every
build, which dominates edits of large programs; a per-function elaboration cache and a
`clever watch` mode are not built.

---

## 3. Running Tests

Clever uses a **two-tier test suite** ([`tests/README.md`](tests/README.md)) plus targeted runners.
Every optimized build in the suite runs with `CLEVER_TV=strict` (translation validation enforced).

### Fast tier (default — required before merge, < 5 min)
Runs `clever check` on all negative tests (`err_*`), differential tests across **interp, C, Wasm, and JS**, standard library property tests, and fast feature suites:

```sh
tests/run.sh
```

### Full tier (comprehensive — before releases or after major batches)
Adds the reference interpreter cross-check (`--interp=check`), Lean model `#eval` checks, ASan/UBSan/TSan runtime builds, heap poison tests, kernel sweeps, deterministic simulation, formatter perturbations, and trust golden checks:

```sh
tests/run.sh --tier full
```

### Targeted runs (fast iteration)
```sh
# Specific programs across specific targets
python3 tools/difftest.py --targets interp,c,wasm,js --no-cache goldilocks adt_result

# Negative compile-error tests only
python3 tools/difftest.py --targets interp --no-cache err_

# Differential fuzzer
python3 tools/fuzz/fuzz.py --count 300 --jobs 8

# Documentation code snippets & relative links
python3 tools/check_docs.py
```

### Writing new tests
- **Expected values must come from an independent model**, never from running the compiler and copying its output. Add reference models under `tests/models/` or `tools/gen_case_expects.py`.
- **Positive tests:** `tests/cases/NAME.clvr` + `tests/cases/NAME.expect`.
- **Negative (compile-error) tests:** `tests/cases/err_NAME.clvr` + `tests/cases/err_NAME.err` (substrings expected on `clever check` stderr).

---

## 4. Proof & Mutation-Testing Workflow

Clever guards against vacuous laws and unauthorized axioms:

```sh
# Full proof audit: drift checks, Lean model checks, axiom audits, planted mutants
proofs/check.sh

# Fast check without mutant runs
proofs/check.sh --no-mutants

# Audit kernel soundness theorems (must use only propext, Classical.choice, Quot.sound)
lake env lean --run tests/kernel/audit.lean

# Audit translation-validation, legalization and lowering theorems
lake env lean --run proofs/validate_audit.lean
lake env lean --run proofs/legalize_audit.lean
lake env lean --run proofs/lower_audit.lean
```

When adding or editing laws:
1. Prefer Clever's own kernel (`proof by bv`, `simp`, `decide`, `cases`, `induction`) when the claim is within the kernel fragment; fall back to `proof by lean:` for wide nonlinear arithmetic or multi-pass loop simulations.
2. Run `clever laws F.clvr --vacuity` and `clever laws F.clvr --cex` to check for vacuous preconditions or counterexamples.
3. Run `clever spec-mutate F.clvr` or `clever mutate F.clvr` (or add a planted one-token mutant in `proofs/`) to confirm the law actually pins the implementation.
4. Keep [`docs/guides/PROOF_STATUS.md`](docs/guides/PROOF_STATUS.md) accurate if you add, prove, or modify repository laws.
5. Do **not** introduce `sorry` or `Lean.ofReduceBool` / `bv_decide` native axioms into audited proofs.

---

## 5. Benchmarks & Performance Rules

- Benchmarks live under [`bench/`](bench/) and are never run as a per-commit gate.
- Always compare against the fastest fair configuration of each competitor in the same run (e.g. Rust `--release` with fat LTO and `-C target-cpu=native`), alternating runs across fresh processes.
- Put the result in [`BENCHMARKS.md`](BENCHMARKS.md) with its date, machine, baseline and losses, replacing the older row; put the method in a note under [`docs/perf/`](docs/README.md) and only the raw data that note cites under `docs/perf/data/`.
- Report ties and losses as plainly as wins, along with host load averages.

---

## 6. Formatting & Pull Requests

- Format `.clvr` files with `clever fmt`.
- Keep PRs focused on a single concern (a compiler pass, a library module, a bugfix with regression test, or docs).
- Before opening a PR, run:
  1. `lake build`
  2. `tests/run.sh` (fast tier green)
  3. `python3 tools/check_docs.py` (if touching `README.md` or `docs/book/`)
  4. `proofs/check.sh` (if touching proofs, kernel, or `LeanModel`)

## License

By contributing you agree that your contributions are licensed under the [Apache License 2.0 with LLVM Exceptions](LICENSE), as section 5 of that license provides.
