# The CleverLang 0.5 Book

Welcome to **CleverLang** — a fast systems language with Kotlin ergonomics, second-class
borrows (ownership without lifetimes), a self-hosted zero-LLVM native compiler (`bin/clever`),
and machine-checked laws verified by Lean 4 next to the code they specify.

Every Clever code snippet in this book is automatically compiled and checked (and law blocks
proved) by [`tools/check_docs.py`](../../tools/check_docs.py).

CleverLang 0.5 is pre-1.0 software: the self-hosted compiler, NatIR backend, standard library,
and verification tools are tested on real systems, though some interfaces may still evolve before 1.0.

---

## Chapters

1. **[Quickstart](01-quickstart.md)**
   Install the unified `clever` toolchain (zero-LLVM native compiler + Lean 4.34 trust root), write and prove your first verified program, inspect its trust report, use native dev tooling (`fmt`, `lsp`, `cache`), and compile one source to native ARM64/x86-64, WebAssembly, JavaScript, C, and Lean 4.
2. **[Language Tour](02-language-tour.md)**
   `val`/`var`, checked vs. wrapping arithmetic, `data` records, `enum`s and exhaustive `when`, `Option` (`T?`, `?.`, `?:`), `Result` (`?`), generics, coherent traits, `@derive`, and built-in collections (`Buf`, `Bytes`, `String`, `Map`, `Set`).
3. **[Second-Class Borrows](03-second-class-borrows.md)**
   Ownership without lifetimes: passing `&T` and `&mut T` down the stack, why borrows can never be stored or returned, copy-on-write (`rc == 1`) via `.share()`, state-passing equivalence for proofs, and idiomatic patterns.
4. **[Proving & Trust Reports](04-proving-and-trust.md)**
   Writing `law`s, `requires`/`ensures` contracts, loop `invariant`s, and `@noabort`; discharging proofs with `proof by bv`, Clever proof scripts, and `proof by lean:`; checking law quality (`clever laws`, `clever spec-mutate`); reading `clever trust` and pinning dependency surfaces in `clever.lock`.
5. **[Capabilities, Concurrency & GPU](05-capabilities-concurrency-gpu.md)**
   Zero ambient authority (`Io`, `Fs`, `Net`, `Clock`, `Rng`), deterministic replay and simulation (`--seed`, `--clock`, `--root`, `--net`, `clever sim`), data-parallel `par for`, structured concurrency (`suspend`, `scope`, `spawn`, `Channel`, `actor class`, `locked class`, `Atomic`), and Metal GPU kernels (`par(gpu) for`, exact `F32` vs `FastF32`).
6. **[Constant-Time Cryptography](06-constant-time-crypto.md)**
   Enforcing branchless, address-independent execution with `Secret<T>`, auditing `declassify` via `clever secrets`, parametric modules (`module Foo(...)`) with zero-capability `const fun`, and `@hw` / `@native` fast paths.
7. **[Coming from Rust, Kotlin, or Lean](07-coming-from-rust-kotlin-lean.md)**
   A practical mental-model Rosetta Stone mapping familiar concepts and pitfalls into idiomatic Clever.
8. **[Single-Page Reference (v0.5)](08-v01-reference.md)**
   Concise lookup tables for types, literals, operators, declarations, attributes, proof tactics, and CLI commands.

---

## Going Deeper

- [Compile Speed & Unified Toolchain in 0.5](../COMPILE_SPEED_05.md)
- [NatIR Zero-LLVM Backend](../NATIR.md)
- [Security Policy & Explicit TCB](../../SECURITY.md)
- [What Is Verified](../verification.md) and the [proof status of every law](../guides/PROOF_STATUS.md)
- [Optimizer & `clever checks` Guide](../guides/OPTIMIZER.md)
- [Debugging with `-g` and Source Maps](../guides/DEBUGGING.md)
- [Benchmarks](../../BENCHMARKS.md)
- [Vision](../VISION.md)
- [Implementer specifications](../spec/README.md)
