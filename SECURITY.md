# Security Policy & Trusted Computing Base (TCB)

Clever's core rule is: **nothing is called verified without stating what that claim rests on.**
Every build can emit a machine-readable, diffable trust report (`clever trust F.clvr` or
`clever c|wasm ... --trust-report report.json`) that separates what was **proven**, what is
**checked at run time**, what is only **tested**, what is **assumed**, and what is in the
**trusted computing base (TCB)**.

This document defines Clever v0.1's explicit TCB, threat model, security boundaries, and
vulnerability reporting process.

---

## 1. Explicit Trusted Computing Base (v0.1)

A Clever program's guarantees rest on the following components. Each component used by a given
build is itemized in `clever trust`.

| Component | Role | Status in v0.1 |
|---|---|---|
| **Lean 4 kernel** (`v4.34.0`) | Checks every `proof by lean:` theorem, the metatheory in `proofs/gate0/`, and the soundness proofs of Clever's own kernel (`Clever/Kernel/`). | **Trusted root** (core Lean only; no Mathlib). |
| **Clever kernel** (`Clever/Kernel/`) | Checks `proof by bv` (bit-blasting + LRAT certificate verification) and Clever proof scripts (`simp`, `decide`, `cases`, `induction`, `rewrite`). Soundness and consistency of the word/data kernels are Lean theorems (`tests/kernel/audit.lean`). | **Compiled Lean code** — soundness proven in Lean; executing the compiled binary trusts the Lean compiler & runtime. |
| **Core-to-kernel translation** | Word kernel: `FromCore.lean` is **proven** sound against `CoreSem` (`FromCoreSound.lean`); `CoreSem` is **tested** against the reference interpreter (`clever kernel diff`). Data kernel: `Rec/FromCore.lean` is **tested** (`clever kernel rec-diff`). | Word translation proven against `CoreSem`; `CoreSem` and data translation tested. |
| **Frontend & static analyses** | `Parser`, `Elab`, `Ownership`, `Moves`, `Effects`, `Secrecy`, `Caps`, `Tasks`, `Mono`. | **Tested** (unit + negative regression + differential suites; not formally proven). |
| **Flow lowering & optimizer** | `Lower` (Core → Flow), `Optimize`, `Sched`, `Legalize`. Translation validation (`--tv=on`, default; `CLEVER_TV=strict` in CI) checks per-function refinement of `Optimize` passes and linear check-elision certificates; `Sched` validates every reordered region against its dependency table; 13 legalization rewrites carry Lean lemmas (`proofs/legalize_audit.lean`). | **Validated + tested** (`Lower` loop expansion and printers are tested, not proven). |
| **Target printers & toolchains** | `Backend/C.lean`, `Backend/Js.lean`, `Backend/Metal.lean`, `Backend/LeanModel.lean`, plus downstream `clang` / LLVM, `wasm-ld`, `xcrun metal`, Node/Wasm engines, libc, OS, CPU. | **Trusted** (checked by differential testing across interp / C / Wasm / JS / Lean / Metal, and fuzzing). |
| **Runtime** (`runtime/`) | `clever_heap.h`, `clever_heap_host.h`, `clever_rt.c` (`par for` / task executor), `clever_io.c` (capability host), `clever_metal.m`, `clever_prof.c`. | **Trusted & tested** (C11 `-Wall -Wextra -Werror`, ASan + UBSan + TSan + heap poison suites). |
| **Program assumptions** | Unproven laws, `extern` contracts, `cap class ... models ...` refinements, `@hw` hardware instructions matching their reference bodies, `@native` alternatives in `std`, `declassify` sites, `unsafe` blocks/functions, and host FFI obligations (disjoint valid buffers, `clv_reset()` after `--trap=return`). | **Explicitly assumed** — listed in `clever trust` and pinned per dependency in `clever.lock`. |

---

## 2. What Clever Guarantees (and What It Does Not)

### Memory & Arithmetic Safety
- **Guaranteed (within TCB):** No undefined behavior in safe Clever. Arithmetic overflow (`+`, `-`, `*`, unary `-`), division/remainder by zero, out-of-bounds array/slice/`Buf`/`Bytes` indexing, shift counts `>= bitwidth`, failed `!!` unwraps, and violated `requires` clauses all trap deterministically (`trap: <reason>` in the interpreter; `__builtin_trap` or status return under `--trap=return` in C; `unreachable` in Wasm).
- **Eliminating checks:** Checks are never disabled globally. A check is removed only when the compiler's range/linear fact engine proves it cannot fire (certificate-checked) or a `--use-proofs` manifest entry matching the exact code hash discharges it. The manifest is not trusted: every command that takes one proves it again first, without a cache, and refuses it if anything differs. `--no-verify` skips that and makes the file trusted input; `clever trust` then lists its laws, and every removed check, under `assumed`.
- **`unsafe` boundary:** Raw pointer operations (`RawPtr`, `unsafe { ... }`, `unsafe fun`, `resizeUninit`) are rejected inside contracts, laws, loop invariants, constants, and `par` blocks, and are surfaced in `clever trust` and `clever.lock`.

### Constant-Time Cryptography (`Secret<T>`)
- **Checked by the compiler:** Values of type `Secret<T>` cannot influence control flow (`if`, `when`, `while`, `&&`, `||`), memory addresses/indices, variable-time operations (`/` and `%`), secret-dependent traps, or vector lane shuffles (`lookup*`, `compressLanes`). Conditional selection uses `select(...)` backed by an opaque barrier (`__asm__ volatile`).
- **Explicit boundary:** Moving a value from `Secret<T>` to `T` requires `declassify(expr)`. Every `declassify` site with file/line/column is listed by `clever secrets F.clvr`.
- **Not claimed by `Secret<T>`:**
  - Compiler backend preservation: the opaque barrier prevents clang from introducing branches on tested targets (`tests/sec/run.sh`), but clang/LLVM itself is not formally proven constant-time.
  - Microarchitectural side channels: speculative execution (Spectre/Meltdown), cache state left by prior code, or hardware data-dependent timing when CPU DIT (`PSTATE.DIT` / `DOITM`) is not enabled.
- **Erasure of secrets (on by default).** Every entry into a secret computation (an export, or a call from public code) runs behind a wrapper that zeroes the stack the call used, up to the deepest frame estimate clamped to 4–64 KiB (`memset_s` / `explicit_bzero` plus a compiler barrier). Code without secrets compiles byte-identically. `--no-zeroize-secrets` turns it off. Not covered: registers after the return, memory the caller owns (arguments and results), a trap that aborts the process, and copies the OS makes (swap, core dumps). There are no heap secrets to erase, because `Buf<Secret<T>>` is rejected.
- **DIT.** `clever c --dit` (also `clever build --dit`) runs the exports that handle `Secret<T>` data with the ARMv8.4 DIT bit set and restores it after. It is a no-op on CPUs without FEAT_DIT. It relies on Arm's list of DIT instructions; timing was not measured.
- **Checking the machine code.** `clever secrets F --verify-bin [--opt O1,O2,O3,Os] [--dit]` reads clang's AArch64 assembly of the functions that handle secret data and fails on a division, on a forward branch where every input is secret, on missing barriers, or on a missing erasure call. It passes on `lib/crypto` x25519, chacha20poly1305, aes and the Ed25519 secret-scalar path at all four levels. It checks this build's assembly; it is not a proof about clang. AArch64 only.

### Capability Security & Supply Chain
- **No ambient authority:** Only `main(io: Io)` receives the root capability bundle (`Out`, `In`, `Fs`, `Clock`, `Rng`, `Net`, `Args`). Child processes and run-time code need a parameter of their own, `main(io: Io, proc: Proc)` or `Jit`. A library that is not passed a capability cannot access the filesystem, network, clock, or randomness, or start a process.
- **No install scripts:** `comptime` / `const fun` executes with zero capabilities and cannot invoke `extern` or `partial` functions.
- **Kernel sandbox (`--sandbox`).** `clever c F --exe --sandbox`, `clever build --sandbox` or `sandbox = true` on a `[[bin]]` in `clever.toml` make the executable ask the OS kernel, before `main` runs, to deny what the capabilities reachable from `main` do not need: macOS Seatbelt, or Linux Landlock plus seccomp. Fork and exec are always denied: `Proc` can start processes in a program built without `--sandbox`, and starts none in one built with it. If the sandbox cannot be installed the program exits with status 70 before `main`. `--print-sandbox` shows the profile and `clever trust` reports it. Limits: on macOS, Seatbelt does not mediate creating an `AF_INET` socket (bind, connect and send on it are denied); descriptors opened before `main` (stdio) stay usable; a custom `cap class` linked with `--caps=host` gets no kernel permission of its own; other platforms refuse to run. `tests/sandbox/run.sh` holds the matrix (the Linux half ran in a container, not on bare metal). A program can also narrow the network to TCP ports with `@sandbox(connect = [443], listen = [8080])`, which installs the sandbox without the flag (Linux needs Landlock ABI 4, Linux 6.7, or the program exits 70); hosts are not filtered, and on Linux UDP is not restricted. Unix domain sockets are limited to the `Fs` root, and only in a program that uses `Net.connectUnix` or `Net.listenUnix`; on Linux the kernel limits creating one but not connecting to one, so foreign code linked into the program can connect to any it finds. `@sandbox(..)` allows none.
- **Confined filesystem (`Fs`):** `Fs` paths are resolved step-by-step relative to a pinned directory descriptor using `O_NOFOLLOW` / `openat` family calls to block `..` traversal and symlink escapes out of the root directory.
- **Semantic lockfile (`clever.lock`):** `clever build` fails if any dependency's reachable trust surface changes (signatures, contracts, laws or their proof status, `extern`s, capabilities, intrinsics, `unsafe`, or toolchain hashes) until reviewed and accepted via `clever lock --accept` or `clever update --review --accept`.

### Machine code
- **Not claimed:** that the emitted machine code is proven to compute what the source says. Laws are about the Lean model of the source; from there to the bytes there is translation validation of the Flow optimizer by an unproven checker, and tests.
- **Weave Stage 2 and CPC2** (`lib/weave`) check the *structure* of `clever-nat`'s code: decoding, control flow, stack discipline, register definedness, calls. Well-formed code that computes something else passes. CPC2 receipts carry a digest without a key: they detect accidents and are not signatures.
- **`lib/nat-tv`** holds Lean theorems about instruction semantics and about its own fixtures. Neither the compiler nor `clever-nat` uses it.

### Concurrency & Determinism
- **Data-race freedom:** `par for` partitions disjoint mutable chunks checked at compile time; `scope`/`spawn` enforces non-escaping tasks and exclusive capability ownership; shared mutable state uses `Actor`, `Locked<A>`, or `Atomic<T>`.
- **Ordered defaults:** `Map<K, V>` and `Set<K>` are deterministic B+trees (no hash-seed iteration nondeterminism).
- **Consensus builds (`--consensus`):** Forbid floating-point types (`F32`, `F64`, `FastF32`) and enforce deterministic heap/stack resource limits (`@limits`).

---

## 3. Reporting a Security Vulnerability

We treat **soundness bugs** in the proof system, static analyses, or translation validator as
high-severity security bugs, alongside memory-safety and sandbox-escape bugs in the runtime.

Examples of high-priority security issues:
- Proving `false` (or a false law) without `sorry` or unauthorized axioms in `clever prove`
- Forging or bypassing `clever.lock` / `--use-proofs` manifest integrity checks
- Bypassing `Ownership`, `Moves`, `Tasks`, `Secrecy`, or `Caps` checks to trigger UAF, data races, secret-dependent branches, or ambient authority
- Escaping `Fs` confinement or triggering memory corruption in `runtime/`
- Miscompilation where C/Wasm/JS/Metal disagrees with `Clever/Flow/Interp.lean`

### How to report
1. **Do not open a public issue** for exploitable soundness, sandbox-escape, or cryptographic side-channel vulnerabilities.
2. Report privately via **GitHub Security Advisories** ("Security" → "Report a vulnerability" on the repository) or contact the maintainers directly.
3. Include:
   - A minimal `.clvr` reproducer (and `clever` command + flags)
   - Expected behavior vs. observed behavior
   - Output of `clever trust` or `clever prove` if relevant
   - Platform, OS, and `clang --version`

We aim to acknowledge reports within 48 hours and coordinate a fix and regression test (under `tests/proof/`, `tests/cases/err_*`, or `tests/runtime/`) before public disclosure.
