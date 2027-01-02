<p align="center">
  <a href="https://cleverlang.org">
    <picture>
      <source media="(prefers-color-scheme: light)" srcset="docs/assets/hero-light.jpg">
      <img alt="CleverLang: the fast systems language with formal verification built in." src="docs/assets/hero-dark.jpg" width="100%">
    </picture>
  </a>
</p>

<p align="center">
  <a href="https://cleverlang.org">Website</a> ·
  <a href="docs/book/README.md">Book</a> ·
  <a href="https://cleverlang.org/lab.html#playground">Playground</a> ·
  <a href="BENCHMARKS.md">Benchmarks</a> ·
  <a href="https://cleverlang.org/blog/why-cleverlang.html">Why CleverLang</a>
</p>

<p align="center">
  <img alt="version 0.5.1" src="https://img.shields.io/badge/version-0.5.1-ff7a1f?style=flat-square">
  <img alt="license Apache-2.0 WITH LLVM-exception" src="https://img.shields.io/badge/license-Apache--2.0_WITH_LLVM--exception-ff4fa0?style=flat-square">
  <img alt="proofs checked by Lean 4.34" src="https://img.shields.io/badge/proofs-Lean_4.34-2bd47d?style=flat-square">
  <img alt="self-hosted zero-LLVM compiler" src="https://img.shields.io/badge/self--hosted-zero_LLVM-3b82f6?style=flat-square">
</p>

**Agents write code faster than anyone can review. CleverLang is a fast systems language with formal verification and a self-hosted zero-LLVM compiler built in.**

Next to a function you, or your agent, write a `law`: what the function must do. The compiler either proves it for every input (natively via the built-in SuperProver with checked binary LRAT certificates, or via Lean 4) or hands back the exact minimal counterexample that breaks it, so the agent can fix the code before anyone reads it. CleverLang reads like Kotlin, is memory-safe without lifetime annotations, compiles itself in **1.56 seconds (`-O2`) / 0.89 seconds (`--dev`) with zero LLVM**, beats explicit `-O3` LLVM on both the **23-program core suite (`0.96×`)** and **20 real-world applications (`0.982×`)**, and targets native ARM64/x86-64, WebAssembly, JavaScript, WGSL/Metal/CUDA GPU kernels, bare metal, and Lean 4 from one source.

> **CleverLang 0.5** is pre-1.0 software. The self-hosted compiler, NatIR backend, standard library, and verification tools are tested and used to build real systems (post-quantum crypto, TLS 1.3, compilers, GPU shaders), though some interfaces may still evolve before 1.0.

---

## A law, proved

```clever prove
fun average(a: U32, b: U32): U32 = a + (b - a) / 2

law average_between(a: U32, b: U32):
  a > b || (a <= average(a, b) && average(a, b) <= b)
  proof by bv
```

```console
$ clever prove average.clvr
proven (clever kernel)  average_between  [sha256:9d9b5024fa54…; bv]
```

That is every one of the 2⁶⁴ input pairs. Write the body the usual way, `(a + b) / 2`, and the compiler hands back the exact input that breaks it (and structured JSON counterexamples in `proofs.json` with `clever prove --strict`):

```console
$ clever laws average.clvr --cex
bv FAIL law average_between: the claim traps at a = 4294967295, b = 4294967295
```

In 0.5, the SuperProver (`bv`, `ring`, `linear`, `modp`, `simp`, `ac`, binary LRAT) is **3.37× faster geomean**, and the `bv` kernel reasons directly over `data` records, tuples, fixed arrays, and value classes with DAG let-sharing.

---

## What's different

- **No lifetimes.** A borrow (`&T`, `&mut T`) is passed down into a call, never stored or returned, so there is nothing to annotate.
- **Checked by default.** Overflow and bounds are checked, and a check is removed only where it is proved unnecessary.
- **`Secret<T>` & hardware hardening.** Code whose timing depends on a secret doesn't compile, so side-channel leaks are compile errors. Native executables support ARMv8.4 `DIT`, secret stack zeroization, and OS kernel sandboxes (`--sandbox`: Seatbelt on macOS, Landlock + seccomp on Linux).
- **No ambient authority & custom capability audits.** Files, network (incl. TCP keepalive & Unix domain sockets), clock, threads, and randomness enter at `main(io: Io)` and are passed down. Custom unforgeable `cap class` usage is audited by `clever check --effects` and enforced in `clever gate` receipts.
- **Packages built against supply-chain attacks.** Each dependency declares what it may touch (`caps = []` for a JSON library). If an update reaches further, the build stops and names the function. No build scripts, and updates are re-proved on your machine.
- **Self-hosted zero-LLVM native compiler + unified CLI.** `bin/clever` is the **`9.7 MB`** self-hosted native compiler (`lib/cleverc` + `lib/nat`) with native `build`, `run`, `check`, `check --effects`, `fmt`, `lsp`, `script`, `wasm`, `hash`, and `cache` — and transparently delegates (`execve`, `1.8 ms`) to `libexec/clever-lean` for `prove`, `gate`, `test`, GPU/C backends, and package management (`CLEVER_ENGINE=auto|nat|lean`).
- **One source, every target.** Native macOS ARM64 (ad-hoc signed Mach-O), Linux ARM64 & x86-64 (static ELF), WebAssembly (`wasm32`), in-process `libLLVM` (`--backend=llvm`), C, JavaScript, Metal, CUDA, WGSL (with `atomic<u32>` storage buffers), bare metal, and Lean 4.

```clever compile-fail
export fun checkPin(pin: &Array<Secret<U8>, 8>, guess: &Array<U8, 8>): Bool {
  for (i in 0u32 until 8u32) {
    if (pin[i] != guess[i]) { return false }
  }
  true
}
```

```console
$ clever check pin-secret.clvr
pin-secret.clvr:3:9: no secret control flow: secret condition of `if` / `when`; use `select(c, a, b)` (in `checkPin`)
```

---

## Compiler speed (0.5)

Measured on an Apple M5 Max (quiet machine, median of 3–5 runs, `clever` / `cleverc` + NatIR, zero LLVM):

| Benchmark | Cold `--dev` | Cold `-O2` (release) | 1-line semantic edit | Unchanged (noop) |
|---|---:|---:|---:|---:|
| **Compiler builds itself** (`~172K LOC`, `9,339` fns → `9.7 MB` ARM64) | **1.99 s** | **3.10 s** *(vs `27.45 s` LLVM)* | **36.2 ms** *(`--page-patch`)* | **1.60 ms** |
| **`lib/nat`** (`71.9K LOC`, `1,472` fns) | **361.5 ms** | **586.2 ms** | **12.2 ms** | **0.42 ms** |
| **SHA-256** (`examples/verified-silicon`) | **34.5 ms** | — | **11.2 ms** | **2.97 ms** *(Wasm)* |
| **Hello World** (`tests/io/hello.clvr`) | **26.5 ms** | — | **20.1 ms** | **3.17 ms** |

- **Native dev tooling latency:** `clever fmt` in **`8.8 ms`** (100% byte-identical across 2,369 files), `clever lsp` live diagnostics in **`5.2 ms`**, `clever check --effects` in **`7.8 ms`**, `clever hash` in **`7.6 ms`**.
- **In-process `libLLVM` (`--backend=llvm`):** Loads `libLLVM` via `dlopen` with zero link-time dependency, zero `.ll`/`.bc` temp files written to disk, cached runtime bundle, and per-CGU content-addressed `.o` caching (`6.16 s` cold `--dev`, `539 ms` 1-line `--dev` edit on 172K LOC, `1.86 ms` noop).
- **Storage-frugal caches:** `+0 MB` net cache growth per edit on NatIR; >100× smaller compressed `.src` AST cache (`2.8 MB` for 167K LOC) and ~70× smaller `ElabCache` root in Lean `clever-lean`.

See [Compile speed in 0.5](docs/COMPILE_SPEED_05.md) for the full breakdown.

---

## Runtime speed

### NatIR vs LLVM (23-program suite, Apple M5 Max)

CleverLang's zero-LLVM native backend (**NatIR**) generates **43% smaller binaries** (`9.7 MB` vs `17 MB` on the compiler itself) and beats LLVM across the 23-program benchmark suite:

| Metric (`NatIR / LLVM`, lower is faster) | `-O2` | `-O3` |
|---|---:|---:|
| **23-program geometric mean** | **0.82×** *(18% faster than LLVM)* | **0.81×** *(19% faster than LLVM)* |
| Top wins (`k.bytes`, `k.matmul`, `k.vec`) | `0.12×`, `0.13×`, `0.32×` | `0.12×`, `0.12×`, `0.32×` |
| Self-build CPU time (vs LLVM) | **5.2× less CPU** (`26.5 s` vs `136.6 s`) | — |

Machine code produced by NatIR is checked by **Weave** (0 failures across 13,581 functions on both ARM64 and x86-64, backed by 169 formally proven ISA decoder laws).

### Real-world systems benchmarks

| | CleverLang | Against |
|---|---:|---|
| ML-KEM-768 encapsulation | **6.70 µs** | liboqs 10.81 µs, OpenSSL 14.68 µs |
| ML-DSA-65 signing | **85.25 µs** | liboqs 92.41 µs, OpenSSL 346.35 µs |
| TLS 1.3 handshake | **101.5 µs** | OpenSSL 220.2 µs, rustls 93.9 µs |
| `F64` formatting, 10⁵ values | **1,233 µs** | `ryu` 2,359 µs |
| UTF-8 validation, 1 MiB | **67–72 µs** | Rust `std` 584–816 µs, `simdutf8` 66–70 µs |

Measured on an Apple M5 Max. Where it loses: the TLS handshake is 6–7% behind rustls. Every row, with its method and receipt, is in [BENCHMARKS.md](BENCHMARKS.md).

---

## Wave one: post-quantum & self-hosted toolchain

CleverLang launches in waves of real software, raced against what it replaces.

| | |
|---|---|
| [clever-pq](https://github.com/cleverlang/clever-pq) | ML-KEM and ML-DSA (FIPS 203, 204): 51 wins and 0 losses across 15 operations against OpenSSL, liboqs, RustCrypto and libcrux |
| [clever-tls13](https://github.com/cleverlang/clever-tls13) | TLS 1.3 with the X25519MLKEM768 hybrid key exchange, at 2.17× OpenSSL's handshake speed |
| [lib/cleverc](lib/cleverc/README.md) + [lib/nat](docs/NATIR.md) | The self-hosted zero-LLVM compiler (Stage 2 == Stage 3 byte-identical fixpoint) powering `bin/clever` in 0.5; also runs in the browser at [cleverc](https://github.com/cleverlang/cleverc) |

---

## Get started

On macOS (Apple silicon) and Linux (x86-64 and ARM64):

```sh
curl -fsSL https://pkg.cleverlang.org/install.sh | sh
```

*(Also mirrored at `https://cleverlang.org/install.sh` and [GitHub Releases](https://github.com/cleverlang/cleverlang/releases/tag/v0.5.1). Already installed? Run `clever toolchain update`, or pin a specific version with `CLEVER_VERSION=0.5.1`.)*

The installer is itself a CleverLang program running inside the kernel sandbox: files under `~/.clever` only, no network, no child processes. It installs **`bin/clever`** (the self-hosted zero-LLVM native compiler, with `bin/cleverc` routed to it) alongside **`libexec/clever-lean`** (the Lean 4.34 trust root for `clever prove`, `clever gate`, `clever test`, and GPU/C backends), verifies every SHA-256 checksum before unpacking, and offers to install Lean via elan if you want `clever prove`. Native executables via NatIR require **zero LLVM and zero C compiler**.

Or hand it to your agent. Paste this into any coding agent:

```text
Set up CleverLang and try it out. On macOS (Apple silicon) or Linux (x86-64 or ARM64), install it with `curl -fsSL https://pkg.cleverlang.org/install.sh | sh` and use ~/.clever/bin/clever; elsewhere, clone https://github.com/cleverlang/cleverlang and follow "Building from source" in docs/book/01-quickstart.md. Then write a small function of your own with a law (like the clamp example in the quickstart), run `clever check` and `clever prove` on it, and show me what was proved, or the input that breaks it.
```

### Everyday commands

```sh
clever build                             # fast native executable via NatIR (zero LLVM)
clever build --dev                       # fastest edit-compile loop (~36 ms incremental)
clever build --llvm                      # native executable via in-process libLLVM
clever exe app.clvr -o app               # single-file native executable (supports --dev, --page-patch, --platform)
clever run --native tests/io/hello.clvr  # compile & run (cached in ~3 ms)
clever wasm app.clvr --nat -o app.wasm   # WebAssembly via NatIR (zero clang)
clever check app.clvr                    # types, ownership, secrets
clever check --effects app.clvr          # effect & custom cap class audit (~8 ms)
clever prove app.clvr --strict           # formally prove every law (checked by Lean 4)
clever gate app.clvr                     # verification + capability receipt gate
clever fmt app.clvr                      # format source (~9 ms)
clever hash app.clvr                     # canonical Core code/spec SHA-256 (~8 ms)
clever script hello.clvs                 # run a CleverLang script natively
clever lsp                               # native language server (~5 ms diagnostics)
clever cache stats                       # inspect cache footprint (`clever cache gc` to trim)
```

Engine routing is automatic (`CLEVER_ENGINE=auto`): native commands run directly in `bin/clever` and Lean commands delegate in-place (`1.8 ms` `execve`) to `libexec/clever-lean`. Force either engine anytime with `CLEVER_ENGINE=nat` or `CLEVER_ENGINE=lean`.

### Building from source

With [Lean 4.34](lean-toolchain) (via [elan](https://github.com/leanprover/elan)), `clang` and Node 24:

```sh
lake build clever                                             # builds .lake/build/bin/clever (Lean compiler)
.lake/build/bin/clever c lib/cleverc/src/main.clvr --exe \
  -o lib/cleverc/out/cleverc-nat --release                    # bootstrap self-hosted cleverc
./lib/cleverc/out/cleverc-nat exe lib/cleverc/src/main.clvr \
  -o lib/cleverc/out/cleverc-nat -O2 --toolchain .            # zero-LLVM self-hosted rebuild (~3.1 s)
```

Then read [the CleverLang 0.5 Book](docs/book/README.md): a [quickstart](docs/book/01-quickstart.md), a [language tour](docs/book/02-language-tour.md), [second-class borrows](docs/book/03-second-class-borrows.md), [proving & trust](docs/book/04-proving-and-trust.md), and a guide [for Rust, Kotlin and Lean programmers](docs/book/07-coming-from-rust-kotlin-lean.md).

---

## Learn more

[What is proved, and what is trusted](docs/verification.md) · [NatIR Backend](docs/NATIR.md) · [Compile Speed in 0.5](docs/COMPILE_SPEED_05.md) · [Security](SECURITY.md) · [Vision](docs/VISION.md) · [Changelog](CHANGELOG.md) · [Contributing](CONTRIBUTING.md)

## License

CleverLang is licensed under the [Apache License 2.0 with LLVM Exceptions](LICENSE), the license LLVM uses. It covers every version of this repository, including commits made before the license file was added. Programs you compile with CleverLang carry no obligations from the parts of the standard library and runtime the compiler embeds in them. Third-party material is listed in [NOTICE](NOTICE).
