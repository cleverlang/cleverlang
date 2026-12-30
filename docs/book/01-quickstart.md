# 1. Quickstart

This chapter takes you from installing `clever` to compiling, running, proving, and auditing your first Clever program across zero-LLVM native binaries (macOS ARM64, Linux ARM64/x86-64), in-process LLVM, WebAssembly, C, JavaScript, and Lean 4.

---

## Install

On macOS (Apple silicon) and Linux (x86-64 and ARM64):

```sh
curl -fsSL https://pkg.cleverlang.org/install.sh | sh
```

*(Also mirrored at `https://cleverlang.org/install.sh` and [GitHub Releases](https://github.com/cleverlang/cleverlang/releases). Pin a release with `CLEVER_VERSION=0.5.0`.)*

The script downloads the release archive and hands it to `clever-install`, an installer written in CleverLang that runs in the kernel sandbox: it can read and write files under `~/.clever` only, with no network and no processes. It checks the archive's size and SHA-256 before it unpacks anything, then checks every file in it, and shows each step as it goes.

In **CleverLang 0.5**, the toolchain ships as one unified CLI:
- **`bin/clever`** is the self-hosted native compiler (`cleverc` + `lib/nat`, zero LLVM dependency), and `bin/cleverc` routes straight to it. It handles `build`, `exe`, `c --exe`, `run --native`, `wasm --nat`, `check`, `check --effects`, `fmt`, `hash`, `script`, `lsp`, and `cache` natively in milliseconds.
- **`libexec/clever-lean`** is the Lean 4.34 trust root and reference compiler. Commands that need Lean (`prove`, `gate`, `test`, `trust`, `mutate`, GPU/C backends, package lock/fetch) are delegated automatically via an in-place `execve` (~1.8 ms). Set `CLEVER_ENGINE=auto|nat|lean` to override routing explicitly.

The toolchain goes into `~/.clever/toolchains/`, and `clever` and `cleverc` into `~/.clever/bin`. The script asks once whether to put `~/.clever/bin` on your `PATH` (with no terminal it only prints the line to add) and, with a yes, adds a line that sources `~/.clever/env` to your shell profiles (`CLEVER_MODIFY_PATH=yes` or `no` answers without the question); open a new shell afterwards.

`clever prove` runs Lean 4.34.0 for laws that Clever's own kernel does not prove and that it has no cached result for. The script looks for that Lean in [elan](https://github.com/leanprover/elan)'s toolchains; if it is missing, it offers to install it with elan (about 560 MB to download). Set `CLEVER_INSTALL_LEAN=yes` or `no` to answer without the question. `sh install.sh --help` lists the other settings.

The sandbox is Seatbelt on macOS and Landlock with seccomp on Linux. A Linux kernel without Landlock (before 5.13, or with it turned off) cannot sandbox the installer, so the script unpacks with `tar` instead, after the same SHA-256 check. The Linux `bin/clever` binary is **fully static**, and `libexec/clever-lean` requires only glibc 2.17+ (built on Ubuntu 20.04 / glibc 2.31). Building native executables and WebAssembly modules via NatIR (`clever build`, `clever exe`, `clever wasm --nat`) requires **no LLVM and no C compiler**. An optional C compiler (`clang`) is only needed for `--via-c` / C FFI linking, and `libLLVM` is loaded dynamically via `dlopen` only when you pass `--llvm` / `--backend=llvm`.

Other platforms have no prebuilt release yet: build from source, as below.

### Updating, and more than one toolchain

`clever` in `~/.clever/bin` picks a toolchain, then runs it. To update to the latest release:

```sh
clever toolchain update
```

It installs the new version next to the ones you have and makes it the default; the old version stays until you remove it. The rest:

```sh
clever toolchain list               # installed versions; * marks the default
clever toolchain install 0.5.0      # another version (the default stays)
clever toolchain default 0.5.0      # switch the default
clever toolchain uninstall 0.4.3    # remove one (not the default)
clever toolchain show               # the version used here, and why
```

A project pins its version with a file named `clever-toolchain` holding just the version (`0.5.0`); `clever` and `cleverc` run that version anywhere under its directory, and say how to install it if it is missing. `clever +0.5.0 build` runs one command with another version, and `CLEVER_TOOLCHAIN_VERSION` sets one for a shell. `clever self uninstall` removes the toolchains, `~/.clever/bin` and the `PATH` lines again.

### Building for another machine

`--platform` builds an executable for another machine, the way Go's `GOOS`/`GOARCH` do:

```sh
clever exe app.clvr --platform linux-x86_64 -o app           # zero-LLVM static ELF (NatIR)
clever c app.clvr --exe --platform linux-x86_64 -o app       # same via clever c --exe
clever build --release --platform linux-arm64                # a package, into build/linux-arm64/
```

A Linux executable built via NatIR (the default) or LLVM is static (position-independent, RELRO): one self-contained ELF binary that runs on any Linux kernel of that CPU, with nothing installed there, including multi-threaded (`par for` / `spawn` / `Locked`), networked (`Net`), and `--sandbox` programs. It holds no C library.

With `--via-c`, or when the program or an option needs the C route (see [below](#building-from-source)), the executable is linked with musl instead. The toolchain carries what it is built from (`lib/targets/`: musl 1.2.6, LLVM's compiler-rt and clang's headers, built from pinned sources by `tools/cross/build-linux-targets.sh`), and it is compiled by the clang and lld of the Lean that `clever prove` uses, so install that Lean (`elan toolchain install leanprover/lean4:v4.34.0`, or yes at the installer's question). Nothing of the machine's own C compiler or libraries takes part, so the same program, built to the same output name, gives the same bytes on every machine.

Not with `--platform`: `--asan`, `--debug`, tests (they run on this machine), and `--link` of objects already compiled for this machine (C sources are compiled for the target). macOS as a target of `--via-c` comes later. A static executable built through C contains musl, whose MIT license asks that its notice travel with copies: `lib/targets/linux-*/licenses/` has it.

An install made before the toolchain commands existed linked `clever` straight into `~/.local/bin`, so `clever toolchain` is not there yet: run the install command once more. It puts `~/.clever/bin` in place and points those links at it.

## Building from source

The reference compiler and prover live in **Lean 4.34.0** (core Lean only — no Mathlib), and the self-hosted native compiler (`lib/cleverc` + `lib/nat`) is written in **CleverLang**. You will need:

- [elan](https://github.com/leanprover/elan) (reads [`lean-toolchain`](../../lean-toolchain) automatically)
- `clang` (for building Lean FFI shims and bootstrapping Stage 1; optional LLVM 18+ `libLLVM` if you want `--backend=llvm`)
- Node.js 24+ (to run Wasm / JS output)
- Python 3.9+ (for test and doc-test tools)

Build the Lean compiler and bootstrap the self-hosted zero-LLVM `clever` binary:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build clever                                             # builds .lake/build/bin/clever (Lean compiler)
.lake/build/bin/clever c lib/cleverc/src/main.clvr --exe \
  -o lib/cleverc/out/cleverc-nat --release                    # bootstrap self-hosted cleverc (Stage 1)
./lib/cleverc/out/cleverc-nat exe lib/cleverc/src/main.clvr \
  -o lib/cleverc/out/cleverc-nat -O2 --toolchain .            # zero-LLVM self-hosted rebuild (~3.1 s)
```

If you built from source rather than installing, alias `clever` to `./lib/cleverc/out/cleverc-nat` (or `.lake/build/bin/clever`):

```sh
alias clever="$PWD/lib/cleverc/out/cleverc-nat"
```

---

## Your First Verified Program

Save the following as `clamp.clvr`. Notice three things immediately:

1. Arithmetic (`+`, `-`, `*`) is **checked by default** — overflow traps rather than silently wrapping.
2. `export fun` exposes a function to C, Wasm, and JS hosts.
3. `law` states a machine-checked property right next to the code, verified by Clever's own kernel (`proof by bv`).

```clever prove
export fun clamp(x: U64, lo: U64, hi: U64): U64 {
  if (lo > hi) { lo }
  else if (x < lo) { lo }
  else if (x > hi) { hi }
  else { x }
}

export fun midpoint(a: U64, b: U64): U64 {
  // Overflow-free midpoint: never traps even when a + b >= 2^64
  val lo = if (a < b) { a } else { b }
  val hi = if (a < b) { b } else { a }
  lo + ((hi - lo) >> 1)
}

law clamp_in_bounds(x: U64, lo: U64, hi: U64):
  lo > hi || (clamp(x, lo, hi) >= lo && clamp(x, lo, hi) <= hi)
  proof by bv

law clamp_idempotent(x: U64, lo: U64, hi: U64):
  clamp(clamp(x, lo, hi), lo, hi) == clamp(x, lo, hi)
  proof by bv

law midpoint_in_range(a: U64, b: U64):
  (a <= b && midpoint(a, b) >= a && midpoint(a, b) <= b) ||
  (b < a && midpoint(a, b) >= b && midpoint(a, b) <= a)
  proof by bv
```

---

## The Core Workflow

### 1. Type-check, ownership-check, and secrecy-check

```sh
clever check clamp.clvr
# ok: 2 functions, 3 laws
```

### 2. Run in the reference interpreter

```sh
clever run clamp.clvr clamp 42 10 20
# 20

clever run clamp.clvr midpoint 18446744073709551614 18446744073709551615
# 18446744073709551614
```

If an expression traps (overflow, division by zero, out-of-bounds index, failed `requires`), `clever run` prints `trap: <reason>` and exits with code **3**.

### 3. Prove laws and emit a proof manifest

```sh
clever prove clamp.clvr -o clamp.proofs.json
```

Each `proof by bv` law is translated from Core, bit-blasted, refuted by SAT, and its LRAT certificate is verified by Clever's kernel (`proven (clever kernel)`). The manifest `clamp.proofs.json` records each law's proof status keyed by the cryptographic hash of the code.

### 4. Inspect the trust report

```sh
clever trust clamp.clvr --use-proofs clamp.proofs.json
```

A command that takes a manifest proves it again before it believes it, so an edited or outdated one is an error. `--no-verify` skips that, for a manifest you have just made yourself; the report then calls its laws `claimed`, not `proven`.

`clever trust` lists five sections:
- `proven` — verified laws, kernel translation theorems, and checks removed by proof
- `checked` — remaining runtime trap sites and translation-validated optimization results
- `tested` — compiler passes validated differentially rather than formally proven
- `assumed` — unproven laws, `extern` contracts, host FFI obligations, intrinsics
- `trusted` — Lean/Clever kernels, C compiler, runtime, CPU

Use `--json` for machine-readable output, or pass `--trust-report report.json` directly to `clever c` or `clever wasm`.

---

## Compiling to Every Target

From the same source:

### Native Executables (Zero-LLVM NatIR & In-Process LLVM)

For programs with `fun main(io: Io)` (see [Chapter 5](05-capabilities-concurrency-gpu.md)), `clever exe`, `clever c --exe`, and `clever build` compile directly to a signed Mach-O (macOS ARM64) or static ELF (Linux ARM64 / x86-64) via **NatIR** in one process — zero LLVM, zero `clang`, zero external linker:

```sh
clever exe hello.clvr -o hello             # native executable via NatIR (-O2 default)
clever exe hello.clvr -o hello --dev       # fast dev build (supports --cache DIR --page-patch)
clever run --native hello.clvr             # compile once into cache and run (~3 ms on cache hit)
clever c hello.clvr --exe -o hello         # equivalent via `clever c --exe`
./hello
```

You can also target **in-process `libLLVM`** (loaded via `dlopen`, zero `.ll`/`.bc` temp files) or the **C11 backend**:

```sh
clever exe hello.clvr --backend=llvm -o hello  # or `clever build --llvm`
clever c clamp.clvr -o clamp.c --use-proofs clamp.proofs.json
clever c hello.clvr --exe --via-c -o hello     # C11 route (also used automatically for --link, --asan, -g, @sandbox(..))

# Generate a matching C header or Rust FFI module with layout assertions
clever header clamp.clvr -o clamp.h
clever rust clamp.clvr -o clamp.rs
```

Here is a minimal standalone `main(io: Io)` program:

```clever
fun main(io: Io) {
  io.out.println(b"Hello from Clever!")
}
```

Run it in the interpreter or compile & run it natively:

```sh
clever run hello.clvr main          # reference interpreter
clever run --native hello.clvr      # native executable (cached)
# Hello from Clever!
```

### WebAssembly (`clever wasm`)

Compile directly to `wasm32` with zero external toolchain via NatIR (`--nat`), or through freestanding wasm32 C and `clang`/`wasm-ld` (the consensus route):

```sh
clever wasm clamp.clvr --nat -o clamp.wasm    # zero-clang NatIR wasm32 emitter
clever wasm clamp.clvr -o clamp.wasm          # freestanding C + clang/wasm-ld
```

### JavaScript (`clever js`)

Emits a zero-dependency ES module (64-bit and 128-bit arithmetic automatically legalized to 32-bit limbs):

```sh
clever js clamp.clvr -o clamp.mjs
```

### Lean 4 Model (`clever lean`)

Emits a core Lean 4.34 module with every function and `law` as a Lean theorem:

```sh
clever lean clamp.clvr -o ClampModel.lean
```

### Everyday Native Dev Tools

All of the following run natively in `bin/clever` (single-digit milliseconds, no Lean startup):

```sh
clever fmt clamp.clvr                  # canonical formatter (~9 ms; --check for CI)
clever check --effects clamp.clvr      # effect & custom cap class audit (~8 ms)
clever hash clamp.clvr                 # canonical Core code/spec SHA-256 (~8 ms)
clever script hello.clvs               # run a CleverLang script natively
clever lsp                             # Language Server Protocol over stdio (~5 ms diagnostics)
clever cache stats                     # inspect build cache footprint (`clever cache gc --max-mb N`)
```

---

## Next Steps

Continue to [Chapter 2: Language Tour](02-language-tour.md) to learn Clever's data types, pattern matching, error handling, generics, traits, and collections.
