# Compilers, backends and compile speed in 0.5

What compiles what in this repository, how long it takes, and what 0.5 changed. Final release
headline numbers below were measured on a quiet Apple M5 Max (18 cores) at `v0.5.0`; historical
milestone tables retain their exact commit measurements. What is proven about these parts is in
[verification.md](verification.md).

## 0.5.0 Final Headline Timings (Quiet Machine, Apple M5 Max)

`bin/clever` in 0.5.0 is the unified self-hosted native compiler (`lib/cleverc` + `lib/nat`, zero LLVM) with automatic `1.8 ms` `execve` delegation to `libexec/clever-lean` for Lean-only commands (`prove`, `gate`, `test`, GPU/C backends).

### Zero-LLVM NatIR (`clever` / `cleverc exe`)

| Benchmark | Cold `--dev` | Cold `-O2` (release) | 1-line edit | Unchanged (noop) |
|---|---:|---:|---:|---:|
| **Self-build (`cleverc`, ~172K LOC, 9,339 fns → `9.7 MB` ARM64)** | **1.99 s** | **3.10 s** *(best 3.03 s)* | **36.2 ms** *(`--page-patch`)* | **1.60 ms** |
| **`lib/nat` (`71.9K LOC`, 1,472 fns)** | **361.5 ms** | **586.2 ms** | **12.2 ms** | **0.42 ms** |
| **SHA-256 (`examples/verified-silicon`)** | **34.5 ms** | — | **11.2 ms** | **2.97 ms** *(Wasm)* |
| **Hello World (`tests/io/hello.clvr`)** | **26.5 ms** | — | **20.1 ms** | **3.17 ms** |

### In-Process `libLLVM` (`clever exe --backend=llvm` / `clever build --llvm`)

| Benchmark | Cold `--dev` | Cold `-O2` | 1-line edit (`--dev`) | Unchanged (noop) |
|---|---:|---:|---:|---:|
| **Self-build (`cleverc`, ~172K LOC, 9,339 fns → `17 MB` ARM64)** | **6.16 s** *(`cg 557 ms`)* | **27.45 s** | **538.8 ms** | **1.86–2.43 ms** |

- **NatIR v6 runtime speed vs LLVM (23-program suite, Apple M5 Max):** **`0.82×`** at `-O2` (18% faster than LLVM) and **`0.81×`** at `-O3` (19% faster than LLVM), with **43% smaller binaries** (`9.7 MB` vs `17 MB`) and full multi-core `par for` / `spawn` / `Locked` runtime support.
- **Native CLI dev tooling:** `clever lsp` live diagnostics **`5.2 ms`**, `clever fmt` **`8.8 ms`** (2,369/2,369 byte-identical to Lean), `clever check --effects` **`7.8 ms`**, `clever hash` **`7.6 ms`**.
- **Stage 2 == Stage 3 zero-LLVM self-hosting fixpoint** verified on macOS ARM64 (`9.7 MB`), Linux x86-64 (`17 MB` static ELF), and Linux ARM64 (`9.7 MB` static ELF).

## The parts

| Path | What it is |
|---|---|
| `lib/cleverc` | `cleverc`, the unified self-hosted compiler written in CleverLang (`bin/clever` in 0.5.0): own front end, Flow optimizer, `lib/nat` built in, in-process `libLLVM` via `dlopen`, and native `build`/`fmt`/`lsp`/`check --effects`/`hash`/`script`/`cache` |
| `Clever/`, `Main.lean` | `libexec/clever-lean`, the Lean 4.34 reference compiler and trust root: `prove`, `gate`, `test`, translation validation, Clever's kernel, GPU/C/JS/Lean backends |
| `lib/nat` | the NatIR v6 backend (`clever-nat`): SSA optimizer, ARM64 and x86-64 code generators, Mach-O and ELF image writers, and `src/wasm` wasm32 emitter |
| `lib/isa` | the ARM64 and x86-64 instruction encoders, with 169 bit-vector laws |
| `lib/weave` | structural checks of finished machine code (Weave Stage 2, CPC2; 0/13,581 failures on ARM64 & x86-64) |
| `lib/ssa` | the Machine-SSA library of clever-wasm, on `lib/isa` and `lib/weave`; the compilers here do not use it |
| `lib/nat-tv` | validators for NatIR and machine code, and models of both processors, in Lean; no compiler runs them |

Both compilers go from source to Core to Flow, and leave Flow by one of two main backends:

| | NatIR (`lib/nat`, default in 0.5.0) | LLVM (`--backend=llvm` / `--llvm`) |
|---|---|---|
| ARM64: macOS, Linux | `clever build`, `clever exe`, `clever c --exe` | `clever build --llvm`, `clever exe --backend=llvm` |
| x86-64: Linux | the same with `--platform linux-x86_64` | the same with `--platform linux-x86_64` |
| wasm32 | `clever wasm --nat`, `clever exe -o F.wasm` | `clever wasm` (freestanding C + clang) |
| needs, for each program | nothing else (zero LLVM, zero C compiler) | `libLLVM` (loaded in-process via `dlopen`) and a linker |

`cleverc` is self-hosted (Stage 2 == Stage 3 byte-identical with zero LLVM). Bootstrapping from a fresh source checkout builds Stage 1 once via `lake build clever`, after which the NatIR routes use no part of LLVM.

`clever exe` runs in one process: no `clang`, linker, `codesign`, NatIR file or child process. macOS executables are signed ad hoc by `lib/nat`, and Linux executables are standalone static ELFs. `clever exe --backend=llvm` loads `libLLVM` in-process via `dlopen` with zero `.ll`/`.bc` temp files, a disk-cached runtime bundle (`rt-llvm-*.bin`), and pre-key CGU CAS.

## Early 0.5 Milestone Baseline (2026-12-28, Loaded Machine)

Median wall time of the whole command in ms, with the minimum in parentheses, from
[`bench/compile_speed`](../bench/compile_speed/README.md) (the routes take turns, load average 6 to 14).
**Cold** starts with an empty build cache; `nat-core`, `natwasm`, `cleverc` and `lib/nat`'s compiled runtime are ready.
**Unchanged** is the same command again.

| 7 rounds | hello, cold | hello, unchanged | SHA-256, cold | SHA-256, unchanged |
|---|---:|---:|---:|---:|
| `clever c --exe` (LLVM) | 623.8 (598.2) | 5.0 (4.2) | 773.5 (716.0) | 5.8 (4.9) |
| `clever c --exe --dev` (LLVM) | 435.1 (402.9) | 4.6 (4.4) | 574.5 (471.0) | 5.6 (4.5) |
| `clever c --exe --natir` | 68.1 (63.3) | 59.4 (54.7) | 194.3 (141.1) | 183.6 (130.1) |
| `clever c --exe --natir --dev` | 50.5 (45.6) | 43.1 (40.9) | 92.1 (62.3) | 73.0 (55.5) |
| `cleverc exe -O2` | 25.3 (23.2) | 3.7 (3.3) | 51.1 (42.7) | 4.8 (3.4) |
| `cleverc exe --dev` | 24.5 (23.3) | 3.6 (3.2) | 53.6 (42.0) | 5.1 (3.7) |
| `clever wasm` (clang) | 229.4 (209.1) | 4.7 (4.5) | 464.8 (426.1) | 5.8 (4.9) |
| `clever wasm --nat` | 63.5 (59.0) | 56.3 (53.2) | 149.8 (123.1) | 142.9 (127.1) |
| `cleverc exe --backend=wasm` | 26.0 (24.3) | 3.6 (3.5) | 74.2 (59.3) | 4.4 (3.5) |

If `lib/nat`'s runtime is not compiled yet either, `cleverc exe --dev` takes 26.7 ms for hello and 54.6 ms for SHA-256: it is
compiled in a task beside the front end.

| `lib/nat`, about 30,000 lines, 3 rounds | cold | unchanged |
|---|---:|---:|
| `clever c --exe` (LLVM) | 9430.0 (9360.8) | 6.1 (4.7) |
| `clever c --exe --dev` (LLVM) | 2234.8 (1898.7) | 7.5 (6.1) |
| `cleverc exe -O2` | 1497.3 (1385.8) | 5.5 (4.7) |
| `cleverc exe --dev` | 1186.9 (1066.0) | 5.1 (4.0) |

- **`clever c --natir` and `clever wasm --nat` have no quick answer** for an unchanged program: the front end runs again.
- **The compiled programs differ.** LLVM's code is the fastest: on the SHA-256 example `cleverc exe -O2` took 904 million
  cycles, `-O3` 833 and `clever c --exe` 793 (`c3594506`). Use `-O3` or LLVM where the program's
  speed matters more than the build's.
- **`cleverc exe --dev` saves little on small programs**, where the front end is most of the time.

## What changed in 0.5

Each row is a comparison made by the branch that did the work, old and new alternating unless noted.
The commit is where its numbers come from.

| Change | Before | After | Commit |
|---|---:|---:|---|
| `cleverc` compiles itself, `exe -O2` | 32.4 s | 11.0 s | `3b113b14` |
| `cleverc exe -O2` of `lib/nat` | 2,731 ms | 1,188 ms | `187ab70d` |
| `cleverc exe -O2 --cache` of `lib/nat`, unchanged | 2,799 ms | 4.0 ms | `187ab70d` |
| `cleverc exe --dev` of hello, all caches empty | 45.2 ms | 28.4 ms | `187ab70d` |
| `cleverc`'s elaboration of itself (`--no-opt`) | 5,626 ms | 1,063 ms | `aadd1aae` |
| `cleverc`'s core passes on itself (`--no-opt`) | 2,251 ms | 983 ms | `aadd1aae` |
| `cleverc`'s peak memory on itself (`--no-opt`) | 2,579 MB | 982 MB | `aadd1aae` |
| `cleverc exe --dev` of `lib/cleverc`, `--jobs 12` | 6,176 ms | 3,256 ms | `bb02dcba` |
| `cleverc exe -O2` of `lib/cleverc`, `--jobs 12` | 10,212 ms | 7,515 ms | `bb02dcba` |
| `cleverc bundle --cgu 8`, printing the IR of `lib/cleverc` | 564.7 ms | 286.4 ms | `b0aaad8f` |
| `clever-nat`, NatIR to executable, a generated input with repeated functions, `-O2` | 64.3 ms | 27.5 ms | `5b6edf9f` |
| `clever c --exe` of hello after a one-line edit | 735 ms | 131 ms | `6f686706` |
| `clever c --exe` of SHA-256 after a one-line edit | 500 ms | 170 ms | `6f686706` |
| `clever build`, nothing changed | 46.9 ms | 6.0 ms | `6f686706` |
| `clever wasm` of SHA-256, unchanged | 389 ms | 5.2 ms | `6f686706` |
| wasm modules of `lib/nat`, 12 programs together | 2,679,950 B | 830,647 B | `a6bada32` |
| `cleverc exe --dev` of `cleverc` | 6,277 ms | 4,099 ms | `perf/05-cleverc-dev-and-o-n2` |
| `cleverc exe --dev` of `lib/nat` | 892 ms | 663 ms | `perf/05-cleverc-dev-and-o-n2` |
| `cleverc exe --dev` of `cleverc`, peak memory | 2,020 MB | 1,266 MB | `perf/05-cleverc-dev-and-o-n2` |
| `cleverc exe --dev --cache` of `lib/nat` after a one-line edit | 517 ms | 93 ms | `perf/05-cleverc-incr-cache` |
| `cleverc exe --dev --cache` of `cleverc` after a one-line edit | 3,410 ms | 320 ms | `perf/05-cleverc-incr-cache` |

In the last two rows "before" is the same compiler without a cache, one run each at load average 9 to 12. The three
above them are minimums of 3 to 5 alternating runs at load average 16 to 24.

What is behind them:

- **One process.** `lib/nat` is linked into `cleverc`, which builds its SSA module straight from Flow; before, NatIR was
  written as text and parsed again.
- **Functions in parallel.** Lowering, optimization, building NatIR and code generation run on several threads, and
  are joined in source order: `--jobs 1` and `--jobs 12` give the same bytes. Files are parsed in parallel too. Elaboration,
  most core passes and the inliner run on one.
- **Whole-build tickets.** A finished build records the identity of every file it read. `clever` checks the record in a C
  constructor, before Lean's runtime starts; `cleverc --cache` checks it before it parses anything.
- **The runtime once.** `lib/nat`'s runtime and `cleverlibc` are compiled objects shared by all programs.
- **Less work per function.** `lib/nat` uses linear-scan register allocation at `-O0` and `-O1` and for large functions, skips
  passes that a function has no use for, and compiles identical functions once.
- **Only what an edit reaches.** `cleverc exe --cache` keeps machine code by the digest of a function's lowered Flow, and
  after an edit inside function bodies its front end reads a slice of the program. The image is the clean build's, byte for
  byte ([FTL.md](../lib/cleverc/tests/mirror/FTL.md)).
- **No Flow passes at `cleverc exe --dev`.** Lowered Flow goes to `lib/nat` as it is, unless `--require-noabort` is given.
- **128-bit values cost only the functions that have them.** One such function used to send the whole module through
  legalization.
- **Better lookups in `cleverc`:** hash tables for names and instances, and no copies of tables that are only read.

### What did not get faster

- The first `clever c --exe` with an empty cache: LLVM takes most of it. SHA-256 and `lib/nat` were level, hello about 7% slower
  (`6f686706`).
- A one-line edit of `lib/nat` with `clever c --exe`: about 10% faster only (5.2 to 4.7 s), because the Flow optimizer dominates.
- The wasm32 emitter itself: 1.5 to 3 times slower than before, since it now runs optimizer passes (`a6bada32`).
- `cleverc` compiled by itself has one thread, and compiles itself in about 48 s instead of 11 s (`187ab70d`).

### Wasm32 output

`lib/nat`'s modules against the other routes, from `a6bada32` (Node 24, V8):

| | against `clever wasm` (LLVM) | against `clever wasm --direct` |
|---|---:|---:|
| size, 12 programs together | 830,647 B and 753,651 B | 830,647 B and 2,198,415 B |
| run time, geometric mean of 22 workloads | 1.24× | 1.18× |

SHA-256, SHA-512, SHA-3, X25519, Ed25519 and `HashMap` are level with LLVM or faster (up to 8% behind).
ChaCha20-Poly1305 takes 2.7 times as long and Poseidon2 1.9 times: vectors reach `lib/nat` split into scalars.

### Track 5 follow-up on Apple M5 Max

The baseline is `0cf8d2ab`. Both versions of `cleverc` were built with the Lean compiler.
Medians of nine alternating runs of `sha256 bench 64` on 2026-12-29, with process cycles
from `/usr/bin/time -l` and hash time from the program. Cold builds used fresh build caches
and a warm runtime cache, seven rounds for SHA-256.

| Route | Cycles before → after | Hash ms before → after | Build ms before → after |
|---|---:|---:|---:|
| `cleverc exe -O2` | 917M → 894M | 149.4 → 139.3 | 50.0 → 44.8 |
| `cleverc exe -O3` | 846M → 803M | 127.2 → 117.4 | 71.2 → 74.2 |
| `clever c --exe` (unchanged LLVM reference) | 810M | 121.3 | 705.5 |

In the ARM64 round body, three rotates and two XORs became one rotate and two
`eor` instructions with rotated operands. The first two additions of the four-term
sum can run independently of the rotated XORs. The `-O2` schedule still loops over
eight words with masked indices. The unrolled `-O3` code still reloads some state
from stack slots. Small timing differences vary with machine load.

For `lib/nat/src/main.clvr`, ten alternating cold builds with `cleverc exe -O2` gave
medians of 1,391 ms before and 1,368 ms after. Both compilers built the same source.

On Node 26.13.1, `lib/nat/tests/wasm/bench.mjs --rounds=5 --ms=20` measured a
geometric mean of 1.224× LLVM before and 1.171× after across 23 workloads.
ChaCha20-Poly1305 (64 KiB) fell from 121.3 to 41.3 µs (LLVM 44.9 µs) by retaining
128-bit shifts and permutations through NatIR. The other eleven release modules
were byte-identical, including Poseidon2, which still took 363 µs per 100 iterations
(LLVM 208 µs). Keeping vector arguments in helpers dominated by lane extraction
slowed SHA-256 and SHA-512 in an earlier trial, so those still use scalar lowering.

## Tests of these parts

On the merged tree (`1e612d8b`), all with exit code 0:

| Command | Result |
|---|---|
| `python3 tests/natir/smoke.py` | 3 targets, run natively or in Docker |
| `python3 tests/natir/wasm.py` | 11 of 11 checks, 200,000 `fma` cases at each of 3 levels |
| `python3 tests/natir/wasm.py --cases` | 1,228 of 1,228 programs |
| `node lib/nat/tests/wasm/run.mjs` | 33 modules, 2,048 control-flow walks |
| `python3 lib/cleverc/tests/mirror/exe_programs.py CC` | 32 of 32 |
| `python3 lib/cleverc/tests/mirror/exe_tickets.py CC` | all pass |
| `… exe_cases.py CC --vectors 24 --traps 3` | 306 cases pass, 0 fail; 1 known gap, 50 skipped; 16,896 results and 1,488 traps |
| `… exe_cases.py CC --backend wasm --vectors 16 --traps 2` | 306 cases pass, 0 fail; 1 known gap, 50 skipped; 12,796 results and 1,132 traps |
| `cleverc` compiled by itself, twice | the same bytes, also with `--jobs 1` |
| `sh tests/buildsys/direct.sh` | all pass (tickets, `run --native`) |
| `sh tests/llvm/run.sh` | ARM64 and x86-64 pass |

`CC` is `cleverc`, built with `.lake/build/bin/clever c lib/cleverc/src/main.clvr --exe -o CC`.
The known gap is `sandbox_read`: `cleverc` refuses a program with an `@sandbox` policy. It also still accepts 38 of the 825 test programs
that `clever` rejects (`b0aaad8f`), which is one reason it is experimental: check a program with `clever check`.

After a change in `lib/cleverc`, `lib/nat`, `lib/isa`, `lib/weave` or the modules of `lib/std` that they import, run `python3 lib/cleverc/scripts/embed_nat_rt.py`. It writes the build id
that ties tickets and all else in a cache to the compiler; with an old one, a changed `cleverc` can answer from the tickets of the last.
