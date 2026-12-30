# clever-nat bridge — status report (Milestones 1–3)

`clever-nat` gained what a real language frontend needs from its backend:

- indirect calls,
- unlimited arguments,
- large frames and large images,
- writable globals,
- explicit SIMD,
- a non-leaking allocator and a full OS / file / network / time / math runtime,
- a documented, parseable **NatIR text format** that `cleverc --backend=nat` (Track B) can
  target today.

Measured on an Apple M5 Max (macOS 27.3), 2026-11-28. Every number below names its script; the
outputs are in `receipts/` and `bench/results/`. (The case counts are those of that date; the
receipts now hold the newer runs described in CLEVER_NAT_READY.md.)

| gate | before | now | receipt |
|---|---|---|---|
| differential cases, AArch64 | 65 / 255 | **65 / 255** (21,538 calls identical) | `receipts/cases_a64.txt` |
| differential cases, x86-64 | 63 / 255 | **63 / 255** (18,954 calls) | `receipts/cases_x64.txt` |
| same suite **through NatIR text** (`emit-ir` → `compile-ir`) | — | **65 / 255** a64, **63 / 255** x64; same pass/fail sets, same call counts | `receipts/cases_*_via_natir.txt` |
| kernel parity (clang -O3 / nat a64 / nat x64 / Lean) | 7 / 7 | **7 / 7** | `receipts/kernels_parity.txt` |
| NatIR round trip of the 7 kernels (build vs `emit-ir`→`compile-ir`, a64 + x64) | — | **7 / 7 identical** | `receipts/natir_roundtrip.txt` |
| encoder proofs (`proof by bv`) | 721 laws, 169 `@noabort(strict)` | **726 laws, 171 `@noabort(strict)`** (+`encBlr`, `encMrs`) | `receipts/encoder_proofs.txt` |
| bridge feature tests (`tests/bridge`) | — | **52 / 52** (13 programs × a64 `-O2` / `-O0` / `--long-branches` + x64) | `receipts/bridge_tests.txt` |
| runtime vs clang -O3 | 0.988× | **0.993×** geomean of medians (1.004× of mins; **0.985×** in CPU time), see §5 | `bench/results/shootout_bridge.md` |
| `unsafe` / `extern` in `src/`, `../isa/src/`, `rt/` | 0 / 0 | **0 / 0** | `grep -rnwE "unsafe\|extern" src rt` |

## 1. Milestone 1: production backend features (commit `af6bdf6`)

| feature | how |
|---|---|
| `faddr i64 @f` | AArch64 `adrp`+`add` with a new fixup to the function's offset; x86-64 `lea [rip+rel32]` |
| `calli T %fn, args…` | AArch64 `blr` (new proven encoder `encBlr`); x86-64 `call r64`. Same convention as direct calls, multi-results through `res2 #k`. The allocator treats the target as a use of the call; a spilled target is reloaded |
| > 8 arguments | `argLayout()` is shared by caller and callee on both targets. Arguments past 8 per class (integer / float+vector) go to an outgoing area at the bottom of the caller's frame (8 bytes per scalar, 16-aligned 16 per vector); the callee reads `[x29/rbp + 16 + off]` and is forced to have a frame |
| large frames | Frame `[out args][saves][spills][slots]`; every offset beyond an immediate's range goes through `x17` (AArch64) or disp32; saves fall back from `stp` to single stores past its 504-byte range. 64 KiB and 1 MiB slots are tested, with live values across calls and a 9-argument call out of the 1 MiB frame |
| large functions / images | `b.cond` / `cbz` / `cbnz` past ±1 MiB: the function is re-emitted with every conditional branch as `b.!cc +8; b target` (±128 MiB). `--long-branches` forces it, and the whole bridge suite passes in that mode. GVN's open-addressing table scales with the function (4 slots per instruction). Tested: an 800-block / 3,000-instruction function and a 1,000-function image with **1.2 MB of `__text`**, compiled from 265k NatIR lines in 5.4 s |
| SIMD | `vcmgt` / `vcmhi` / `vbsl` / `vtbl1` from the already proven NEON encoders, plus `vbitmask` (`ushr` + one multiply-gather per 64-bit half; derivation in `isel_a64b.clvr`) and `vcmpeq` on all widths. x86-64: `pcmpgt{b,w,d,q}`, sign-flip for unsigned, `pand`/`pandn`/`por`, `pshufb` after a saturating `+0x70` (keeps NEON's "index ≥ 16 → 0"), `pmovmskb` / `movmskps` / `movmskpd` / `packsswb`. Every lane width is checked against a Python reference on both targets |
| mutable globals | `global mut`: initialized ones in the file-backed part of `__DATA` / `.data`, `zero N` ones in the zero-fill tail (Mach-O `vmsize > filesize`, ELF `memsz > filesz`); an 8 MiB table costs no file bytes. Writable globals are treated as reachable from any pointer by the alias analysis |
| syscalls | Darwin reports errors with the carry flag; `svc` is now followed by `csneg x0, x0, x0, cc`, so both targets return `-errno` |

## 2. Milestone 2: the runtime (commit `ae3aec8`, `rt/natrt.clvr`, 1,414 lines of CleverLang)

**Allocator** (replaces the bump allocator that never freed):
- 32 size classes, each with its own free list, carved from 64 MiB arenas: 64 B–1 KiB in steps
  of 64, then powers of two up to 64 MiB. Above 64 MiB: direct `mmap` / `munmap`.
- Blocks are 64-byte aligned; blocks ≥ 128 KiB get a cache colour (see §5).
- API: sized `__rt_free`, `__rt_realloc`, `__rt_calloc`, heap accounting and a limit
  (`trap: out of memory`).
- Buffers return the blocks they outgrow. Ownership is bit 63 of the capacity word, so the
  frontend's 24-byte stack/literal headers can never be freed.
- `buf_free/cow/retain/release` and the `rc_*` reference-count primitives are for Track B.

`tests/bridge/alloc` result:
- 1,000,000 alloc/free pairs of 64–4,095 bytes plus 1,000 cycles of 80 MiB direct mappings;
- live heap back to **0**, peak RSS **3.5 MB** (a leaking allocator would need about 2 GiB).

**OS runtime**, raw system calls on Darwin arm64 and Linux x86-64:
- files (17 calls),
- argc / argv / envp (captured by `__rt_init` at entry), `getenv`, `getcwd`, `getpid`,
- `system` (fork + execve + wait4),
- monotonic clock (`CNTVCT_EL0` through a new proven `mrs` encoder; Linux `clock_gettime`),
  wall clock, entropy,
- IPv4 TCP: socket / bind / listen / accept / connect / send / recv / poll / shutdown /
  getsockname.

Every group has a test that passes natively and in the amd64 container. The TCP test runs a
listener and a client in one process.

**Math** without libm:
- floor / ceil / trunc / round are exact;
- exp / log / sin / cos use fdlibm's algorithms: **150 of 151** checked results are
  bit-identical to the host libm, the other is 1 ulp off;
- pow with a non-integer exponent: ≤ 11 ulp measured.

## 3. Milestone 3: NatIR text, `compile-ir` / `emit-ir` (commit `361bb07`)

**`src/ir_text.clvr`** (1,353 lines) holds both directions:
- **Serializer.** Pre-SSA; runtime functions only declared; only the globals in use.
- **Parser.** Two passes, so values, blocks, functions and globals may be used before their
  definition.
- **Verification**, each failure reported as `natir:LINE: …`:
  - duplicate and undefined values and blocks,
  - missing terminators,
  - phis whose incoming blocks are not exactly the predecessors (caught two of my own test
    bugs),
  - `param` and `call` signature mismatches,
  - functions that are used but never defined.

**`compile-ir`** lowers `rt/natrt.clvr` first, links the text against it by name, and
synthesizes the entry from `@main` when there is no `@__nat_start`.

**`docs/NATIR_FORMAT.md`** is the contract for Track B:
- grammar and every operation;
- calling convention: stack arguments and multi-results;
- frames and branch ranges;
- the runtime ABI, every function with its signature and error convention;
- the alias model a producer must respect, or opt out of with `mayalias`;
- a worked example that the doc check compiles and runs.

## 4. Verification

```sh
scripts/build.sh                              # out/nat-core
python3 scripts/test_bridge.py                # 52 / 52 (needs docker for x64)
scripts/roundtrip_ir.sh                       # 7 / 7 kernels identical through NatIR, a64 + x64
python3 scripts/run_cases.py [--via-ir] [--target x64]   # 65 / 255, 63 / 255, also via NatIR
scripts/receipts.sh                           # 7 / 7 four-build parity + 726 laws
bench/shootout.sh                             # runtime and compile time vs clang
```

## 5. Performance

The final 5-round shootout (`bench/results/shootout_bridge.md`) ran under a **load average of
about 29** from activity outside the benchmark. Absolute times are about 1.5× the quiet numbers
of `CLEVER_NAT_READY.md`.

| kernel | clang -O3 | clever-nat | nat / O3 |
|---|---:|---:|---:|
| vec | 115.3 | 112.3 | 0.97 |
| bytes | 106.5 | 82.7 | 0.78 |
| field | 85.3 | 81.8 | 0.96 |
| chacha | 236.0 | 246.7 | 1.05 |
| sha256 | 145.8 | 158.9 | 1.09 |
| control | 1042.8 | 1153.9 | 1.11 |
| matmul | 25.2 | 26.2 | 1.04 |

- **Wall-clock medians:** geomean **0.993×**.
- **Wall-clock minimums:** geomean **1.004×**.
- **CPU time** (user + sys from `wait4`, 11 interleaved runs, much less sensitive to load):
  geomean **0.985×** (`receipts/shootout_bridge_cputime.md`).

**Compared with the previous compiler** (interleaved runs against the HEAD-built binaries):
- geomean 0.996×, i.e. no code-quality regression;
- the hot loops' IR is unchanged.

**A regression I found and fixed:**
- The first allocator gave every 4 MiB buffer its own page-aligned mapping. That made vec
  about 3.5% slower in user time: all streams sat at the same offset modulo the page size.
- Big blocks now come from the arenas with a cache colour, and vec matches HEAD again (CPU
  median 92.5 vs 93.0 ms).
- Before the fix, the shootout geomean was 1.007×.

**Compile time rose** to about 140 ms per kernel (was 105–115 ms on a quieter machine):
- every build compiles the runtime, which grew from 555 to 1,414 lines;
- that is still 2–3× faster than `clever c` or `cleverc` plus clang -O2.

## 6. Caveats

- **The mission's larger goal is not reached by this work.** The goal is 255 / 255 cases plus
  `cleverc`, `clever-sat`, `clever-json`, `clever-sqlite`, `clever-redis`, `clever-browser` and
  `zeclever` compiled with zero LLVM. That depends on Track B producing NatIR for the whole
  language.
- **What this work does deliver:**
  - the backend features those programs need;
  - the runtime;
  - the format and its loader.
- **The frontend was unchanged by this work** (65 / 255). It has grown since: see
  CLEVER_NAT_READY.md, "Differential test suite".
- **Branch relaxation was not exercised by a naturally > 1 MiB function.** The register
  allocator's interference matrix makes a single function that large impractical to test.
  - Tested: the relaxed code path (forced, on every bridge test) and the range check that
    triggers it.
  - Not tested: the trigger firing on its own.
- **Accuracy limits:**
  - sin / cos have no Payne–Hanek reduction, so accuracy degrades beyond |x| ≈ 2^20·π/2;
  - pow with a non-integer exponent is `exp(y·log x)`.
- **The allocator** is single-threaded (there are no threads yet) and needs the size at free
  time.
- **System calls** take at most 6 arguments.
- **No stack-overflow detection.**
- **`system()` on macOS** uses the raw `fork` syscall and detects the child with `getpid`,
  because the raw call does not report it in `x0`.
- **x86-64** is verified in an amd64 container under Rosetta, not on x86 hardware, and is not
  benchmarked.
- **`ret %a, %b` placement.** The frontend's two-register return form puts `%b` in integer
  result register 1, even when `%a` is a float. The text format assigns results by class
  instead (section 5.3 of the format). The frontend never produces the mixed case, and parsed
  text always uses the by-class rule.
- **The alias model is a contract.** Producers must guarantee Clever's no-aliasing rules for
  pointer parameters, or mark functions `mayalias`.
