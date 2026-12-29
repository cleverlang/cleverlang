# Safe signed-byte SME GEMM receipts

> **Port to 0.5 (2026-12-25, `feat/05-simd-sme2-i8mm`, base `76c1fc6c`).** The text below is the
> original record on the older base. Measured again after the port, on an M5 Max, macOS 27.4,
> Apple Clang 21.0.0, load average 6 to 18: `tests/hw/sme2.py --sanitize` passes on all eight
> paths with the same output hash. `bash bench/sme2/run.sh 15`, SME / SMMLA / SDOT: 256³ 0.081 /
> 0.357 / 0.580 ms, 1024³ 1.399 / 24.629 / 29.932 ms. SME is 4.407× and 17.605× as fast as SMMLA.
> The 256³ SME time is about twice the original one (0.044 ms); the 1024³ time is about the same.

Measured on 2026-12-01 on branch `feat/simd-sme2-matmul` from base `054a1c26`.
The host is an Apple M5 Max running arm64 Darwin 27.3.0 with Apple Clang 21.0.0
(`clang-2100.3.34.2`). `FEAT_SME`, `FEAT_SME2`, `FEAT_SME2p1`, and
`FEAT_SME_F16F16` all report 1. An ACLE `svcntsb()` probe reports a 64-byte
streaming vector length.

## Safe API and exact semantics

```clever
@noabort(strict)
@hw("smeGemmI8")
fun smeGemmI8(out: &mut Array<U32, 256>, lhs: &Bytes, rhs: &Bytes)
```

The interface writes a **fixed 16×16 tile**. Unsigned bytes and words carry signed
two's-complement bits, as in `smmlaI8` and `sdotI8`. For
`P = lhs.len / 64 = rhs.len / 64`, it overwrites all 256 row-major output words.

```
out[16*r+c] = sum(q=0..P-1, t=0..3,
  signed8(lhs[64*q+4*r+t]) * signed8(rhs[64*q+4*c+t])) mod 2^32
```

Each 64-byte panel contains four reduction bytes for each of sixteen rows (lhs)
or columns (rhs). Ignore incomplete trailing panels. If complete-panel counts
mismatch, overwrite the output with zeros. Empty inputs also produce zeros. No
invalid-length path traps. Zero-pad edge rows, columns and K when packing a matrix.
The operation allocates nothing and exposes no raw pointers or `unsafe` blocks.

`bench/sme2/gemm.clvr` supplies a fully safe, `@noabort(strict)` rectangular adapter.

```clever
packedGemm(m: U64, n: U64, k: U64,
  out: &mut Slice<U32>, lhs: &Bytes, rhs: &Bytes): Bool
```

It consumes `ceil(M/16)` lhs panels and `ceil(N/16)` rhs panels, each of
`ceil(K/4)*64` bytes, and writes ordinary row-major M×N output. Padded values must
be zero. Dimensions above 1,048,576 or undersized slices return false without
writing. Valid zero dimensions and K=0 are supported. Trailing output elements
stay unchanged. Its explicit sub-borrow guards make every index total, without
extending or bypassing the compiler's existing analyses. `smeGemm` is its square
benchmark adapter. Both the public tile and these examples contain **zero unsafe
blocks**. The entire measured GEMM orchestration is safe Clever.

The new intrinsic uses the existing compiler paths.

- `Clever/Prelude/hw.clvr` is the single executable reference body for the
  interpreter, Lean model, JS, LLVM Wasm and direct Wasm. No new IR operation,
  kernel rule or separate portable semantic implementation was added.
- `Clever/Prim/Hw.lean` selects the hardware arm under
  `defined(__ARM_FEATURE_SME) && !defined(CLEVER_NO_HW)`.
- `runtime/clever_sme.h` contains the compiler-managed streaming/ZA implementation,
  embedded into generated C by the ordinary and split-unit emitters. It is also
  included in `clever runtime DIR`. No external include path is needed to compile
  emitted C. Reference fallback remains available on other CPUs and under
  `-DCLEVER_NO_HW`.
- The helper uses `svcntsw()` and predication to subdivide the fixed API tile on
  other streaming vector lengths. This host's 512-bit SVL performs 16×16×4 = 1,024
  signed-byte MACs per SMOPA. Other SVLs were not physically tested.
- **SMOPA is an SME instruction.** The implementation requires SME on the
  SME2-capable host. Clang exposes the operation as `svmopa_za32_s8_m`.
- `clever trust` reports one intrinsic assumption and zero remaining trap sites.
  The differential tests check the assumption that hardware computes the same
  result as the safe reference body.

The ACLE streaming and ZA contracts follow the
[Arm ACLE specification](https://arm-software.github.io/acle/main/acle.html)
and [Clang SME attributes](https://clang.llvm.org/docs/AttributeReference.html#arm-locally-streaming).

## Clang probe: compile, execute, disassemble

```sh
export PATH="/usr/bin:/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
bash bench/sme2/probe.sh
```

All three flags **compile and execute** both signed int8 SMOPA and float32 FMOPA
using `<arm_sme.h>`, `__arm_new("za")` and `__arm_locally_streaming`.

| Flags | 256³ raw int8 ms | GOPS | 1024³ raw int8 ms | GOPS |
|---|---:|---:|---:|---:|
| `-march=armv8.6-a+sme2` | 0.043 | 780.336 | 1.582 | 1,357.449 |
| `-mcpu=apple-m5` | 0.042 | 798.915 | 2.301 | 933.283 |
| `-mcpu=native` | 0.027 | 1,242.757 | 1.651 | 1,300.717 |

These first sanity-probe observations use the best of eight raw tile-loop trials,
prepacked all-one/all-two inputs, a 256-word scratch output reused for each tile,
and correctness checks of the resulting tile. The full GEMM benchmark below
writes and checks every N² output. The float probe checks exactly representable
all-one/all-two sums.

The float work ends at the hardware probe. Adding `smeGemmF32` would require
defining fused rounding, NaNs, and signed zeros consistently across backends.

## Differential verification

```sh
lake build clever
/opt/homebrew/bin/python3 tests/hw/sme2.py -n 32 --sanitize
```

**PASS: 140 tiles and 46 rectangular/invalid matrix calls, all 49,043 output words
bit-identical to an independent Python signed-integer GEMM oracle.**

| Execution path | Selection | Result |
|---|---|---|
| C hardware | `clang -O3 -mcpu=native` | exact match |
| C reference | `clang -O3 -DCLEVER_NO_HW` | exact match |
| Interpreter | `clever run --calls` | exact match |
| LLVM Wasm | `clever wasm`, Node | exact match |
| Direct Wasm | `clever wasm --direct`, Node | exact match |
| JS | `clever js`, Node | exact match |
| Additional C without SME | `-mcpu=native+nosme` | exact match |
| Additional sanitized C reference | ASan + UBSan, no recovery | exact match |

The oracle uses unbounded signed products and sums, reducing only the final word.
Cases include `-128*-128`, negative sums, every row/column/reduction position in
asymmetric basis tests, random full-range bytes (seed `0x5ae2`), empty and incomplete
panels, unequal input counts, 1×1, K=0, 3×5×7, 17×19×5, 31×3×9, 2×33×17, and random
rectangular dimensions crossing both tile boundaries. It independently checks
packing against ordinary row-major GEMM, then executes the safe rectangular
adapter on all targets. Invalid dimensions and each undersized buffer return false
with unchanged output. The suite also checks sentinel words past valid output.
Every fixed tile starts with `0xdeadbeef`, so an omitted operation cannot pass.
All native C differential outputs deliberately start one byte past their allocation
to exercise the generated byte-buffer ABI without assuming word alignment. The
SME helper uses byte addresses for its output stores.
These bounded six-target cases do not exhaust the full 32-bit overflow domain.

SHA-256 of the little-endian output words, excluding return flags:

```
c9a16331bc785014055aac38895cbd98cd41e39ae88b2011e187ead4f7225172
```

The fast tier runs the same verifier with four additional random matrices.
Generated sources, binaries, results and disassemblies are under ignored
`out/sme2/`. The verifier compiles C, LLVM Wasm and direct Wasm with
`--require-noabort`. JS uses the same checked reference body.

## Real instructions and standalone C

```sh
.lake/build/bin/clever c tests/hw/sme2.clvr --freestanding --require-noabort -o out/sme2/freestanding.c
clang -std=c11 -O3 -mcpu=native -ffreestanding -Wall -Wextra -Werror -c out/sme2/freestanding.c -o out/sme2/freestanding.o
xcrun llvm-objdump -d --triple=aarch64-unknown-linux-gnu --mattr=+sme2 out/sme2/freestanding.o
/opt/homebrew/bin/python3 tools/check_asm.py sme2_hw
```

The object disassembly shows both streaming and ZA transitions around SMOPA.

```asm
smstart sm
smstart za
...
smopa za0.s, p0/m, p1/m, z0.b, z1.b
...
smstop za
smstop sm
```

The assembly expectation pins at least one SMOPA and both streaming/ZA transitions.
The differential verifier additionally requires `smopa za0.s`, SMSTART and SMSTOP
in the native executable and their absence from **both** fallback executables.
Compiler-managed ZA ABI support can call preservation helpers outside the compute
loop.

Freestanding C compiles cleanly with `-Wall -Wextra -Werror` for native SME,
`CLEVER_NO_HW`, and cross-compiled x86_64 fallback. A split-unit release executable
also executes the intrinsic and prints the independently known first and last
words `65536` / `65536` for four `-128*-128` terms. Its disassembly contains the
streaming SMOPA region. The generated Lean model also typechecks.

## Full safe GEMM benchmark

```sh
bash bench/sme2/run.sh 15
```

| GEMM | Kernel | Wall ms | GOPS | Retired instructions |
|---|---|---:|---:|---:|
| 256³ | SDOT | 0.309 | 108.590 | 5,662,290 |
| 256³ | SMMLA | 0.191 | 175.678 | 3,040,850 |
| 256³ | SME | **0.044** | **762.601** | **366,941** |
| 1024³ | SDOT | 31.203 | 68.823 | 342,167,356 |
| 1024³ | SMMLA | 26.023 | 82.523 | 174,385,594 |
| 1024³ | SME | **1.480** | **1,451.002** | **10,452,340** |

SME is **4.341× / 17.583× faster than SMMLA** and **7.023× / 21.083× faster
than SDOT** for 256³ / 1024³ respectively. All 65,536 and 1,048,576 outputs
agreed with the independent scalar calculation on every trial.

The three kernels consume the same deterministic full-range signed matrices
(seed `0x18aa`) in their respective packed layouts. The SMMLA and SDOT baselines
come from `bench/i8mm/gemm.clvr`. SME runs the public intrinsic through the safe
rectangular adapter above. Each trial poisons the output before
timing and checks every output against independent scalar GEMM afterwards.
Packing, allocation, poisoning and the scalar oracle are excluded from timing.
SME output copies and explicit safety guards are included.

Time is `CLOCK_MONOTONIC` wall time. Retired instruction counts use
`proc_pid_rusage(...RUSAGE_INFO_V4).ri_instructions` deltas around each kernel,
including measurement overhead. The table reports independent minima for time and
instructions over 15 rotating trials after one warmup per kernel.
GOPS = `2*N^3 / seconds / 1e9`. One thread requests user-interactive QoS, which
provides no core affinity. The shared machine's load varied across runs. The
comparison covers the three Clever kernels listed in the table.

## Soundness and regression checks

- `lake build clever` passed.
- `Clever/Tests/Hw.lean` passed. All intrinsic/reference names agree and every optimized
  reference has zero trap sites. All-value-secret constant-time checks remain
  enabled, including a new SME secret-branch mutant. Wrong output shape, input
  element type and arity are rejected normally.
- `clever checks` returned `[]` for both the tile and rectangular adapter on C and Wasm.
  Their native, LLVM Wasm and direct Wasm strict compilations pass.
- `tests/kernel/axiom_sweep.lean` passed after importing every file under
  `Clever/Kernel/`. The sweep covered **3,735 theorems in 42 modules** and found
  only `propext`, `Classical.choice`, and `Quot.sound` dependencies.
- Clever formatting, Python syntax, shell syntax, generated expectation consistency,
  runtime-export consistency, and `git diff --check` all passed.
- `tests/run.sh --tier fast --jobs 6` exited 0. **952/952 differential programs**
  passed on the interpreter, C, Wasm and JS, and **42/42 fast-tier sections**
  passed. The JS section also passed **154/154** on `interp-w32`. The fast
  tier excludes 24 full-tier sections by design. This run took 1,457 seconds on
  the shared host and exceeded the suite's 300-second advisory budget.

The system Python is 3.9. The invocation uses Homebrew Python for `tomllib`
and puts `/usr/bin` before the Lean toolchain binaries.

```sh
export PATH="/usr/bin:/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
bash -c 'python3() { /opt/homebrew/bin/python3 "$@"; }; export -f python3; tests/run.sh --tier fast --jobs 6'
```
