# Signed int8 matrix tile receipts

> **Port to 0.5 (2026-12-25, `feat/05-simd-sme2-i8mm`, base `76c1fc6c`).** The text below is the
> original record on the older base. Measured again after the port, on an M5 Max, macOS 27.4,
> Apple Clang 21.0.0, load average 6 to 18: `tests/hw/i8mm.py` passes on all seven paths with the
> same two output hashes. `bash bench/i8mm/run.sh 15`, SMMLA against SDOT: 256³ 0.483 / 0.577 ms
> (1.195×), 1024³ 24.441 / 29.770 ms (1.218×), register compute 2.777 / 2.779 ms (a tie).

Date: 2026-12-01. Branch: `feat/simd-i8mm-smmla`. Base: `b03bf0fc`.
Host: Apple M5 Max, arm64 Darwin 27.3.0, Apple Clang 21.0.0
(`clang-2100.3.34.2`), Lean 4.34.0. `hw.optional.arm.FEAT_I8MM = 1`.

## API and implementation

```clever
smmlaI8(acc: Vec<U32, 4>, a: Vec<U8, 16>, b: Vec<U8, 16>): Vec<U32, 4>
sdotI8(acc: Vec<U32, 4>, a: Vec<U8, 16>, b: Vec<U8, 16>): Vec<U32, 4>
```

**API adjustment from the task's notation:** this compiler deliberately has unsigned
vector carriers; `Vec<I8,16>` and `Vec<I32,4>` are unsupported. These functions follow
the existing `sar`/`mulHiDbl` convention: bytes and words carry two's-complement bits,
and the operation determines signedness. This change does not introduce signed vector
types or silently alias them to unsigned vectors. Byte `128` means `-128`; accumulator
word `0x80000000` means `-2147483648`. The normal typechecker rejects incorrect vector
shapes, widths and arity (`Clever/Tests/Hw.lean`).

For `smmlaI8`, `a` contains two consecutive eight-byte rows, and `b` contains two
consecutive eight-byte **columns** of B. For `r,c` in `0..1`:

```
result[2*r+c] = (acc[2*r+c] + sum(k=0..7, signed(a[8*r+k])*signed(b[8*c+k]))) mod 2^32
```

`sdotI8` supplies the actual SDOT baseline: four independent signed four-byte dots.
Both operations are pure, total, safe Clever functions marked `@noabort(strict)`.
There are **zero `unsafe` blocks** in the new Clever sources.

The architecture is the existing `@hw` pattern:

- `Clever/Prelude/hw.clvr` is the executable reference for the interpreter, Lean model,
  JS and both Wasm routes. The small unrolled reference sign-extends a byte with
  `(byte ^ 128).toU32() -% 128`, then uses unsigned wrapping products and sums. Thus
  `-128 * -128` is exactly `16384` and accumulator overflow never traps or invokes C UB.
- `Clever/Prim/Hw.lean` supplies `vmmlaq_s32` under
  `defined(__ARM_FEATURE_MATMUL_INT8) && !defined(CLEVER_NO_HW)`. Otherwise C compiles
  the same reference body. `sdotI8` similarly uses `vdotq_s32` under DOTPROD.
- `Clever/Driver.lean` bumps the existing embedded-prelude revision so Lake rebuilds
  the `include_str` dependency. There are no new Flow instructions, backend-specific
  semantic implementations, proof rules or kernel changes.

The instruction mapping agrees with the
[Arm ACLE Neon reference](https://arm-software.github.io/acle/neon_intrinsics/advsimd.html#matrix-multiply).
As for existing hardware intrinsics, instruction/reference equivalence is a tested
backend assumption and appears automatically in `clever trust`; it is not a new Lean axiom.
CUDA device execution is outside the existing GPU profile: `Flow/GpuKernel.lean`
rejects CPU `@hw` intrinsics and all `Vec` values before device emission. This change
preserves that diagnostic; no CUDA device execution is claimed on this Mac.

## Differential verification

Run from the checkout root:

```sh
export PATH="/usr/bin:/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
lake build clever
/opt/homebrew/bin/python3 tests/hw/i8mm.py
```

**PASS: 10,000 identical records for each intrinsic** on all seven execution paths:

| Execution path | Build / route | Result |
|---|---|---|
| C hardware | `clang -O3 -mcpu=native` | exact oracle match |
| C without I8MM | `clang -O3 -mcpu=native+noi8mm` | exact oracle match |
| C reference | `clang -O3 -DCLEVER_NO_HW` | exact oracle match |
| Interpreter | `clever run --calls` | exact oracle match |
| Wasm LLVM | `clever wasm`, Node | exact oracle match |
| Wasm direct | `clever wasm --direct`, Node | exact oracle match |
| JS | `clever js`, Node | exact oracle match |

Apple Clang rejects the requested spelling `-mno-i8mm` as an unknown argument.
Its supported equivalent `-mcpu=native+noi8mm` removes
`__ARM_FEATURE_MATMUL_INT8` while retaining `__ARM_FEATURE_DOTPROD`.
The verifier requires SMMLA in the native binary and its absence from both fallback
binaries; this prevents accidentally comparing two hardware arms.

The independent Python model uses signed, unbounded integer products and sums, reducing
only the final result modulo `2^32`. The corpus includes 20 signed extrema/overflow
combinations, an asymmetric lane-order case, all 256 input-lane basis pairs, and
9,723 random matrices from seed `0x18aa`. Every accumulator byte is randomized too.
All results match byte for byte, with these SHA-256 hashes of the 160,000 output bytes:

```
smmlaI8 11261b1c6eb651c399f2eeebfd00283d3c9efe0ba69838519452dafce7f01dee
sdotI8  160201d7d6df162738a0cdd600bcf20206b247f60c608056233d01722938b91d
```

Additional checks:

- `tools/difftest.py --targets interp,c,wasm,js,lean,interp-spec --no-cache --jobs 6 simd_i8mm`:
  **96/96 calls on each of six targets**, all passing. The committed `.expect` is
  generated independently in `tests/models/expects/vector.py`.
- `tests/hw/i8mm.py -n 320`: all seven paths pass, including every basis pair. This
  bounded version is included in the fast tier's hardware-intrinsics section.
- The portable C body also passes all 10,000 records for both operations under
  `-fsanitize=address,undefined -fno-sanitize-recover=all`; outputs equal native C.

Generated data, C, binaries and disassemblies are under ignored `out/i8mm/`.

## Real instruction proof

```sh
.lake/build/bin/clever c tests/cases/simd_i8mm.clvr --freestanding --require-noabort -o out/i8mm/tile-freestanding.c
clang -std=c11 -O3 -mcpu=native -ffreestanding -Wall -Wextra -Werror -c out/i8mm/tile-freestanding.c -o out/i8mm/tile.o
xcrun llvm-objdump -d --triple=aarch64-unknown-linux-gnu --mattr=+i8mm,+dotprod out/i8mm/tile.o
```

The tile's complete body is five instructions:

```asm
ldp    q0, q1, [x1]
ldr    q2, [x1, #0x20]
smmla  v0.4s, v1.16b, v2.16b    // encoding 4e82a420
str    q0, [x0]
ret
```

This is the real SMMLA `.4s` instruction (`smmla.4s v0, v1, v2` in Apple's arrangement
syntax), with no call, branch or trap. The explicit disassembly triple selects GNU
operand syntax because this Xcode version's Apple printer drops SMMLA's operands.
`tests/asm/smmla_hw.toml` pins exactly one SMMLA with no calls or conditional branches;
`tools/check_asm.py smmla_hw` passes. The native executable also executes SMMLA during
every 10,000-record differential run.

## Safe GEMM and compute measurements

```sh
bash bench/i8mm/run.sh 15
```

`bench/i8mm/gemm.clvr` performs the entire GEMM in safe Clever. The C driver allocates
and packs deterministic full-range signed int8 matrices before timing, and checks
**every output** against an independent scalar GEMM. Both implementations use identical
packed inputs, 2×2 output tiles, and K blocks of eight. SMMLA uses one instruction per
block; SDOT uses two real signed `sdotI8` calls and the required lane shuffles. Zipped
`chunksExact(16)` views avoid checks in the compute loop.

Best wall time and fewest retired instructions of 15 alternating trials, after one
warmup each; one thread, `clang -O3 -mcpu=native`, user-interactive QoS requested.
GOPS counts a multiply and an add as two operations (`2*N^3/time`). Instruction counts
are `proc_pid_rusage(...RUSAGE_INFO_V4).ri_instructions` deltas around each kernel,
including the small measurement overhead; time and instruction minima are independent.

| Workload | SMMLA ms | SMMLA GOPS | SMMLA retired | SDOT ms | SDOT GOPS | SDOT retired | Speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| 256³ GEMM | 0.358 | 93.727 | 3,040,798 | 0.580 | 57.852 | 5,662,238 | 1.620× |
| 1024³ GEMM | 42.939 | 50.012 | 174,413,285 | 51.810 | 41.449 | 342,201,804 | 1.207× |
| Register compute, 1.024 Gops | 5.235 | 195.606 | 20,007,196 | 5.235 | 195.606 | 36,007,200 | 1.000× |

The compute row keeps eight independent accumulators in registers for 2,000,000 rounds,
checks all 32 final lanes against a scalar oracle (including wraparound), and contains
eight SMMLA versus sixteen SDOT instructions per round. Both compute exports are also
`@noabort(strict)`. These instruction counts were checked in the disassembled binary.

**The requested ~2× raw wall-clock throughput is not established on this host.** SMMLA
does twice the MACs per instruction, and the larger GEMM retires about half as many
instructions, but the measured raw compute time is tied. An earlier 15-trial run measured
1.196× / 1.228× for the two GEMMs (0.480/0.574 ms and 46.239/56.775 ms), with raw compute
again tied (4.886/4.885 ms). The machine was shared: load averages exceeded 50 during
verification and were about 19 for the repeat shown in the table. QoS does not pin a
core. These are observed measurements, not a universal M2–M5 speed claim.
Packing and allocation are excluded; this is a simple packed microbenchmark, not a
cache-blocked production LLM kernel.

## Soundness, totality and regression checks

- `lake build clever`: PASS (490 jobs; existing linter warnings only).
- `lake env lean Clever/Tests/Hw.lean`: PASS, including table/prelude consistency,
  type/arity rejection, zero optimized reference trap sites, and secret-input
  constant-time checks and their existing negative mutants.
- C, LLVM Wasm and direct Wasm builds of `tests/cases/simd_i8mm.clvr` with
  `--require-noabort`: PASS. `clever checks ... --target c --json` and
  `--target wasm --json` both return `[]` (zero traps).
- Freestanding C for the tile: PASS, with `-Wall -Wextra -Werror`.
- `tests/kernel/axiom_sweep.lean`, after importing every module discovered under
  `Clever/Kernel/`: **3,735 theorems in 42 kernel modules, 0 beyond
  propext/Classical.choice/Quot.sound**. No kernel source changed; no `sorry`, `admit`,
  `native_decide`, `trustCompiler` or axiom declarations were added.
- `clever fmt --check` for the new Clever files, generated-expect consistency, and
  `git diff --check`: PASS.
- `tests/run.sh --tier fast --jobs 6`: **PASS, exit 0**, 952/952 differential programs
  on interpreter/C/Wasm/JS and 42/42 sections, including the new I8MM check. The fast
  tier normally skips 24 full-tier sections. Wall time was 716 seconds (715.3 seconds
  in the section runner), exceeding the suite's advisory 300-second budget on this
  shared host; the budget notice does not change its successful exit status. No checks
  were disabled or relaxed.

The system `/usr/bin/python3` is 3.9 and lacks this suite's `tomllib`; Homebrew Python
was selected through an exported Bash function while keeping `/usr/bin` first in PATH:

```sh
export PATH="/usr/bin:/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
bash -c 'python3() { /opt/homebrew/bin/python3 "$@"; }; export -f python3; tests/run.sh --tier fast --jobs 6'
```

No push was performed.
