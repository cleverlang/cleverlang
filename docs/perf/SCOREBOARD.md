# Scoreboard: Clever's crypto against itself and the state of the art

`bench/scoreboard.py` times every crypto workload Clever has, one thread, on the macOS host,
for Clever at one or more checkouts and, with `--competitors`, for the fastest configuration
of the state of the art. It runs once per batch of merges, for the rows the batch affected
(SPEC-v3 §0.3 rule 8), and this file's tables are updated from that run; no benchmark gates
a single merge.

```sh
python3 bench/scoreboard.py --check                       # every row names an existing export (tests/run.sh)
python3 bench/scoreboard.py --rows 'sha3*,mlkem*' --competitors \
    --checkout before=DIR                                 # per batch: affected rows, vs Rust
python3 bench/scoreboard.py --competitors \
    --checkout pre-w1=DIR1 --checkout pre-w2=DIR2         # the full table
```

Protocol: a fresh process per sample, the order alternating and reversed every other round,
15 rounds, medians, the median of paired ratios, rounds won, the load average at the start
and end. A ratio within 5% of 1 is a tie; `REGRESSION` needs a paired median above 1.05 and
at least two thirds of the rounds lost.

Raw data: the quiet run below is `out/scoreboard/quiet.json` / `quiet.md` and `out/quiet/` of
the main checkout; the 2026-11-11 runs are `full2.json` (the table) and `bisect.json` (the
bisection) of the `scoreboard` worktree (none committed). Raw result JSON is not committed;
only the summary tables are.

## Quiet run (2026-11-13)

Main at **46b599a**, Apple M5 Max (6 P + 12 E cores), macOS 27.3, Apple clang 21.0.0, Clever
C at `-O3 -mcpu=native`. Every agent stream paused; the only other load was the user's
desktop applications. One session under the host benchmark lock; each benchmark started only
when the 1-minute load average was below 6. Load (1 / 5 / 15 min) at the start and end of
each run:

| Run | Start | End |
|---|---|---|
| `python3 bench/scoreboard.py --competitors --rounds 15` (all 37 rows) | 5.93 / 11.74 / 14.49 | 4.72 / 9.02 / 12.95 (per row 4.4-5.2) |
| `bench/forkjoin/run.sh 7` | 4.72 / 9.02 / 12.95 | 5.40 / 8.53 / 12.57 |
| `bench/tasks/run.sh` (best of 5) | 5.40 / 8.53 / 12.57 | 5.19 / 8.38 / 12.46 |
| `bench/gpu/run.sh` (n-body, 16,384 bodies) | 5.19 / 8.38 / 12.46 (first, cold); 3.82-4.00 (three reruns, best of 7) | 5.49 / 8.39 / 12.44 |
| `bench/gpu/kernels/run_reduce.sh` (2^24 `U64`, medians of 9), two runs | 5.49 / 8.39 / 12.44; 3.84 / 5.67 / 10.15 | the same |
| compile time, `clever c` over `lib/crypto` | 5.49 / 8.39 / 12.44 | 4.09 / 5.98 / 10.47 |

These numbers supersede the provisional 2026-11-11 table (taken at load 7-52), which is
removed. The self-comparison of 2026-11-11 below was not re-run.

### Clever against the state of the art

Medians of 15 rounds; ratio = the median of paired ratios Clever / competitor (below 1:
Clever faster), with the rounds Clever won. Within 5% of 1 is a tie.

| Row | Clever | Competitor | Competitor time | Ratio | Clever won | Verdict |
|---|---:|---|---:|---:|---:|---|
| SHA-256, 64 B | 50.49 ns | Rust `sha2` hw / OpenSSL EVP | 47.45 / 50.95 ns | 1.063 / 0.994 | 0 / 13 | loss / tie |
| SHA-256, 1 KiB | 355.5 ns | Rust `sha2` hw / OpenSSL EVP | 352.9 / 358.1 ns | 1.007 / 0.997 | 3 / 8 | tie / tie |
| SHA-256, 1 MiB | 334.8 us | Rust `sha2` hw / OpenSSL EVP | 330.9 / 337.3 us | 1.001 / 1.000 | 7 / 8 | tie / tie |
| SHA-512, 64 B | 81.77 ns | Rust `sha2` hw / OpenSSL EVP | 83.30 / 81.44 ns | 0.977 / 1.010 | 15 / 4 | tie / tie |
| SHA-512, 1 KiB | 664.8 ns | Rust `sha2` hw / OpenSSL EVP | 647.4 / 657.2 ns | 1.035 / 1.019 | 1 / 1 | tie / tie |
| SHA-512, 1 MiB | 624.5 us | Rust `sha2` hw / OpenSSL EVP | 596.9 / 608.7 us | 1.058 / 1.038 | 0 / 1 | loss / tie |
| BLAKE2b-512, 64 B | 89.93 ns | `blake2b_simd` | 86.48 ns | 1.046 | 0 | tie (at the edge) |
| BLAKE2b-512, 1 KiB | 696.6 ns | `blake2b_simd` | 661.3 ns | 1.035 | 2 | tie |
| BLAKE2b-512, 1 MiB | 677.9 us | `blake2b_simd` | 656.8 us | 1.028 | 0 | tie |
| SHA3-256, 64 B | 123.9 ns | Rust `sha3` (`asm`) | 136.9 ns | 0.905 | 15 | **win** |
| SHA3-256, 1 KiB | 1,001 ns | Rust `sha3` (`asm`) | 1,026 ns | 0.974 | 15 | tie |
| SHA3-256, 1 MiB | 974.3 us | Rust `sha3` (`asm`) | 989.5 us | 0.978 | 14 | tie |
| X25519 | 12.56 us | dalek / AWS-LC `_alt` | 18.88 / 11.75 us | 0.666 / 1.067 | 15 / 1 | **win** / loss |
| Ed25519 verify | 19.00 us | dalek / AWS-LC `_alt` | 21.58 / 19.49 us | 0.870 / 0.979 | 15 / 14 | **win** / tie |
| ChaCha20-Poly1305 seal, 64 B / 1 KiB / 1 MiB | 131.6 ns / 717.6 ns / 350.7 us | none yet | | | | |
| ML-KEM-768 keygen | 6.59 us | `libcrux-ml-kem` 0.0.11, NEON | 10.07 us | 0.659 | 15 | **win** |
| ML-KEM-768 encaps | 7.51 us | `libcrux-ml-kem` 0.0.11, NEON | 8.42 us | 0.894 | 15 | **win** |
| ML-KEM-768 decaps | 8.32 us | `libcrux-ml-kem` 0.0.11, NEON | 8.98 us | 0.925 | 15 | **win** |
| Poseidon2, canonical (2026-11-18, main → proof branch) | 2,340.00 → 2,333.89 ns | Plonky3 `p3-goldilocks` 0.8.0 | 705.56 ns | 3.307 | 0 | **loss** |
| Poseidon2, lazy reduction (2026-11-18, main → proof branch) | 589.79 → 590.18 ns | Plonky3 `p3-goldilocks` 0.8.0 | 694.03 ns | 0.851 | 15 | **win** |
| Pasta Fp multiply latency | 11.34 ns | Zakura (aarch64 asm) | 11.65 ns | 0.974 | 13 | tie |
| Pasta Fp square latency | 11.16 ns | Zakura | 11.74 ns | 0.950 | 15 | tie (at the edge) |
| Pasta Fp multiply throughput | 7.53 ns | Zakura | 7.43 ns | 1.023 | 3 | tie |
| Pasta Fq multiply latency | 12.02 ns | Zakura | 12.22 ns | 0.968 | 13 | tie |
| Pasta Fq square latency | 10.38 ns | Zakura | 10.89 ns | 0.948 | 15 | win |
| Pasta Fq multiply throughput | 6.98 ns | Zakura | 6.85 ns | 1.029 | 1 | tie |
| Vesta MSM 256, one thread | 623 us | Zakura generic | 838 us | 0.742 | 15 | **win** |
| Vesta MSM 2,048, one thread | 3,792 us | Zakura generic | 4,569 us | 0.833 | 15 | **win** |
| Vesta MSM 16,384, one thread | 24,319 us | Zakura generic | 28,016 us | 0.874 | 15 | **win** |
| Fixed-base MSM 256 | 621 us | Zakura prepared | 717 us | 0.857 | 15 | **win** |
| Fixed-base MSM 2,048 | 4,170 us | Zakura prepared | 4,619 us | 0.904 | 13 | **win** |
| Fixed-base MSM 16,384 | 21,858 us | none | | | | |
| secp256k1 ECDH | 19.79 us | RustCrypto `k256` / AWS-LC | 22.75 / 87.08 us | 0.869 / 0.225 | 15 / 15 | **win** / **win** |
| secp256k1 ECDH (2026-11-22, f2cd19cb → `feat/v01-sweep`) | 38.23 → 23.12 us | RustCrypto `k256` / AWS-LC | 19.38 / 74.89 us | 1.195 / 0.310 | 0 / 15 | loss / **win** |
| secp256k1 ECDH (2026-11-23, `3da3acc6`) | **17.95 us** | RustCrypto `k256` / AWS-LC | 19.73 / 76.14 us | **0.903** / **0.235** | 14 / 15 | **win** / **win** |
| P-256 ECDH | 37.49 us | RustCrypto `p256` / AWS-LC (P-256 asm) | 76.01 / 23.25 us | 0.490 / 1.616 | 15 / 0 | **win** / **loss** |
| P-256 ECDH (2026-11-22, f2cd19cb → `feat/v01-sweep`) | 55.89 → 22.53 us | RustCrypto `p256` / AWS-LC (P-256 asm) | 64.68 / 19.67 us | 0.349 / 1.153 | 15 / 0 | **win** / loss |
| P-256 ECDH (2026-11-23, `3da3acc6`) | **20.29 us** | RustCrypto `p256` / AWS-LC (P-256 asm) | 65.97 / 19.86 us | **0.307** / **1.019** | 15 / 3 | **win** / **tie** |
| BLS12-381 pairing | 394.7 us | `blst` 0.3.16 asm | 314.2 us | 1.276 | 0 | **loss** |
| BLS12-381 pairing (2026-11-22, f2cd19cb → `feat/v01-sweep`) | 296.95 → 262.41 us | `blst` 0.3.16 asm | 290.80 us | 0.902 | 15 | **win** |
| BLS12-381 pairing (2026-11-23, `3da3acc6`) | **262.65 us** | `blst` 0.3.16 asm | 291.63 us | **0.900** | 15 | **win** |

What changed against the provisional table: SHA3-256 (was 1.23-1.29, a loss) and ML-KEM-768
(was 1.52-1.60, a loss) are now a win or tie, after the work that landed since 2026-11-11
(f651092 there, 46b599a here); the Pasta field rows are ties, as docs/perf/SOTA.md measured on
a quiet host; X25519 is 12.56 us as there. The losses that remain: SHA-256 at 64 B and
SHA-512 at 1 MiB against Rust's hardware `sha2` (5.8-6.3%), X25519 against AWS-LC's
assembly (6.7% quiet run; 16.3% below), canonical Poseidon2 (3.3x; the lazy form wins).
The 2026-11-22 rows superseded 2026-11-13 (`f2cd19cb` post-`Secret<..>`), and the 2026-11-23
rows (`feat/overnight-compiler-speed`, `3da3acc6`, load 4.5 to 5.2, "Curves, 2026-11-23" below)
supersede them: BLS12-381 pairing beats `blst` (`0.900x`), P-256 closes the gap to AWS-LC
(`1.019x` tie), and secp256k1 beats RustCrypto `k256` (`0.903x`, 14/15) while remaining on
`Secret<..>` coordinates.

### Fork-join against rayon (`bench/forkjoin/run.sh 7`)

Best of 7; 1 thread and 18 threads (`CLEVER_THREADS` / `RAYON_NUM_THREADS`); last column
Clever / rayon at 18 threads (above 1: Clever slower).

| Program | size | cut | Rust side | Clever 1 | Clever 18 | speedup | rayon 1 | rayon 18 | speedup | C/R at 18 |
|---|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| fib | 30 | 0 | fib | 6.24 ms | 0.64 ms | 9.8x | 9.54 ms | 0.65 ms | 14.7x | 0.98 |
| fib | 35 | 0 | fib | 65.21 ms | 6.36 ms | 10.3x | 121.59 ms | 7.09 ms | 17.1x | 0.90 |
| fib | 35 | 22 | fib | 32.14 ms | 1.28 ms | 25.1x | 21.44 ms | 1.11 ms | 19.4x | 1.16 |
| sort | 1,000,000 | 8192 | sort | 69.57 ms | 10.03 ms | 6.9x | 66.49 ms | 11.24 ms | 5.9x | 0.89 |
| sort | 10,000,000 | 16384 | sort | 664.47 ms | 109.64 ms | 6.1x | 632.18 ms | 115.85 ms | 5.5x | 0.95 |
| sort | 10,000,000 | 16384 | `par_sort_unstable` | 652.07 ms | 115.27 ms | 5.7x | 302.61 ms | 30.23 ms | 10.0x | 3.81 |
| tree | 22 | 10 | tree | 4.91 ms | 0.30 ms | 16.5x | 8.89 ms | 0.53 ms | 16.9x | 0.57 |
| tree | 24 | 10 | tree | 19.85 ms | 1.14 ms | 17.4x | 35.77 ms | 1.85 ms | 19.3x | 0.62 |
| tree | 24 | 10 | boxtree | 17.89 ms | 1.11 ms | 16.1x | 43.82 ms | 5.09 ms | 8.6x | 0.22 |
| enumtree | 22 | 10 | boxtree | 8.61 ms | 1.21 ms | 7.1x | 14.34 ms | 1.44 ms | 10.0x | 0.84 |
| enumtree | 24 | 10 | boxtree | 36.79 ms | 4.19 ms | 8.8x | 63.55 ms | 4.44 ms | 14.3x | 0.94 |
| queens | 12 | 3 | queens | 5.35 ms | 0.28 ms | 19.1x | 5.35 ms | 0.41 ms | 13.1x | 0.69 |
| queens | 13 | 3 | queens | 27.83 ms | 1.41 ms | 19.8x | 28.07 ms | 1.65 ms | 17.0x | 0.85 |
| queens | 14 | 3 | queens | 141.35 ms | 8.21 ms | 17.2x | 149.00 ms | 8.64 ms | 17.2x | 0.95 |

At 18 threads Clever is level with or faster than rayon on every row but fib with a
sequential cutoff (1.16) and the comparison against rayon's library sort (3.81: a different
algorithm, as in SPEC-v3 §10.9).

### Suspend tasks against tokio (`bench/tasks/run.sh`)

Best of 5; `sim` is the seeded single-thread scheduler; last column Clever / tokio at 18
threads.

| Program | a | b | c | sim | Clever 1 | Clever 18 | speedup | tokio 1 | tokio 18 | speedup | C/T at 18 |
|---|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| crawl | 20000 | 16 | 2000 | 44.39 ms | 38.84 ms | 32.81 ms | 1.2x | 38.94 ms | 53.54 ms | 0.7x | 0.61 |
| crawl | 20000 | 16 | 200 | 11.86 ms | 6.18 ms | 20.79 ms | 0.3x | 6.30 ms | 17.83 ms | 0.4x | 1.17 |
| pipeline | 20000 | 2000 | 0 | 159.79 ms | 143.94 ms | 40.53 ms | 3.6x | 143.95 ms | 83.69 ms | 1.7x | 0.48 |
| fanout | 2000 | 20000 | 0 | 37.72 ms | 36.13 ms | 2.50 ms | 14.4x | 42.63 ms | 2.50 ms | 17.0x | 1.00 |
| fanout | 20000 | 200 | 0 | 252.86 ms | 4.23 ms | 8.51 ms | 0.5x | 9.25 ms | 11.29 ms | 0.8x | 0.75 |

The one loss is the crawler with ~0.2 us of work a page (1.17), where both runtimes are
slower on 18 threads than on one.

### GPU (Metal)

**n-body** (`bench/gpu/run.sh 16384 7`, all-pairs accelerations of 16,384 bodies, three runs
at load 3.8-4.0):

| Build | Best time | Pairs/ns | Against exact |
|---|---:|---:|---|
| GPU, exact `F32` | 10.47-10.80 ms | 24.9-25.7 | checksum equal to the CPU's |
| GPU, `FastF32` | 2.28-2.32 ms | 115.9-117.7 | up to 20,224 ulps |
| CPU, `clever c`, one core | 201.6-204.3 ms | 1.31-1.33 | checksum equal |

The first run of the session (best of 5, a cold GPU) took 27.2 ms exact and 5.28 ms
`FastF32`; the reruns match SPEC-v3 §5.7's 10.50-10.53 ms and 2.29-2.33 ms.

**Reduction** (`bench/gpu/kernels/run_reduce.sh`, max of 2^24 `U64`, medians of 9, best in
parentheses; all 2^24-element checks equal the C models):

| Run | GPU (process with 1 CPU thread) | CPU `par reduce`, 1 thread | GPU (process with 18) | CPU `par reduce`, 18 threads |
|---|---:|---:|---:|---:|
| 1 (load 5.5) | 1.13 ms (0.96) | 2.11 ms (1.92) | 1.17 ms (0.98) | 0.83 ms (0.69) |
| 2 (load 3.8) | 2.38 ms (2.28) | 1.86 ms (1.82) | 1.86 ms (0.97) | 0.82 ms (0.71) |

On a quiet host the 18-thread CPU reduction beats the GPU (0.82-0.83 ms against 1.17-1.86
ms median; 0.69-0.71 against 0.97-0.98 best). SPEC-v3 §5.4's "the GPU reduction beats the
18-thread CPU (1.1-1.8x)" was measured at load 6.7-16, where the CPU threads were contended;
it does not hold on a quiet host. The GPU's time varies between processes (best 0.96-0.98 ms
in three of the four, 2.28 ms in one).

### Compile time

`clever c` over the 20 programs of `lib/crypto`, without and with translation validation
(`--tv=off` / `--tv=on`), alternating, three runs:

| | `--tv=off` | `--tv=on` | Change |
|---|---:|---:|---:|
| Sum of the per-file means | 32.81 s | 39.06 s | +19.1% |
| Sum of the per-file best | 30.71 s | 36.38 s | +18.5% |

Largest files (mean, off / on): `ecdsa.clv` 10.14 / 12.24 s, `bls12381.clv` 6.36 / 8.03 s,
`montfield.clv` 4.64 / 5.84 s, `vesta.clv` 3.66 / 3.88 s, `ed448.clv` 1.82 / 2.14 s,
`x448.clv` 1.32 / 1.72 s (+29.7%, the largest increase); every other file is under 0.6 s.
The validator's cost is within SPEC-v3 §6.12.7's budget of +20% (measured there as +18%,
26.0 against 30.8 s at load below 3; the absolute times here are higher at load 4-5.5).

## Clever against itself: one regression since wave 1 (2026-11-11, provisional, not re-run)

Against the start of wave 1 (`pre-w1`, parent of 71eaa66) and of wave 2 (`pre-w2`, parent of
d6aa818), current main (f651092) is the same or faster on every row except two:

| Row | now / pre-w1 | now / pre-w2 |
|---|---:|---:|
| SHA3-256 64 B / 1 KiB / 1 MiB | 1.10 / 1.15 / 1.10 | 0.97 / 0.97 / 1.00 |
| ML-KEM-768 keygen / encaps / decaps | 1.09 / 1.10 / 1.06 | 0.99 / 1.02 / 1.04 |

so the regression is in wave 1, not waves 2 or 3. Bisection (`bisect.json`, load 6-11, 15
rounds) puts it at **37aa90b** (`sched: keep the input order unless an item would stall`):

| Row | now / f796b09 (parent) | now / 37aa90b | now / `--opt-off sched` |
|---|---:|---:|---:|
| SHA3-256 64 B / 1 KiB / 1 MiB | 1.19 / 1.18 / 1.17 | 0.99 / 1.00 / 1.00 | 0.99 / 0.99 / 0.98 |
| ML-KEM-768 keygen / encaps / decaps | 1.21 / 1.11 / 1.12 | 1.07 / 0.97 / 0.99 | 1.09 / 0.99 / 0.99 |
| X25519 | 0.94 | 1.01 | 0.87 |
| Fq multiply throughput | 0.91 | 1.00 | 1.00 |
| Vesta MSM 2,048 | 0.94 | 1.00 | 0.90 |

The same commit made X25519, the Pasta throughput kernel and the MSM 6-10% faster.
**Open question for the Sched owner:** turning the pass off on current main
(`--opt-off sched`) does *not* bring SHA3 and ML-KEM back to f796b09's speed, so the cost is
not only the new ordering: something else in 37aa90b (or the code shape it produces with the
pass off) is involved. Not fixed here.

## std: JSON, hashing, SCALE (2026-11-17, one thread; rerun after the review fixes)

Host lock held; competitors at `-C target-cpu=native`, fat LTO; JSON rerun at load
9.7-19.5, hashers at load 5.0-5.8 (raw rows not committed); method and the full tables in SPEC-v3 §17.5 (JSON), §17.11
(hashers), §3.6 (SCALE). After the review both sides of the hash bench see their keys
plainly (the Rust loops had `black_box` per key) and both sides of the JSON bench use one
estimator.

| Row | Clever | Competitor | Ratio | Verdict |
|---|---:|---|---:|---|
| typed JSON encode, 10,000 records | 1.02 ms | serde_json / sonic-rs 1.20 / 0.976 ms | 0.85 / 1.05 | **win** / tie |
| typed JSON decode, 10,000 records | 1.68 ms | serde_json / sonic-rs 3.16 / 2.45 ms | 0.53 / 0.68 | not like-for-like: Clever's decoder accepts canonical text only (no whitespace, fixed key order); serde and sonic-rs decode general JSON |
| JsonValue parse twitter / canada / citm (2026-11-18, `perf/json-arena`, load 9.8-11.6; superseded by `perf/json-2` `0976c0da`, SPEC-v3 §17.5) | 0.426 / 1.689 / 0.934 ms | serde_json `from_slice` 0.990 / 3.725 / 1.788 ms | 0.43 / 0.45 / 0.52 (were 1.05 / 1.59 / 1.29 in the same run; `perf/json-2`: **0.18 / 0.44 / 0.24**) | **win** |
| JsonValue stringify twitter / canada / citm (same runs) | 0.078 / 1.472 / 0.183 ms | serde_json `to_vec` 0.239 / 1.379 / 0.285 ms | 0.33 / 1.07 / 0.64 (`perf/json-2`: **0.37 / 0.86 / 0.71**) | **win** / **win** (`perf/json-2`) |
| JsonValue parse twitter / canada / citm (same runs) | | sonic-rs 0.272 / 1.522 / 0.625 ms (`perf/json-2`: 0.405 / 1.873 / 0.776 ms at load 103-121) | 1.57 / 1.11 / 1.49 (`perf/json-2`: **0.75** / 1.09 / **0.84**; load 38-48: **0.74** / 1.11 / **0.88**) | **win** / loss (canada) / **win** (`perf/json-2`; external `simdjson-data` not bundled locally) |
| JsonValue stringify twitter / canada / citm (same runs) | | sonic-rs 0.132 / 1.430 / 0.271 ms (`perf/json-2`: 0.189 / 1.491 / 0.405 ms) | 0.59 / 1.03 / 0.68 (`perf/json-2`: **0.60 / 0.84 / 0.59**) | **win** |
| FoldHasher, 4-16 B, 1-4 KiB, `u64` | 0.21-58.3 ns | foldhash 0.2 fast (FixedState and RandomState) | 0.95-1.06 | tie |
| FoldHasher, 32-256 B | 1.67-4.94 ns | foldhash 0.2 fast | 1.06-1.10 | loss |
| SipHash-1-3, 4-64 B | 4.15-12.2 ns | siphasher 1 (std DefaultHasher) | 1.19-1.53 (0.88-1.02) | loss (tie or win vs std) |
| SipHash-1-3, 256 B-4 KiB | 43-725 ns | siphasher 1 | 1.09 | loss |
| SCALE encode / decode, 10,000 transactions | 217 / 506 us | parity-scale-codec 3.7.5 | 1.22 / 1.06 | loss / loss (at the edge) |

## Not covered yet

In `bench/scoreboard.py`: the threaded MSMs, SHAKE, SHA3-512, the JS and wasm targets
(docs/perf/JS.md has the JS numbers), and competitors for the ChaCha20-Poly1305 seal and the
fixed-base MSM at 16,384 terms. Of the Metal kernels only n-body and the reduction are timed
above (not the GPU Poseidon2 or MSM bucket sums of `bench/gpu/kernels`).

## Collections (`vec` rows, 2026-11-17)

The nine `vec` rows of `bench/scoreboard.py` time `bench/vec/vec.clv`'s exports at 10^5
elements through `bench/scoreboard/vecops.c` (Clever against itself across checkouts, the speed
guard). Their Rust side (Vec, driftsort, ipnsort, the radix crates, VecDeque, BinaryHeap, in its
fastest configuration) is `bench/vec/run.sh`; the before/after table against it is in SPEC-v3
§17.4 ("Benchmarks").

## Curves (`p256-ecdh`, `bls12381-pairing`, 2026-11-18)

Branch `perf/curves` against its base 9bc6b43's `lib/crypto` through the same compiler
(`--checkout before=out/base-src`), `--competitors`, 15 alternating rounds, one lock slot
per source file, run twice: at 953ebbf9 and at 8ecbec41 (the same code with one dispatch
moved). The host was not quiet either time (load 184 to 197 during the ECDH rows and 83 to
86 during the pairing in run 1; 146 to 150 and 134 in run 2), so the times are inflated and
only the paired ratios carry over; the quiet-run table above is not updated from these
runs.

| Workload | Run | Clever | before | Competitor | Its time | Ratio | Rounds won | Verdict |
|---|---|---:|---:|---|---:|---:|---:|---|
| P-256 ECDH | 1 | 55.10 us | 71.01 us (0.720, 15/15) | RustCrypto `p256` / AWS-LC (P-256 asm) | 147.8 / 47.79 us | 0.370 / 1.131 | 15 / 4 | **win** / loss |
| P-256 ECDH | 2 | 38.61 us | 54.47 us (0.703, 15/15) | RustCrypto `p256` / AWS-LC (P-256 asm) | 112.0 / 34.84 us | 0.340 / 1.121 | 15 / 3 | **win** / loss (was 1.616) |
| secp256k1 ECDH (guard) | 1 | 44.96 us | 45.53 us (1.038, 6/15) | RustCrypto `k256` / AWS-LC | 54.88 / 227.5 us | 0.898 / 0.206 | 12 / 15 | **win** / **win** |
| secp256k1 ECDH (guard) | 2 | 28.25 us | 28.56 us (0.986, 9/15) | RustCrypto `k256` / AWS-LC | 34.75 / 129.9 us | 0.834 / 0.222 | 15 / 15 | **win** / **win** |
| BLS12-381 pairing | 1 | 793.6 us | 1,084 us (0.746, 15/15) | `blst` 0.3.16 asm | 812.8 us | 0.986 | 10 | tie |
| BLS12-381 pairing | 2 | 510.6 us | 647.0 us (0.780, 15/15) | `blst` 0.3.16 asm | 498.1 us | 1.016 | 4 | tie (was 1.276) |

Cycles and instructions per call of the same workload (`/usr/bin/time -l`, the fewest
cycles of 15 alternating short runs under the host lock, load 60 to 67): P-256 ECDH 96.5k
and 444k, AWS-LC 87.4k and 434k (1.104, 1.023), before 139.1k and 542k; the pairing 1.291M
and 7.16M, blst 1.264M and 7.00M (1.022, 1.023), before 1.596M and 9.76M; secp256k1 ECDH
72.3k, before 73.1k. What changed step by step, what was tried and rejected, and what is
left: SPEC-v3 §16.7.

## Curves, 2026-11-22 (`feat/v01-sweep`)

`python3 bench/scoreboard.py --rows bls12381-pairing,p256-ecdh,k256-ecdh --competitors
--rounds 15 --checkout before=<f2cd19cb>` in one `tools/heavy.sh` session after the HashMap
pairs, both trees through the same compiler (no compiler or runtime change since
f2cd19cb), load 3.5 at the start and 3.9 at the end. Of every scoreboard source only
`bls12381.clv` and `ecdsa.clv` generate different C from before, so no other row can move.

| Workload | now | before | Competitor | Its time | Ratio | Rounds won | Verdict |
|---|---:|---:|---|---:|---:|---:|---|
| BLS12-381 pairing | 262.41 us | 296.95 us (0.884, 15/15) | `blst` 0.3.16 asm | 290.80 us | 0.902 | 15 | **win** (was 1.276 on 2026-11-13, 1.016 on 2026-11-18) |
| P-256 ECDH | 22.53 us | 55.89 us (0.404, 15/15) | RustCrypto `p256` / AWS-LC (P-256 asm) | 64.68 / 19.67 us | 0.349 / 1.153 | 15 / 0 | **win** / loss (2.84 at f2cd19cb) |
| secp256k1 ECDH | 23.12 us | 38.23 us (0.609, 15/15) | RustCrypto `k256` / AWS-LC | 19.38 / 74.89 us | 1.195 / 0.310 | 0 / 15 | loss / **win** (1.97 at f2cd19cb) |

Where f2cd19cb stood: since the `Secret<..>` migration, ECDH and [k] G run through
`mulSecret` on secret coordinates, which used only the complete projective formulas and the
generic CIOS product called once per use; the Jacobian windows, P-256's shift reduction
and secp256k1's endomorphism of 2026-11-18 were on the public path, which nothing called
any more. The branch moves them to secret values (SPEC-v3 §16.2, §16.3) and adds the
pairing work of §16.4.

Per call (`/usr/bin/time -l` on the curve driver, the fewest cycles of many alternating runs
under the lock, measured on the task branches, whose C for these rows is the merged C):
the pairing 1.131M cycles and 6.290M instructions against `blst`'s 1.255M and 6.963M (0.902
and 0.903; before 1.280M and 7.136M; 21 runs, load 8 to 9), its Miller loop 504k against
515k cycles and its final exponentiation 610k against 725k; P-256 ECDH 97.7k cycles and
478.6k instructions against AWS-LC's 84.7k and 426.7k (1.153 and 1.122; before 241.9k and
1,216k); secp256k1 ECDH 99.9k and 437.9k against `k256`'s 83.2k and 435.6k (before 166.1k;
9 to 15 runs, load 3 to 16). The steps and what is left are in SPEC-v3 §16.7.

## Curves, 2026-11-23 (`feat/overnight-compiler-speed`, `3da3acc6`)

`python3 bench/scoreboard.py --rows x25519,ed25519,k256-ecdh,p256-ecdh,bls12381-pairing --competitors --rounds 15 --checkout before=<fee12532>`
under `tools/heavy.sh`, load 5.2 at start and 4.5 at end, Apple clang 21.0.0 `-O3 -mcpu=native`.
All rows remain strictly constant-time over `Secret<..>` (`clever secrets` 0 warnings/branches).

| Workload | now | before (`fee12532`) | Competitor | Its time | Ratio | Rounds won | Verdict |
|---|---:|---:|---|---:|---:|---:|---|
| secp256k1 ECDH | **17.95 us** | 23.88 us (`0.747×`, 15/15) | RustCrypto `k256` / AWS-LC | 19.73 / 76.14 us | **0.903** / **0.235** | 14 / 15 | **win** / **win** *(was 1.195 loss vs `k256`)* |
| P-256 ECDH | **20.29 us** | 22.96 us (`0.881×`, 15/15) | RustCrypto `p256` / AWS-LC (P-256 asm) | 65.97 / 19.86 us | **0.307** / **1.019** | 15 / 3 | **win** / **tie** *(closed from 1.153 loss)* |
| BLS12-381 pairing | 262.65 us | 263.05 us (`0.999×`, 8/15) | `blst` 0.3.16 asm | 291.63 us | **0.900** | 15 | **win** |
| Ed25519 verify | 17.25 us | 16.94 us (`1.011×`, 5/15) | `dalek` / AWS-LC `_alt` | 19.36 / 17.52 us | **0.871** / **0.981** | 13 / 11 | **win** / **tie** |
| X25519 | 13.42 us | 13.41 us (`1.001×`, 7/15) | `dalek` / AWS-LC `_alt` | 18.55 / 11.55 us | **0.723** / 1.163 | 15 / 0 | **win** / **loss** *(untouched)* |

Hardware counters (`/usr/bin/time -l`, 2,000 timed + 200 warm = 2,200 calls, min of 5 runs, load 4.8):
- **secp256k1 ECDH:** `77,263 cycles / 311,286 insns` per call vs `fee12532` `102,368 cycles / 444,543 insns` (`-24.5% cycles, -30.0% insns`) and RustCrypto `k256` `85,914 cycles / 443,363 insns` (**`-10.1% cycles, -29.8% insns`**).
- **P-256 ECDH:** `89,267 cycles / 409,115 insns` per call vs `fee12532` `100,187 cycles / 484,705 insns` (`-10.9% cycles, -15.6% insns`) and AWS-LC `87,875 cycles / 434,568 insns` (**`-5.9%` fewer instructions than `s2n-bignum` assembly**, `+1.6%` cycles).

What changed (`lib/crypto/{safegcd,montfield,towers,weierstrass}.clv`): packed 59-step unrolled SafeGCD (`porninDivStep`/`porninDivStep5`/`gcdSteps59PackedSecret`), inline 4-limb `PM` secret `mulSecret`/`sqSecret` & `condSubPmSecret`, `addWeakP256Secret`, `halfSecret`, even-limb `R15` `divSqToBytesSecret` (returning `X * Z^-2` directly in plain form without extra `fromMontSecret`), `Vec<U64, 2>` SIMD table scan (`lookupSecret`/`lookupAffSecret`), Co-Z affine precomputation `tableAffCoZSecretMut` + `mulAffCoZToJacSecret` for `A_MINUS3` curves, and word-indexed `windowSecret` (`checks remaining none`).
