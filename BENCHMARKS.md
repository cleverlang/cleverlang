# Clever Benchmarks

A consolidated, unvarnished record of every benchmark currently measured across Clever's backends (**native C**, **verified direct Wasm 2.0**, **LLVM Wasm**, **JavaScript**, **CUDA**, and **Metal**).

**Conventions & honesty policy:**
- **Every measured row is included — wins, ties, and losses alike.** Nothing is cherry-picked or omitted.
- Unless stated otherwise, **Ratio = `Clever / competitor`**: **< 1.00× means Clever is faster**, **> 1.00× means Clever is slower**, and within **±5%** (`0.95–1.05×`) is called a **tie**.
- All baselines use each competitor's fastest configuration (e.g., Rust `--release` with fat LTO, `codegen-units=1`, `-C target-cpu=native`; AWS-LC/OpenSSL/blst/libcrux assembly where available).
- Non-like-for-like comparisons (different algorithm, canonical-only decoder, or in-repo C++ baselines vs third-party assembly libraries) are explicitly flagged in place.
- Deep-dive protocols, load averages, and historical A/B logs live in [`docs/perf/`](docs/perf/).

---

## 1. Native C (`clever c`) — Cryptography

**Host:** Apple M5 Max (18 cores: 6 P + 12 E), macOS 27.3, Apple clang 21.0.0 (`-O3 -mcpu=native`), single-threaded, quiet host (load 4.4–5.9).
**Protocol:** 15 alternating fresh-process rounds, medians (`python3 bench/scoreboard.py --competitors --rounds 15`). Source: [`docs/perf/SCOREBOARD.md`](docs/perf/SCOREBOARD.md) (2026-11-13; Poseidon2 rows 2026-11-18).

| Workload | Clever | Competitor | Competitor Time | Ratio | Clever Won | Verdict |
|---|---:|---|---:|---:|---:|---|
| SHA-256, 64 B | 50.49 ns | Rust `sha2` hw / OpenSSL EVP | 47.45 / 50.95 ns | 1.063 / 0.994 | 0/15 / 13/15 | **Loss** / Tie |
| SHA-256, 1 KiB | 355.5 ns | Rust `sha2` hw / OpenSSL EVP | 352.9 / 358.1 ns | 1.007 / 0.997 | 3/15 / 8/15 | Tie / Tie |
| SHA-256, 1 MiB | 334.8 µs | Rust `sha2` hw / OpenSSL EVP | 330.9 / 337.3 µs | 1.001 / 1.000 | 7/15 / 8/15 | Tie / Tie |
| SHA-512, 64 B | 81.77 ns | Rust `sha2` hw / OpenSSL EVP | 83.30 / 81.44 ns | 0.977 / 1.010 | 15/15 / 4/15 | Tie / Tie |
| SHA-512, 1 KiB | 664.8 ns | Rust `sha2` hw / OpenSSL EVP | 647.4 / 657.2 ns | 1.035 / 1.019 | 1/15 / 1/15 | Tie / Tie |
| SHA-512, 1 MiB | 624.5 µs | Rust `sha2` hw / OpenSSL EVP | 596.9 / 608.7 µs | 1.058 / 1.038 | 0/15 / 1/15 | **Loss** / Tie |
| BLAKE2b-512, 64 B | 89.93 ns | `blake2b_simd` | 86.48 ns | 1.046 | 0/15 | Tie (edge) |
| BLAKE2b-512, 1 KiB | 696.6 ns | `blake2b_simd` | 661.3 ns | 1.035 | 2/15 | Tie |
| BLAKE2b-512, 1 MiB | 677.9 µs | `blake2b_simd` | 656.8 µs | 1.028 | 0/15 | Tie |
| SHA3-256, 64 B | 123.9 ns | Rust `sha3` (`asm`) | 136.9 ns | 0.905 | 15/15 | **Win** |
| SHA3-256, 1 KiB | 1,001 ns | Rust `sha3` (`asm`) | 1,026 ns | 0.974 | 15/15 | Tie |
| SHA3-256, 1 MiB | 974.3 µs | Rust `sha3` (`asm`) | 989.5 µs | 0.978 | 14/15 | Tie |
| X25519 | 12.56 µs | `curve25519-dalek` / AWS-LC `_alt` | 18.88 / 11.75 µs | 0.666 / 1.067 | 15/15 / 1/15 | **Win** / **Loss** |
| Ed25519 verify | 19.00 µs | `ed25519-dalek` / AWS-LC `_alt` | 21.58 / 19.49 µs | 0.870 / 0.979 | 15/15 / 14/15 | **Win** / Tie |
| ChaCha20-Poly1305 seal (64 B / 1 KiB / 1 MiB) | 131.6 ns / 717.6 ns / 350.7 µs | *(no competitor wired yet)* | — | — | — | — |
| ML-KEM-768 keygen | 6.59 µs | `libcrux-ml-kem` 0.0.11 NEON | 10.07 µs | 0.659 | 15/15 | **Win** |
| ML-KEM-768 encaps | 7.51 µs | `libcrux-ml-kem` 0.0.11 NEON | 8.42 µs | 0.894 | 15/15 | **Win** |
| ML-KEM-768 decaps | 8.32 µs | `libcrux-ml-kem` 0.0.11 NEON | 8.98 µs | 0.925 | 15/15 | **Win** |
| Poseidon2, canonical | 2,334 ns | Plonky3 `p3-goldilocks` 0.8.0 | 705.6 ns | 3.307 | 0/15 | **Loss** |
| Poseidon2, lazy reduction | 590.2 ns | Plonky3 `p3-goldilocks` 0.8.0 | 694.0 ns | 0.851 | 15/15 | **Win** |
| Pasta `Fp` mul latency | 11.34 ns | Zakura (aarch64 asm) | 11.65 ns | 0.974 | 13/15 | Tie |
| Pasta `Fp` sqr latency | 11.16 ns | Zakura (aarch64 asm) | 11.74 ns | 0.950 | 15/15 | Tie (edge) |
| Pasta `Fp` mul throughput | 7.53 ns | Zakura (aarch64 asm) | 7.43 ns | 1.023 | 3/15 | Tie |
| Pasta `Fq` mul latency | 12.02 ns | Zakura (aarch64 asm) | 12.22 ns | 0.968 | 13/15 | Tie |
| Pasta `Fq` sqr latency | 10.38 ns | Zakura (aarch64 asm) | 10.89 ns | 0.948 | 15/15 | **Win** |
| Pasta `Fq` mul throughput | 6.98 ns | Zakura (aarch64 asm) | 6.85 ns | 1.029 | 1/15 | Tie |
| Vesta MSM 256 (1 thread) | 623 µs | Zakura generic | 838 µs | 0.742 | 15/15 | **Win** |
| Vesta MSM 2,048 (1 thread) | 3,792 µs | Zakura generic | 4,569 µs | 0.833 | 15/15 | **Win** |
| Vesta MSM 16,384 (1 thread) | 24,319 µs | Zakura generic | 28,016 µs | 0.874 | 15/15 | **Win** |
| Fixed-base MSM 256 / 2,048 / 16,384 | 621 / 4,170 / 21,858 µs | Zakura prepared (256 / 2,048) | 717 / 4,619 µs / — | 0.857 / 0.904 / — | 15 / 13 / — | **Win** |
| secp256k1 ECDH (2026-11-23, `Secret<..>`, `3da3acc6`) | **17.95 µs** | RustCrypto `k256` / AWS-LC | 19.73 / 76.14 µs | **0.903×** / **0.235×** | 14/15 / 15/15 | **Win** / **Win** *(was 1.195× loss)* |
| P-256 ECDH (2026-11-23, `Secret<..>`, `3da3acc6`) | **20.29 µs** | RustCrypto `p256` / AWS-LC asm | 65.97 / 19.86 µs | **0.307×** / **1.019×** | 15/15 / 3/15 | **Win** / **Tie** *(was 1.153× loss)* |
| BLS12-381 pairing (2026-11-23, `3da3acc6`) | **262.65 µs** | `blst` 0.3.16 asm | 291.63 µs | **0.900×** | **15/15** | **Win** *(was 1.276× loss)* |

---

## 2. Native C (`clever c`) — Text, Numbers, UTF-8, Search, Base64, JSON, Hashing & SCALE

**Host:** Apple M5 Max, macOS 27.3, single-threaded, clang `-O3 -mcpu=native` vs Rust `--release` (fat LTO, `codegen-units=1`, `-C target-cpu=native`).
Sources: [`docs/perf/TEXT.md`](docs/perf/TEXT.md) (2026-11-17 / 2026-11-18) and [`docs/perf/SCOREBOARD.md`](docs/perf/SCOREBOARD.md) (2026-11-17 / 2026-11-18).

### Numbers, UTF-8, Search & Base64

| Workload | Clever | Competitor(s) | Ratio (Clever / Comp) | Verdict |
|---|---:|---|---:|---|
| `F64` format, random bits (`10^5`) | 1,233 µs | `ryu` 2,359 µs / `zmij` 1,863 µs | **0.52×** / **0.68×** | **Win** / **Win** |
| `F64` format, cents (`10^5`) | 822 µs | `ryu` 2,325 µs / `zmij` 881 µs | **0.35×** / **0.94×** | **Win** / **Win** |
| `U64` format, uniform (`10^5`) | 328 µs | `itoa` 769 µs | **0.43×** | **Win** |
| `U64` format, mixed lengths (`10^5`) | 308 µs | `itoa` 1,052 µs | **0.29×** | **Win** |
| `F64` parse, random bits (`10^5`) | 2,086 µs | Rust `std` 2,341 µs / `fast-float2` 2,249 µs | **0.90×** / **0.94×** | **Win** / **Win** |
| `F64` parse, cents (`10^5`) | 808 µs | Rust `std` 868 µs / `fast-float2` 787 µs | **0.91×** / 1.03× | **Win** / Tie |
| `U64` parse, uniform (`10^5`) | 981 µs | Rust `std` 1,675 µs / `atoi_simd` 1,155 µs | **0.59×** / **0.86×** | **Win** / **Win** |
| `U64` parse, mixed (`10^5`) | 996 µs | Rust `std` 1,173 µs / `atoi_simd` 1,032 µs | **0.85×** / 0.96× | **Win** / Tie |
| UTF-8 validate, ASCII 16 KiB | 0.08 µs | Rust `std` / `simdutf8` NEON (0.08 µs) | **0.32×** / **0.94×** | **Win** / **Win** |
| UTF-8 validate, ASCII 1 MiB | 9.0 µs | Rust `std` / `simdutf8` NEON (8.2–8.8 µs) | **0.56×** / 1.02–1.07× | **Win** / Tie (1.01× warm) |
| UTF-8 validate, Latin / CJK / emoji 1 MiB | 67–72 µs | Rust `std` 584–816 µs / `simdutf8` 66–70 µs | **0.09–0.13×** / 1.02× | **Win** / Tie |
| String `find`, rare 6 B in 1 MiB | — | `memchr::memmem` NEON | **0.70–0.75×** | **Win** *(synthetic word haystack)* |
| String `find`, common 4 B (`the `) in 1 MiB | — | `memchr::memmem` NEON | **0.37–0.43×** | **Win** |
| String `find`, common 1 B in 1 MiB | — | `memchr::memmem` NEON | **0.75–0.80×** | **Win** |
| String `find`, dense 6 B (`needle ` repeated) | — | `memchr::memmem` NEON | 1.25–1.26× | **Loss** |
| Base64 encode, 1 MiB | 61.4 µs | `base64` 242 µs / `base64-simd` 82–89 µs | **0.25×** / **0.72×** | **Win** / **Win** |
| Base64 decode, 1 MiB | 81.2 µs | `base64` 240 µs / `base64-simd` 117 µs | **0.33×** / **0.69×** | **Win** / **Win** |

### JSON, Hashers & SCALE

| Workload | Clever | Competitor(s) | Ratio | Verdict / Caveat |
|---|---:|---|---:|---|
| Typed JSON encode, 10k records | 1.02 ms | `serde_json` 1.20 ms / `sonic-rs` 0.976 ms | **0.85×** / 1.05× | **Win** / Tie |
| Typed JSON decode, 10k records | 1.68 ms | `serde_json` 3.16 ms / `sonic-rs` 2.45 ms | 0.53× / 0.68× | **Not like-for-like:** Clever accepts canonical JSON only (no whitespace, fixed key order) |
| `JsonValue` parse (`perf/json-arena` → `perf/json-2` `0976c0da`, SPEC-v3 §17.5; twitter / canada / citm) | 0.426 / 1.689 / 0.934 → 0.305 / 2.038 / 0.654 ms | `serde_json` (`perf/json-2`: 1.672 / 4.683 / 2.683 ms at load 103–121) | **0.18×** / **0.44×** / **0.24×** *(arena: 0.43 / 0.45 / 0.52×)* | **Win** |
| `JsonValue` parse (`perf/json-arena` → `perf/json-2` `0976c0da`; twitter / canada / citm) | 0.305 / 2.038 / 0.654 ms *(load 103–121)* | `sonic-rs` (0.405 / 1.873 / 0.776 ms) | **0.75×** / 1.09× / **0.84×** *(load 38–48: 0.74 / 1.11 / 0.88×; arena: 1.57 / 1.11 / 1.49×)* | **Win** (twitter, citm) / **Loss** (canada) |
| `JsonValue` stringify (`perf/json-arena` → `perf/json-2`; twitter / canada / citm) | 0.113 / 1.247 / 0.239 ms | `serde_json` (0.307 / 1.456 / 0.339 ms) | **0.37×** / **0.86×** / **0.71×** *(arena canada: 1.07×)* | **Win** |
| `JsonValue` stringify (`perf/json-arena` → `perf/json-2`; twitter / canada / citm) | 0.113 / 1.247 / 0.239 ms | `sonic-rs` (0.189 / 1.491 / 0.405 ms) | **0.60×** / **0.84×** / **0.59×** *(arena canada: 1.03×)* | **Win** |
| `FoldHasher`, 4–16 B, 1–4 KiB, `u64` | 0.21–58.3 ns | `foldhash` 0.2 fast | 0.95–1.06× | Tie |
| `FoldHasher`, 32–256 B | 1.67–4.94 ns | `foldhash` 0.2 fast | 1.06–1.10× | **Loss** |
| `SipHash-1-3`, 4–64 B | 4.15–12.2 ns | `siphasher` 1 / Rust `std` DefaultHasher | 1.19–1.53× / 0.88–1.02× | **Loss** / Tie–Win |
| `SipHash-1-3`, 256 B–4 KiB | 43–725 ns | `siphasher` 1 | 1.09× | **Loss** |
| SCALE encode / decode, 10k txns | 217 / 506 µs | `parity-scale-codec` 3.7.5 | 1.22× / 1.06× | **Loss** / **Loss** (edge) |

---

## 3. Native C (`clever c`) — Containers (`Map`, `HashMap`, `Buf`)

### Ordered `Map<K, V>` (B+tree) vs Rust `BTreeMap`
Sources: [`docs/perf/MAP.md`](docs/perf/MAP.md) (2026-11-17 macOS vs faster of sys/mimalloc; 2026-11-21 aarch64 Linux after inline 8-byte key prefixes, vs sys allocator).

| Workload | `n = 10^3` | `n = 10^4` | `n = 10^5` | `n = 10^6` | Notes |
|---|---:|---:|---:|---:|---|
| `Map<U64, U64>` insert (macOS vs best sys/mimalloc) | 0.94× (tie) | **0.59×** | **0.80×** | **0.75×** | **Win** at `≥10^4` |
| `Map<U64, U64>` lookup (incl. build) | 1.00× (tie) | **0.77×** | **0.79×** | **0.72×** | Derived lookup-only at `10^6`: **0.68×** |
| `Map<U64, U64>` remove (incl. build) | 1.03× (tie) | **0.78×** | **0.82×** | **0.74×** | Derived remove-only at `10^6`: **0.74×** |
| `Map<U64, U64>` iterate (incl. build) | **1.14× (Loss)** | **0.92×** | **0.78×** | **0.62×** | 1k cursor loop reloads header; derived `10^6` iter-only: **0.46×** |
| `Map<U64, U64>` fresh-key insert / lookup / remove (`10^6`) | — | — | — | **0.74× / 0.62× / 0.75×** | **Win** |
| `Map<String, Buf<U64>>` insert (after 2026-11-21 inline prefix, Linux vs Rust sys) | **0.38×** | **0.54×** | **0.57×** | **0.57×** | Was 1.49–1.88× loss vs mimalloc before inline-prefix; not yet re-tested vs mimalloc |
| `Map<String, Buf<U64>>` lookup (after inline prefix, Linux vs Rust sys) | **0.42×** | **0.51×** | **0.51×** | **0.65×** | 2.03–2.15× speedup over pre-prefix Clever |
| Long-key `Map<String, U64>` (18–22 B keys, Linux vs Rust sys) | — | **0.59×** ins / **0.60×** lkp | **0.67×** ins / **0.61×** lkp | — | Blob-backed keys (`>8 B`) |

### `HashMap<U64, U64>` vs Rust `hashbrown` 0.16 / `std`
Source: [`docs/perf/HASHMAP.md`](docs/perf/HASHMAP.md) (`2026-11-23`, `3da3acc6`, macOS, locked host load 4.0–4.8, 11 alternating rounds vs faster of `hashbrown` + `foldhash`/`FxHash`; `SipHash` rows from `2026-11-17` + `0.80×` remove `10^5`).

| Workload | Clever `FoldHasher` / Fastest `hashbrown 0.16` (`10^5` / `10^6`) | Clever `SipHash` / Rust `std` (`10^5` / `10^6`) | Verdict vs fastest `hashbrown` |
|---|---:|---:|---|
| insert (`10^5` / `10^6`) | **0.966×** (9/11) / **0.929×** (11/11) | **0.69×** / **0.79×** | Tie (`< 1.00×`) / **Win** |
| lookup (`10^5` / `10^6`) | **0.992×** (7/11) / **1.030×** (2/11) | **0.66×** / — | Tie / Tie *(closed from 1.072× loss)* |
| remove (`10^5` / `10^6`) | **0.983×** (9/11) / **1.039×** (2/11) | **0.80×** / **0.84×** | Tie / Tie *(closed from 1.116× loss)* |
| iterate (`10^5` / `10^6`) | **0.727×** (11/11) / **0.897×** (11/11) | **0.59×** / 0.97× | **Win** / **Win** |
| pre-reserved insert (`10^5` / `10^6`) | **0.966×** (9/11) / **0.866×** (11/11) | **0.57–0.67×** | Tie (`< 1.00×`) / **Win** *(closed from 1.19×/1.06× loss)* |
| `HashMap<Bytes, U64>` (`10^5` / `10^6` cold) | 1.261× (0/11) / 1.704× (0/11) | 1.02× / 1.93× | **Loss** / **Loss** *(`REPS=3` churn rep2/3 cut 2.36× & 1.65×)* |

### `Buf<T>` Growth vs Rust `Vec<T>` (after 2026-11-21 small-alloc slab fix)
Source: [`docs/perf/HASHMAP.md`](docs/perf/HASHMAP.md#L516-L596) (aarch64 Linux VM, fresh process, best of 15).

| Workload | `10^4` | `10^5` | `10^6` | `10^7` | Verdict |
|---|---:|---:|---:|---:|---|
| `u64Push` (Clever / Rust `Vec`) | 1.15× | 1.20× | 1.09× | 1.05× | **Loss** (small) / Tie (`10^7`) |
| `bytePush` (Clever / Rust `Vec`) | 1.83× | 1.32× | 1.18× | 1.07× | **Loss** |
| `recPush` (Clever / Rust `Vec`) | 1.00× | 1.05× | **0.94×** | **0.94×** | Tie / **Win** |
| `capPush` (pre-reserved) | 1.38× | 1.20× | 1.04× | 1.00× | **Loss** (small) / Tie (`≥10^6`) |
| `strPush` (`Buf<String>`) | **0.41×** | **0.38×** | **0.40×** | **0.40×** | **Win** (2.5–3.2× faster) |

---

## 4. Parallelism & Structured Async (18 Cores)

**Host:** Apple M5 Max (18 cores), macOS, quiet host. Source: [`docs/perf/SCOREBOARD.md`](docs/perf/SCOREBOARD.md#L98-L139) (2026-11-13).

### Fork-Join (`par for`) vs Rust `rayon` (best of 7)

| Program | Size / Cut | Rust Side | Clever 18T | `rayon` 18T | Clever / `rayon` | Verdict |
|---|---|---|---:|---:|---:|---|
| `fib` | 30 / 0 | `fib` | 0.64 ms | 0.65 ms | 0.98× | Tie |
| `fib` | 35 / 0 | `fib` | 6.36 ms | 7.09 ms | **0.90×** | **Win** |
| `fib` | 35 / 22 | `fib` | 1.28 ms | 1.11 ms | 1.16× | **Loss** |
| `sort` (same alg) | 1M / 8192 | `sort` | 10.03 ms | 11.24 ms | **0.89×** | **Win** |
| `sort` (same alg) | 10M / 16384 | `sort` | 109.64 ms | 115.85 ms | **0.95×** | **Win** (edge) |
| `sort` vs library | 10M / 16384 | `par_sort_unstable` | 115.27 ms | 30.23 ms | 3.81× | **Loss** *(different algorithm: pdqsort vs merge sort)* |
| `tree` | 22 / 10 | `tree` | 0.30 ms | 0.53 ms | **0.57×** | **Win** |
| `tree` | 24 / 10 | `tree` / `boxtree` | 1.14 / 1.11 ms | 1.85 / 5.09 ms | **0.62×** / **0.22×** | **Win** |
| `enumtree` | 22 / 24 | `boxtree` | 1.21 / 4.19 ms | 1.44 / 4.44 ms | **0.84×** / **0.94×** | **Win** |
| `queens` | 12 / 13 / 14 | `queens` | 0.28 / 1.41 / 8.21 ms | 0.41 / 1.65 / 8.64 ms | **0.69×** / **0.85×** / **0.95×** | **Win** |

### Structured `suspend` Tasks vs Rust `tokio` (best of 5)

| Program | Params (`a, b, c`) | `sim` (1T) | Clever 18T | `tokio` 18T | Clever / `tokio` | Verdict |
|---|---|---:|---:|---:|---:|---|
| `crawl` | `20000, 16, 2000` | 44.39 ms | 32.81 ms | 53.54 ms | **0.61×** | **Win** |
| `crawl` (tiny work ~0.2 µs) | `20000, 16, 200` | 11.86 ms | 20.79 ms | 17.83 ms | 1.17× | **Loss** *(both slower on 18T than 1T)* |
| `pipeline` | `20000, 2000, 0` | 159.79 ms | 40.53 ms | 83.69 ms | **0.48×** | **Win** |
| `fanout` | `2000, 20000, 0` | 37.72 ms | 2.50 ms | 2.50 ms | 1.00× | Tie |
| `fanout` | `20000, 200, 0` | 252.86 ms | 8.51 ms | 11.29 ms | **0.75×** | **Win** |

---

## 5. Application Benchmark — `apps/kv` (RESP2 Server) vs Valkey 9.1.3 & Garnet 2.2.11

**Host:** Apple M5 Max (18 cores), macOS, `redis-benchmark` (`-c 50 --threads 4`) & `memtier_benchmark` (`-t 8 -c 25`, 200 conns, 1M keys). Source: [`apps/kv/README.md`](apps/kv/README.md) (2026-11-13).

| Benchmark | Clever `kv` (best mode) | Valkey 9.1.3 (best) | Garnet 2.2.11 | Notes |
|---|---|---|---|---|
| `redis-benchmark` **P1** (SET / GET / INCR / LPUSH / MGET) | **142.8k / 153.8k / 148.1k** / 137.9k / **148.1k** ops/s | 117.6k / 121.2k / 133.3k / **142.8k** / 142.8k ops/s | — | `kv` wins 4/5; Valkey wins LPUSH (142.8k vs 137.9k) |
| `redis-benchmark` **P16** (SET / GET / INCR / LPUSH / MGET) | **2.35M / 2.35M / 2.22M / 2.35M / 1.74M** ops/s | 1.67M / 1.90M / 1.90M / 1.67M / 0.71M ops/s | — | **Win** across all 5 (**1.17–2.45×** higher) |
| `memtier` 1:10 **P1** / **P16** | 199k / **2.47M** (`--shards 2`) | **204k** / 1.77M | 104k / 1.61M | Valkey wins P1 (204k vs 199k); `kv` hits macOS loopback ceiling (~2.5M) at P16 |
| `memtier` 1:1 **P1** / **P16** | **208k** / **2.45M** (`--shards 2`) | 201k / 1.53M | 102k / 1.64M | **Win** |
| **Memory RSS (1M keys × 16 B)** | **117 B/key** (67 B logical) | **85 B/key** (65 B `used_memory`) | — | **Loss (+38% RSS)** due to arena doubling keeping outgrown blocks resident |

---

## 6. Verified Direct WebAssembly (`clever wasm --direct`) vs Clang/LLVM Wasm & Rust

**Host:** Apple Silicon, Node v24.14.1 / V8 13.6, 15 alternating rounds, medians (`bench/wasm_direct/run.sh`). Ratio < 1.00× means `clever wasm --direct` (zero Clang/LLVM, **813 Lean soundness theorems** in `proofs/wasm_audit.lean`, including proved `Peephole`) is faster. Source: [`docs/perf/WASM-DIRECT.md`](docs/perf/WASM-DIRECT.md) (2026-11-22, commit `20bb0c4f`).

| Workload | `wasm --direct` | LLVM Wasm | Best Rust (`wasm32`) | Direct / LLVM (wins) | Direct / Best Rust |
|---|---:|---:|---:|---:|---:|
| Poseidon2 perm (lazy) | **1,338 ns** | 1,491 ns | 1,204 ns | **0.901× (15/15, Win)** | 1.114× |
| SHA-256 1 MiB (hw-intrinsic export) | 535 MiB/s | 554 MiB/s | 598 MiB/s | 1.035× (Tie) | 1.118× |
| SHA-256 1 KiB / 64 B | 500 / 243 MiB/s | 516 / 259 MiB/s | 553 / 261 MiB/s | 1.035× (Tie) / 1.067× (**Loss**) | 1.108× / 1.073× |
| SHA-256 portable 1 MiB | **535 MiB/s** | 499 MiB/s | — | **0.930× (15/15, Win)** | — |
| SHA-512 1 MiB (hw-intrinsic export) | 845 MiB/s | 904 MiB/s | 937 MiB/s | 1.069× (**Loss**) | 1.107× |
| SHA-512 1 KiB / 64 B | 736 / 337 MiB/s | 783 / 373 MiB/s | 807 / 354 MiB/s | 1.063× / 1.105× (**Loss**) | 1.098× / 1.049× |
| SHA-512 portable 1 MiB | **878 MiB/s** | 738 MiB/s | — | **0.841× (15/15, Win)** | — |
| BLAKE2b-512 1 MiB / 1 KiB | 1,459 / 1,380 MiB/s | 1,574 / 1,514 MiB/s | 1,604 / 1,559 MiB/s | 1.080× / 1.098× (**Loss**) | 1.100× / 1.130× |
| SHA3-256 1 KiB | 777 MiB/s | 787 MiB/s | 813 MiB/s | 1.016× (Tie) | 1.047× (Tie) |
| Keccak-f[1600] | 165 ns | 159 ns | — | 1.036× (Tie) | — |
| X25519 scalar mult | **51.2 µs** | 52.6 µs | 38.1 µs | **0.975× (14/15, Win)** | 1.358× (**Loss**) |
| Ed25519 verify (64 B) | 71.0 µs | 62.6 µs | 37.4 µs | 1.133× (**Loss**) | 1.895× (**Loss**) |
| ML-KEM-768 keygen | 18.9 µs | 17.4 µs | 12.3 µs (`+simd128`) | 1.088× (**Loss**) | 1.539× (**Loss**) |
| ML-KEM-768 encaps | 21.9 µs | 19.6 µs | 15.5 µs (`+simd128`) | 1.116× (**Loss**) | 1.404× (**Loss**) |
| ML-KEM-768 decaps | 28.1 µs | 24.5 µs | 18.4 µs (`+simd128`) | 1.150× (**Loss**) | 1.533× (**Loss**) |
| `HashMap` insert / lookup (`10^5`) | 2.41 / 3.61 ms | 2.14 / 3.05 ms | — | 1.129× / 1.178× (**Loss**) | — |
| `Map` (B+tree) insert (`10^5`) | **6.88 ms** | 10.82 ms | — | **0.636× (15/15, Win)** | — |
| `Buf<Rec>` `sortBy` (`10^5`) | 3.29 ms | 2.40 ms | — | 1.368× (**Loss**) | — |
| `Buf<String>` `sort` (`10^5`) | 24.56 ms | 16.06 ms | — | 1.556× (**Loss**) | — |
| `Map<String, Buf>` insert (`10^5`) | 11.95 ms | 10.52 ms | — | 1.171× (**Loss**) | — |

**Code size caveat:** `wasm --direct` modules are still larger than LLVM's (Binaryen `wasm-opt -O3` shrinks them 2–4× for at most 2–6.5% speed). Float primitives are not yet emitted on `--direct`.

---

## 7. JavaScript (`clever js`) vs Wasm & `@noble`

**Host:** Apple M5 Max, Node v24.14.1, 7 alternating rounds (`bench/js/run.sh`, loaded host). Source: [`docs/perf/JS.md`](docs/perf/JS.md) (2026-11-11).

| Workload | Clever Wasm | Clever JS | `@noble` (pure JS) | JS / Wasm | JS / `@noble` | Verdict vs `@noble` |
|---|---:|---:|---:|---:|---:|---|
| SHA-256, 1 KiB | 2.56 µs | 4.21 µs | 3.99 µs | 1.65× | 1.06× | Tie (edge) |
| BLAKE2b-512, 1 KiB | 0.90 µs | 13.68 µs | 14.56 µs | 15.2× | **0.94×** | **Win** |
| SHA3-256, 1 KiB | 1.60 µs | 10.55 µs | 17.73 µs | 6.6× | **0.59×** | **Win** |
| Keccak-f[1600] | 0.22 µs | 1.36 µs | 2.51 µs | 6.3× | **0.54×** | **Win** |
| X25519 scalar mult | 75.1 µs | 1.19 ms | 682 µs | 15.8× | 1.74× | **Loss** *(32-bit limbs vs `@noble` `bigint`)* |
| Ed25519 verify, 64 B | 82.9 µs | 3.74 ms | 727 µs | 45× | 5.14× | **Loss** *(32-bit limbs vs `@noble` `bigint`)* |
| Poseidon2 `perm_chain_xor(100)` | 435 µs | 2.27 ms | — | 5.2× | — | — |

---

## 8. GPU — CUDA (`clever cuda`) vs Real 3rd-Party SOTA (`supranational/sppark`, NVIDIA `cuda-samples`) & Silicon Roofline

**Hardware:**
- **RTX PRO 6000 Blackwell (`sm_120`, 96 GB, CUDA 13.0, Driver 580.82.07)** + 48-thread AMD EPYC 9B45 host (`54faae87`, compiled under `CLEVER_TV=strict`, **14/14 GPU differential tests / 826/826 calls passing**, **0 stack frame & 0 register spills**).
- **L4 (`sm_89`, 58 SMs, 2,040 MHz):** measured `231.9 GB/s` GDDR6 · `29.06 TFLOPS` FP32 FMA · `7.57 TIMAD/s` INT32 (`100.0%` spec) · `721.7 Bmul64/s`.
- **A100-SXM4-40GB (`sm_80`, 108 SMs, 1,410 MHz):** measured `1,365.3 GB/s` HBM2e · `15.95 TFLOPS` FP32 FMA · `9.72 TIMAD/s` INT32 (`99.7%` spec) · `1,069.6 Bmul64/s`.

Full report, `ptxas -v` register/occupancy tables, and `cuobjdump --dump-sass` counts: [`docs/perf/CUDA-BLACKWELL.md`](docs/perf/CUDA-BLACKWELL.md) (2026-11-22, commit `54faae87`).

### 256-bit Pasta `Fq` Montgomery Mul (`1,048,576 × 256` = 268.44M muls, bit-exact `354f99dd905b6879`)

| Implementation | Blackwell (`sm_120`) | L4 (`sm_89`) | Regs / Spills (`sm_89`/`120`) | Clever vs SOTA |
|---|---:|---:|---|---|
| **Clever CUDA (`54faae87`, CIOS + `IMAD.WIDE.U32` row fusion)** | **2.422 ms (`110.84 B/s`)** | **9.447 ms (`28.42 B/s`)** | **34 / 36 regs · 0 B spill** (328 SASS `sm_89`) | **111.1% of `sppark` (Blackwell)** · **103.5% (L4 = 98.4% silicon mul peak!)** |
| **`supranational/sppark` (`0803310`, `mont_t<255>` hand PTX)** | 2.691 ms (`99.74 B/s`) | 9.776 ms (`27.46 B/s`) | 40 regs · 0 B spill | Baseline SOTA |
| Idiomatic CUDA C++ (`ref_fq.cu`, `nvcc -O3`) | 4.673 ms (`57.45 B/s`) | 15.525 ms (`17.29 B/s`) | 40 regs · 0 B spill | Clever is **1.93× faster** on Blackwell |

### N-body (`N = 65,536`, 4.29B pairs) vs NVIDIA `cuda-samples` (`__shared__`-tiled + `rsqrtf`)

| Variant | Blackwell (`sm_120`) | L4 (`sm_89`) | Regs / Smem (`sm_89`/`120`) | Clever vs `cuda-samples` |
|---|---:|---:|---|---|
| **Clever CUDA Tiled FastF32 + `rsqrt`** (`54faae87`) | **2.633 ms (`32.62 TFLOPS`)** | **8.135 ms (`10.56 TFLOPS`)** | **40 / 48 regs · 4 KiB smem · 0 B spill** | **107.5% (Blackwell)** · **120.7% (L4)** — **BEATS `cuda-samples`!** |
| **NVIDIA `cuda-samples` `tiled_fast_rsqrt`** | 2.830 ms (`30.36 TFLOPS`) | 9.815 ms (`8.75 TFLOPS`) | 40 regs · 4 KiB smem · 0 B spill | Baseline SOTA |
| **Clever CUDA Tiled Exact F32 (`max_ulp = 0`)** | 7.110 ms (`12.08 TFLOPS`) | 18.146 ms (`4.73 TFLOPS`) | **40 / 48 regs · 4 KiB smem · 0 B spill** | **91.6% (Blackwell)** · **96.3% (L4)** (**Loss** by 4–8%; `max_ulp = 0`) |
| **NVIDIA `cuda-samples` `tiled_exact`** | **6.514 ms (`13.19 TFLOPS`)** | **17.468 ms (`4.92 TFLOPS`)** | 40 regs · 4 KiB smem · 0 B spill | Baseline SOTA |

### Poseidon2 Goldilocks-12 (`16.78M` perms, bit-exact `2957ff9798d57db8`) & Vesta MSM

| Implementation | L4 (`sm_89`) | Blackwell (`sm_120`) | Regs / Spills / SASS | Clever vs SOTA |
|---|---:|---:|---|---|
| **Clever CUDA `p2gl64`** (`54faae87`, 64-bit folded state + `IMAD.WIDE`) | **45.122 ms (`371.8 M/s`)** | *(v3 G4 pool 503; 4,576 SASS)* | **54 regs · 0 B spill · 4,616 / 4,576 SASS** | **111.7% of `sppark` partial** · **144.5% of `sppark` canon** |
| **`supranational/sppark` `gl64_t` (partial)** | 50.401 ms (`332.9 M/s`) | — | 42 regs · 0 B spill | Baseline SOTA |
| **`supranational/sppark` `gl64_t` (canonical)** | 65.182 ms (`257.4 M/s`) | — | 44 regs · 0 B spill | Baseline SOTA |
| **Vesta MSM Bucket Sums** (`2.10M` EC adds) | — | **0.963 ms (`2,178 M/s`)** | 128 regs · 0 B spill | **33.2× faster** than 48-core EPYC CPU (bit-exact) |

---

## 9. GPU — Metal (`clever metal`) on Apple M5 Max

**Host:** Apple M5 Max, macOS, quiet host (load 3.8–5.5). Source: [`docs/perf/SCOREBOARD.md`](docs/perf/SCOREBOARD.md#L140-L167) (2026-11-13).

| Workload | Clever Metal | Clever CPU | Notes |
|---|---:|---:|---|
| **N-body** (`16,384` bodies, exact `F32`) | **10.47–10.80 ms** (25 pairs/ns) | 202–204 ms (1 core) | **19× faster** than 1-core CPU; bit-identical checksum |
| **N-body** (`16,384` bodies, `FastF32`) | **2.28–2.32 ms** (117 pairs/ns) | 202–204 ms (1 core) | **88× faster** than 1-core CPU (up to 20,224 ULP diff) |
| **`par reduce` max of `2^24` `U64`** | 1.13–2.38 ms median (0.96 ms best) | **0.82–0.83 ms** median (0.69 ms best, 18 cores) | **Loss on quiet host:** 18-core CPU beats Metal (memory-bandwidth bound + dispatch overhead) |

---

## 10. Compile Times

### `clever c` Translation Validation Overhead (`lib/crypto`, 20 files, 3 runs)
Source: [`docs/perf/SCOREBOARD.md`](docs/perf/SCOREBOARD.md#L168-L183) (2026-11-13).

| Metric | `--tv=off` | `--tv=on` (default) | Overhead |
|---|---:|---:|---:|
| Sum of per-file means (20 files) | 32.81 s | 39.06 s | **+19.1%** |
| Sum of per-file best (20 files) | 30.71 s | 36.38 s | **+18.5%** |

### `clever wasm --direct` vs `clever wasm` (LLVM) Compile Time (slowest `lib/crypto` modules)
Source: [`docs/perf/WASM-DIRECT.md`](docs/perf/WASM-DIRECT.md#L170-L176) (2026-11-22, `20bb0c4f`).

| Module | `wasm --direct` | LLVM Wasm | Winner |
|---|---:|---:|---|
| `x448.clv` | **2.1 s** | 2.7 s | Direct |
| `ed448.clv` | **3.5 s** | 4.5 s | Direct |
| `vesta.clv` | **5.6 s** | 11.4 s | Direct (2.0× faster) |
| `montfield.clv` | **10.6 s** | 16.4 s | Direct (1.5× faster) |
| `ecdsa.clv` | **30.7 s** | 31.7 s | Direct |
| `bn254.clv` | 24.3 s | **11.2 s** | LLVM |
| `groth16.clv` | 29.7 s | **19.2 s** | LLVM |
| `bls12381.clv` | 29.9 s | **19.2 s** | LLVM |

---

## Summary of Open Performance Gaps (No Sugarcoating)

Every clear loss currently open across the codebase:

1. **Native crypto vs hand-written assembly:** Canonical Poseidon2 (`3.31×` Plonky3; lazy wins at `0.85×`), X25519 vs AWS-LC asm (`1.16×`), SHA-256 64 B / SHA-512 1 MiB vs Rust hw `sha2` (`1.06×`). *(P-256 vs AWS-LC asm closed to `1.019×` tie, secp256k1 vs RustCrypto `k256` won at `0.903×`, BLS12-381 pairing vs `blst` asm won at `0.900×`.)*
2. **Native stdlib & data structures:** Cold single-run `HashMap<Bytes, U64>` vs `hashbrown` (`1.26–1.70×`; all 10 `HashMap<U64, U64>` rows now `0.73–1.04×` = win/tie, and `REPS=3` `Bytes` churn cut `1.65–2.36×`), `JsonValue` parse on `canada` vs `sonic-rs` (`1.09–1.11×`; `twitter`/`citm` win at `0.75–0.84×`), SCALE encode (`1.22×`), `Buf` push at small sizes (`1.15–1.83×`), `Map<U64,U64>` 1k iterate (`1.14×`), dense `String.find` (`1.25×`), `apps/kv` RSS memory (`117` vs `85 B/key` for Valkey).
3. **Parallelism / Async edge cases:** `par for` merge sort vs `rayon::par_sort_unstable` (`3.81×`, different algorithm), `fib` cut 22 (`1.16×`), tiny `crawl` (`1.17×`).
4. **Verified Direct Wasm (`--direct`):** `Buf<String>` sort (`1.56×` LLVM), `Buf<Rec>` sort (`1.37×` LLVM), `HashMap` (`1.13–1.18×` LLVM), Ed25519 (`1.13×` LLVM / `1.90×` Rust), ML-KEM (`1.09–1.15×` LLVM / `1.40–1.54×` Rust `+simd128`), BLAKE2b (`1.08×` LLVM), SHA-512 intrinsic (`1.07×` LLVM), module size larger than LLVM, no float primitives yet.
5. **JavaScript target:** Elliptic curves X25519 (`1.74×`) and Ed25519 (`5.14×`) vs `@noble` (32-bit limbs vs `bigint`).
6. **GPU:** Metal `par reduce` loses to 18-core CPU on a quiet host. On CUDA ([`docs/perf/CUDA-BLACKWELL.md`](docs/perf/CUDA-BLACKWELL.md)): Clever now beats `sppark` on Pasta `Fq` (**111.1%** Blackwell / **103.5%** L4) and Poseidon2 `p2gl64` (**111.7%** partial / **144.5%** canon on L4) and beats NVIDIA `cuda-samples` on N-body FastF32 (**107.5%** Blackwell / **120.7%** L4); the remaining small CUDA gap is Tiled Exact IEEE-754 N-body (**91.6%** Blackwell / **96.3%** L4 vs `cuda-samples` `tiled_exact`), plus `p2gl64` v3 has not yet been timed live on Blackwell (G4 returned 503 after the `#pragma unroll 1` fix; verified on L4).
