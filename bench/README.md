# Benchmarks

Every benchmark, and every implementation Clever is compared against, lives here; nothing in
`tests/` depends on this folder. Each benchmark checks that every implementation produces the
same result before it reports a time.

| Folder | What | Compared against |
|---|---|---|
| `scoreboard.py`, `scoreboard/` | the overall scoreboard ([docs/perf/SCOREBOARD.md](../docs/perf/SCOREBOARD.md)) | Rust crates, AWS-LC, OpenSSL |
| `poseidon2/` | Poseidon2 permutation: native, wasm, both wasm routes, the lazy-field variant | Plonky3, Rust (`rust/`) |
| `crypto/` | `pasta`, `sha2`, `x25519`, `blake2b`, `fields` (prime-field arithmetic) | Rust crates, AWS-LC, OpenSSL |
| `base64/`, `utf8/` | Base64 encoding, UTF-8 validation | simdutf |
| `text/` | lib/std's float and integer text and parsing, UTF-8 check, search, Base64 ([docs/perf/TEXT.md](../docs/perf/TEXT.md)) | ryu, zmij, itoa, fast-float2, atoi_simd, simdutf8, memchr, base64, base64-simd, Rust std |
| `json/` | JSON validation, minification and parsing to a tape | simdjson |
| `i8mm/`, `sme2/` | signed int8 matrix product, 256³ and 1024³, on SMMLA and on the SME tile (`SIMD_I8MM_RECEIPTS.md`, `SIMD_SME2_RECEIPTS.md`) | the same product on SDOT (and SMMLA), in Clever |
| `map/`, `tasks/`, `forkjoin/` | ordered maps, the task runtime, fork-join | Rust `BTreeMap`, tokio, rayon |
| `gpu/` | Metal: n-body, kernels (Poseidon2, MSM, reductions) | the CPU build |
| `js/` | the JS target | wasm, @noble |
| `compiler/` | Clever itself: the proof checker, proofs, the optimizer, the kernel on wasm | Bend's checker, earlier builds |

Rules for numbers (docs/perf): run on the host with the load recorded, alternate the order of
implementations, treat a difference under 5% as a tie, and measure each competitor in its
fastest deployed configuration.
