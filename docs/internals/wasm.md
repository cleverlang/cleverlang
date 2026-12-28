# The wasm routes

## `clever wasm F -o out.wasm`: through LLVM (the default)

1. Flow is lowered as for C (small literal loops expanded), optimized, and legalized for wasm
   by `Legalize.legalizeWasmC`: `U128` becomes `(lo, hi)` pairs of `i64`, 128-bit division uses
   the Flow helper, and `mulhiU 64` stays one instruction.
2. The C backend's `wasm32` dialect prints freestanding C with no `__int128` and no runtime
   library. It defines its own `memcpy`, `memmove` and `memset`, since wasm MVP has no bulk
   memory.
3. clang links it (`CLEVER_CC`, else the first clang with the wasm32 target) with
   `-mcpu=mvp -mmultivalue`, the experimental-mv ABI (a `U128` result comes back as two `i64`
   results) and `--no-wasm-opt`, plus `-msimd128` for a module that uses `Vec`. Memory is a
   64 KiB shadow stack first (an overflow wraps below address 0 and traps), then the data, then
   `__heap_base`. The optimization flag is `-O3`; `CLEVER_WASM_CFLAGS` replaces it
   (`wasmCFlags` and `wasmCOptFlags` in `Clever/Driver.lean`).

`mulhiU 64` is printed as `clv_mulhi64`: four 32×32 multiplies with an empty `asm` on one
input half. Without the `asm`, LLVM recognizes the textbook expansion, folds it back into an
`i128` multiply and calls `__multi3`, which is what Rust's wasm build of Poseidon2 spends
about 45% of its time in. With it, the multiplies stay inline.

Measured while building this route (Poseidon2, M5 Max, Node 24):

- With Binaryen on `PATH`, clang runs `wasm-opt -O3` after linking. That makes the output
  depend on the machine and turns on sign-ext and mutable-globals, and it did not help, so the
  route passes `--no-wasm-opt`.
- `-O3 -mllvm -inline-threshold=100`, the best setting for the older `__int128` route, is 9–13%
  slower here on canonical Poseidon2 and ties on the noncanonical one; plain `-O3` is the default.
- Expanding small loops before LLVM, as for C, made `-O3` 7–20% faster than keeping them rolled,
  for modules 1.7–1.9× larger.

The trusted base of this route includes clang, LLVM and wasm-ld; `clever trust` says so.

## `clever wasm F --direct -o out.wasm`: Clever's own emitter

A Wasm 2.0 emitter with no clang, LLVM or wasm-opt, whose passes (stackification, local
coalescing, peephole rewrites, instruction selection) are proven to refine their input
(`proofs/wasm_audit.lean`). It does not emit float primitives (a module that needs one is refused, and `clever wasm` without
`--direct` compiles it), and its modules are larger than LLVM's.
Design, proofs and measurements: [perf/WASM-DIRECT.md](../perf/WASM-DIRECT.md).

## `clever wasm F --nat -o out.wasm`: through NatIR

Flow becomes NatIR, as for `clever c --natir`, and `lib/nat/src/wasm` (`natwasm`, a CleverLang program)
writes the module: no clang, LLVM or wasm-opt. `clever` builds `natwasm` once into the build cache. The
module has the ABI of the other two routes. Floats and SIMD are emitted; `fma` is computed in software, since
wasm has no such instruction. `Vec` values reach `natwasm` already split into scalars, so programs that depend on
SIMD, like ChaCha20-Poly1305, are slower than with the other routes. Exports and imports cannot have `Vec`
parameters or results, and imports come from `env` only. Nothing about this route is proven; it is tested on
`tests/cases` (`python3 tests/natir/wasm.py --cases`). `cleverc exe F -o out.wasm` uses the same emitter in one
process. Sizes and speed: [COMPILE_SPEED_05.md](../COMPILE_SPEED_05.md).

An earlier, unverified direct emitter was removed on 2026-11-14; the wasm-only optimizer steps
in [OPTIMIZER.md](../guides/OPTIMIZER.md) were written for it.
