# cleverc

For the native LLVM mirror, see [the compiler flags, caches, NatIR examples
and tests](tests/mirror/FTL.md).

A self-hosted CleverLang compiler written in pure CleverLang (`src/*.clvr`, one package
`cleverc`, no `unsafe`, no `extern`). It compiles CleverLang to C11 that links against
CleverLang's own runtime (`runtime/clever_heap.h`, `runtime/clever_io.c`) and is built
with clang; it also runs as WebAssembly (`wasm/`).

**Experimental software.** cleverc is under active development: the language it accepts, the
C and WebAssembly it emits and its command line may change without notice. Do not rely on it
for production builds yet.

See [CLEVERC_READY.md](CLEVERC_READY.md) for the status report: supported language,
packages, the real applications it builds (clever-sat, clever-json), test pass rates,
static checks, bootstrap hashes, proofs, benchmarks and limitations.

For a CleverLang 0.3.0 checkout, export the matching runtime before building.
Its generated `clever_sys.inc` accompanies `clever_io.c`, `clever_sys.c` and the headers.

```sh
export CLEVERLANG=/path/to/cleverlang
export CLEVER="$CLEVERLANG/.lake/build/bin/clever"
export CLEVER_STD="$CLEVERLANG/lib/std" CLEVER_PRELUDE="$CLEVERLANG/Clever/Prelude"
export CLEVER_RUNTIME="$PWD/out/runtime"
"$CLEVER" runtime "$CLEVER_RUNTIME"

./build0.sh                          # stage 0: the Lean `clever` builds out/stage1/cleverc-core
bin/cleverc exe hello.clvr -o hello  # a native executable of main(io: Io) (packages: clever.toml)
bin/cleverc build src/*.clvr -o cc   # split units, parallel clang, content-addressed .o cache
bin/cleverc harness t.clvr -o t      # `clever run`-style test driver: ./t fn args...
bin/cleverc lib lib.clvr -o lib.c    # a C library with the `clever header` export ABI (+ lib.h)
scripts/bootstrap.sh                 # stage1 -> stage2 -> stage3, fixpoint check
scripts/run_cases.sh                 # differential tests against tests/cases/*.expect
scripts/run_errs.sh                  # negative tests: tests/cases/err_*.clvr must be rejected
scripts/run_strict.sh                # tests/strict: stray words, non-ASCII, duplicates (--lean: vs the reference)
scripts/scan_check.sh                # 0.3.0 scan API, native I/O and private system boundary
scripts/multipkg.sh                  # a multi-package build against the Lean compiler
scripts/app_sat.sh                   # clever-sat built by cleverc vs by Lean clever
scripts/prove.sh                     # cleverc's own laws and @noabort proofs (Lean trust root)
scripts/wasm_selfhost.sh             # cleverc as WebAssembly compiling itself in node
scripts/bench.sh                     # cleverc vs Lean clever
scripts/dev.sh                       # development rebuild with the current core
```

Layout of `src/`: `lex` (lexer), `syms`/`ctx` (interner, arenas), `ast`/`parse` (parser),
`pkg`/`resolve`/`modules`/`prelude` (packages, names, module instances, prelude),
`types`/`layout`/`helpers` (types, C layout, per-type helpers), `em`/`emit_*` (check+emit:
`emit_vec` SIMD vectors, `emit_lambda` function values, `emit_conc` concurrency),
`secrecy` (static checks), `emit_fn` (instances, entry points, measures, library ABI),
`rt` (C runtime text), `laws` (proofs), `main` (CLI).

## License

cleverc is licensed under the [Apache License 2.0 with LLVM Exceptions](LICENSE) (`Apache-2.0 WITH LLVM-exception`), like the rest of CleverLang. It covers every version of this repository, including commits made before the license file was added. The C runtime and library code cleverc writes into your compiled program carry no obligations. See [NOTICE](NOTICE).
