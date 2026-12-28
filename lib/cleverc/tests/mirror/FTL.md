# Native mirror compiler

`src/main.clvr` is the compiler: front end, Flow optimizer, LLVM IR printer
and the native and wasm back ends of `lib/nat`, in one program. It targets the
prelude and `lib/std` of this repository. `differential.py` still expects a
0.4.0 reference tree.

Run from a common ancestor of the input, toolchain and output. Use relative
paths without `..` components for the compiler's filesystem capability. The
compiler looks for `Clever/Prelude` and `lib/std` in the current directory if
you omit `--toolchain`.

```sh
# from the repository root
.lake/build/bin/clever c lib/cleverc/src/main.clvr --exe -o lib/cleverc/out/cleverc-unified
cc=lib/cleverc/out/cleverc-unified
"$cc" exe tests/io/hello.clvr -o out/hello --time
"$cc" exe tests/io/hello.clvr -o out/hello-linux --platform linux-x86_64
"$cc" exe tests/io/hello.clvr -o out/hello.wasm
node lib/cleverc/tests/mirror/wasm_host.mjs out/hello.wasm
```

## Executables: `cleverc exe`

`exe FILE -o OUT` goes from source to a finished file in one process. It
writes only the output and, if they are missing, the caches: no NatIR file, no
child process, no clang, linker or `codesign`.

| Flag | Meaning |
| --- | --- |
| `--backend=nat` (default) | Mach-O for `darwin-arm64`, signed ad hoc, or static ELF for `linux-arm64` and `linux-x86_64` |
| `--backend=wasm` (default for `OUT.wasm` and `--platform wasm32`) | A WebAssembly module |
| `--backend=llvm` | As `bundle`: writes `OUT.ll` and `OUT.flow`. Linking them needs `scripts/link-llvm.sh`, that is LLVM and a linker. |
| `-O0` | No optimizer |
| `--dev`, `-O1`; `-O2` (default) | Flow runs only its semantic passes: Linear removes checks it proves redundant, zero fills and ghost code go, and borrow facts travel as NatIR attributes. `lib/nat` does the rest at its level 1 or 2. |
| `-O3` | The whole Flow pipeline, then `lib/nat` at level 3. Slower to compile. On the SHA-256 example the code runs 20% fewer instructions and takes 8% fewer cycles than with `-O2`, and about as many as through `natir -O2` and `clever-nat`. |
| `--rt-cache DIR` | Where the compiled runtime object is kept (default: `--cache`, else `lib/cleverc/out` under the toolchain) |
| `--cache DIR` | Per-function Flow cache and prelude images |

A native program can use the `Fs`, `Out`, `Err`, `In`, `Clock`, `Rng` and
`Args` members that `rt/flow_fs.clvr` and `lib/nat/rt/natrt.clvr` define. `Net`,
`Proc`, `Jit`, `Threads`, mapped files and directory scans are not there yet:
the compiler names the call and stops. Use `bundle` for them. A failed check
prints `trap: <reason>` on standard output and exits with status 3, as every
`clever-nat` program does. `par` and tasks run on one thread. Recursion may
use the main thread's real stack (`RLIMIT_STACK`).

A wasm module has 32-bit memory, but pointers and lengths are `i64`. With a
`main` it exports `main`; without one it exports the program's `export`
functions and `__clever_alloc(bytes)` for slice arguments. A slice is an
address and a length, a float its IEEE 754 bits. `wasm_host.mjs` implements the
imports `env.syscall_N`, `env.fma` and `env.fmaf`. A failed check is a wasm
trap. There is no `Fs` or `Rng`.

`src/flow/nat_rt.clvr` embeds `rt/flow_fs.clvr` and `rt/flow_wasm.clvr`. After
editing them run `python3 scripts/embed_nat_rt.py` (`--check` in tests). They are
written in the runtime dialect of `lib/nat/rt/natrt.clvr`.

## Flow, LLVM IR and NatIR

```sh
cc=out/cleverc-unified
"$cc" flow lib/cleverc/src/main.clvr -o out/self.flow --dev --cache out/cache --time
"$cc" both lib/cleverc/src/main.clvr -o out/self -O2 --cache out/cache --jobs 8
"$cc" natir tests/io/hello.clvr -o out/hello.natir -O2
lib/nat/bin/clever-nat compile-ir out/hello.natir -o out/hello -O2
out/hello
```

| Flag | Application Flow pipeline |
| --- | --- |
| `--no-opt`, `-O0` (default) | Lower and legalize without the optimizing passes |
| `--dev`, `-O1` | Local folding, range simplification and dead code removal |
| `--standalone-opt`, `-O2`, `-O3` | Full pipeline with inlining, promotion, Linear and scheduling |
| `--require-noabort` | Reject failed checks. A dev request uses the full optimizer for this proof. |
| `--jobs N` | Upper bound on logical Linear tasks (default 32). Set 1 for a serial comparison. |
| `--cgu N` | Partition LLVM output into N shards for parallel external code generation. |

`--time` reports wall milliseconds and Flow counters on stderr. Add the
phases **except** `flow_linear`, which is part of `flow_opt`. Scheduling
is separate. Emission includes writing the file and, for `bundle`, building
the system runtime with full optimization. External linking and process
startup and teardown are outside the phase measurements.

## Caches

The default prelude image directory is `lib/cleverc/out` under the toolchain.
`--cache DIR` redirects prelude images and enables the per-function Flow
cache. Use a trusted local directory. Remove it to force a cold build.
Unreadable or corrupt entries are treated as misses and writes are best
effort. Prelude files are read to hash their contents. On a hit the compiler
relocates syntax IDs without tokenizing or parsing the prelude again.

Flow keys include the mode, platform, module context, local body, sites and
transitive call graph. Recursive components invalidate together. Changes to
the site count can invalidate unrelated functions. The compiler optimizes
identical bodies once and keeps each original symbol in output order.
`hits` and `stored` count unique functions only. The `folded` counter
counts the remaining copies.

Regenerate `src/wire/prelude_codec.clvr` with `python3 scripts/prelude_codec.py`
when the syntax schema changes. Review the offset mapping when adding arena
references. Change the image version on parser semantics changes and the
Flow domain in `src/flow/cache.clvr` on optimizer or encoding changes.

## Tests and measurements

`exe` is tested from the repository root. The scripts print what they skip and
the known gaps of the front end by name.

```sh
python3 lib/cleverc/tests/mirror/exe_programs.py "$cc" --docker
python3 lib/cleverc/tests/mirror/exe_cases.py "$cc" --levels=-O2
python3 lib/cleverc/tests/mirror/exe_cases.py "$cc" --backend=wasm --levels=-O2
```

Set `NAT_CORE` to a built nat-core executable if it is outside lib/nat/out.
A reference with compiled Lean modules and the 23-API library corpus is
needed for the differential suite. Run these from `lib/cleverc`.

```sh
python3 tests/mirror/ftl.py "$cc" --ref ../..
COMPILER="$cc" sh tests/mirror/bootstrap.sh out/ref
python3 tests/mirror/differential.py --compiler "$cc" --ref out/ref --libs out/libs040
python3 tests/mirror/differential.py --compiler "$cc" --ref out/ref --libs out/libs040 --standalone-opt
python3 tests/mirror/phase_bench.py "$cc" --ref out/ref --sat /path/to/clever-sat/sat
```

The benchmark copies inputs before editing. It emits one JSON object per
run and checks Flow hashes across worker counts and cached and clean edits.
Use `--baseline BIN --self-dir DIR` with a timer-instrumented earlier
compiler and a matching archived source package for a before/after run.
