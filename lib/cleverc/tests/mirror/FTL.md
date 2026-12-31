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
"$cc" run tests/io/hello.clvr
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
| `--backend=llvm` | An executable through an installed LLVM (18 or newer) and a linker. On a Mac the `libLLVM.dylib` beside `opt` and `llc` compiles in this process, with no `.ll` or `.bc` file; elsewhere, or without a usable one, the tools run. `CLEVER_LLVM_INPROC=0` always runs the tools and `CLEVER_LIBLLVM` names another library. `--time` says which it was (`by=`). With `--dev`, LLVM runs at `-O0`, without `opt`. |
| `-O0` | No optimizer |
| `--dev`, `-O1` | No Flow passes, unless `--require-noabort` is given; `lib/nat` at level 1. |
| `-O2` (default) | Flow runs only its semantic passes: Linear removes checks it proves redundant, zero fills and ghost code go, and borrow facts travel as NatIR attributes. `lib/nat` does the rest at its level 2. |
| `-O3` | The whole Flow pipeline, then `lib/nat` at level 3. Slower to compile. On the SHA-256 example the code runs 20% fewer instructions and takes 8% fewer cycles than with `-O2`, and about as many as through `natir -O2` and `clever-nat`. |
| `--rt-cache DIR` | Where the compiled runtime object is kept (default: `--cache`, else `lib/cleverc/out` under the toolchain) |
| `--cache DIR` | Per-function Flow cache, prelude images, the tickets of whole builds, and what `exe` keeps per function (below) |
| `--jobs N` | Upper bound on the threads for parsing, core checks, lowering, Linear, building NatIR and `lib/nat` (default 32; building NatIR uses at most 16, code generation at most 12). Elaboration runs on one. The output does not depend on it. Small modules use one. |

`lib/nat` gets its SSA module straight from Flow, without NatIR text. Its
per-function passes run on threads, each with a private copy of the functions it
takes, largest first; the results are joined in function order. Only the inliner
sees the whole module and runs on one thread. `--time` shows the parts:
`nat_build` (Flow to SSA; except at `-O3` also Linear and the other semantic passes, so `flow_opt`
and `legalize` are 0), `nat_prep`, `nat_opt` (first scalar round), `nat_inline`,
`nat_codegen` (all later passes to machine code), `nat_join`, `nat_link`.

With `--cache DIR` an unchanged build is answered from a ticket in `DIR`: when
every source file, manifest, searched directory, prelude and the output still
have the size and modification time they had, nothing else is read. A touched
input is compared by content first. A build with symbolic links or store
dependencies has no ticket. The ticket holds `natBuildId`, a hash of the sources
of `cleverc` with its `rt/`, `lib/nat`, `lib/isa`, `lib/weave` and the modules of `lib/std` that
they import, which `scripts/embed_nat_rt.py` writes: **run the script after changing any of them**, or use a fresh cache directory, because a compiler cannot
see that its own code is newer than the constant says. The compiled runtime (`rt-*.nco`) is
also found by `natBuildId`: another compiler may generate other code for it.

When something did change, `exe --cache DIR` at `-O0`, `--dev` and `-O2` for the native
targets compiles only what the edit reaches. The image is the clean build's, byte
for byte: both take the same way from lowered Flow to `lib/nat` (`src/flow/nat_par.clvr`), where an
unchanged function is only declared, and the first build with `DIR` runs in parallel like any other. `DIR` has two files per program, target and level:

- `incr-*.pack`, the back end (`lib/nat/src/incr.clvr`, `src/flow/nat_incr.clvr`): machine code
  and inliner decisions by the SHA-256 of a function's lowered Flow. Layouts,
  constants, checks, trait instances and callee signatures are all in the lowered code, so
  whatever changes them changes the digest. A caller also depends on the digests of what
  was inlined into it.
  The file is a first part and a tail. An edit of a few functions looks them up in the tail's
  index and replaces only the tail, so the other records are neither decoded nor written.
  When the tail is about a quarter of the first part, the whole file is written again.
- `incr-*.snap`, the front end (`src/slice.clvr`, `src/slice_build.clvr`, `src/slice_stub.clvr`):
  the last source and its lowered functions, also as a first part and a tail. When the edit stays in the bodies of
  plain functions (`fun` and `partial fun`, `main`, those with `@noabort` too), the front end compiles only a slice: the bodies of
  those functions and of what they call, and of the other declarations only those that these
  need. Constants, types, traits, impls and operators are chosen one by one, and an impl or
  operator comes with its type. A one-line edit of `cleverc` itself is a slice of 4 KB out of
  6.5 MB. The slice of the old source must reproduce the recorded digests, and the new one
  must differ from it in the edited functions alone.
  When the bodies would be more than 10 KB, as those behind `main` are, functions that are not
  edited get a stub for a body if they can. What callers may learn of a function besides its declaration
  (effects, allocation, references it keeps, copy-on-write facts, cost, what it does with
  pointers) is in the snapshot from the last full build, and the passes take it from there.
  Every slice also has to come to the same facts as the full build.
  `--backend=llvm --cache` has such a snapshot too, for each level. At `--dev` and `-O0` it holds the
  code that the printer gets, from `-O2` on the lowered code, for the passes behind that copy
  code between functions.

Everything else runs the whole front end and still reuses the machine code: an edit of a signature,
type, constant, import, `inline`, generic or `suspend` function, or contract; a function
that constants are computed with, or that a kernel calls; one that `main` does not reach; new functions; a change of effects or recursion; and
functions that use more than about a quarter of the program even with stubs. At `-O2` also a
change of the size of a function so small that callers unroll loops around it. Programs with `generate`
lines always do. `--time` says which it was (`[slice]`) and what was reused (`[incr]`).
`tests/mirror/exe_incr_cache.py` compares each kind of edit with a clean build.
`tests/mirror/exe_slice.py` checks that errors are the same with and without the cache, for both back ends.
`tests/mirror/exe_fold.py` checks which functions share their code, and that a function of
secrets never does with one of public values.

| ms, M5 Max, load average 9 to 12 | no cache | first build | first edit | next edits |
| --- | --- | --- | --- | --- |
| `lib/nat` `--dev` / `-O2` | 517 / 867 | 604 / 935 | 162 / 316 | 93 / 246 |
| `cleverc` `--dev` / `-O2` | 3410 / 8054 | 3703 / 8555 | 508 / 596 | 320 / 407 |

One run each, with `cleverc` built through LLVM at `-O2` as one module. The edit of `lib/nat` is in
`alignUp`, which is inlined: at `-O2` 14 functions are compiled again, at `--dev` 3.

With `--dev --page-patch`, one line changed in a function that is not inlined, and the output in
a directory without sources (M5 Max, load average about 10, 13 edits, median): `lib/nat` 15 ms,
`cleverc` 32 ms, and about 6 ms more for the start and end of the process.

`run FILE [options] [-- ARGS]` is `exe --dev` into the cache (`--cache`, else
`lib/cleverc/out/run`) and then the program, with its exit status. It goes
through `Proc.run`, so the program's output arrives when it has ended and its
standard input is empty. Use `exe` for interactive programs.

A native program can use the `Fs`, `Out`, `Err`, `In`, `Clock`, `Rng` and
`Args` members that `rt/flow_fs.clvr` and `lib/nat/rt/natrt.clvr` define, and
`Proc`, `Net`, `Jit`, mapped files and directory scans. Domains
(`clever_domain_*`) are not there: the compiler names the call and stops. A
failed check on any thread prints one `trap: <reason>` on standard output and
exits with status 3, as every `clever-nat` program does. Recursion may use the
main thread's real stack (`RLIMIT_STACK`), and 15 MiB on other threads.

`par` and tasks run on up to `CLEVER_THREADS` threads (default: the CPUs, at
most 64), see `rt/flow_threads.clvr`. Threads start with the first work for
them. While there is one, the allocator and the reference counts use no atomic
operations. On Darwin threads come from `libSystem` through the import table in
`lib/nat/src/macho_import.clvr`, where a new function is one line; only images
that use an entry have `LC_DYLD_CHAINED_FIXUPS`. On Linux they come from
`clone`. `tests/mirror/exe_multicore.py` tests all this.

A wasm module has 32-bit memory, but pointers and lengths are `i64`. With a
`main` it exports `main`; without one it exports the program's `export`
functions and `__clever_alloc(bytes)` for slice arguments. A slice is an
address and a length, a float its IEEE 754 bits. `wasm_host.mjs` implements the
imports `env.syscall_N`, `env.fma` and `env.fmaf`. A failed check is a wasm
trap. There is no `Fs` or `Rng`.

`Vec` values stay in `v128` where that pays (`src/flow/vec128.clvr`). A wider
vector is split into 128-bit pieces. A function goes to scalar code when an
operation has no `v128` form, or when it packs and unpacks more lanes than it
saves in arithmetic; functions that pass vectors to each other are decided
together.

`src/flow/nat_rt.clvr` embeds `rt/flow_fs.clvr` and `rt/flow_wasm.clvr`. After
editing them, or any source of `cleverc`, `lib/nat`, `lib/isa` or `lib/weave`, run
`python3 scripts/embed_nat_rt.py` (`--check` in tests). They are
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
| `--jobs N` | Upper bound on the threads for parsing, core checks and Linear (default 32). Set 1 for a serial comparison. |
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
python3 lib/cleverc/tests/mirror/exe_tickets.py "$cc"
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
