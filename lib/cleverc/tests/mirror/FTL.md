# Native mirror compiler

These examples use the native LLVM mirror built from `src/main.clvr`. Its
reference toolchain and differential suite target Clever 0.4.0. The legacy
C driver has a different command line.

Run from a common ancestor of the input, toolchain and output. Use relative
paths without `..` components for the compiler's filesystem capability.
Here `out/ref` is a 0.4.0 checkout under `lib/cleverc`. The compiler looks
for `Clever/Prelude` and `lib/std` in the current directory if you omit
`--toolchain`.

```sh
cc=out/cleverc-mirror
"$cc" flow src/main.clvr -o out/self.flow --toolchain out/ref --dev --cache out/cache --time
"$cc" both src/main.clvr -o out/self --toolchain out/ref -O2 --cache out/cache --jobs 8
"$cc" natir out/ref/tests/io/hello.clvr -o out/hello.natir --toolchain out/ref -O2
../nat/bin/clever-nat compile-ir out/hello.natir -o out/hello -O2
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

Set `NAT_CORE` to a built nat-core executable if it is outside lib/nat/out.
A reference with compiled Lean modules and the 23-API library corpus is
needed for the differential suite. Run these from `lib/cleverc`.

```sh
python3 tests/mirror/ftl.py "$cc" --ref out/ref
COMPILER="$cc" sh tests/mirror/bootstrap.sh out/ref
python3 tests/mirror/differential.py --compiler "$cc" --ref out/ref --libs out/libs040
python3 tests/mirror/differential.py --compiler "$cc" --ref out/ref --libs out/libs040 --standalone-opt
python3 tests/mirror/phase_bench.py "$cc" --ref out/ref --sat /path/to/clever-sat/sat
```

The benchmark copies inputs before editing. It emits one JSON object per
run and checks Flow hashes across worker counts and cached and clean edits.
Use `--baseline BIN --self-dir DIR` with a timer-instrumented earlier
compiler and a matching archived source package for a before/after run.
