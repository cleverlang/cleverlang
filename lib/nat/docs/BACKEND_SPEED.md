# Native compiler speed and diagnostics

Build with `CLEVER=/path/to/clever scripts/build.sh` from `lib/nat`. The driver
accepts the same controls for source builds and NatIR.

```sh
bin/clever-nat build bench/kernels/vec.clvr -O1 --stats --time -o out/vec
bin/clever-nat compile-ir tests/bridge/icf.natir -O2 --map --stats --time -o out/icf
bin/clever-nat compile-ir tests/bridge/icf.natir --target linux-x86_64 \
  --regalloc=linear --no-icf --no-rt-cache --verify -o out/separate
```

## Choosing passes

* `-O0` runs SSA construction and cleanup. `-O1` adds one scalar optimization
  round. Both use linear scan by default.
* `-O2` (default) and `-O3` share the optimizing pipeline. Both use graph
  coloring up to 384 virtual registers and linear scan above that threshold.
  The count excludes physical registers and precedes spill rewriting.
* `--regalloc=auto|linear|graph` selects the policy. Forced graph coloring can
  exhaust memory on large generated functions. The older `--linear-scan`
  spelling and `--ls-vregs N` threshold override remain available.
* `--no-icf` disables identical-function folding. With `--icf` (default),
  internal functions can share an address if their signatures, flags, facts,
  slots and normalized bodies agree. Symbols used as function pointers,
  exports and runtime functions keep their identities. Use `--map` to inspect
  the resulting addresses.

## Runtime objects

The driver caches the runtime for `build` and `compile-ir` under
`~/.cache/clever-nat`. Use `--rt-cache DIR` or set `NAT_RT_CACHE` to choose a
directory. Use `--no-rt-cache` or an empty `NAT_RT_CACHE` to compile the runtime
together with each application. The cache contains executable code. Choose
a directory controlled by the user running the compiler.

The filename includes the target and runtime ABI hash and a hash of the
backend revision and options. Bump `RT_REVISION` in `src/rtmemo.clvr` when a
backend change invalidates generated runtime code. A miss builds a runtime
object and publishes it by atomic rename. An unreadable or damaged entry
is rebuilt. A failed write still permits in-memory linking. `--stats` reports
the cache outcome and the number of application functions folded or allocated
by linear scan. An image linked against the precompiled runtime may include
unused runtime functions and can be larger than a whole-program build.

The library entry `natCompileIrBytes` takes no filesystem capability and
remains equivalent to `compile-ir --no-rt-cache`. Hosts can retain a blob
from `natPrecompileRuntime` and call `natLinkWithCachedRuntime` for each app.
The explicit CLI commands `precompile-rt` and `link-cached` also accept a
library with additional exports.

## Reproduction

Set `CLEVER` to the reference compiler. The full-language suite uses that
frontend to lower the repository's expectation calls to NatIR, with this
worktree's backend for native execution. The standalone source parser has
a smaller language subset. Run its coverage survey with `--frontend standalone`.
The x64 and Linux ARM64 checks require Docker.

```sh
python3 scripts/test_speed.py
sh scripts/test_api.sh
python3 scripts/test_bridge.py
python3 scripts/test_bridge.py --flags=--regalloc=linear
for target in a64 x64; do
  python3 scripts/run_cases.py --frontend clever --target "$target"
  python3 scripts/run_cases.py --frontend clever --target "$target" --via-ir --regalloc linear
done
scripts/weave_cases.sh
scripts/weave_cases.sh --regalloc=linear
scripts/bench_scale.sh
scripts/bench_scale.sh 16000 linear
python3 scripts/bench_speed.py out/before --baseline >out/before.jsonl
python3 scripts/bench_speed.py out/nat-core >out/after.jsonl
```

Save the original core as `out/before` before rebuilding. Each JSON line
records a workload, optimization level, mode, wall samples in milliseconds,
the last pass profile and process CPU samples in milliseconds. NatIR rows
also record folding and cache settings and the preliminary invocation time.
The preliminary invocation can hit an existing cache. For a cold fill, use
a fresh cache directory. Wall time includes driver startup, input and output.
The CLI's `--time` total covers compilation through writing the image after
reading inputs, including runtime cache work. Per-pass timings are diagnostic
and do not cover every operation.
