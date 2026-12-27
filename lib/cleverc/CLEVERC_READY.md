# cleverc — status report (v4: the three tracks unified, fast generated code)

`cleverc` is a self-hosted CleverLang compiler written in pure CleverLang: 44,267 lines in 60
files of `src/` (one package `cleverc`; 0 `unsafe`, 0 `extern`; the Lean reference compiler
accepts it: `scripts/leancheck.sh` → `ok: 1547 functions`). It compiles CleverLang to C11
linked against CleverLang's runtime, to WebAssembly through C, and directly to WebAssembly
and JavaScript. Measured on an Apple M5 Max on 2026-11-28; `receipts/v4_*` hold every output
named below. Main is at the commit that adds this report; nothing is pushed.

v4 merges Track 2 (`feat/full-static-checks`) and Track 3 (`feat/backends-security-pkg`) into
Track 1's main, closes the err_* cases the merge exposed, and rewrites the hot paths of the
generated C so that zeclever runs as fast as its Lean build.

| | v3 (`868a16e`) | v4 (this report) |
|---|---|---|
| Differential cases (`tests/cases`) | 255 / 255 | **255 / 255**: dev core, stage2 core, stage2 under ASan + UBSan with `clv_heap_used == 0` (`receipts/v4_cases_stage2.txt`, `v4_cases_asan_stage2.txt`) |
| Negative cases (`err_*`) rejected | 279 / 648 | **648 / 648** (`receipts/v4_errs.txt`) |
| False positives | — | **0**: the 255 cases, cleverc's `src/`, zeclever (main + tests), clever-redis, clever-sqlite, clever-browser, clever-sat, clever-json all accepted; `scripts/run_pos.sh` identical to Track 1 alone (258 accepted, the same 42 standalone `lib/crypto` rejections) |
| Bootstrap | stage2 == stage3 | **holds**: stage2 C == stage3 C, stage2 binary == stage3 binary (`receipts/v4_bootstrap.txt`) |
| Security hardening (`scripts/sec_check.sh`) | — | **all checks pass**: 0 / 64 key words left after erasure at -O1..-Os, `--dit`, `--sandbox` Seatbelt EPERM matrix, `secrets --verify-bin` (`receipts/v4_sec_check.txt`) |
| Packages / workspaces (`scripts/pkg_check.sh`) | — | **24 / 24** (`receipts/v4_pkg_check.txt`) |
| `@noabort(strict)` (`scripts/noabort_check.sh`) | — | **12 / 12** reference fixtures, clever-redis (22) / clever-sqlite (30) / cleverc cores, 8 + 8 probes (`receipts/v4_noabort_check.txt`) |
| Proofs (`scripts/prove.sh`) | 16 laws | **16 / 16 laws**, every `@noabort(strict)` function free of trap sites (`receipts/v4_prove.txt`) |
| WebAssembly self-host | identical | **wasm C == native C** (5,128,516 bytes), 8 / 8 programs (`receipts/v4_wasm.txt`) |
| Direct JS / Wasm backends | — | 105 of 255 cases each (Track 3: 98); no case that passed regressed |
| zeclever replay vs Lean | 0.31 s / 0.03 s (~10×) | **34.9 ms / 35.2 ms (0.99×)** |
| clever-browser render vs Lean | 217 ms / 31 ms (~7×) | **75 ms / 45 ms (1.7×)** |

## 1. Milestone 1: the merge

Commits `a042df3` (Track 2), `c465f2c` (Track 3), `c9c7490` and `0cabb0e` (the remaining
err_* rules).

**Track 2 (static checks).** One conflict, `main.clvr`'s `compileProgram` call; the checks run
after compilation. Track 2 was written against the v2 compiler. On Track 1's main, 10 of the
255 cases and 2 zeclever files were wrongly rejected. Each rule was fixed, not disabled:
`cap class X models M` is an alias with `FL_CAPMODEL`, not a top-level `type`; FastF32
locals declared with the type; unsuffixed float literals adopt FastF32; a receiver typed by a
type parameter takes its bound's `Codec` marker; `macro fun` may call a `comptime fun`;
generic impl heads `Box<T>` stand for `This`; a member call on another instance of a generic
impl (`Box<Box<T>>`) is not self-recursion; `Slice<R>` allows nested plain records;
`share()` of a non-heap value is not heap work in `par` bodies; `main(io)` of a non-root
file; a move of `io` in an `if` branch that returns.

45 err_* cases had been rejected on Track 2 only because v2 lacked the feature (capabilities,
`withMappedFile`, unsafe code, record views, `par reduce` grain, FastF32 laws and consensus).
Two parallel branches added the real rules: `src/check_caps.clvr` and Track 2's capability
rules re-pointed at the alias form (21 cases), and `src/check_unsafe.clvr` (24 cases).

**Track 3 (hardening, packages, noabort, direct backends).** Conflicts in `main.clvr`,
`rt.clvr`, `secrecy.clvr` and `bin/cleverc`:
- `rt.clvr` keeps Track 1's division-free `cap >= 2^40` rule, the reference's.
- Track 3's `pkgLoad` replaces `loadPackages`. Dependency directories now go through
  Track 1's `--link` pairs (vendored symlinks). Content hashes now include `.clv` files: the
  store's crypto package is all `.clv`, and its pin did not match before.
- `bytesLess`, defined twice, is deduplicated; Lean rejected the duplicate.
- The noabort checker treats `checkedU8` as a checked narrowing. Track 3's probe file was
  made valid under the full checks.

## 2. Milestone 2: generated-code speed

Profiling (xctrace / `sample`, cycles and instructions from `/usr/bin/time -l`) found these
causes, fixed in `fc64241`:

| cause | fix |
|---|---|
| module constants computed by `const fun`s (`const XIM = F.cmont(XI)`, Montgomery forms in every BN254 / BLS12 tower) were re-evaluated at every use: 6.2 G instructions for zeclever's replay vs Lean's 0.48 G | folded at compile time by the const-fun interpreter (static `X.f(..)` calls of module instances added), emitted as C literals; a const-fun call with constant arguments folds the same way; what the interpreter cannot run is computed once per use site (`src/emit_cfold.clvr`) |
| `Vec<T, N>` lanes as a struct array (scalar code for blake2b, sha256, png filters) | a union of the lanes and a clang vector type with the same layout; element-wise unsigned ops, shifts / rotations, min / max / saturating, comparisons, blend are single vector expressions (NEON) |
| `addCarry` as two `__builtin_add_overflow` + `||` | `__builtin_addcll` / `__builtin_subcll` (adcs / sbcs chains) |
| small constant loops (field limbs) left as loops | `#pragma clang loop unroll(full)` for ≤ 16 iterations over constant bounds |
| `inline fun` emitted as a plain external function | `static inline` `always_inline`, its body in the shared header of split builds |
| `sha256Rounds4` / `sha256Sched4` (prelude `@hw`) ran their reference bodies | Arm SHA2 instructions first, the reference body for other targets (the reference's scheme) |
| `X.sub(0, X.len)` passed as `&mut Slice` was copied in and out (the DOM node array of the browser, every page) | the buffer itself is passed |
| copy-on-write check and push slot were runtime calls | inline fast paths |
| shared `&Bytes` parameters re-read their header (NULL-able handle, aliasing) | `restrict`, and data pointer / length read once at entry for indexing, `len`, word loads |
| no inlining across split units | `bin/cleverc build` links with ThinLTO by default (`CLEVERC_LTO=0` turns it off) |

**Runtime** (`receipts/v4_runtime.txt`; best of 11 wall-clock runs, outputs identical
between all three builds). The machine had a load average of about 10 from unrelated work
during these runs, so absolute times are noisy; the cycle counts are a second check.
"Before" is this tree at `0cabb0e` (the merged compiler before the codegen work).

| workload | before | after | Lean | after / Lean |
|---|---|---|---|---|
| zeclever `replay-conformance 401` (checkpoint 400) | 307.3 ms | **34.9 ms** | 35.2 ms | **0.99×** (cycles 112 M vs 112 M; instructions 461 M vs 472 M) |
| clever-browser `render tests/acid_test.html` | 155.2 ms | **75.1 ms** | 44.7 ms | **1.68×** |
| clever-sqlite, 20k-row insert / index / query script | 1799.7 ms | **1106.1 ms** | 984.5 ms (`--release`: -O3, ThinLTO) | 1.12× |
| clever-redis, `redis-benchmark -n 200000 -P 16` SET / GET / INCR / LPUSH | 728.2 ms | **694.9 ms** | 682.7 ms (`--release`) | 1.02× |

**Build time.** ThinLTO costs link time. Cold builds measured under the same load (noisy):
zeclever ~20 s, clever-browser ~9 s. v3 measured 3.5 s and 3.0 s on a quiet machine without
LTO. Incremental builds keep per-unit caching: only `inline fun` bodies live in the shared
header. Putting all small functions there too gave no speed with ThinLTO on and broke
one-unit rebuilds, so it is off (`INLINE_MAX` in `src/emit_inline.clvr`).

## 3. Real applications (`receipts/v4_app_*.txt`, stage2 core)

| application | result |
|---|---|
| zeclever | tests entry point: **48 / 48** fixture commands identical to the Lean build; CLI **3 / 3** |
| clever-browser | **6 / 6** renders identical (PNG bytes, `--dump`, logs, `tui --snapshot`) |
| clever-sqlite | interop 9 / 9 with sqlite3; 500 sessions identical to the Lean build (stdout, stderr, status, file bytes); crash recovery 48 / 48; 2,000 fuzzed files identical |
| clever-sat | 360 CNFs × {plain, LRAT}: **720** identical runs |
| clever-json | header == `dist/clever_json.h`; 318 JSONTestSuite files × 5 modes identical |
| clever-redis | redis-cli sessions byte-identical to Redis 7.4.2 and to the Lean build; 4 × 500 random sequences: 0 disagree with Redis / Valkey; vs the Lean build 122,749 commands, 0 differ; framefuzz 5,000 frames 0 differ; AOF crash safety 40 crashes + 8 kill -9 recovered. **See caveats: the full script did not complete cleanly in one run.** |

## 4. Honest caveats

- **clever-browser is still 1.7× slower than its Lean build.** The gap is in the PNG deflate
  match finder (`longestMatch` / `parseLazy`): the cleverc build retires 2× the
  instructions there, all checked-arithmetic and bounds checks that the reference's range
  analysis proves away (`cand - 1`, `c + best - 1`, window bounds). Clang cannot prove them
  from the C. Closing it needs a range-based check eliminator in cleverc, which is not
  done. The JS engine (jsExec) is also slower, for the same reason.
- **clever-sqlite** is 1.12× behind the Lean `--release` build (-O3 + ThinLTO).
- **clever-redis full-script flakiness.** `scripts/app_redis.sh` ran 4 times. Every
  differential comparison passed in all runs. But one run failed the AOF crash step's sizing
  run ("acked 0 sent 0"), one more did the same, and two had one malformed frame where
  **Redis and Valkey** (the references) returned `<NOCONNECT>` while the cleverc build
  answered. Run on their own right after, the frame fuzz (0 differ) and the crash step (all
  48 recoveries) pass, every time they were tried. Port exhaustion under load was suspected
  but not confirmed (no TIME_WAIT sockets were seen). This needs a quiet-machine rerun.
- **Restrict / caching soundness** rests on the borrow rules: shared borrows of a buffer
  cannot meet a `&mut` of it in one call, and writes to a shared block copy first. Every
  case, ASan sweep and application agrees. `&mut` parameters are not `restrict`: no gain
  was measured, so the risk was not taken.
- **Direct JS / Wasm backends**: 105 of the 255 cases; the rest are not lowered (warning,
  trapping stubs).
- **Concurrency**: `par` / `par for` / `par reduce` still run sequentially; tasks are threads
  run one at a time.
- `lib/crypto` files checked *standalone* hit 42 rejections (secrecy rules and literal
  typing); this is unchanged since Track 1. The same files compile inside zeclever and
  clever-browser.
- Earlier caveats still hold: views of heap-element buffers are copied in and out (whole
  `Slice` views now are not), Map / Set are sorted buffers, model-mode capabilities only,
  `@derive(Eq, Ord, Show)` uses built-ins, lambdas are clang blocks.

## 5. Reproducing

```sh
scripts/bootstrap.sh                                         # stage2 == stage3
export CLEVERC_CORE=$PWD/out/stage2/cleverc-core
scripts/run_cases.sh; scripts/run_errs.sh; scripts/run_pos.sh
CHECK_HEAP=1 CFLAGS="-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=undefined" scripts/run_cases.sh
scripts/sec_check.sh; scripts/pkg_check.sh; scripts/noabort_check.sh
scripts/prove.sh; scripts/wasm_selfhost.sh; scripts/leancheck.sh
scripts/run_cases_direct.sh js; scripts/run_cases_direct.sh wasm
scripts/app_{sat,json,browser,zeclever,redis,sqlite}.sh
```

Track reports kept for detail: `CLEVERC_CHECKS_READY.md` (Track 2),
`CLEVERC_BACKENDS_SEC_READY.md` (Track 3); v3's application details are in git history
(`git show 868a16e:CLEVERC_READY.md`).

## Appendix A: architecture as of v2 (still current)


```
src/pkg.clvr       clever.toml ([package] name, [deps] name = { path = .. }), header scan
                   (package / import lines), dependency loading through [deps] (std falls
                   back to --std DIR), path folding (the Fs capability refuses `..`)
src/resolve.clvr   gnames across packages: a root file's and std's public names keep their
                   source names; another package's are `pkg::name`, private ones
                   `pkg::file::name`; resolution file > package > explicit import > `.*`
                   import (two `.*` packages declaring a name: ambiguous); visibility errors;
                   locals shadow (a name bound in a declaration is not renamed in it)
src/prelude.clvr   embedded prelude source (fsFail, net*, enum Ordering), and the reference's
                   Clever/Prelude/hw.clvr + gpu.clvr loaded as source (--prelude DIR)
src/modules.clvr   `module M(params) { .. }` / `instance X = M(args)`: each instance re-parses
                   the module's tokens; members become X$d, value parameters constants, instance
                   parameters the bound instance (functors: Quad(F: Fld))
src/emit_vec.clvr  SIMD Vec<T, N> (a struct of lanes; every operation a lane loop that clang
                   vectorizes): constructors, splat/from/loadLe/loadBe/load/loadPartial,
                   storeLe/storeBe/store/storePartial, lane arithmetic, saturating and signed
                   forms, shifts/rotations, mulHi/mulWide/mulHiDbl, comparisons, blend,
                   reductions, laneMask/maskBits, concat/halves, shuffles, lookup16/32/64,
                   tbl16, (de)interleave, compressLanes; byte words of arrays; views:
                   X.sub(o, n) passed as &mut (copied in and out), copyFrom, fill, Array.sub
src/emit_lambda.clvr  function types `(A, &B) -> R` / `Fn<..>`, lambdas, function values
                   (clang blocks: inline literals see the enclosing locals; escaping ones are
                   Block_copy'd; a `var` a lambda assigns is __block)
src/emit_conc.clvr structured concurrency on a sequential schedule: par(..), scope/spawn/await,
                   locked/actor classes, Locked/ActorRef/Atomic boxes, Channel queues
src/secrecy.clvr   the static checks of §4 (secrecy labels, moves, call borrows, declaration
                   rules)
emit_fn.clvr       recursion measures (`decreases (..)` of functions, lexicographic, checked
                   at entry within the recursive group: SCCs of the call graph), externs
                   (`models g`; a weak trapping stub otherwise), `cleverc lib` (the C export
                   ABI of `clever header`: (pointer, length) pairs, a header next to the C)
wasm/              cleverc as WebAssembly: freestanding libc shim, a size-class heap over
                   memory.grow, an in-memory Fs host, 128-bit compiler-rt helpers, the node
                   driver run.mjs
```

Smaller additions: `val (..) = io` and record destructuring; `Buf<T>.zeros` (v1 silently
returned an empty buffer); `String(b)`, `copyRange`, `toBuf`, `swapWith`, `compareTo` on any
buffer, `codepoints()`, `isPlain<T>()`, `isWord<T>()`, `byteSwap`; extension members of
scalars and floats (std's `F64.exp`, `toStr`, `toFixed`) and `Bytes` → `Buf<T>` extensions;
user `impl Eq` used by `==`; built-in structural `compare()`; field defaults over earlier
fields; named arguments evaluated in source order; `X.chunks(k)` (run-time size) and chunk
loops over views, arrays and enclosing chunks; harness `\uXXXX` / `\xHH` string arguments.

Bugs fixed on the way (all pre-existing in v1): `x.value` on a record local returned the
record (taken for a smart-cast optional's `.value`); the harness dropped owned heap arguments
the callee had already dropped (a double free); a field of a temporary lost the temporary's
declaration (C did not compile); a record and an enum reaching each other through a buffer
were typedef'd in the wrong order.

v3 adds: `src/derive.clvr` (derives, `by`, the per-file generated sources), `src/emit_traits.clvr` (operators, `get`/`set`, diverging operands, `par reduce`, `gpuLoadTile`), `src/consteval.clvr` (`const fun` and `macro fun` at compile time), `src/emit_unsafe.clvr`, `src/sha256.clvr` (package content hashes), `src/emit_caps.clvr` / `src/emit_app.clvr` (capabilities), `src/emit_records.clvr` (record views).

## Appendix B: the static checks of v2 (still made)

The rules v2 introduced (the v3 additions are in §1, "Static checking"):

- **secrecy** (`src/secrecy.clvr`, the reference's `Core/Secrecy` rules): labels from
  `Secret<..>` declarations (parameters, results, fields, annotations, elements of arrays and
  slices), inferred for unannotated locals; *no secret control flow* (if / when / while
  conditions, `&&` / `||`, `for` bounds, `ctz` / `clz`), *no secret addresses* (indices, load
  and store offsets, `sub` ranges, lookup indices, `compressLanes`), *no secret traps*
  (checked `+ - *`, `/`, `%`, negation, shifts / rotations by a secret amount, `checked..()`,
  loop measures), *no leak by typing* (arguments, results, record fields, assignments,
  stores, `fill` / `push` / `copyFrom` / vector stores into public memory, `&mut` borrows must
  match exactly); `@hw` intrinsics take and give secrets; enum fields cannot be secret;
- **moves**: a heap value or a capability used where an owned value is taken (`val`,
  assignment, owned arguments, constructors) is moved; reading it again is an error that
  names the move; `if` / `when` branches start from the same state and join (a diverging
  branch does not count); an outer local moved in a loop body and not reassigned there is
  moved on the next iteration; task / actor / lock handles are copied, not moved;
- **borrows of one call**: a place borrowed `&mut` by one argument cannot be borrowed by
  another (two `X.sub(..)` views of one buffer are left to the run-time check, as in the
  reference);
- **assignability**: `val` locals and by-value parameters cannot be assigned, written
  through or borrowed `&mut`; `par for` bodies cannot write outer locals;
- **exhaustiveness**: a `when` over an enum that gives a value must cover every variant (or
  have `else`); an `if` without `else` cannot end a function with a result;
- **declarations**: reserved vector intrinsic names, where `Vec` and tuple types may appear,
  `decreases` measures are `U8 .. U64`, heap elements are not moved out of local buffers,
  `Secret<Secret<T>>`, visibility of imports, unknown packages.

None of these rejects any of the 255 passing programs, cleverc's own sources or the six
applications (cleverc checks its own 22.7k lines with them on every self-build); the
reference's complete checking remains `--verify-with-lean`.
