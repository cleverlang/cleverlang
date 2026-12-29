# cleverc — fast runtime report (range-based check elimination, fixed-length views)

Branch `feat/range-bce-fast-rt`, from the unified v4 (`6d3fe73`). `cleverc` is still pure
CleverLang: 46,442 lines in 61 files of `src/` (one new file, `src/emit_range.clvr`, 1,633
lines), 0 `unsafe` declarations or blocks added, 0 `extern`; the Lean reference compiler accepts
it (`scripts/leancheck.sh` → `ok: 1626 functions`). Measured on an Apple M5 Max on 2026-11-28;
`receipts/fastrt_*` hold every output named below. Nothing is pushed.

| | v4 (`6d3fe73`) | this branch |
|---|---|---|
| zeclever replay vs Lean | 0.99× | **1.00× wall (35.0 / 35.0 ms), 0.99× cycles** |
| clever-browser render vs Lean | 1.68× | **0.92× wall (41.5 / 44.9 ms), 0.92× cycles** |
| clever-sqlite 20k-row script vs Lean `--release` | 1.12× | **0.99× wall (934 / 944 ms), 0.97× cycles** |
| clever-redis redis-benchmark vs Lean `--release` | 1.02× | **0.99× (341.9 / 345.2 ms; network-bound, ±5 % run to run)** |
| Differential cases | 255 / 255 | **255 / 255** stage2, **255 / 255** stage2 under ASan + UBSan with `clv_heap_used == 0` |
| `err_*` rejected | 648 / 648 | **648 / 648** |
| Bootstrap | stage2 == stage3 | **holds** (C and binary byte-identical) |
| sec / pkg / noabort / prove / wasm self-host | pass | **pass** (pkg 24 / 24, noabort 12 / 12 + 8 / 8 probes, 16 / 16 laws, wasm C == native C) |
| New range tests (`tests/range`, Lean-checked) | — | **64 / 64 calls**, plain and ASan + UBSan |

## 1. Milestone 1: what changed in the generated code

### 1.1 The range analyzer (`src/emit_range.clvr`)

A per-function analysis that runs while the function is emitted, in emission order (the
evaluation order of the generated C). It is the reference's Flow/Linear engine (SPEC-v2
§1.2–1.6) on cleverc's AST:

- **Atoms** are unknown integers with a constant range: a type's range, a load's
  (`loadLe16` → `[0, 65535]`), a buffer length's `[0, 2^56]` (every block is smaller than
  the address space: 57 bits on x86-64 with 5-level paging, 52 on Arm64, 32 on wasm32). A
  write never changes an atom; it gives the local a new **form**, so a fact about atoms
  never becomes false.
- **Forms** are linear combinations of atoms plus a constant: the exact value of an integer
  expression. Checked `+ - *` (by a constant) are exact, since they trap otherwise; a
  wrapping operation is exact when the ranges show it cannot wrap, and otherwise gets an
  atom numbered by its operation and operand forms (value numbering: `at +% i` computed in
  a guard and in an index is one value); `x & mask`, `%`, `/`, `>>` by constants, `min` /
  `max`, `ctz`, truncations get atoms with their ranges; `if (c) a else b` of simple branches
  gets an atom with the hull of both branches' bounds (each under its own condition) and the
  facts `j <= x` / `j >= x` that hold on both branches (`min` / `max` written as `if`).
- **Facts** `form <= 0` come from `if` / `while` conditions, `&&` / `||` operands, the
  negation of a guard whose branch cannot fall through (`if (i >= n) return`), `when` arms,
  `for (i in a until b)` (`a <= i < b`), `requires`, `val` Bools defined by a comparison, and
  the type range of every integer `val` / `var` after its definition ran (`val c = cand - 1`
  without a trap means `cand >= 1`).
- A **check is removed** when its failure, added to the facts, has no integer solution:
  Fourier–Motzkin elimination with integer (gcd) tightening over the facts that share atoms
  with the goal (at most 14 atoms, 48 facts, 600 rows; `I128` arithmetic, giving up past
  2^100).
- **Soundness of the walk.** A local that a loop may change gets a fresh atom at the loop's
  head and after it (assigned in the body, or passed to a call: a `&mut` parameter can change
  it; only a `var` can change); an `if` joins by keeping a form only when both branches agree
  (a branch that cannot fall through drops out); inside conditionally evaluated operands
  (`&&`, `||`, `?:`, `?.`, `when` arms) an assignment gives an unknown value; a `&mut` borrow
  of a local makes it unknown at once; functions with lambdas, `par` bodies, `spawn` /
  `scope` or lock dereferences are not analyzed. An initializer's form is used only when no
  call in it takes a `var` it also reads.

Checks it removes: checked `+ - *` (computed with wrapping arithmetic, which is then exact),
buffer and array indexing (reads and stores), word loads and stores (`loadLe32`,
`storeBe64`, ..), vector loads and stores (`Vec<U8, 16>.loadLe(b, o)`, `v.storeLe(b, o)`),
and checked integer conversions. In longestMatch (clever-png's deflate match finder) every
one of its 43 checks goes, as in the reference's C; over the four applications:

| application | checks the analysis removed (of those it queried) | zero-copy sub-view arguments |
|---|---|---|
| zeclever | 5,192 of 10,781 | 152 |
| clever-browser | 4,791 of 5,796 | 45 |
| clever-sqlite | 623 of 2,209 | 0 |
| clever-redis | 353 of 1,434 | 0 |

`--no-range` turns the analysis off (for comparison); `--range-debug` writes each check it
kept, with its goal and facts, as a comment after the function.

**Tests.** `tests/range/range_traps.clvr` (18 functions, 51 calls) is written to break a
wrong analysis: guards that do not cover the access, counters that walk past zero, branch
joins, `&mut` borrows after a guard, wrapping indices, a Bool computed from an old value,
assignments inside `&&`, loops that change their bound, `when` arms, `requires`, nested
loops with `break`, word loads one past the end, `min` / `max` shapes, signed limits.
`tests/range/push_fill.clvr` covers §1.4 (13 calls, including the heap limit's
out-of-memory points). The expected outputs are the Lean reference's `clever run`; both
pass on the stage2 core and under ASan + UBSan.

### 1.2 Fixed-length views and the buffer ABI

- **`&mut Bytes` / `&mut Slice<T>` are views of fixed length** (SPEC-v3 §2.2): made unique
  when the view is created (§2.3), so a function's view keeps its data pointer and length
  for the whole call. An owned use of a view (`val c = v`, returning it) now copies its
  elements, as in the reference (a view is a pointer and a length), instead of sharing the
  block; so no one can hold a second reference to a view's block while it is written.
- **Extended C ABI.** A function with a shared borrow of a buffer of plain elements
  (`&Bytes`, `&Buf<U32>`, `&Slice<T>`) or a `&mut` view of plain elements takes, after the
  buffer pointer, its data pointer and length as two more C parameters. The caller passes
  what it has in registers (its own cached pair, or the block's after making a `&mut` view's
  block unique); after inlining nothing is reloaded from a block header (the reference's
  `(ptr, len)` ABI). Element and word stores through a `&mut` view go straight to the data
  pointer. Calls that are not direct (function values, the harness, exports, operator and
  helper calls) use `NAME_s`, a static inline wrapper with the plain ABI. Functions with
  secret data keep the plain ABI (the erasure wrappers rename their bodies).
- **Zero-copy sub-views.** A view parameter reached only through its data pointer and length
  (indexing, `len`, word and vector loads and stores, `copyFrom` / `fill` of its sub-views,
  passing it on to such parameters) is *pure*; a caller passes `X.sub(o, n)` to it as
  (no block, X's data + o, n), not as a temporary copy in and out (v4's caveat "views of
  heap-element buffers are copied in and out"). PNG encoding no longer copies the filtered
  image (megabytes) in and out of `filterImage` and `zlibIntoS`.
- **`restrict`** on the data pointers of pure views: every access to their memory in the
  call goes through that pointer (or one based on it), and the borrow rules with the
  run-time overlap check of two sub-views keep other arguments' memory apart.

### 1.3 Other generated-code changes

| change | why |
|---|---|
| `clv_trap` is `__attribute__((cold, noreturn))`; every check is `__builtin_expect(.., 0)` | trap paths out of the hot loops' layout |
| Arm UDOT for the prelude's `udotU8` (`vdotq_u32`, the reference's C), prelude `@hw` intrinsics always inline | 9 % of the browser's PNG encode ran the reference body as a call (Adler-32) |
| `b.append(x.sub(o, n))` of bytes appends straight from x's block | the sub-view was copied to a new block first (clever-sqlite's `slice`) |
| returning an owned local moves it | a reference-count increment and decrement per return |
| zero-filled buffers (`Bytes.zeros`) through the heap's zeroing allocation (calloc for large blocks: fresh pages are not cleared again); the same `cost(size)` as before | `__bzero` was 3 % of the browser |
| `push` stores the element, then the length; the reference count is read on its own | an 8-byte store forwarded into a paired 16-byte load stalled every push |
| `for (i in lo until hi) { b.push(v) }` (v a literal or `val`): one runtime fill that makes exactly the reservations of the single pushes (so the same blocks, the same heap-limit trap point) and fills each block's room at once | 1.8 M single pushes per page in clever-browser (`bufU32`) |
| `cleverc build`: clang's inlining threshold 500 across the ThinLTO units (`CLEVERC_INLINE`, 0 = clang's default), ThinLTO's module cache (`-cache_path_lto`) | the reference inlines small functions before clang (its Flow inliner) |

Not done: 64-byte aligned buffer data. A block is the 32-byte header followed by the data,
and the reference's heap rules (SPEC-v3 §2.4) charge exactly `32 + cap * esz` bytes;
aligning the data would change every block's cost and the heap limit's trap points.

## 2. Milestone 2: runtime

`receipts/fastrt_runtime.txt`. All builds interleaved run by run (before, after, Lean), the
minimum kept; the machine carried other load (load average about 12), so cycles and
instructions retired (`/usr/bin/time -l`) are given next to wall clock. Outputs were checked
identical first (PNG bytes, replay output, sqlite stdout and database bytes).

| workload | before (v4) | after | Lean | after / Lean |
|---|---|---|---|---|
| zeclever `replay-conformance 401` | 112 M cycles, 462 M instr | **35.0 ms**, 112 M cycles, 457 M instr | 35.0 ms, 113 M cycles, 473 M instr | **1.00×** wall, 0.99× cycles |
| clever-browser `render tests/acid_test.html` | 283 M cycles, 1,681 M instr | **41.5 ms**, 140 M cycles, 792 M instr | 44.9 ms, 153 M cycles, 837 M instr | **0.92×** wall, 0.92× cycles |
| clever-sqlite 20k-row script | 4,116 M cycles, 29.7 G instr | **934 ms**, 3,590 M cycles, 26.6 G instr | 944 ms, 3,711 M cycles, 25.8 G instr | **0.99×** wall, 0.97× cycles |
| clever-redis `redis-benchmark -n 200000 -P 16` SET/GET/INCR/LPUSH | 344.7 ms | **341.9 ms** | 345.2 ms | **0.99×** |

Where the browser's time went (profiles in order): the `&mut Bytes` header reloads in every
inlined helper (1.69 G → 1.07 G instructions with the extended ABI), the copy-in/out of
sub-views and `__bzero`, the reference body of `udotU8`, the push loops' store-forwarding
stall (7 % of the run), then the checks of the PNG match finder and filters. Removing every
check of the v4 build at once (`clv_trap` → `__builtin_unreachable`, an experiment) had
gained only 12 %: most of the gap was the buffer ABI, not the checks.

Build time: unchanged in shape (split units, a content-addressed object cache, ThinLTO); a
link now reuses ThinLTO's cached modules. zeclever built in 24–27 s and the browser in
12–16 s from a warm object cache under the same load; the inlining threshold did not
measurably change compile time (clever-sqlite 5 s either way).

## 3. Milestone 3: verification

All on the final stage2 core unless noted.

| check | result | receipt |
|---|---|---|
| `scripts/bootstrap.sh` | stage2 C == stage3 C, stage2 binary == stage3 binary (sha256 `c27b4f60…`) | `fastrt_bootstrap.txt` |
| differential cases | 255 / 255 | `fastrt_cases_stage2.txt` |
| cases under ASan + UBSan, `CHECK_HEAP=1` | 255 / 255 | `fastrt_cases_asan_stage2.txt` |
| `err_*` | 648 / 648 rejected | `fastrt_errs.txt` |
| `tests/range` (range_traps 51, push_fill 13 calls) | all match the Lean reference, plain and sanitized | `fastrt_range_tests.txt` |
| `sec_check.sh` | all checks passed | `fastrt_sec_check.txt` |
| `pkg_check.sh` | 24 / 24 | `fastrt_pkg_check.txt` |
| `noabort_check.sh` | 12 / 12 fixtures, 8 / 8 + 8 / 8 probes | `fastrt_noabort_check.txt` |
| `prove.sh` | 16 / 16 laws; no trap site in any `@noabort(strict)` function | `fastrt_prove.txt` |
| `wasm_selfhost.sh` | wasm C == native C (5,864,106 bytes), 8 / 8 programs | `fastrt_wasm.txt` |
| `leancheck.sh` | `ok: 1626 functions` | `fastrt_leancheck.txt` |
| zeclever | 48 / 48 fixture commands, CLI 3 / 3 identical to Lean | `fastrt_app_zeclever.txt` |
| clever-browser | 6 / 6 renders identical (acid_test, hostile_loop: PNG, dump, tui) | `fastrt_app_browser.txt` |
| clever-sqlite | interop 9 / 9; 500 sessions identical to Lean; crash 48 / 48; 2,000 fuzzed files: 0 crashes, identical to Lean | `fastrt_app_sqlite.txt` |
| clever-sat | 720 identical runs | `fastrt_app_sat.txt` |
| clever-json | 318 files × modes identical | `fastrt_app_json.txt` |
| clever-redis | vs Lean 122,749 commands, 0 differ; 0 disagree with both Redis and Valkey; frame fuzz and AOF crash: see caveats | `fastrt_app_redis.txt` |

## 4. Honest caveats

- **The application receipts are from the stage2 core one commit earlier** (`5f40c56`), before
  the push-loop fill (`2e6cf6a`). The final core passed the cases, ASan, `err_*`, the range
  tests (including `push_fill`, whose heap-limit trap points match the reference), and
  every check script; its four flagship binaries were checked output-identical to the Lean
  builds for the benchmark workloads. The application scripts were not rerun on it.
- **clever-redis full script**: the one full run failed its frame-fuzz step on a single frame
  where the cleverc server's connection did not open (`<NOCONNECT>`), the same kind of
  flakiness v4 reported (there for the reference servers). Rerun right after: 5,000 frames, 0
  differ; AOF crash safety 40 + 8 recovered (appended to the receipt). A clean single run
  of the whole script on a quiet machine is still owed.
- **Timing under load.** The machine was shared throughout (load average 12–70); wall
  clocks moved ±10–20 % between sessions. The ratios above come from interleaved runs and
  agree with the cycle counts; redis's ratio is within its run-to-run noise.
- **Soundness rests on** the analysis (tested, not proven: every rule is in the header of
  `src/emit_range.clvr`), the buffer length bound 2^56, and the borrow rules for `restrict`
  and the extended ABI. A function whose call sites cannot all be seen by cleverc (exports,
  the harness, function values) keeps the plain ABI through `NAME_s`.
- **The analysis is per function.** Facts do not cross calls (the reference inlines first);
  clang's inlining at threshold 500 covers part of that. Functions with lambdas, `par` or
  `spawn` are not analyzed.
- The wasm host shim gained `__muloti4` and room for 256 arguments (cleverc now has 61 source
  files; the old limit was 64 arguments).

## 5. Reproducing

```sh
scripts/bootstrap.sh                                          # stage2 == stage3
export CLEVERC_CORE=$PWD/out/stage2/cleverc-core
scripts/run_cases.sh; scripts/run_errs.sh
CHECK_HEAP=1 CFLAGS="-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=undefined" scripts/run_cases.sh
scripts/case.sh $PWD/tests/range/range_traps.clvr out/r; scripts/case.sh $PWD/tests/range/push_fill.clvr out/r
scripts/sec_check.sh; scripts/pkg_check.sh; scripts/noabort_check.sh; scripts/prove.sh
scripts/wasm_selfhost.sh; scripts/leancheck.sh
OUT=/tmp/cleverc-fastrt/browser scripts/app_browser.sh        # and app_{zeclever,sat,json}.sh
APPS_W=/tmp/cleverc-fastrt/w scripts/app_sqlite.sh; APPS_W=/tmp/cleverc-fastrt/w scripts/app_redis.sh
```
