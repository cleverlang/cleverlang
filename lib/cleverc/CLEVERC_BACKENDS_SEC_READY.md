# cleverc — Track 3: security hardening, package manager, `@noabort(strict)`, JS + Wasm-direct

Branch `feat/backends-security-pkg` (from `59a91d8`), not pushed. Measured on the Apple M5 Max
(macOS 27.3, Node v24.14.1, clang of the toolchain) on 2026-11-28. Every number below comes from
a script in `scripts/`, and its output is kept in `receipts/backends_sec_*.txt`.

**Summary.**

| Deliverable | Result |
|---|---|
| 1. Security hardening | **All checks pass** (`scripts/sec_check.sh`): erasure 0/64 key words left at -O1..-Os (control 60); DIT on/off verified on FEAT_DIT hardware; the reference's sandbox EPERM matrix matches for pure/fs/net/fsnet; `--verify-bin` PASS on x25519, chacha20poly1305 and aes at -O1..-Os with `--dit`, FAIL on `verify_bin_div.clvr` |
| 2. Package / workspace manager | **All checks pass** on the reference's `tests/buildsys` fixtures (`scripts/pkg_check.sh`, 24 checks) |
| 3. `@noabort(strict)` checker | 12/12 reference fixtures give identical verdict lines; clever-redis **22/22**, clever-sqlite **30/30**, cleverc **16/16** proven; 8/8 adversarial bad probes caught |
| 4. JS backend | **98 / 255 cases** pass in Node (target was 180–210: **missed**) |
| 4. Wasm-direct backend | **98 / 255 cases** pass in Node (target was 150–200: **missed**) |
| Regressions | none: leancheck OK, `prove.sh` OK, bootstrap fixpoint holds (stage2 == stage3, C and binaries), C suite **211 PASS** (baseline 210) |

Code: 11,547 new lines in 10 new `src/` files plus `src/js/harness.js`. `src/` is still
0 `unsafe` and 0 `extern` (the words occur only in strings and comments). Lean
(`scripts/leancheck.sh`) accepts the whole package (1043 functions).

## Changes outside the new files

I kept edits to files that Tracks 1 and 2 own to a minimum:

- `src/main.clvr`: about 220 lines of hooks (flags, the new commands, `pkgLoad` in place of
  `loadPackages`). This is the one place a merge needs attention.
- `bin/cleverc`: the driver for `secrets`, `lock`, `fetch`, package-form `build`, `test-pkg`,
  `wasm --direct`, `js` and `harness-js`.
- `src/emit_method.clvr`: one hook line (`TY_NET -> xNetCall`).
- `src/rt.clvr`: one line. The allocation-size check is now an overflow-checked multiply, with
  exactly the same semantics. Without this, a runtime `udiv` was inlined into secret code and
  `--verify-bin` failed chacha20poly1305 at -O3.
- `src/secrecy.clvr`: two real false positives fixed (+10 lines). A `.sub` view now keeps its
  base's elements label, and an array of secret arrays counts as secret memory. Without these,
  cleverc rejected `lib/crypto/x25519.clvr` and `blake2b.clvr`.

## 1. Security hardening (`src/sec_hardening.clvr`)

- **Secret erasure (on by default; `--no-zeroize-secrets` turns it off) and `--dit`.**
  - A function handles secret data when its parameters, result or annotated locals are
    `Secret<..>`, or when it holds the secret result of a call.
  - Every entry of a secret computation is either exported or called from public code. Its body
    is renamed `clv_s_fN_*` and declared `noinline` with hidden visibility.
  - A wrapper keeps the original symbol. It runs `clv_dit_enter`, then the body, then
    `clv_stack_scrub(N)` (`memset_s`/`explicit_bzero` behind an asm barrier), then `clv_dit_leave`.
  - `N` is a per-function frame estimate along the deepest call chain, kept between 4 KiB and
    64 KiB. All of this follows the reference's `Clever/Backend/C.lean`.
- **Export ABI.** `cleverc lib` now exports `&`/`&mut` fixed arrays of scalars by pointer.
  `tests/sec/zeroize.clvr` needs this.
- **`--sandbox` / `--print-sandbox`.**
  - The capabilities come from the host symbols reachable from `main`.
  - The install code ports `Clever/Backend/Sandbox.lean`: a Seatbelt profile; Landlock plus
    seccomp-bpf on Linux; exit 70 when it cannot be installed (fail-closed).
  - The `Net` capability members were missing in cleverc, so I added them; the network
    fixtures need them.
- **`cleverc secrets F [--verify-bin [--opt ..] [--dit] [--json]]`.** The report is printed by
  the native core. `verify-asm` is a pure-CleverLang AArch64 assembly checker. It flags
  `udiv`/`sdiv`, sorts branches into back edges, forward branches and stack-protector checks,
  confirms that erasure survived (the wrapper calls `clv_stack_scrub`, which calls
  `memset_s`/`explicit_bzero`), and looks for `msr dit, #1`.

`scripts/sec_check.sh` (receipt `backends_sec_sec_check.txt`), verbatim:

```
== secret erasure (default on; --no-zeroize-secrets is the control)
ok   the default build wraps seal (clv_stack_scrub), the control does not
ok   -O1: --no-zeroize-secrets build: 60 words of the expanded key left in the 65536 bytes; default build: 0 words of the expanded key left in the 65536 bytes
ok   -O2: --no-zeroize-secrets build: 60 words of the expanded key left in the 65536 bytes; default build: 0 words of the expanded key left in the 65536 bytes
ok   -O3: --no-zeroize-secrets build: 60 words of the expanded key left in the 65536 bytes; default build: 0 words of the expanded key left in the 65536 bytes
ok   -Os: --no-zeroize-secrets build: 60 words of the expanded key left in the 65536 bytes; default build: 0 words of the expanded key left in the 65536 bytes
== --dit
ok   FEAT_DIT present; DIT before 0, inside 1, after 0
ok   a caller running with DIT keeps it: 1
ok   seal with --dit: digest 5825b08c..., DIT after the call 0
ok   x25519 --dit: RFC 7748 x25519_iter(1000) = 684cf59b...; 8 msr dit, #1 in the object
== --sandbox (macOS 27.3 Seatbelt; probe.c runs inside the sandbox via atexit)
ok   pure (Out): fib(90) = 2880067194370816120 | open_outside=EPERM create_root=EPERM socket=ok bind=EPERM connect=EPERM fork=EPERM exec=EPERM
ok   fs (Fs, Out): read back: sandboxed hello | open_outside=EPERM create_root=ok socket=ok bind=EPERM connect=EPERM fork=EPERM exec=EPERM
ok   net (Net, Out): echoed: ping over loopback | open_outside=EPERM create_root=EPERM socket=ok bind=ok connect=ok(ECONNREFUSED) fork=EPERM exec=EPERM
ok   fsnet (Fs, Net, Out): stored 22 | open_outside=EPERM create_root=ok socket=ok bind=ok connect=ok(ECONNREFUSED) fork=EPERM exec=EPERM
ok   control: without --sandbox the probe succeeds in all four (open, create, bind, connect, fork, exec)
ok   fail-closed: exit 70 before main
ok   --sandbox belongs to executables (rejected for harness)
ok   sandbox_init linked only into --sandbox builds
== secrets --verify-bin
ok   lib/crypto/x25519.clvr --verify-bin -O1..-Os --dit: verdict: PASS  (92 function x level rows)
ok   lib/crypto/chacha20poly1305.clvr --verify-bin -O1..-Os --dit: verdict: PASS  (76 function x level rows)
ok   lib/crypto/aes.clvr --verify-bin -O1..-Os --dit: verdict: PASS  (40 function x level rows)
ok   tests/sec/verify_bin_div.clvr: FAIL as expected (FAIL: 1 division instruction(s): udiv	x8, x8, x1)
ok   --json: one object, verdict PASS
sec_check: all checks passed
```

## 2. Package and workspace manager (`src/pkg_lock.clvr`)

- **Manifest and hashing.**
  - The full manifest subset of the reference is parsed strictly: unknown sections and keys
    are errors that name their line.
  - SHA-256 is pure CleverLang. It matches `shasum`, and hashes 1 MB in 46 ms.
  - A package's content hash follows the reference's layout: `name NUL size NUL bytes` for
    each of its files.
  - A dependency given only by `hash` is found in the store, `<store>/sha256-<hex>`.
- **Conflict resolution** has three layers, the same as `Clever/Pkg/Load.lean` and
  `Resolve.lean`:
  1. Identical content at two paths counts as one package.
  2. A root `[override]` applies everywhere.
  3. Otherwise the second version is isolated as `name__<hash8>`. If a requester exposes a type
     of that version in its public API, the build fails. The message names both hashes, both
     requesters and the exposed type, and gives a ready-to-paste `[override]` snippet.
- **Budgets and the lock.** Capability budgets apply transitively. `clever.lock` is written by
  `lock` and checked by `build`.
- **`build` and `test-pkg`.**
  - Split units are compiled in parallel (`--jobs N`).
  - There are two caches, both content-addressed, under `~/.clever/build` or `$CLEVERC_CACHE`:
    an L1 cache of whole targets and an L3 cache of objects.
  - `--release` uses ThinLTO; `--asan` and `--freestanding` are also supported.
  - `--sandbox` and `sandbox = true` install the kernel sandbox.

`scripts/pkg_check.sh` (receipt `backends_sec_pkg_check.txt`):

```
== 1. workspace
ok   workspace: node prints 15833508360044788621 7763959600974169666 12345
ok   test-pkg: tests: 2 passed, 0 failed
ok   --package node --release (ThinLTO): same output
ok   --package of no member: cleverc: `nope` is no member of the workspace
== 2. capability budgets
ok   caps: capability budget: dependency `jsonish` (caps = [] in clever.toml) uses capability `Fs` (`jsonish::sneaky` takes it)
ok   caps = ["Fs"] builds
== 3. dependency conflicts
ok   identical content at two paths is one package (21 22)
ok   two private versions coexist (codec -> 11, codec__97cb48dd -> 12), both locked
ok   public clash: both hashes, both requesters, the exposed type, the [override]
ok   the [override] snippet appended: builds, prints 3 7
== 4. split units = one unit (--dev, --release, --asan)
ok   split units: 12 builds (dev, release+ThinLTO, ASan+UBSan) agree with the single unit
== 5. cache (L1 whole target, L3 units by content)
ok   --no-cache and cached builds write identical C units
ok   no-op rebuild: built node (dev, up to date)
ok   one private function edited: built node (dev, 9 units: 8 cached, 1 compiled)
ok   the edit is in the binary (salted = ...677)
ok   the core's plan of a no-op build (content hashes of the graph): 47 ms
== 6. clever.lock verification
ok   edited dependency: package `wire` has content hash sha256:4a7b3762...; clever.lock records sha256:...
ok   lock --accept, then it builds
== 7. the store
ok   fetch: stored lib7 sha256:018a1880... -> <store>/sha256-018a1880...
ok   a dependency with only a hash builds from the store
ok   a wrong pin: ... pins sha256:0000...
== 8. sandbox = true / build --sandbox
ok   build --sandbox and sandbox = true install the sandbox (sandbox_init linked), a plain [[bin]] does not
== 9. --freestanding, --jobs
ok   freestanding: one object, 0 undefined symbols
ok   --jobs 1 --no-cache: built node (dev, 9 units: 0 cached, 9 compiled)
pkg_check: all checks passed
```

## 3. `@noabort` / `@noabort(strict)` (`src/noabort_check.clvr`)

- **What counts as a trap site:** an index (and `.sub` bounds); checked `+ - *` and checked
  narrowing; division or remainder by zero; a shift amount; an unwrap; a callee's `requires`.
- **How a site is discharged.** Facts are difference constraints of the form `a - b <= w` over
  locals, buffer lengths and the constant 0. They are closed with Bellman-Ford. Facts come from:
  - conditions on each path: `&&`, `||` (the facts both sides share), `!`, early exits, `while`
    conditions, `for` bounds, and `!=` at a bound;
  - `val` definitions, including the facts of both branches of an `if` value;
  - assignments, which kill a fact or shift it (`x = x + c`), and loops, which kill what they
    assign.

  Intervals cover `& % >> /` and conversions. Calls of one-expression functions are summarised
  by their result. A callee's `requires` is proven at the call, and its `ensures result < X`
  bounds the call's value (cleverc's parser drops `ensures`, so the checker recovers them from
  the tokens).
- **What is counted apart:** allocation, check points (recursion; a `@musttail` self call counts
  as a loop) and host calls. `strict` requires all three to be zero.
- **Commands:** `cleverc checks F` lists the sites; `--require-noabort` works with `check`,
  `lib` and `c`, and exits 4 when an obligation fails.

`scripts/noabort_check.sh` (receipt `backends_sec_noabort_check.txt`):

```
     12 / 12 fixtures identical        (tests/effects/noabort_*.prove: verdict lines incl. sites, line:col, counts)
ok   clever-redis src/core/api.clvr: require-noabort: 22 obligation(s), 22 proven, 0 failed
ok   clever-sqlite src/core/api.clvr: require-noabort: 30 obligation(s), 30 proven, 0 failed
ok   cleverc src/ (laws.clvr's helpers and the rest): require-noabort: 16 obligation(s), 16 proven, 0 failed
ok   probes: 8/8 bad caught, 8/8 ok proven
ok   cleverc c api.clvr --require-noabort -o rcore.c: require-noabort: 22 obligation(s), 22 proven, 0 failed; C + header written
ok   a failed obligation: exit 4, no C
ok   checks: checks      bump: 1 trap site(s)
noabort_check: all checks passed
```

Timings: the whole of cleverc (20k lines) takes 152 ms; the clever-sqlite core takes 9 ms.

## 4. JavaScript and direct WebAssembly (`src/wir*.clvr`, `src/emit_wasm_direct.clvr`, `src/emit_js.clvr`)

**Architecture.**

- **Shared lowering (`wir_lower.clvr`).** One lowering produces WIR: WebAssembly's structured
  control flow as a tree (`wir.clvr`).
  - It reuses cleverc's own front end instead of re-implementing typing. It mirrors the C
    emitter's instance emission (`enterCallee`, scopes, `declLocal`, smart casts), so
    `quietType` gives every expression's exact type.
  - Each call's instance is taken from the call edges the C emitter records while typing that
    call. This covers generics, methods and impls.
- **Runtime.** The allocator, buffers, checked arithmetic and formatting are built as WIR. The
  128-bit integer runtime is written in CleverLang (`wir_rt128.clvr`) and compiled by the same
  lowering.
- **Wasm-direct.** `cleverc wasm --direct F -o F.wasm` writes the WebAssembly 2.0 binary
  (MVP, sign extension, bulk memory; no clang/LLVM) plus a Node runner `F.wasm.mjs`.
- **JS.** `cleverc js F -o F.mjs` (alias `harness-js`) prints the same WIR as an ES module:
  int32 numbers, BigInt i64, a growable ArrayBuffer behind a DataView. Traps carry the C
  runtime's reason texts.

**Differential results.** `scripts/run_cases_direct.sh js|wasm` runs every `tests/cases` case
that has a `.expect` file: one Node process per case, and a fresh instance for every call.

```
wasm PASS:  98   FAIL: 127   CFAIL: 30      (receipts/backends_sec_cases_wasm.txt; 16,299 calls in the passing cases)
js   PASS:  98   FAIL: 127   CFAIL: 30      (receipts/backends_sec_cases_js.txt)
C (this branch's stage2 core):  PASS 211  FAIL 14  CFAIL 30
```

The two pass sets differ by one case each way:
- `adt_rec_deep` passes on Wasm but times out on JS (deep recursion with BigInt arithmetic).
- `poly_trait` passes on JS but fails Wasm validation.

The 30 CFAILs are the same cases that cleverc's C path cannot compile.

The 127 failing cases, by the first construct the lowering does not handle:

| Count | Construct |
|---|---|
| 35 | function values / lambdas, SIMD `Vec`, `Map`/`Set` |
| 15 | other intrinsic calls (`par`, `scope`, `Channel`, `isPlain`, …) |
| 12 | other methods |
| 10 | other fields |
| 9 | other buffer methods |
| 7 | floats |
| 6 | expressions cleverc's quiet typing returns as an error |
| 6 | non-primitive template pieces |
| 4 | orderings of non-integers |
| 6 | other single items |

A function that contains such a construct traps (`unreachable`) when called, so the rest of the
program still runs.

**Timings and sizes** (best of 5 runs of the stage-2 core; the C harness is the same core
emitting C):

| Case | wasm-direct | js | C harness | `.wasm` | `.mjs` |
|---|---|---|---|---|---|
| heap_records | 4.3 ms | 3.9 ms | 3.5 ms | 4.6 KB | 35 KB |
| sgn_arith_128 | 4.2 ms | 3.9 ms | 2.8 ms | 7.4 KB | 51 KB |
| std_strings | 43.7 ms | 48.3 ms | 25.7 ms | 343 KB | 1.3 MB |
| plain_sort | 42.0 ms | 42.0 ms | 27.3 ms | 18 KB | 211 KB |

## Regression gates (receipts)

```
scripts/leancheck.sh      ok: 1043 functions, 0 laws
scripts/prove.sh          ... ok: no trap site survives in any @noabort(strict) function    (exit 0)
scripts/bootstrap.sh      C: out/stage2/c == out/stage3/c (byte-identical); C hashes identical
                          565d6ee5...  out/stage2/cleverc-core
                          565d6ee5...  out/stage3/cleverc-core
                          1b423df2...  (all stage2 C) == (all stage3 C)
scripts/run_cases.sh      PASS: 211  FAIL: 14  CFAIL: 30     (stage2 core; baseline 210 — +partial_recursion)
```

## Caveats

- **The JS/Wasm targets were missed.** 98/255 is well below the 180–210 (JS) and 150–200 (Wasm)
  asked for.
  - Everything listed above is still to do; the largest single piece is closures, which need
    `call_indirect` and environments.
  - Recursion `decreases` checks are not done either: those cases report a stack overflow
    instead of "recursion measure did not decrease".
  - Floats are rejected rather than lowered.
  - Memory is never freed (a bump allocator), so a long-running loop that allocates can exhaust
    the heap. The "out of memory" traps of `heap_flow` fail for this reason.
  - Values have value semantics through copies at owner boundaries, not through reference
    counting.
  - SIMD is not used.
- **The JS backend is not the reference's Flow-level printer.** It prints the same WIR as the
  Wasm backend, so the two backends' coverage is shared.
- **`--verify-bin` on lib/crypto builds standalone files.** The crypto files are compiled as
  separate files, and x25519 is compiled together with safegcd. A package build of `lib/crypto`
  pulls in `bls12381`/`montfield`, which cleverc does not compile yet (Track 1 territory).
  cleverc's C emitter has no `ctBool` value barriers, so the barrier column is always 0.
- **The sandbox was tested on macOS only.** The Linux Landlock/seccomp code is a port of the
  reference's and compiles on macOS under `#if`, but I did not run it on Linux.
- **Package manager limits.**
  - `fetch` for `git`/`url` dependencies goes through the driver (`git clone` / `curl`) and was
    not exercised against a remote.
  - The lock records package content hashes, not the reference's per-definition hashes with
    laws.
  - Through the shell driver, wall-clock time is dominated by process start-up in this
    environment (`/usr/bin/true` takes about 250 ms here). A no-op `build` takes seconds, while
    the core's own plan takes 47 ms. The reference's "< 150 ms no-op" is not met end to end.
- **`@noabort` is checked on the AST.** The reference evaluates the obligation on optimized Flow
  IR. My checker is sound in what it reports as sites, but it can be more conservative than the
  reference. Where cleverc lacks a feature, the reported names differ cosmetically (for example
  `bounded$impl` is printed to match the reference).
- **The new code was made acceptable to Lean mechanically.** Lean's ownership checker forbids
  nested builder calls on one `&mut` receiver. I hoisted them into `val hN = …` temporaries with
  a rewriting script (in evaluation order), which makes parts of `wir_lower.clvr` verbose.
