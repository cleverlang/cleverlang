# cleverc — full static checks (Track 2)

Branch `feat/full-static-checks` (from `59a91d8`). Measured 2026-11-28 on the Apple M5 Max;
every number names the script that reproduces it, and `receipts/checks_*.txt` hold the outputs.

| | before (`59a91d8`) | after (this branch) |
|---|---|---|
| Negative cases (`err_*`) rejected (`scripts/run_errs.sh`) | **318 / 648** | **648 / 648** |
| … rejected by a new check whose message is the reference's (`clever`'s `.err` text) | — | 328 of the 330 new rejections (the other 2: a different, also valid, first error; §4) |
| Differential cases (`scripts/run_cases.sh`, harness mode) | 211 PASS / 14 FAIL / 30 CFAIL | **211 / 14 / 30, the same cases, the same messages** |
| False-positive guard (`scripts/run_pos.sh`: non-err `tests/cases`, `lib/std`, `lib/crypto`, clever-sat, clever-json, cleverc's own `src/`) | 228 accepted | **228 accepted, the same 228; every rejection message unchanged** |
| Wide guard (every `.clvr` file of the 55 `clever-*` projects on this machine, 1,039 files) | 564 accepted | **the same 564 accepted, the 475 rejections with identical messages** |
| Generated C of clever-sat (exe) and clever-json (lib + header) | — | **byte-identical** to the base compiler's |
| Bootstrap fixpoint (`scripts/bootstrap.sh`) | holds | **holds**: stage2 C == stage3 C, stage2 binary == stage3 binary |
| `scripts/leancheck.sh` (stage 0, the Lean compiler, accepts `src/`) | ok | **ok: 958 functions** |
| `scripts/prove.sh` | 16 laws, 16 `@noabort(strict)` | **16 / 16 laws proven, 16 `@noabort(strict)` functions free of trap sites** |
| Source | 17,115 lines, 29 files | **25,269 lines, 38 files** (+8,154 in 9 new `src/check_*.clvr`; one line changed in `src/main.clvr`); still 0 `unsafe`, 0 `extern` |

The 648 includes 4 cases (`err_partial_rec_*`) added to the suite after the v2 receipt
(`receipts/errs.txt` of v2 counted 644).

## 1. Architecture: modular passes after code generation

Every new rule lives in a new file; the only edit to an existing file is the one call in
`src/main.clvr`:

```
val ok = compileProgram(ctx, em, mode) && runFullChecks(ctx, em)
```

No `src/emit_*.clvr`, `parse.clvr`, `resolve.clvr`, `rt.clvr` or `secrecy.clvr` line changed, so
the branch merges with Track 1 (language features) and Track 3 (hardening, JS/wasm backends)
without conflicts in their files.

```
src/check_all.clvr       the orchestrator runFullChecks; a parent/owner index of the whole AST;
                         token views of attributes and modifiers (the parser keeps only flags,
                         so `@cold`, `@derive(..)`, `comptime`, `kernel`, `ensures`, `exists by`,
                         `models`, supertraits, impl markers are read from the tokens); the call
                         graph (plain calls by name, member calls by the receiver's type); the
                         typed walk: every instantiated function is walked once with the
                         emitter's own scopes (parameters, locals, loop variables, smart casts,
                         lambda parameters typed and labelled from the template parameter's
                         function type), so the rules can ask `quietType` for the type of any
                         expression; the snapshot/restore of the emitter state (§2)
src/check_adt.clvr       defaults (borrowed, later parameter, type), discriminants (duplicate,
                         repr range), `T??`, extension functions (built-in names, duplicates),
                         recursive enums (base variant, through a record), record cycles,
                         unreachable arms / `else`, smart casts of `var`s, the error type of `?`,
                         export/extern boundary types (recursive enums, heap records, maps,
                         stored functions, handles; enums and value classes from externs), `==`
                         on recursive enums and heap records, heap values in arrays, moves out
                         of fields and elements (and out of borrowed arrays in instances)
src/check_conc.clvr      `scope { }` only in a suspend fun, `spawn` directly in a scope, no
                         `return` from a task, tasks never leave their scope (result, assignment,
                         a store into an outer place), lent captures (used, changed or moved
                         before the scope ends), two tasks sharing a `&mut` capture or a
                         capability (a task in a loop counts twice), `share()` of a capture,
                         what tasks / messages / channels carry, actor and locked-class state,
                         `Atomic<T>`, `par(..)` components
src/check_eff.clvr       effect inference {partial, suspend} to a fixpoint over the call graph
                         and the fragment rule (logic never calls program; only a suspend fun
                         suspends; contracts and laws are logic); recursive groups (Tarjan SCC):
                         structural recursion over an enum, measures on every member with the
                         same shape, partial groups, calls from logic into a partial member;
                         measures that cannot trap or call or borrow; unused measures; unmeasured
                         `while` in logic; inline recursion; stored functions whose `apply` is
                         partial; `@musttail` (recursive, group all musttail, C prototypes at both
                         ends, tail position, nothing owned or in the frame)
src/check_traits.clvr    impl coherence (one per trait and head, prelude impls included; no
                         blanket impls; declared heads; impl type parameters in the head; no
                         `Eq`/`Ord` for floats), members against the trait (missing, extra,
                         signature, own type parameters, laws), supertraits and their cycles,
                         default bodies with type parameters, delegation `: Tr by f`, operators,
                         generic exports, `Codec` bounds, type-argument counts, `@derive`
                         (unknown, Codec format, SCALE tags, floats, Ord without Eq, Show fields),
                         capabilities in records, layout attributes (`@cold`, `@inline(always)`,
                         `@musttail` combinations), statement attributes, reserved attributes
                         (`@hw`, `@native`, `@world`, `@symbol`), `@budget`, `@limits(stack)`,
                         `@consensus` (no float types, literals or conversions)
src/check_contracts.clvr `ensures` on a partial fun, `exists by` placement, `old` of by-value
                         parameters, `unsafe` / assignments / atomics in contracts and laws,
                         `models` only on pure externs and its model's signature and logic-ness,
                         effectful externs, `Io` only for `main` and affine, cap classes and their
                         model functions, laws over capabilities, `f(..).after.q`, laws using
                         shared state, `comptime` modifiers and callers, `const fun` parameters
                         and callees, constants reaching externs or partial funs, constant cycles,
                         module members (`export`, `type` at top level, parameter types, `F.M`
                         members, self-use), instance arguments (externs, cycles), proofs (Clever
                         scripts parsed as the kernel does, laws named, the lemma graph's cycles,
                         Lean proofs included)
src/check_ct.clvr        compile-time evaluation of constants (unsigned integers and Bool through
                         `const` / `comptime` functions, `if`, blocks, `val`/`var`, assignment,
                         `for`, `while`): traps, and loops that certainly exceed the 10^8 budget
src/check_values.clvr    lossless `toT()`, float→integer, shift amounts (signed, wider), FastF32
                         mixing and methods, order on composite values, String/Bytes, slices
                         (stored, owned parameters, results, element types, plain records), maps
                         (keys, optional values, constructors), tuples (scalar tuples vs `Tuple$n`
                         records: nesting, Vec and Secret components, binding without
                         destructuring, arity), arrays of vectors (`var` only) and of heap records,
                         `Secret<aggregate>`, the arguments of one call (lent `&mut`/`&` and
                         changed by another argument, through views too; moves out of borrows
                         and records; borrowed and moved together; views of different elements),
                         for-in writes, self-changing indices, `copy` keeping a heap record,
                         `push` on a byte view, `append`/`copyFrom`/`swapWith` on itself,
                         `update` lambdas, function parameters used as values, `once` parameters
                         (loops, passing on, recursion, two uses on a path), lambdas moving
                         captures, `return` in lambdas, stored functions (once, type parameters,
                         assigning or heap captures, their own type), explicit and inferred type
                         arguments (non-generic, count, Unit), `Eq`/`Ord` bounds, methods and
                         arithmetic on unbounded type parameters, `Codec` ambiguity
src/check_gpu_sec.clvr   facts of functions (heap work, extern reach, shared state, GPU loops)
                         propagated over the call graph; chunk-loop sources (writable first
                         source, `chunks(n)` with several sources or a call, size 0, one root
                         twice, a source named in the body); `par for` bodies (no return/break,
                         extern calls, unsafe, atomics, heap work directly or through calls);
                         `par(gpu)` (nesting, calls containing GPU loops, externs, warp functions,
                         U128 captures, F64); `kernel fun` (heap parameters, allocation, partial,
                         recursive, extern callees); `lanes for` (bounds, 1..16 lanes, break,
                         return, nesting); `elements()` in sequential loops; secrecy of lambdas
                         (secret conditions and results), function arguments' Secret shapes,
                         tuple results by component, intrinsics writing public memory with a
                         secret, `declassify` of an aggregate
```

Every rejection comes from a rule of the reference (`Clever/Core/*.lean`, `Clever/Syntax/Parser.lean`,
`Clever/Driver.lean`, `Clever/Kernel/Script.lean`, `Clever/Flow/TailCall.lean`) or `docs/spec`; no
rule looks at file names or test names. Messages follow the reference's wording (328 of the 330
new rejections contain the reference's `.err` text).

## 2. Zero false positives: how it is kept

* The checks run after the program compiled, and their type queries use the emitter's own
  functions; those create instances and C declarations as a side effect, so `runFullChecks`
  snapshots the emitter (C buffers, instance tables, call edges, type-completion flags) and
  restores it afterwards. Result: the generated C of every program that passes is byte-for-byte
  what the base compiler emits (clever-sat and clever-json compared; the harness sweep is
  unchanged). An early version without the restore broke 22 harness cases (stray typedefs); the
  sweep caught it.
* After every batch: `scripts/run_errs.sh`, `scripts/run_pos.sh` (new: the false-positive
  guard), the Lean compiler's `clever check` of `src/` (stage 0 must accept the new code), and
  periodically `scripts/run_cases.sh` in harness mode. cleverc's own 25k lines pass the new checks
  (it is in the guard, and the bootstrap's stage 1/2 compile it with them on). Twice the new rules
  rejected cleverc's own new code (an argument aliasing `c` borrowed and `&mut` in one call),
  which the Lean compiler rejects too; both were fixed in the code, not in the rule.
* Rules were narrowed until the guard was clean, always to the reference's actual rule (read in
  the Lean source), e.g. structural recursion over any enum (`isRecursiveEnum` is "is an enum"),
  several `chunks(n)` sources allowed when all are run-time sized, sub views of one buffer allowed
  (run-time overlap check) but not views of different elements, plain records may hold arrays,
  tuples of scalars may hold Secret and Vec components, arrays of vectors only as `var`s, a record
  of flat buffers may be changed by a task.

## 3. Receipts

### 3.1 Negative cases by category (`scripts/run_errs.sh`; `receipts/checks_errs.txt`)

| category | cases | rejected before | rejected after |
|---|---:|---:|---:|
| `err_adt_*` | 35 | 12 | 35 |
| `err_alias_*` | 2 | 1 | 2 |
| `err_array_*` | 1 | 1 | 1 |
| `err_assign_*` | 3 | 3 | 3 |
| `err_cap_*` | 2 | 2 | 2 |
| `err_conc_*` | 36 | 6 | 36 |
| `err_const_*` | 1 | 0 | 1 |
| `err_ct_*` | 5 | 0 | 5 |
| `err_derive_*` | 8 | 0 | 8 |
| `err_eff_*` | 37 | 14 | 37 |
| `err_fast_*` | 7 | 2 | 7 |
| `err_flt_*` | 11 | 3 | 11 |
| `err_fs_*` | 18 | 18 | 18 |
| `err_gen_*` | 18 | 5 | 18 |
| `err_gpu_*` | 24 | 8 | 24 |
| `err_hashmap_*` | 1 | 1 | 1 |
| `err_heap_*` | 34 | 8 | 34 |
| `err_help_*` | 3 | 3 | 3 |
| `err_hw_*` | 1 | 0 | 1 |
| `err_if_*` | 1 | 1 | 1 |
| `err_inl_*` | 1 | 0 | 1 |
| `err_isplain_*` | 2 | 2 | 2 |
| `err_isword_*` | 2 | 2 | 2 |
| `err_kernel_*` | 4 | 0 | 4 |
| `err_lanes_*` | 5 | 0 | 5 |
| `err_layout_*` | 13 | 3 | 13 |
| `err_literal_*` | 2 | 2 | 2 |
| `err_loop_*` | 12 | 6 | 12 |
| `err_make_*` | 2 | 2 | 2 |
| `err_missing_*` | 1 | 1 | 1 |
| `err_mono_*` | 1 | 0 | 1 |
| `err_move_*` | 6 | 3 | 6 |
| `err_mulhi_*` | 1 | 1 | 1 |
| `err_multi_*` | 4 | 4 | 4 |
| `err_musttail_*` | 11 | 0 | 11 |
| `err_mut_*` | 2 | 2 | 2 |
| `err_mutual_*` | 1 | 0 | 1 |
| `err_native_*` | 1 | 0 | 1 |
| `err_own_*` | 3 | 0 | 3 |
| `err_par_*` | 11 | 3 | 11 |
| `err_parse_*` | 1 | 1 | 1 |
| `err_partial_*` | 4 | 0 | 4 |
| `err_poly_*` | 70 | 16 | 70 |
| `err_private_*` | 1 | 1 | 1 |
| `err_rec_*` | 2 | 2 | 2 |
| `err_recursion_*` | 1 | 0 | 1 |
| `err_recursive_*` | 1 | 0 | 1 |
| `err_req_*` | 5 | 2 | 5 |
| `err_sec_*` | 66 | 59 | 66 |
| `err_sgn_*` | 11 | 7 | 11 |
| `err_shared_*` | 12 | 3 | 12 |
| `err_shift_*` | 1 | 0 | 1 |
| `err_sl_*` | 13 | 4 | 13 |
| `err_swapwith_*` | 1 | 0 | 1 |
| `err_trait_*` | 1 | 1 | 1 |
| `err_trust_*` | 2 | 0 | 2 |
| `err_tup_*` | 16 | 8 | 16 |
| `err_type_*` | 1 | 1 | 1 |
| `err_unknown_*` | 1 | 1 | 1 |
| `err_unsafe_*` | 13 | 9 | 13 |
| `err_unterminated_*` | 1 | 1 | 1 |
| `err_vec_*` | 74 | 71 | 74 |
| `err_view_*` | 16 | 11 | 16 |
| `err_wrong_*` | 1 | 1 | 1 |
| **total** | **648** | **318** | **648** |

### 3.2 Differential cases (`scripts/run_cases.sh`; `receipts/checks_cases.txt`)

```
before: PASS 211  FAIL 14  CFAIL 30
after:  PASS 211  FAIL 14  CFAIL 30   (the same case names in each class; every CFAIL message identical)
```
The 14 FAIL / 30 CFAIL are pre-existing (unsupported features); none is caused by a new check.

### 3.3 False-positive guard (`scripts/run_pos.sh`; `receipts/checks_pos.txt`)

```
before: OK 228  REJ 72
after:  OK 228  REJ 72   (the same 228 files accepted; the 72 rejections have identical messages)
```
Accepted include clever-sat (`sat/main.clvr`), clever-json (`json/json.clvr`) and cleverc's own `src/*.clvr`. The 72 rejections are pre-existing: failing test cases, `lib/std` (`unknown function clvWaitTimer`, …) and most of `lib/crypto`.

### 3.4 Wide guard (`receipts/checks_wide.txt`)

```
base (59a91d8): OK 564  REJ 475
new:            OK 564  REJ 475   (identical OK set; identical rejection messages)
```
A first run of this guard found the only bug of the branch: an overflow trap in the compile-time evaluator on clever-regex's deeply nested constants (23 files of that package). Fixed (`5600144`), then rerun as above.

### 3.5 Bootstrap, Lean, proofs (`receipts/checks_bootstrap.txt`)

```
C: out/stage2/c == out/stage3/c (byte-identical); stage2 binary == stage3 binary
  9c3b5a73…  out/stage2/cleverc-core
  9c3b5a73…  out/stage3/cleverc-core
leancheck: ok: 958 functions
prove: 16 laws proven (clever kernel), 16 @noabort(strict) functions: no trap site survives
clever-sat sat.c, clever-json json.c and json.h: identical to the base compiler's output
```

## 4. Caveats (honest)

* **The checks see only programs cleverc can compile.** `runFullChecks` runs after code
  generation succeeded, so the 30 CFAIL test cases, `lib/std` and most of `lib/crypto` (which
  cleverc rejects for pre-existing reasons: `unknown function clvWaitTimer`, `unknown method fill`,
  a secrecy false positive in `blake2b.clvr:210`, …) are not yet seen by the new passes. When Track
  1 makes them compile they will be checked for the first time; the false-positive rate there is
  not measured. The same holds for any err case: 318 of the 648 were already rejected before
  (some by unsupported features rather than by a check).
* **Approximations of Core-level analyses** (the reference runs them on elaborated Core or Flow
  IR; these run on cleverc's AST with the emitter's types): the `@musttail` tail-position and frame
  analysis and the C value types of prototypes (`i64`, `ptr`, …) are decided on the source; `once`
  "two uses on one path" is decided by the `if`/`when` branch structure; captures, writes and moves
  of locals are syntactic (`useKind`: assignment roots, `&mut` arguments, a list of changing
  methods); the compile-time evaluator covers unsigned integers and Bool only (a signed or
  aggregate constant is left to the code generator, without a verdict), and it reports the 10^8
  budget only for loops that certainly exceed it (a constant trip count above 10^8, `while (true)`
  without a way out), interpreting at most 4·10^6 steps otherwise.
* **Typed rules see each function's first instance**; a generic function that is never
  instantiated gets only the AST-level rules.
* **Prelude facts are encoded**, not loaded: cleverc does not load `Clever/Prelude/codec.clvr` or
  `ord.clvr` as source, so "Codec<Scale> is implemented for Bool and every integer type" and
  "scalars implement Eq/Ord" are written into `check_traits.clvr` (from those files).
* **Two first messages differ** from the reference while still rejecting by a real rule:
  `err_poly_array_ord_float` (cleverc reports `<` on `Array<F64>` inside the instance of `less`,
  the reference the unsatisfied `T: Ord` bound at the call) and `err_poly_capture_alias` (the
  same aliasing, reported as "borrowed and modified by another argument" instead of "passed as
  `&mut` and also borrowed"). Line numbers can differ by one where the reference reports at a
  different token of the same construct.
* **Bugs found on the way**: an overflow trap in the evaluator's depth counter on deeply nested
  constant expressions (found by the wide guard on clever-regex; fixed with depth guards in every
  recursive entry of the evaluator and the walk).
