# Core mirror

The reference is Clever 0.4.0 at `39ce9600`. This directory forms one sibling module in `package cleverc`. Only the unit runners are exported as native entry points. The declarations listed below are available to CleverLang consumers. All executable Elab sections have local implementations. The pass bindings still require integration. These checks exercise individual operations and programs assembled from syntax trees. They do not establish byte identity for Flow or LLVM.

[Integration boundaries](#integration-boundaries) · [Translation status](#translation-status) · [File map and checks](#file-map-and-checks) · [Unit checks](#unit-checks) · [Declaration inventory](#declaration-inventory) · [Commits](#commits)

## Entry points and representation

- `coreArena()` owns the type pool and the label, value, expression, statement and place buffers. Keep it with each `Program`. Construct types with `a.types.intern(t)`, then use `a.addExpr`, `a.addStmt`, `a.addPlace`, `a.addLabels` and `pushValue`. Label 0 is public. A type ID is canonical within its pool. Compare labels with `sameLabels`. Syntax has a separate `syntaxArena()` and independent IDs.
- `elabProgramWith(syntax, program, index, script, platform, h)` returns `Result<ElabOutput,Bytes>`. The output holds `program`, `index` and `arena`. `elabProgram(syntax,program,platform,h)` disables indexing and script mode. `elabProgramJobs(syntax,program,platform,h,jobs)` does the same with the function bodies on several threads; its result and its messages do not depend on `jobs`. `evalMacroCall(syntax,program,e,platform,h)` returns a `MacroResult` containing a value ID and arena.
- Use `ElabContext(initSt(decls,platform),coreArena(),sx)` for individual operations. `resolveTyL` returns a type and label ID. `elabExpr`, `elabBlock` and `elabStmt` append Core nodes. `getData`, `getEnum`, `getSig`, `getConst`, `elabFunc` and `elabLaw` perform on-demand declaration processing. `indexAt` yields entries at a position newest first.
- `a.evalClosed` and `a.runFunction` implement Core evaluation. The latter returns the result and mutable outputs. `foldExpr`, `foldStmt`, `foldPlace` and `foldArg` append ordered expression occurrences, including duplicates, to a caller buffer. `reach`, `reachFrom`, `constsOf` and `interestingNats` operate on the corresponding arena and program.

Lean strings use UTF-8 `Bytes`. Lists and arrays use `Buf`. Recursive fields use `U64` arena IDs, with the constructor order retained. Names that collide with language syntax include `preconditions` for requires, `postconditions` for ensures, `decreaseBy` for decreases, `nativeName`, `isComptime`, `isPartial`, `isSuspend`, `parMode`, `varName`, `sealedNames`, `fallback` and `isOnce`. Numeric literals and word values use `U128`, signed interpretations use `I128`, and positions, counts, indices and sizes use `U64`. The modulus of U128 has an explicit high bit. A Lean `Nat` or `Int` outside the corresponding representation cannot be passed through this interface. In particular, arbitrary-precision source literals and size calculations are a parity limitation.

`St` and `FState` replace the Lean state monad. Speculative elaboration saves the context and restores it on a retry. Ordered association buffers preserve the lookup winner. The top scope is at the end, and bindings in one scope are newest first. `withFState`, `modifyF`, `withTupleOk`, `withNarrow`, `inLoop` and `withTvars` use direct state changes or paired save and restore functions. `rangeE` uses Lean's compiled `rangeEFast` lookup. Lean's derived printing, proof and runtime-specific instances are outside the executable port. In Types 457–578, the runtime's pointer-based record cache and memoization are omitted. Lookup and computation follow the pure definitions.

## Integration boundaries

The hook records in [elab_program.clvr](elab_program.clvr) and [elab_resolve.clvr](elab_resolve.clvr) specify exact argument types and ownership. The syntax projection and the adapters are local while the neighboring tracks are separate. Sibling lookup requires no imports yet. All callbacks are fields on `ProgramHooks.syntax` or `ProgramHooks.resolve` and its nested `core` and `prims` records.

| Provider | Required bindings and order |
| --- | --- |
| `mirror/syntax` | Replace `Pos`, `ModuleOrigin`, `ParMode` in [index.clvr](index.clvr), the syntax nodes and arena in [elab_syntax.clvr](elab_syntax.clvr), and declaration projections in [elab_state.clvr](elab_state.clvr). Preserve declaration IDs, names, origins, source positions, aliases, hidden errors, defaults, loop annotations, privacy and source order. Populate `DeclExtra` for function, law, constant, value class and directive payloads. The ID retains the complete declaration for desugaring. Supply `parseProgram` from Syntax.Parser for generated helper source, `usedLater` from Script.Info and a `Platform` value. Pass the host platform for the Lean default. |
| `mirror/core_passes` before elaboration | `SyntaxPasses.instantiate`, `caps`, `actors`, `derive` and `traits` call Instantiate.run, Caps.desugar, Actors.desugar, Derive.run and Traits.desugar in sequence. The last step returns trait and impl metadata. This directory then runs `valueNews`. |
| `mirror/core_passes` during elaboration | Supply `events` from ParOutline.evE with bound names, used names, use types in traversal order and a return flag. `captures` calls Tasks.captures with membership in the supplied capability type IDs. `movedByVal` calls Moves.movedByVal with the `isHeapTyElab` predicate. `rewriteBody` calls ParOutline.rwE with empty info, the provided function name and capture modes, returning the expression ID. Bind `measureProblem` to Recursion.measureProblem. Bind `checkLending` to Tasks.checkLending with the spawn table and RecordEnv.isHeapTy over the supplied data definitions. Local forward helpers cover Ownership writes, Mono.matchTy and instName, trait names, Comptime.notCallable and MapGen name and size rules. |
| `mirror/core_passes` after elaboration | `CorePasses.recursion` first checks generic functions with instance names normalized, then checks concrete functions with identity normalization. Between these checks `mono`, `monoData`, `resolvePlain` and `shareBorrowedReads` invoke Mono.run, Mono.runData, Mono.resolvePlain and Mono.shareBorrowedReads in order. Finish with Strings.erase, exposed as `eraseStrings`. |
| Primitive registry and soft floats | Supply `primTypeOf` as `Prim.typeOf` with registry IDs and type-pool interning. `Ok(null)` means no family matched, `Err` holds an unpositioned message and `Ok(Some(typing))` carries the signature. Supply `primNames` from Prim.names and `vecMethods` from VecPrim.methodNames. Map `EvalPrims.name` and `eval` to the registry. `floatDecimal` calls SoftFloat.ofDecimal with a positive sign. `relabel` and `floatOp` return primitive IDs, including fast variants. Core primitive family payloads are registry IDs. |
| Flow | `interp` must lower with Lower.lowerProgramWith, call `Legalize.legalize .interp m true`, then call `InterpFast.runFunctionWith .fast` with the supplied fuel and no arguments. Return an arena value or a trap, keeping lowering and fuel errors separate. The compile-time budget is 100000000. |

The hook signatures are provisional. The 0.4.0 checker treats lambda bodies as logic, so a provider implemented by a partial function may need a direct call at the binding site. The isolated tests use pass-through neighboring passes and test adapters. The production path supplies no default elaboration result for a missing case.

## Translation status

| Lean source | Lines | Destination | Clever lines | Status |
| --- | ---: | --- | ---: | --- |
| Core.lean | 1,001 | [core.clvr](core.clvr) and [equality.clvr](equality.clvr) | 718 + 191 | Complete executable model and structural comparisons for elaboration |
| Types.lean | 1,043 | [types.clvr](types.clvr) | 1,090 | Complete pure definitions within the numeric limits above |
| Index.lean | 40 | [index.clvr](index.clvr) | 23 | Complete |
| Walk.lean | 151 | [walk.clvr](walk.clvr) | 226 | Complete ordered traversal |
| Elab.lean | 10,266 | 70 files matching `elab_*.clvr`, including forward bindings | 15,048 | Complete local executable coverage, integration pending |
| Tests | | [unit.clvr](unit.clvr) | 597 | Isolated unit runners |

The constructor and field-order comparison covers all 26 `Expr` variants, 9 `Stmt` variants and 15 `Ty` variants, plus the 23 fields of `Program`, 39 of `Func` and 8 of `DataDef`. The two single-constructor inductives `CaseArm.mk` and `ChunkBind.mk` use records with the same payload order.

### Remaining Elab sections

No executable Elab section is known to be missing. The following Lean-only declarations have no standalone translation.

| Lines | Source | Treatment |
| --- | --- | --- |
| 419–445 | `rangeOf_eq_rangeOfL` | Proof of the equivalent interval computations |
| 473 and 1180 | `Inhabited` instances for `Eval.M` and `ElabM` | Lean type-class defaults |
| 1591–1601 | `lookup_map_consts` | Proof for constant lookup |
| 1603–1605 | `rangeE_eq_fast` | Compiler simplification proof |

Higher-order state wrappers are inlined at call sites. `Eval.Ctx`, `Eval.St`, `Eval.Step` and `Eval.M` correspond to `EvalCtx`, `EvalSt`, `EvalStep` and `EvalMachine` with `Result<T,Signal>`. Errors and traps use `Signal.Err` and `Signal.Trap`. `ElabM` uses `ElabContext` with `Result<T,Bytes>`. The diagnostics use `Pos.errorAt`. `Range.full`, `Range.exact`, `Eval.rotl` and `reduceBatch` are named `rangeFull`, `rangeExact`, `evalRotl` and `REDUCE_BATCH`. The source map below includes local equivalents from neighboring modules so those can be replaced during wiring.

## File map and checks

Unqualified line numbers refer to Elab.lean. Ranges overlap where a definition is split across files. Each row reports the output of `clever check src/core/<file>` with the 0.4.0 compiler. All 76 commands exited with status 0. Counts include reachable sibling declarations and are not additive.

| File | Clever lines | Lean source | `clever check` |
| --- | ---: | --- | --- |
| [core.clvr](core.clvr) | 718 | Core 1–1001 | `ok: 824 functions, 81 laws` |
| [equality.clvr](equality.clvr) | 191 | Core structural equality used at Elab 9293–9308 | `ok: 817 functions, 81 laws` |
| [types.clvr](types.clvr) | 1090 | Types 1–1043 | `ok: 481 functions, 81 laws` |
| [index.clvr](index.clvr) | 23 | Index 1–40 | `ok: 288 functions, 78 laws` |
| [walk.clvr](walk.clvr) | 226 | Walk 1–151 | `ok: 817 functions, 81 laws` |
| [elab_adt.clvr](elab_adt.clvr) | 156 | 9332–9446 | `ok: 1336 functions, 81 laws` |
| [elab_aggregate.clvr](elab_aggregate.clvr) | 134 | 3487–3525, 3664–3674, 4210–4248 | `ok: 1336 functions, 81 laws` |
| [elab_apply.clvr](elab_apply.clvr) | 196 | 4798–4809, 5100–5161, 5689–5727 | `ok: 1336 functions, 81 laws` |
| [elab_args.clvr](elab_args.clvr) | 157 | 6226–6312, 8086–8112 | `ok: 1336 functions, 81 laws` |
| [elab_assign.clvr](elab_assign.clvr) | 172 | 9511–9598, 9767–9800 | `ok: 1336 functions, 81 laws` |
| [elab_binary.clvr](elab_binary.clvr) | 144 | 3926–4081 | `ok: 1336 functions, 81 laws` |
| [elab_block.clvr](elab_block.clvr) | 167 | 4168–4209, 9447–9510 | `ok: 1336 functions, 81 laws` |
| [elab_branch.clvr](elab_branch.clvr) | 225 | 4095–4167, 8728–8738, 8825–8935 | `ok: 1336 functions, 81 laws` |
| [elab_buf_compare.clvr](elab_buf_compare.clvr) | 215 | 7651–7805 | `ok: 1336 functions, 81 laws` |
| [elab_buf_read.clvr](elab_buf_read.clvr) | 140 | 7554–7650 | `ok: 1336 functions, 81 laws` |
| [elab_buffer.clvr](elab_buffer.clvr) | 242 | 3654–3663, 7254–7460, 7547–7553 | `ok: 1336 functions, 81 laws` |
| [elab_calls.clvr](elab_calls.clvr) | 331 | 1622–1752, 2115–2189 | `ok: 942 functions, 81 laws` |
| [elab_chunks.clvr](elab_chunks.clvr) | 106 | 9672–9766 | `ok: 1336 functions, 81 laws` |
| [elab_compare.clvr](elab_compare.clvr) | 232 | 3985–4036, 9119–9243 | `ok: 1336 functions, 81 laws` |
| [elab_complete.clvr](elab_complete.clvr) | 518 | names and defaults that a declaration takes from its traits, records and enums | `exe_cases.py`, `exe_programs.py` |
| [elab_conc.clvr](elab_conc.clvr) | 160 | 2495–2562, 4330–4381, 4557–4562 | `ok: 1336 functions, 81 laws` |
| [elab_const.clvr](elab_const.clvr) | 313 | 2820–2984, 10251–10265 + Comptime | `ok: 1343 functions, 81 laws` |
| [elab_construct.clvr](elab_construct.clvr) | 223 | 6865–7032, 8936–8972 | `ok: 1336 functions, 81 laws` |
| [elab_contracts.clvr](elab_contracts.clvr) | 109 | 3258–3315 | `ok: 1336 functions, 81 laws` |
| [elab_conversion.clvr](elab_conversion.clvr) | 139 | 8513–8583, 8658–8704 | `ok: 1336 functions, 81 laws` |
| [elab_copy.clvr](elab_copy.clvr) | 108 | 7033–7134 | `ok: 1336 functions, 81 laws` |
| [elab_decls.clvr](elab_decls.clvr) | 232 | 2985–3028, 3052–3062, 5728–5746, 8739–8824 | `ok: 1336 functions, 81 laws` |
| [elab_diag.clvr](elab_diag.clvr) | 242 | 1202–1209, 1420–1494, 2360–2377 + Syntax.Token | `ok: 942 functions, 81 laws` |
| [elab_dispatch.clvr](elab_dispatch.clvr) | 222 | 1757–1762, 3362–3674, 4082–4094 | `ok: 1336 functions, 81 laws` |
| [elab_eval.clvr](elab_eval.clvr) | 474 | 449–878, 1766–1771 | `ok: 939 functions, 81 laws` |
| [elab_eval_bin.clvr](elab_eval_bin.clvr) | 234 | 449–610, 845–849 + evaluator operators | `ok: 367 functions, 81 laws` |
| [elab_expr.clvr](elab_expr.clvr) | 148 | 2025–2114, 3675–3706 | `ok: 941 functions, 81 laws` |
| [elab_field.clvr](elab_field.clvr) | 139 | 3540–3637 | `ok: 1336 functions, 81 laws` |
| [elab_for.clvr](elab_for.clvr) | 218 | 8182–8287, 9837–9862 | `ok: 1336 functions, 81 laws` |
| [elab_func.clvr](elab_func.clvr) | 231 | 3029–3343 | `ok: 1336 functions, 81 laws` |
| [elab_generic.clvr](elab_generic.clvr) | 142 | 5747–5877 | `ok: 1336 functions, 81 laws` |
| [elab_heap.clvr](elab_heap.clvr) | 230 | 2646–2793, 6510–6538 | `ok: 1336 functions, 81 laws` |
| [elab_heap_eq.clvr](elab_heap_eq.clvr) | 154 | 5904–6034 | `ok: 1336 functions, 81 laws` |
| [elab_ident.clvr](elab_ident.clvr) | 183 | 3707–3815, 5593–5609, 9003–9009 | `ok: 1336 functions, 81 laws` |
| [elab_intrinsic.clvr](elab_intrinsic.clvr) | 118 | 7135–7183, 8973–8992 | `ok: 1336 functions, 81 laws` |
| [elab_invoke.clvr](elab_invoke.clvr) | 238 | 3453–3485, 4938–5075, 5387–5393, 5565–5580, 5610–5625 | `ok: 1336 functions, 81 laws` |
| [elab_lambda.clvr](elab_lambda.clvr) | 254 | 5394–5564, 5581–5592 | `ok: 1336 functions, 81 laws` |
| [elab_loop.clvr](elab_loop.clvr) | 143 | 3891–3905, 9641–9653, 9801–9836, 9863–9920 | `ok: 1336 functions, 81 laws` |
| [elab_map.clvr](elab_map.clvr) | 276 | 7999–8085, 8113–8181 + MapGen | `ok: 1336 functions, 81 laws` |
| [elab_match.clvr](elab_match.clvr) | 128 | 9244–9331 | `ok: 1336 functions, 81 laws` |
| [elab_method.clvr](elab_method.clvr) | 191 | 5076–5099, 8487–8512, 8584–8727 | `ok: 1336 functions, 81 laws` |
| [elab_measure.clvr](elab_measure.clvr) | 519 | `continue`, tuple measures and inferred measures | `exe_cases.py`, `exe_programs.py` |
| [elab_operator.clvr](elab_operator.clvr) | 206 | 936, 3846–3890, 3906–3925, 5878–5903, 6035–6058, 7461–7473, 7522–7546 | `ok: 1336 functions, 81 laws` |
| [elab_optional.clvr](elab_optional.clvr) | 163 | 9010–9118 | `ok: 1336 functions, 81 laws` |
| [elab_order.clvr](elab_order.clvr) | 206 | evaluation order of operands, places and arguments | `exe_cases.py`, `exe_programs.py` |
| [elab_ownership.clvr](elab_ownership.clvr) | 74 | Ownership 135–181 | `ok: 817 functions, 81 laws` |
| [elab_parallel.clvr](elab_parallel.clvr) | 118 | 4249–4310, 9656–9671 | `ok: 1336 functions, 81 laws` |
| [elab_place.clvr](elab_place.clvr) | 140 | 6780–6864 | `ok: 1336 functions, 81 laws` |
| [elab_place_syntax.clvr](elab_place_syntax.clvr) | 186 | 6313–6419, 7474–7516 | `ok: 1336 functions, 81 laws` |
| [elab_prim.clvr](elab_prim.clvr) | 130 | 7184–7253 + Prim.Base | `ok: 1336 functions, 81 laws` |
| [elab_program.clvr](elab_program.clvr) | 519 | 3344–3361, 9949–10250 | `ok: 1345 functions, 81 laws` |
| [elab_value_writes.clvr](elab_value_writes.clvr) | 145 | 0.5: `valueReqWrite?`, `zerosMsg`, `Ty.noZeroEnum?` | `ok: 7726 functions, 84 laws` |
| [elab_range.clvr](elab_range.clvr) | 126 | 314–418 | `ok: 818 functions, 81 laws` |
| [elab_raw.clvr](elab_raw.clvr) | 108 | 4810–4880 | `ok: 1336 functions, 81 laws` |
| [elab_reduce.clvr](elab_reduce.clvr) | 356 | 6558–6779 | `ok: 1336 functions, 81 laws` |
| [elab_resolve.clvr](elab_resolve.clvr) | 381 | 2378–2494, 2563–2645, 2794–2805, 6213–6225, 8993–9002 | `ok: 1336 functions, 81 laws` |
| [elab_shared.clvr](elab_shared.clvr) | 317 | 4563–4797 | `ok: 1336 functions, 81 laws` |
| [elab_signature.clvr](elab_signature.clvr) | 174 | 3087–3215, 4311–4329 | `ok: 1336 functions, 81 laws` |
| [elab_slice.clvr](elab_slice.clvr) | 101 | 8288–8364 | `ok: 1336 functions, 81 laws` |
| [elab_specialize.clvr](elab_specialize.clvr) | 337 | 5162–5386 | `ok: 1336 functions, 81 laws` |
| [elab_state.clvr](elab_state.clvr) | 678 | 884–920, 946–1201, 1210–1419, 1515–1609, 1753–1755 + syntax declarations | `ok: 945 functions, 81 laws` |
| [elab_stmt.clvr](elab_stmt.clvr) | 178 | 2333–2359, 9599–9943 | `ok: 1336 functions, 81 laws` |
| [elab_string.clvr](elab_string.clvr) | 278 | 7806–7998 | `ok: 1336 functions, 81 laws` |
| [elab_syntax.clvr](elab_syntax.clvr) | 344 | Syntax.AST, Syntax.Token, 2061–2068 | `ok: 581 functions, 81 laws` |
| [elab_task.clvr](elab_task.clvr) | 317 | 4382–4556 | `ok: 1336 functions, 81 laws` |
| [elab_templates.clvr](elab_templates.clvr) | 221 | 2190–2332 | `ok: 940 functions, 81 laws` |
| [elab_text.clvr](elab_text.clvr) | 95 | 160–213 | `ok: 581 functions, 81 laws` |
| [elab_tile.clvr](elab_tile.clvr) | 78 | 4881–4937 | `ok: 1336 functions, 81 laws` |
| [elab_traits.clvr](elab_traits.clvr) | 404 | 2806–2819, 6059–6212, 10093–10164 + Mono | `ok: 1336 functions, 81 laws` |
| [elab_types.clvr](elab_types.clvr) | 386 | 921–945, 1495–1514, 1772–2024 | `ok: 941 functions, 81 laws` |
| [elab_util.clvr](elab_util.clvr) | 344 | 73–159, 214–313 | `ok: 817 functions, 81 laws` |
| [elab_values.clvr](elab_values.clvr) | 136 | 3816–3845, 5626–5688 | `ok: 1336 functions, 81 laws` |
| [elab_vector.clvr](elab_vector.clvr) | 135 | 3526–3538, 8365–8486 | `ok: 1336 functions, 81 laws` |
| [elab_views.clvr](elab_views.clvr) | 152 | 6420–6509, 6539–6557, 7517–7521 | `ok: 1336 functions, 81 laws` |
| [unit.clvr](unit.clvr) | 597 | Executable checks | `ok: 1402 functions, 81 laws` |

### Unit checks

Run `clever run src/core/unit.clvr <entry>` from the project root. Each command exited with status 0.

| Entry | Coverage | Result |
| --- | --- | --- |
| `mirrorCoreChecks` | Type interning, layouts, zero values, walk order, reachability and index order | `true` |
| `mirrorElabChecks` | Shadowing, fresh names, U128 ranges and overlap probes | `true` |
| `mirrorEvalChecks` | Mutable outputs, overflow, short-circuit evaluation and high multiplication | `true` |
| `mirrorResolveChecks` | Recursive enum boxing, secret labels and borrowed bytes | `true` |
| `mirrorProgramChecks` | Program assembly, forward constants, option retry and index order | `true` |
| `mirrorBlockChecks` | Loops, returns, unreachable indexing and statement recovery | `true` |
| `mirrorCallChecks` | Generic inference, deferred literals, ordered defaults and temporaries | `true` |
| `mirrorMatchChecks` | Generic record defaults, optional branches and duplicate patterns | `true` |
| `mirrorComparisonChecks` | Record and array comparisons, branch order and evaluator rollback on break | `true` |
| `mirrorTemplateChecks` | Template copies, name collisions, stored function dispatch and once diagnostics | `true` |
| `mirrorParallelChecks` | Parallel result cells, loop structure and tasks escaping through a nested field | `true` |

## Declaration inventory

The linked files contain the exact signatures, constructors and field order. The first list in each section gives the types and constants, followed by the callable names.

### [core.clvr](core.clvr)

`BorrowMode`, `BinOp`, `UnOp`, `CastKind`, `Intrinsic`, `AtomicOp`, `SliceOp`, `Prim`, `Expr`, `CaseArm`, `CallArg`, `Place`, `TupleBind`, `Stmt`, `ChunkBind`, `CoreArena`, `Param`, `Requires`, `Ensures`, `LoopInv`, `Eff`, `BindLabels`, `Bounds`, `HostSig`, `Func`, `Law`, `Const`, `NetPolicy`, `StackPoint`, `NamedFunc`, `LoopHint`, `NamePair`, `Instance`, `TraitMethod`, `TraitDef`, `GenericImpl`, `PosName`, `Program`, `STACK_POINT_MAX_LIMIT`

`BorrowMode.render`, `BinOp.isComparison`, `BinOp.canTrap`, `BinOp.toSigned`, `BinOp.isShortCircuit`, `BinOp.elide`, `BinOp.render`, `Intrinsic.name`, `intrinsicOfName`, `SliceOp.writes`, `SliceOp.isRaw`, `SliceOp.isAtomic`, `SliceOp.isBuf`, `SliceOp.allocates`, `Expr.typeId`, `Place.typeId`, `Stmt.position`, `coreArena`, `CoreArena.addExpr`, `CoreArena.addStmt`, `CoreArena.addPlace`, `CoreArena.rootPlace`, `CoreArena.root`, `SliceOp.written`, `CoreArena.rootMode`, `CoreArena.isConstRoot`, `CoreArena.rangeRoot`, `CoreArena.elemTy`, `TypePool.sliceOrBuf`, `CoreArena.viaSlice`, `CallArg.mode`, `CoreArena.litW`, `CoreArena.u64`, `CoreArena.boolLit`, `CoreArena.tt`, `CoreArena.ff`, `CoreArena.unitE`, `Eff.render`, `Eff.join`, `implName`, `ensuresName`, `coreFunc`, `coreProgram`, `Program.recordEnv`, `Program.findFunc`, `Program.findConst`, `Program.findData`, `Program.findLaw`, `Program.exports`, `Program.externs`

### [equality.clvr](equality.clvr)

`CoreArena.sameMaybeExpr`, `CoreArena.sameExpr`, `CoreArena.samePlace`, `CoreArena.sameStmt`, `CoreArena.sameCallArg`, `CoreArena.sameSliceOp`, `CoreArena.sameExprList`, `CoreArena.samePlaceList`, `CoreArena.sameStmtList`, `CoreArena.sameNatList`, `CoreArena.sameCallArgList`, `CoreArena.sameCaseArmList`, `CoreArena.sameChunkBindList`, `CoreArena.sameTupleBindList`

### [types.clvr](types.clvr)

`Width`, `Ty`, `Labels`, `LineSpan`, `InstanceOf`, `NamedTy`, `FieldDef`, `VariantDef`, `DataDef`, `DropItem`, `Value`, `TypePool`, `Modulus`, `IntType`, `TyPair`, `FieldDrops`

`coreEq`, `coreCat`, `corePart`, `corePrefix`, `coreNum`, `coreNat`, `coreOne`, `corePair`, `coreMax`, `Width.bits`, `Width.bytes`, `widthOfBits`, `allWidths`, `Width.minBits`, `Width.modulus`, `Width.maxVal`, `Width.fits`, `Width.wrap`, `Width.doubleWidth`, `Width.typeName`, `Width.sTypeName`, `Width.sval`, `Width.ofInt`, `Width.sfits`, `Width.lt`, `Width.le`, `typePool`, `coreHash`, `typeHashArgs`, `Ty.hashCode`, `TypePool.slot`, `TypePool.intern`, `tyU8`, `tyU16`, `tyU32`, `tyU64`, `tyU128`, `Ty.width`, `Ty.intType`, `Ty.intWidth`, `Ty.isUInt`, `Ty.isSInt`, `Ty.isBool`, `Ty.isFloat`, `Ty.isUnit`, `Ty.isAdt`, `Ty.isVec`, `Ty.isSlice`, `Ty.isTuple`, `Ty.isBuf`, `Ty.isInt`, `Ty.isFast`, `Ty.isScalar`, `Ty.isAggregate`, `Ty.optionArg`, `Ty.resultArgs`, `tyOption`, `tyResult`, `tupleRecName`, `Ty.isTupleRec`, `Ty.isTupleLike`, `Ty.bufElem`, `Ty.sliceElem`, `Ty.arrayInfo`, `TypePool.components`, `TypePool.isHeap`, `Ty.children`, `TypePool.floatWith`, `TypePool.hasFastWith`, `TypePool.hasFloatWith`, `coreEnclose`, `TypePool.typeList`, `TypePool.render`, `TypePool.hasTvar`, `TypePool.tvarsOf`, `TypePool.subst`, `TypePool.size`, `builtinTy`, `findRecord`, `findField`, `VariantDef.field`, `DataDef.field`, `DataDef.variant`, `DataDef.tagWidth`, `TypePool.substFields`, `TypePool.instantiate`, `TypePool.genericRecord`, `publicField`, `payloadField`, `builtinEnum`, `TypePool.enumDef`, `alignUp`, `TypePool.alignIn`, `TypePool.sizeIn`, `TypePool.payloadAlign`, `TypePool.sizeOf`, `TypePool.alignOf`, `TypePool.payloadOffset`, `TypePool.variantFieldOffsets`, `TypePool.fieldOffsets`, `TypePool.fieldOffset`, `coreAddOffset`, `TypePool.handleOffsets`, `TypePool.resetOffsets`, `TypePool.heapOffsets`, `TypePool.isHeapEnum`, `TypePool.holdsHeap`, `TypePool.fieldHeap`, `TypePool.isHeapBuf`, `DropItem.shift`, `TypePool.dropItems`, `TypePool.variantDropItems`, `TypePool.isHeapRecord`, `TypePool.isHeapAgg`, `TypePool.isHeapTy`, `pushValue`, `TypePool.valueTy`, `TypePool.checkElems`, `TypePool.checkFields`, `TypePool.hasType`, `TypePool.zeroFields`, `TypePool.zero`, `TypePool.asHost`, `srcName`, `coreHex`, `coreFloatText`, `coreJsonString`, `TypePool.valueList`, `TypePool.renderValue`

### [index.clvr](index.clvr)

`Pos`, `ModuleOrigin`, `ParMode`, `IndexEntry`

`indexAt`

### [walk.clvr](walk.clvr)

`CoreArena.foldExpr`, `CoreArena.foldExprs`, `CoreArena.foldArg`, `CoreArena.foldPlace`, `CoreArena.foldStmts`, `CoreArena.foldStmt`, `coreContains`, `coreAddNew`, `addLiteral`, `CoreArena.callees`, `CoreArena.placeConst`, `CoreArena.constRefs`, `CoreArena.literals`, `Func.codeExprs`, `pushNames`, `Program.reach`, `Program.reachFrom`, `Program.constsOf`, `Program.interestingNats`

### [elab_adt.clvr](elab_adt.clvr)

`DataDef.payloadFree`, `ElabContext.elabEnumMember`, `ElabContext.noSmartCast`, `ElabContext.elabAdtField`, `ElabContext.elabAdtMethod`

### [elab_aggregate.clvr](elab_aggregate.clvr)

`ElabContext.elabTuple`, `ElabContext.elabTupleField`, `ElabContext.elabRepeat`, `ElabContext.elabArrayLit`, `ElabContext.zeroOf`

### [elab_apply.clvr](elab_apply.clvr)

`CallSetup`

`FState.forbidUnsafeCtx`, `sameOptName`, `FState.checkCallCtx`, `ElabContext.callOrder`, `hasBorrow`, `argOrderError`, `ElabContext.overlapCall`, `ElabContext.argumentTemp`, `CoreArena.defaultScope`, `TypePool.closedTy`, `missingArgs`, `FunDecl.paramDefaults`, `ElabContext.completeDefaults`, `ElabContext.elabWithDefaults`, `ElabContext.elabFunCall`

### [elab_args.clvr](elab_args.clvr)

`TempFieldRoot`, `TempConsumer`

`ElabContext.tempFieldBase`, `ElabContext.tempFieldRoot`, `ElabContext.elabViaTempRoot`, `ElabContext.lentTempField`, `CoreArena.strBytesPlace`, `ElabContext.outStrArg`, `ElabContext.elabCallArgOpen`, `ElabContext.elabCallArg`, `ElabContext.callArgCore`, `CoreArena.argType`

### [elab_assign.clvr](elab_assign.clvr)

`HoistedPlace`

`fieldNames`, `missingField`, `ElabContext.elabLValue`, `ElabContext.hoistPlace`, `SyntaxBinOp.bitwise`, `ElabContext.elabCompound`, `ElabContext.elabAssign`

### [elab_binary.clvr](elab_binary.clvr)

`ElabContext.castOperand`, `SyntaxBinOp.equality`, `SyntaxArena.tupleComparison`, `ElabContext.elabTupleCompare`, `ElabContext.elabCompare`, `ElabContext.elabBinary`

### [elab_block.clvr](elab_block.clvr)

`StmtResult`

`SyntaxStmt.stmtBinds`, `ElabContext.divergingGuard`, `ElabContext.elabStmtListE`, `ElabContext.elabStmtList`, `SyntaxArena.blockTail`, `ElabContext.elabBlock`, `ElabContext.bind`, `ElabContext.elabLet`

### [elab_branch.clvr](elab_branch.clvr)

`VariantLookup`, `NarrowPair`, `Branches`, `BoundTmp`

`ElabContext.enumDefOf`, `ElabContext.variantOf`, `Local.smartCastable`, `ElabContext.narrowName`, `FState.pushNarrow`, `ElabContext.condNarrow`, `ElabContext.bindTmp`, `CoreArena.withLets`, `ElabContext.elabBranch`, `ElabContext.elabBranches`, `ElabContext.elabBranchesN`, `CoreArena.skipBlock`, `ElabContext.elabIf`, `ElabContext.elabWhen`

### [elab_buf_compare.clvr](elab_buf_compare.clvr)

`SyntaxArena.binaryExpr`, `SyntaxArena.wordLoad`, `SyntaxArena.wordTest`, `SyntaxArena.conditional`, `SyntaxArena.conditionalStmt`, `SyntaxArena.bufEquality`, `SyntaxArena.wordLoop`, `SyntaxArena.bufOrdering`, `ElabContext.cmpOperand`, `ElabContext.cmpBytes`, `ElabContext.bufCompareSyntax`, `ElabContext.cmpStr`, `ElabContext.cmpBuf`, `ElabContext.cmpElem`, `ElabContext.elabBufCompare`

### [elab_buf_read.clvr](elab_buf_read.clvr)

`SyntaxArena.valueMethod`, `SyntaxArena.uintBinding`, `SyntaxArena.inRange`, `SyntaxArena.optionBlock`, `SyntaxArena.loadInteger`, `ElabContext.bufReadTemp`, `ElabContext.elabBufRead`

### [elab_buffer.clvr](elab_buffer.clvr)

`BufInt`

`ElabContext.elabBufCons`, `ElabContext.elabBufStatic`, `bufInt`, `bufPushInt`, `bufGetInt`, `CoreArena.wholeBuf`, `ElabContext.canShare`, `ElabContext.checkShare`, `ElabContext.elabToBuf`, `ElabContext.elabAppend`, `ElabContext.swapTarget`, `ElabContext.bufMethodAllowed`, `ElabContext.elabBufMethod`

### [elab_calls.clvr](elab_calls.clvr)

`RootStart`, `RootRange`, `PlaceMode`, `ViewPair`

`Expr.isLitOrConst`, `CoreArena.stableOperand`, `St.hoistExpr`, `CoreArena.probe`, `St.hoistArgPlace`, `CoreArena.scaleExpr`, `CoreArena.addScaled`, `CoreArena.rootStart`, `CoreArena.rootRange`, `CallArg.argPlace`, `CoreArena.viewPairs`, `CoreArena.disjointChecks`, `St.withOverlapChecks`, `coreHasIndex`, `coreJoin`, `parameterHelp`, `matchArgs`, `identsOfText`, `TypePool.tyHead`, `builtinMethod`

### [elab_chunks.clvr](elab_chunks.clvr)

`ChunkSource`

`ElabContext.chunkSource`, `SyntaxArena.indexTarget`, `SyntaxArena.chunkBody`, `ElabContext.elabChunks`

### [elab_compare.clvr](elab_compare.clvr)

`CoreArena.andNext`, `CoreArena.testEq`, `CoreArena.unitVariant`, `ElabContext.elabAggregateCompare`, `ElabContext.fieldEq`, `ElabContext.recordEq`, `ElabContext.recordEqDef`, `ElabContext.adtEq`, `SyntaxArena.ident`, `SyntaxArena.natLit`, `SyntaxArena.int32`, `SyntaxArena.assignName`, `SyntaxArena.setAndBreak`, `SyntaxArena.countLoop`, `SyntaxArena.compareLoop`, `SyntaxArena.orderSign`, `SyntaxArena.arrayCompare`, `ElabContext.elabArrayCompare`

### [elab_conc.clvr](elab_conc.clvr)

`plainData`, `ElabContext.atomicData`, `atomicElem`, `concurrencyRecord`, `ElabContext.lockedStateOk`, `ElabContext.lockedData`, `TypePool.taskTag`, `TypePool.taskInlineElement`, `ElabContext.taskLoanOk`, `concCarried`, `St.addConcExtern`, `ElabContext.handleData`, `ElabContext.taskData`, `ElabContext.resolveConcTy`

### [elab_const.clvr](elab_const.clvr)

`CompileOutcome`, `CompileRoot`, `BindingEvents`, `MacroResult`, `ConstInit`

`notCallable`, `St.lookupEdges`, `St.lookupFunDecl`, `St.compileTargets`, `ElabContext.evalAtCompileTime`, `ElabContext.constInit`, `ElabContext.elabConstant`, `ElabContext.getConst`, `ElabContext.bindRoConsts`, `CoreArena.prependLets`, `ElabContext.wrapRoLets`, `evalMacroCall`

### [elab_construct.clvr](elab_construct.clvr)

`fieldDefaults`, `St.variantDefaults`, `fieldSig`, `ElabContext.fieldOrder`, `fieldValues`, `ElabContext.mkValueNew`, `ElabContext.fieldTemp`, `CoreArena.constructFields`, `ElabContext.elabFields`, `ElabContext.elabVariantCons`, `ElabContext.elabRecordCons`, `ElabContext.elabGenericCons`

### [elab_contracts.clvr](elab_contracts.clvr)

`ContractResult`

`ElabContext.bindParam`, `extraLocal`, `ElabContext.ensuresLocals`, `ElabContext.elabContracts`, `ElabContext.elabMeasures`

### [elab_conversion.clvr](elab_conversion.clvr)

`St.freeTypeName`, `ElabContext.elabFloatMethod`, `ElabContext.elabConversion`

### [elab_copy.clvr](elab_copy.clvr)

`copyOrder`, `ElabContext.copyGiven`, `ElabContext.elabVariantCopy`, `ElabContext.elabCopy`

### [elab_decls.clvr](elab_decls.clvr)

`SavedTvars`, `DefaultParam`

`St.pushTvars`, `St.popTvars`, `eraseName`, `St.checkTparams`, `ElabContext.resolveParams`, `ElabContext.getData`, `ElabContext.mentionsBusyEnum`, `unboxable`, `ElabContext.checkDefaults`, `ElabContext.getEnum`

### [elab_diag.clvr](elab_diag.clvr)

`NameUse`

`coreChars`, `diagMin`, `editDistance`, `lowerName`, `didYouMean`, `FState.localNames`, `St.declNames`, `St.nameHelp`, `foreignFunHelp`, `foreignTypeHelp`, `St.funHelp`, `builtinTypeNames`, `St.typeHelp`, `scalarMethodNames`, `methodHelpOf`, `St.methodHelp`, `fieldOnValueHelp`, `coreFindText`, `inInstance`, `isNotThisMethodErr`

### [elab_dispatch.clvr](elab_dispatch.clvr)

`HeapUnwrapped`

`ElabContext.heapUnwrapped`, `ElabContext.unwrapHeapRecv`, `SyntaxExpr.transparent`, `ElabContext.elabExprScoped`, `ElabContext.optionExpr`, `ElabContext.elabExpr`, `ElabContext.elabStmtExpr`, `ElabContext.elabIndex`, `ElabContext.blockedOperand`, `ElabContext.withBlockedCastHint`, `ElabContext.foldTarget`, `ElabContext.elabExprCore`

### [elab_eval.clvr](elab_eval.clvr)

`EvalPVal`, `EvalPrims`, `EvalCtx`, `EvalSt`, `EvalMachine`, `EvalStep`, `Resolved`, `WriteBack`, `EvalOutput`, `EVAL_MAX_STEPS`

`EvalMachine.tick`, `lookupValue`, `EvalMachine.getVar`, `EvalMachine.setVar`, `EvalMachine.getConst`, `EvalMachine.asUInt`, `EvalMachine.asBool`, `EvalMachine.setAt`, `EvalMachine.store`, `EvalMachine.arrayAt`, `EvalMachine.fieldAt`, `EvalMachine.back`, `EvalMachine.primitive`, `EvalMachine.evalList`, `EvalMachine.evalE`, `EvalMachine.resolve`, `EvalMachine.execList`, `EvalMachine.execBody`, `EvalMachine.loopFor`, `EvalMachine.loopWhile`, `EvalMachine.execS`, `EvalCtx.findFunc`, `EvalMachine.evalBody`, `EvalMachine.callFn`, `evalMachine`, `CoreArena.evalClosed`, `CoreArena.runFunction`, `St.constNat`

### [elab_eval_bin.clvr](elab_eval_bin.clvr)

`Signal`

`Signal.signalMsg`, `evalTrap`, `evalFail`, `evalBad`, `evalUnsigned`, `evalAbs`, `evalSigned`, `evalSignedShift`, `evalBin`, `evalRotl`, `evalInt`, `evalIntFits`, `evalFloatCast`, `evalCast`, `evalMulHi`, `evalIntrinsic`

### [elab_expr.clvr](elab_expr.clvr)

`Conv`, `Conversion`

`St.mkBinary`, `SyntaxArena.needsContext`, `widthHalf`, `convTarget`, `intFits`, `SyntaxBinOp.arithOp`, `isStrictlyIncreasing`, `ElabContext.elabIntLit`

### [elab_field.clvr](elab_field.clvr)

`ElabContext.elabLenField`, `ElabContext.readPlace`, `ElabContext.elabField`, `ElabContext.elabIndexed`

### [elab_for.clvr](elab_for.clvr)

`IterSource`

`CoreArena.stmtBlock`, `SyntaxArena.byteLit`, `SyntaxArena.codepoint`, `SyntaxArena.codepointsLoop`, `ElabContext.elabCodepointsFor`, `ElabContext.iterSource`, `SyntaxArena.mapLoop`, `ElabContext.elabMapFor`, `ElabContext.elabForIn`

### [elab_func.clvr](elab_func.clvr)

`BodyResult`

`St.setSig`, `ElabContext.getSig`, `St.implOf`, `CoreArena.wrapDivergence`, `ElabContext.elabFunBody`, `optName`, `reverseEdges`, `ElabContext.elabFuncCore`, `ElabContext.elabFunc`

### [elab_generic.clvr](elab_generic.clvr)

`GenericArg`

`ElabContext.elabGenericArg`, `boundNames`, `ElabContext.inferredArgs`, `St.addInstance`, `ElabContext.elabGenericCall`

### [elab_heap.clvr](elab_heap.clvr)

`ElabContext.heapFields`, `ElabContext.heapRecE`, `CoreArena.viaIndex`, `CoreArena.bufShare`, `ElabContext.shareOwned`, `TypePool.isHeapTyElab`, `ElabContext.heapTyE`, `ElabContext.heapEnumE`, `ElabContext.lockedIn`, `ElabContext.checkHeapRecUse`, `TypePool.packed`, `ElabContext.fieldWhy`, `ElabContext.plainWhy`

### [elab_heap_eq.clvr](elab_heap_eq.clvr)

`ElabContext.elabCmpTrait`, `SyntaxArena.hoistEq`, `ElabContext.heapOperand`, `ElabContext.elabHeapEq`, `ElabContext.heapEqLeaf`, `ElabContext.heapEqSyntax`

### [elab_ident.clvr](elab_ident.clvr)

`ElabContext.expect`, `ElabContext.elabFloatLit`, `ElabContext.elabNull`, `ElabContext.elabFnRef`, `FState.lookupRo`, `FState.lookupFnParam`, `St.recordLocal`, `ElabContext.elabFieldRecv`, `ElabContext.elabIdent`

### [elab_intrinsic.clvr](elab_intrinsic.clvr)

`namedArgs`, `ElabContext.elabBuiltinCons`, `TypePool.mulHint`, `ElabContext.elabIntrinsic`

### [elab_invoke.clvr](elab_invoke.clvr)

`CoreArena.capArg`, `ElabContext.positionalArgs`, `ElabContext.elabFnParamCall`, `ElabContext.elabStoredCall`, `FunDecl.hasReceiver`, `St.traitHasRecv`, `ElabContext.thisMethodCandidates`, `ElabContext.elabWait`, `ElabContext.elabCall`, `ElabContext.elabTyCall`

### [elab_lambda.clvr](elab_lambda.clvr)

`fnLabel`, `CoreArena.sameFnLabels`, `ElabContext.elabFnArg`, `lambdaNames`, `FState.capLabel`, `ElabContext.lambdaCaptures`, `ElabContext.elabLambda`, `ElabContext.elabStoredLambda`

### [elab_loop.clvr](elab_loop.clvr)

`ElabContext.elabPair`, `FState.invAt`, `ElabContext.elabLoopInv`, `ElabContext.loopBody`, `ElabContext.elabWhile`, `ElabContext.elabRange`, `Expr.laneBound`, `ElabContext.elabLanes`

### [elab_map.clvr](elab_map.clvr)

`MapInfo`

`mapScalarSize`, `orderedKey`, `mapMangle`, `TypePool.tyText`, `ordPrefix`, `widePrefix`, `TypePool.mapInfo`, `ElabContext.checkMapValue`, `ElabContext.mapTy`, `TypePool.wideMapRec`, `CoreArena.newBuffer`, `CoreArena.emptyMapE`, `ElabContext.elabMapNew`, `ElabContext.bindMapView`, `mapWrites`, `mapKeyed`, `methodArity`, `ElabContext.elabMapMethod`

### [elab_match.clvr](elab_match.clvr)

`CoreArena.seenExpr`, `SyntaxArena.patternPos`, `ElabContext.elabMatchBodies`, `ElabContext.elabWhenS`

### [elab_method.clvr](elab_method.clvr)

`St.hasExtension`, `ElabContext.elabExtMethod`, `ElabContext.elabMethod`, `ElabContext.storesMember`, `ElabContext.elabUserMethod`, `ElabContext.copyAllowed`, `TypePool.adtBuiltin`, `functionHint`, `ElabContext.elabBuiltinMethod`, `ElabContext.tryThisMethod`, `ElabContext.elabThisMethod`

### [elab_operator.clvr](elab_operator.clvr)

`FloatOp`

`fprimOf`, `SyntaxBinOp.opName`, `SyntaxBinOp.floatOp`, `ElabContext.localViewTy`, `ElabContext.smartCastLocal`, `Ty.tyElem`, `ElabContext.peekTy`, `ElabContext.elemReadSyntax`, `St.hasOperator`, `SyntaxArena.positional`, `ElabContext.operatorFor`, `ElabContext.elabOperator`, `ElabContext.elabSetOperator`, `ElabContext.binary`, `ElabContext.elabUnary`, `ElabContext.elabAmount`

### [elab_optional.clvr](elab_optional.clvr)

`CoreArena.oneCase`, `CoreArena.twoCases`, `ElabContext.elabIs`, `CoreArena.payloadCases`, `ElabContext.elabElvis`, `ElabContext.elabUnwrap`, `CoreArena.propagate`, `ElabContext.elabTry`, `SyntaxArena.member`, `ElabContext.liftMember`, `ElabContext.elabSafeMember`

### [elab_ownership.clvr](elab_ownership.clvr)

`CoreArena.ownershipWritesA`, `CoreArena.ownershipWritesStmts`, `CoreArena.ownershipWritesS`, `CoreArena.ownershipWritesP`, `CoreArena.ownershipWritesE`, `CoreArena.ownershipWritesHit`

### [elab_parallel.clvr](elab_parallel.clvr)

`ParCells`

`ElabContext.elabParComponents`, `ElabContext.parLetLoop`, `ElabContext.elabParLet`, `ElabContext.elabParTuple`

### [elab_place.clvr](elab_place.clvr)

`Placed`, `VariantFieldRef`

`Placed.writable`, `ElabContext.heapVariantField`, `CoreArena.payloadPlace`, `ElabContext.placeIdent`, `ElabContext.recordForField`, `ElabContext.placeField`, `ElabContext.elabPlaceExpr`, `ElabContext.heapPlace`

### [elab_place_syntax.clvr](elab_place_syntax.clvr)

`ElabContext.rooted`, `CoreArena.viaBufElem`, `ElabContext.probePlace`, `ElabContext.bufFieldSyntax`, `ElabContext.bufPlaceSyntax`, `ElabContext.bufPlaceTy`, `ElabContext.isPlaceSyntax`, `ElabContext.viewCallSyntax`, `ElabContext.subViewSyntax`, `ElabContext.thisSubSyntax`, `ElabContext.heapArrayPlaceSyntax`, `ElabContext.viaSliceSyntax`

### [elab_prim.clvr](elab_prim.clvr)

`PrimForm`, `PrimArgInfo`, `PrimTyping`, `PrimSource`, `PrimUnknown`

`sourceArgs`, `SyntaxArena.shuffleError`, `ElabContext.primOperand`, `ElabContext.elabPrimMixed`, `ElabContext.elabPrim`, `ElabContext.elabPrimOn`, `ElabContext.primMethod`

### [elab_program.clvr](elab_program.clvr)

`Desugared`, `SyntaxPasses`, `CorePasses`, `ProgramHooks`, `ElabOutput`, `MonoTables`

`TypePool.tyRecords`, `cycleText`, `firstPosition`, `ElabContext.visitRecord`, `ElabContext.checkRecordCycles`, `reservedNames`, `SyntaxArena.valueNews`, `desugarProgram`, `St.checkExtension`, `St.validateDecl`, `collectReal`, `ElabContext.elabLawCore`, `ElabContext.elabLaw`, `ElabContext.elabTables`, `ElabContext.elabLaws`, `elabStart`, `ElabContext.elabFinish`, `elabProgramJobs`, `ElabContext.generateApply`, `funcNames`, `St.orderedFuncs`, `St.cachedConst`, `programLimits`, `CorePasses.runMono`, `ElabContext.assembleProgram`, `reverseAliases`, `elabProgramWith`, `elabProgram`

### [elab_jobs.clvr](elab_jobs.clvr)

`ownContext`, `ElabContext.plainDelta`, `ElabContext.putDelta`, `ElabContext.takeDelta`, `elabWork`, `ElabContext.elabFuncs`, `ElabContext.elabFuncsHere`, `ElabContext.funcDecls`

[elab_own.clvr](elab_own.clvr) (copies for the workers) and [elab_delta.clvr](elab_delta.clvr) (what one function adds) are generated: run `python3 scripts/elab_codec.py` after a change of a declaration in `types`, `core`, `index`, `names`, `elab_syntax`, `elab_state` or `elab_range`.

### [elab_range.clvr](elab_range.clvr)

`Range`, `NamedRange`, `NamedValue`, `RangeEnv`

`rangeFull`, `rangeExact`, `natMin`, `natMax`, `natSub`, `natShr`, `Range.union`, `bitMask`, `sumFits`, `productFits`, `binRange`, `canElide`, `RangeEnv.lookup`, `CoreArena.rangeOf`, `CoreArena.rangeOfL`

### [elab_raw.clvr](elab_raw.clvr)

`rawBuiltin`, `SyntaxArena.blockArg`, `ElabContext.permissionPlace`, `ElabContext.rawElement`, `ElabContext.elabUnsafeBuiltin`

### [elab_reduce.clvr](elab_reduce.clvr)

`Reduction`, `ReduceStack`

`ElabContext.elabArena`, `Ty.reduceName`, `ElabContext.elabParReduce`, `SyntaxArena.reduceIte`, `SyntaxArena.reduceToWord`, `SyntaxArena.reduceFromWord`, `SyntaxArena.reduceEmpty`, `SyntaxArena.reduceCombine`, `SyntaxArena.ceilDivSyntax`, `SyntaxArena.reduceFromPart`, `SyntaxArena.assignIndex`, `SyntaxArena.reduceWrite`, `SyntaxArena.reductionEnd`, `SyntaxArena.grainLoop`, `reduceStack`, `SyntaxArena.reduceArray`, `SyntaxArena.stackInit`, `SyntaxArena.stackPush`, `SyntaxArena.stackResult`, `SyntaxArena.reduceWorkers`, `SyntaxArena.reduceBlock`

### [elab_resolve.clvr](elab_resolve.clvr)

`ElabContext`, `ResolveHooks`, `Labelled`

`SyntaxTypeExpr.position`, `SyntaxBorrowKind.mode`, `CoreArena.addLabels`, `CoreArena.elemLabels`, `ElabContext.publicTy`, `ElabContext.isDecl`, `tparamNames`, `ElabContext.resolveLen`, `checkPayload`, `TypePool.tyArgOk`, `TypePool.checkTyArg`, `ElabContext.resolveNamed`, `ElabContext.resolveTyL`, `ElabContext.resolveOptional`, `ElabContext.resolveApp`, `ElabContext.resolveTyApp`, `ElabContext.resolveTyTuple`, `ElabContext.resolveTy`, `ElabContext.resolveStoredFn`, `ElabContext.resolveTyAt`

### [elab_shared.clvr](elab_shared.clvr)

`SharedPlace`

`FState.forbidSharedState`, `runtimeParam`, `lookupPair`, `ElabContext.recordReceiver`, `ElabContext.stateConstructor`, `ElabContext.newHandle`, `ElabContext.elabActorStart`, `ElabContext.elabLockedNew`, `ElabContext.sharedPlace`, `memberParams`, `ElabContext.elabLockedCall`, `ElabContext.elabActorSend`, `ElabContext.elabChannelNew`, `ElabContext.elabAtomicNew`, `atomicMethod`, `ElabContext.elabAtomicOp`, `ElabContext.elabChannelOp`, `ElabContext.elabAwait`

### [elab_signature.clvr](elab_signature.clvr)

`FunDecl.host`, `ElabContext.checkFunBounds`, `SyntaxArena.checkConstFn`, `ElabContext.checkCapParams`, `checkSuspendDecl`, `checkAttributes`, `Ty.variadicOk`, `TypePool.checkVariadic`, `ElabContext.checkExtern`, `checkBodyKind`

### [elab_slice.clvr](elab_slice.clvr)

`ElabContext.accessChecked`, `CoreArena.writableError`, `ElabContext.elabCopyFrom`, `ElabContext.elabSliceMethod`

### [elab_specialize.clvr](elab_specialize.clvr)

`TplParam`

`ElabContext.tplParams`, `valueParams`, `ElabContext.checkTemplate`, `templateTarget`, `TypePool.templateKey`, `recursiveTemplate`, `ElabContext.templateCopy`, `ElabContext.elabTemplateCall`

### [elab_state.clvr](elab_state.clvr)

`DeclKind`, `SyntaxParam`, `SyntaxField`, `SyntaxVariant`, `SyntaxDecl`, `DeclIndex`, `Platform`, `ScriptInfo`, `TraitInfo`, `ImplInfo`, `TaskCapture`, `Loan`, `Spawn`, `CaptureMode`, `PosAlias`, `LocalKind`, `Local`, `Ctxt`, `TyUse`, `LoopKind`, `Narrow`, `ModeTy`, `Capture`, `FnBind`, `NamedFnBind`, `TplCtx`, `NamedLocal`, `NamePos`, `NamedNarrow`, `NamedConst`, `FState`, `FunSig`, `NamedSig`, `CallEdges`, `FnType`, `St`, `TargetSide`, `TargetTest`

`emptyFState`, `declIndex`, `suffixIndex`, `memberNames`, `initSt`, `St.findDecl`, `LocalKind.tag`, `Local.mode`, `Pos.render`, `Pos.errorAt`, `aliasLookup`, `St.hiddenErr`, `St.unknownVar`, `St.capModelOf`, `St.capWorld`, `corePrepend`, `FState.freshFrom`, `FState.freshName`, `FState.freshTemp`, `FState.pushScope`, `FState.popScope`, `St.recordIx`, `FState.lookupScoped`, `FState.lookupLocal`, `St.lookupLocalAt`, `FState.setRange`, `St.rangeE`, `St.setRangeOf`, `St.needCheck`, `SyntaxArena.mentionsSecret`, `St.holdsCapIn`, `St.holdsCapGo`, `St.holdsCap`, `St.isCapBinding`, `St.modelView`, `checkPrivate`, `St.noCapFields`, `St.bindLocal`, `SyntaxArena.addExpr`, `SyntaxArena.addStmt`, `syntaxArena`, `postTemp`, `St.postState`, `St.targetQuery`, `St.targetSide`, `St.targetTest`, `St.staticTarget`

### [elab_stmt.clvr](elab_stmt.clvr)

`SyntaxArena.lanesForbidden`, `SyntaxArena.lanesForbiddenE`, `ElabContext.elabValTuple`, `ElabContext.elabBreak`, `ElabContext.elabReturn`, `ElabContext.elabStmt`, `ElabContext.elabStmtCore`

### [elab_string.clvr](elab_string.clvr)

`FState.bindView`, `ElabContext.bindStrView`, `SyntaxArena.valueArgs`, `SyntaxArena.valueCall`, `SyntaxArena.tempMember`, `ElabContext.strPlace`, `CoreArena.sharedBytes`, `ElabContext.strOperand`, `ElabContext.elabStrUtf8`, `ElabContext.elabStrOfBytes`, `ElabContext.elabStrCompare`, `ElabContext.elabStrMethod`, `CoreArena.templateByte`, `CoreArena.templateAppend`, `ElabContext.templateTy`, `ElabContext.templateCall`, `ElabContext.templateValue`, `ElabContext.elabTemplate`

### [elab_syntax.clvr](elab_syntax.clvr)

`IntSuffix`, `SyntaxBorrowKind`, `SyntaxArrayLen`, `SyntaxUnOp`, `SyntaxBinOp`, `SyntaxFnParam`, `SyntaxTypeExpr`, `SyntaxArg`, `SyntaxWhenArm`, `SyntaxWhenSArm`, `SyntaxChunkSrc`, `SyntaxWhenPat`, `SyntaxExpr`, `SyntaxLValue`, `SyntaxStmt`, `SyntaxArena`, `PosExpr`, `PosNat`, `SyntaxFunBody`, `SyntaxEnsures`, `SyntaxLoopInv`, `SyntaxInv`, `FunDecl`, `LawDecl`, `ConstDecl`, `DeclExtra`, `SyntaxProgram`

`SyntaxBinOp.render`, `SyntaxBinOp.prec`, `SyntaxExpr.position`, `IntSuffix.signed`, `IntSuffix.suffixWidth`, `IntSuffix.suffixTy`, `IntSuffix.render`, `syntaxFunc`, `funcDecl`, `SyntaxArena.addType`

### [elab_task.clvr](elab_task.clvr)

`TypePool.hasTaskTyIn`, `TypePool.hasTaskTy`, `CoreArena.allStmtsOf`, `CoreArena.taskDeclared`, `CoreArena.taskEscapes`, `SyntaxArena.tailSpawn`, `ElabContext.elabScope`, `ElabContext.captureTypes`, `ElabContext.captureHeaps`, `captureModes`, `ElabContext.elabSpawn`

### [elab_templates.clvr](elab_templates.clvr)

`PosMessage`

`SyntaxArena.syntaxRoot`, `describeKind`, `SyntaxArena.simpleLValue`, `SyntaxArena.lvalueExpr`, `SyntaxArena.isTemplate`, `TypePool.fnTyStr`, `sameModes`, `St.fnTypeOf`, `St.fnSig`, `fnApplyName`, `St.fnAddArm`, `onceLoopError`, `SyntaxArena.onceOpt`, `SyntaxArena.onceE`, `SyntaxArena.onceArgs`, `SyntaxArena.onceS`, `SyntaxArena.onceStmt`

### [elab_text.clvr](elab_text.clvr)

`SyntaxArena.exprTexts`, `SyntaxArena.argTexts`, `SyntaxArena.parenText`, `SyntaxArena.exprText`, `SyntaxArena.splitAnd`

### [elab_tile.clvr](elab_tile.clvr)

`CoreArena.tileZero`, `ElabContext.elabGpuLoadTile`

### [elab_traits.clvr](elab_traits.clvr)

`St.findTrait`, `St.findSig`, `St.findFunc`, `traitImplName`, `St.closeBounds`, `ElabContext.implHeadTy`, `ElabContext.monoTables`, `CoreArena.sameLabels`, `TypePool.showSig`, `ElabContext.checkImpl`, `lookupTy`, `TypePool.instName`, `TypePool.matchTy`, `TypePool.matchTyList`, `TypePool.implHead`, `St.findImpl`, `St.varHasBound`, `ElabContext.implements`, `arrayImplSource`, `ElabContext.ensureArrayImpl`, `St.methodTraits`, `St.declaresTraitConst`, `FunDecl.requiredCount`, `ElabContext.traitStatic`, `ElabContext.elabTraitMethod`

### [elab_types.clvr](elab_types.clvr)

`REDUCE_BATCH`, `SliceAccess`

`sliceMsg`, `vecMsg`, `tupleUseMsg`, `sliceLoadStore`, `Ty.isSliceElem`, `TypePool.tyHasVec`, `TypePool.tyHasAdt`, `TypePool.tyHasFn`, `TypePool.hasFnGo`, `TypePool.tyHasConc`, `TypePool.tyHasEnum`, `Ty.hasMapInfo`, `TypePool.tyHasMap`, `St.capInTy`, `Ty.isScalarComponent`, `St.tupleRecTy`, `TypePool.tupleComponentOk`, `TypePool.checkTupleRecComponent`, `TypePool.roConstTy`, `CoreArena.roLitE`, `CoreArena.roLitValue`, `SyntaxArena.roConstSyntax`, `TyUse.hostBoundary`, `St.capTuple`, `St.checkTyUse`, `Ty.intTyName`, `TypePool.mismatchHelp`, `withHelp`, `TypePool.expectTy`, `St.checkNoConsensus`, `floatFmt`

### [elab_util.clvr](elab_util.clvr)

`displayName`, `displayFn`, `CoreArena.divEList`, `CoreArena.divE`, `CoreArena.divA`, `CoreArena.divP`, `CoreArena.divSList`, `CoreArena.divS`, `CoreArena.isPureList`, `CoreArena.isPure`, `CoreArena.writesAnyEList`, `CoreArena.writesAnyE`, `CoreArena.writesAnyA`, `CoreArena.writesAnyP`, `CoreArena.writesAnySList`, `CoreArena.writesAnyS`, `CoreArena.placeExpr`, `builtinCall`, `CoreArena.writesRootStmts`, `CoreArena.writesRootS`, `CoreArena.writesRootP`, `CoreArena.writesRootE`, `CoreArena.writesRootHit`, `CoreArena.retype`, `CoreArena.untypedDiv`, `CoreArena.nestIte`, `CoreArena.nestItePruned`

### [elab_values.clvr](elab_values.clvr)

`HostPath`

`St.valueReq`, `ElabContext.tyHasValueReq`, `ElabContext.hostValuePaths`, `FState.lookupNarrow`, `unqualName`, `DataDef.hasField`, `ElabContext.thisFieldName`, `ElabContext.elabThisField`

### [elab_vector.clvr](elab_vector.clvr)

`VecAccess`

`ElabContext.elabVecCons`, `ElabContext.elabVecAccess`, `ElabContext.elabVecLoad`, `ElabContext.elabVecStore`, `SyntaxArena.partialVector`, `ElabContext.elabVecLoadPartial`, `ElabContext.elabVecStorePartial`

### [elab_views.clvr](elab_views.clvr)

`ElabContext.elabOld`, `TypePool.bytesTy`, `CoreArena.strView`, `ElabContext.elabLen`, `ElabContext.checkView`, `ElabContext.elabSub`, `ElabContext.elabRecords`, `ElabContext.elabBorrow`

### [unit.clvr](unit.clvr)

`mirrorTypesCheck`, `mirrorWalkCheck`, `mirrorCoreChecks`, `mirrorElabCheck`, `mirrorElabChecks`, `mirrorEvalCheck`, `mirrorEvalChecks`, `unitResolveHooks`, `mirrorResolveCheck`, `mirrorResolveChecks`, `unitProgramHooks`, `mirrorProgramCheck`, `mirrorProgramChecks`, `mirrorBlockCheck`, `mirrorRecoveryCheck`, `mirrorBlockChecks`, `mirrorCallCheck`, `mirrorCallChecks`, `mirrorMatchCheck`, `mirrorMatchChecks`, `mirrorComparisonCheck`, `mirrorComparisonChecks`, `mirrorTemplateCheck`, `mirrorTemplateChecks`, `mirrorParallelCheck`, `mirrorParallelChecks`

## Commits

Local implementation and test commits in order from base `36ab98d`. The final documentation commit contains this list.

| Commit | Change |
| --- | --- |
| `708b29a30cfb9d18197fd7a86a988173970554f9` | Mirror Core.Index entries and reverse position lookup |
| `b247c4dd257bf40000ba84af924c60e3f9ca7161` | Mirror Core.Types with interned type edges, layouts, drop plans and values |
| `4ce3a4700d2624107e265094e86e88147cd731d1` | Mirror Core constructors, operators, place queries and program records |
| `a0eabd30bfc10849646d8b69af0fbaf9a593dc76` | Mirror Core.Walk preorder, direct references and ordered transitive reachability |
| `6b42f6d6b01c90033721bff149b51e16b6f686b5` | Exercise Core type layout, values, index and traversal order |
| `65d4b8031a2325f2aed2eb013421f1235c400fe1` | Mirror Elab expression utilities, divergence, mutation and contract text |
| `1acb6de4a4f19cbe786b73724aa301de6aadbaeb` | Port Elab unsigned intervals and check elision through U128 |
| `1deea603c0cd97a90e9c93b3cfe336ad2c3551cd` | Mirror Elab state, local naming, capabilities, post-state rewrites and target queries |
| `4ddc955a14d8e046db83b2effe2a1b882ef3bc9b` | Mirror left-to-right argument hoisting, range views, probes and overlap checks |
| `12ed240180b912484f4ec9365c9361a778b28e25` | Check shadowing, fresh ID collisions, overflow and probe order |
| `6b5961dce7deae525795723ea7fc6a19e597a4e4` | Mirror Core evaluator with checked scalar operations, signals, loops and write-back |
| `d8f6daf721cf94db633869d301224a97182f843d` | Port Elab type predicates, tuple records, static literals and use restrictions |
| `66f62723ed65c2320898d55d7556ddb60c51d50d` | Port Elab argument matching, diagnostics, context inference and scalar node construction |
| `aed49e17f44c90c3f3a7378ae3a3b72c6ac65f71` | Mirror syntactic place queries, stored function signatures, once usage and lane restrictions |
| `de630e14b72ed9b4b95690b2aeccf4d5988dc28f` | Mirror recursive type resolution, record and enum declarations, heap checks and concurrency handles |
| `aa137349a4653ec62b7e903e1ee80b26da3a506d` | Check recursive enum boxing, secrecy labels and borrowed byte resolution |
| `a91a400762bbcc9ed43e5c07e4f3bab212e0ccce` | Mirror program assembly, ordered pass boundaries, law and trait checks and apply dispatch |
| `eddd6f3f6af514c15939fa2a8aa0b1ac81d6d2de` | Mirror receiver field resolution and value-class boundary traversal |
| `27d0821d63b33b1a90600c8efee4d44c5b4d865a` | Mirror function bounds, parameter, variadic, suspend and attribute validation |
| `fdb553d3b110448f81eaa2901f1e81b9aef4e1cb` | Mirror function and constant elaboration, contracts, compile-time reachability and macro entry |
| `9de5c086c6ccbf12b703d1459079f7e718573f21` | Elaborate identifiers, literals, option retries, aggregates and narrowed branches in source order |
| `45fbead56e9329bb3b3414ef573331ed2bff5f33` | Check indexed program assembly, constant lookup, optional retry and branch inference order |
| `21ce69e94ebe0af42b415ae893deced28cd21dc9` | Mirror block and statement recovery, tuple bindings, loop ranges, invariants and exits |
| `134398b1282a6ab759ab126704c999cbfa766742` | Mirror unary expressions, shift amounts, operator lookup and compound place hoisting |
| `3df854cb350f3294da90bbd5162ee744e398b50e` | Mirror scalar binary operations, smart-cast hints and tuple comparison synthesis |
| `73a816cf2ef0f7331d1a4c17899e99c4a0ffe2ce` | Check executable range loop, unreachable statement indexing and poisoned binding recovery |
| `c651f8ea607ee8f4be8a56012c45d581ea7c0cc4` | Mirror trait resolution, array instance generation and ordered and wide map typing |
| `3ae0167f145dee8caea54b10f75268db4a85b24b` | Mirror place elaboration, borrow modes, slice bounds, record views and place probes |
| `f2eaa795dad8d8db0fdfc44f78055835b9dd2558` | Mirror open and closed call arguments and temporary field borrows |
| `ed703f8238b44fe5c02e63721bc264c5fa892b6e` | Mirror function application, named and default arguments, and generic inference order |
| `70f2f1a0c01b02b70597ff701ea30491f2ea017d` | Dispatch calls, stored functions, intrinsics, permissions and optional constructors |
| `622b15f0a8b24fa05e3020a114626e35a57fb3fb` | Check generic argument deferral, instance spelling and default argument temporaries |
| `3eb5dd0e1f47dbcc5c8df72c6254a782e10d9486` | Index mirror declarations, integration boundaries and verified Elab coverage |
| `b1ef8dc87e0501cf07e88e4d1698fc391075bab2` | Mirror optional chaining, propagation, unwrap and variant tests |
| `1d99bfdee87c8b68c3e7ec97ff873de8faad36cd` | Compare Core expression, statement and place trees structurally across arena entries |
| `beb7812a0543edfe7e2a09eff46d2253fa67a468` | Mirror subject matching with narrowing, coverage and structural pattern checks |
| `7240f1d341b09963764950b4abdc0967572d328c` | Elaborate record and variant constructors with ordered defaults and generic inference |
| `ba4db9ccb6da3dc44cf4e52fe319aeb80c69c8b4` | Translate record and smart-cast variant copy with heap sharing |
| `00a5719c9968189f6d88371bed39ed4c22acecd4` | Translate enum members, discriminants, smart-cast fields and Option and Result methods |
| `baf11a67b39c49b089817f6196422d8663efad7a` | Mirror UTF-8 conversion and String views for places and temporaries |
| `a59bbd93d7054035b7d6c25c738d23d32669151e` | Resolve static and receiver trait methods and ambiguous implementations |
| `eeaaed0342a0d90f16ad92734342b8dcbe9b1ca1` | Translate map and set methods, mutable receivers and view bindings |
| `85cdd90f5825efec3fbf421401580191ac0ff95c` | Dispatch field access and indexing in Lean resolution and ownership order |
| `7da43cb2a9d1e4dce617134471dc60a17c6b87dc` | Test generic field defaults, case order and duplicate structural patterns |
| `79f996cc39a1fdce54ad706865fcad420e1d9643` | Build aggregate equality and lexicographic array comparison in source order |
| `c4b8e60c8490aec85723bbe69917b3047df40100` | Resolve trait comparisons and hoist indices for heap equality |
| `74ce2cfe2997facc211fbc5d35a64a70c5b4aaaa` | Elaborate byte, buffer and string comparisons with word and tail loops |
| `42dfaa8a6e62d0fc46a184d42c0f6d17751a0aa0` | Check aggregate comparisons and evaluator rollback at loop breaks |
| `332dc9d99c79b8ded9e38254e97042b8a977cef1` | Build string literals and interpolation with ordered formatting and buffer appends |
| `61e634a406a03742a8b4a69a2108f6c27399b21d` | Elaborate mixed primitive operands against the typed registry interface |
| `5c58975e4a890232297d34f81e210e2d5e52da26` | Translate buffer construction, ownership checks, updates and swaps |
| `b50f6ecb1c39b94121d3a87b2d1e86f33358ea14` | Translate optional buffer reads, ranges, pops and endian decoding |
| `25c61049bb261503e32d6fc097d2df9036259248` | Mirror slice methods, bound checks and disjoint view copies |
| `7e52cb494597d696a89ce70111aca9a765f88e92` | Mirror Vec constructors and checked full and partial loads and stores |
| `ddd829df467a6fa5c55d1a3a02630df735ba8c4e` | Mirror shared-state, actor and channel operations and task await |
| `9c52aacc6702406f9b4a3b16159529e90facbf00` | Elaborate exact and fast float methods and integer conversions |
| `50c1f30f484e8810bc14c1531d9240cdc5d529f6` | Resolve stored, user, extension, builtin and implicit receiver methods in order |
| `d84a787ae6b701c1f2e14b5f98f93beae8d92abc` | Mirror parallel let components, result cells, branch chain and destructuring |
| `ef429fdb19a9e0765d57271a31260d279b33f5b6` | Elaborate dynamic and exact chunk sources with element writeback |
| `e921795fee1fd5bc11a53fc2234138b4918c3dac` | Desugar UTF-8 codepoint, map, set, buffer and slice loops and finish statement dispatch |
| `4110954cadfcbf7fc18c252a324a99fe09269cfd` | Build GPU tile loops with source bounds and typed zero fill |
| `589dfd7f4a927e9407979daa93d1ce93c776867f` | Desugar arenas and ordered CPU and GPU monoid reductions |
| `2e06f47ba7782ab73c1f9b66035e05f09e49b58f` | Elaborate scopes, task escapes, captures, loans and outlined task bodies |
| `3c4cae80b4cba475eb7d12be01686b75d7cd980d` | Elaborate function arguments, lifted closures and stored lambda arms |
| `5807b17f59a82d05fc7699bb40f36d7195145b74` | Check templates and specialize calls with inferred types, defaults and capture parameters |
| `77e501f34328bca62c7e97916ee43faaf5651778` | Check template copies, lambda name collisions, stored dispatch and once rejection |
| `9d9d73cdb602561749da5d15605acc0846800e9f` | Exercise parallel cell allocation order and task escapes through nested fields |
