# Flow mirror

This module targets Clever 0.4.0 at `39ce9600`. The branch starts at `36ab98d`. All source files use `package cleverc`. Production code imports `self.flow.*` and uses the existing `FModule`, CF04 codec and LLVM renderer. No production file invokes a compiler or reads the file system.

## Native integration

Import `self.flow.*` and `self.flow.*`. The entry point expects checked, ownership-processed, monomorphized Core with the intended native alternatives selected and strings erased. Construct the arena and layout vector described below.

```clvr
val env = mfEnv(core,layout)
val result = mfBuildNative(env,triple,optimize,mfOptOptions())
if (result.error.len != 0) { return result.error.share() }
val unit = mfNativeUnit(result.module)
val bytes = encodeFlow(unit,4096)
var ok = true
val ll = emitLLVM(unit,65536,ok)
```

Check `ok` and apply the driver's noabort policy to `result.report`. The caller owns executable bundling and the runtime. Supply the platform triple as bytes. The example is a fragment inside a function returning an error string. A zero-length error means success. Discard a mutated output on failure.

- `mfEnv(core: MfCore,layout: Buf<MfLayout>): MfEnv` indexes functions, constants, heap types and byte literals.
- `mfBuildNative(c: &MfEnv,triple: Bytes,optimize: Bool,options: &MfOptOptions): MfNative` returns `module`, lowering `notes`, optimization log `opt`, `graph`, noabort `report`, tail diagnostics `bad` and `error`. It sets the seed and debug setting from options. Its sequence follows the requested native order. Lower includes stack and lock processing and Coro. C legalization checks the exact form. Optimization is optional. Tail checking precedes loop conversion for marked functions. Call graph analysis and noabort reporting use the resulting module.
- `mfNativeUnit(src: &FModule): FModule` retains functions reachable from exports and rebuilds body and primitive tables for library output. `mfLiveUnit` only drops the functions and leaves both tables alone, which is enough for lib/nat. Use the full module for reports. Existing `flowTransform` handles a complete CX04 executable bundle.
- The release driver's `buildFlow` runs optimization before optional native scheduling and C legalization. The driver also checks tail obligations on unoptimized Flow. The C legalizer only validates. To follow the release driver, call the separate stages in that order. Native replacement selection, scheduling, executable assembly and command-line policy remain driver responsibilities.

## Core transfer contract

[`core.clvr`](core.clvr) gives the exact field and constructor signatures. The local `Mf` prefix keeps them separate from incoming Core declarations. The integration can fill these types or replace them with shared declarations. There is no import of an unfinished Core module.

| Reference | Declarations needed from Core |
| --- | --- |
| `Core/Types.lean` | `Core.Width` as a bit count, `Core.Ty`, `Core.Labels`, `Core.FieldDef`, `Core.VariantDef`, `Core.DataDef`, `Core.RecordEnv`, `Core.DropItem`, `Core.Value` |
| `Core/Core.lean` | `Core.BorrowMode`, `Core.BinOp`, `Core.UnOp`, `Core.CastKind`, `Core.Intrinsic`, `Core.AtomicOp`, `Core.SliceOp` |
| Recursive syntax in `Core/Core.lean` | `Core.Expr`, `Core.CaseArm`, `Core.CallArg`, `Core.Place`, `Core.Stmt`, `Core.ChunkBind` |
| Declarations in `Core/Core.lean` | `Core.Param`, `Core.Requires`, `Core.Ensures`, `Core.LoopInv`, `Core.Eff`, `Core.Func`, `Core.Law`, `Core.Const`, `Core.NetPolicy`, `Core.StackPoint`, `Core.Program` |
| Associated values | `Clever.Pos` as `MfPosCore`, module origin as `MfModuleOrigin`, parallel mode as `MfParMode`, `Clever.Prim` as the bytes of the release serialization key |

`MfCore(program,types,labels,values,exprs,places,stmts)` stores zero-based references. Intern equal types at a single ID, including types reached only via fields or host signatures. ID zero is a valid node. Use `MfOption(present,id)` and `FOptStr(present,text)` for absence. Each expression and place has its exact type ID. Preserve expression, function, parameter, field, variant, loop hint, proof and statement order. Names and text are UTF-8 bytes. Integer literals and discriminants are U128 bit patterns. Widths are 1, 8, 16, 32, 64 or 128. Write primitive keys exactly, including namespaces and pretty-printer whitespace. The existing Flow parser decodes those keys.

- The `types` arena supplies every type, element, lane, type argument and tuple element. `labels` supplies parameter, result, binding and field security labels. `values` supplies constant values and their child values. `MfValue.Str.bytes` holds byte values.
- `exprs` supplies function bodies, decreases, claims, clauses, initializers, operands, indices, slice offsets and lengths, value arguments, case bodies and fallbacks. `places` supplies assignments, reference arguments, chunk sources and nested place bases. `stmts` supplies block and loop bodies. Variant and field indices select the instantiated definition.
- Keep the pre-erasure `hostSig` for boundary checks. Compute physical layouts using `Core.Strings.eraseTy` where applicable. `Core.Func.codeExprs` and `Core.foldExpr` traversal are implemented locally in [lower_env.clvr](lower_env.clvr). The release driver applies `Core.Native.apply` before optimized native lowering.
- Supply `layout[t]` for every type ID. [lower_memory.clvr](lower_memory.clvr) defines `MfLayout` and `MfVariantLayout`. The table is the interface to the Core record environment. The values below must already reflect instantiation and boxing.

| Layout field | Source |
| --- | --- |
| `size`, `align` | `Core.Ty.sizeOf`, `Core.Ty.alignOf` in `Core.Program.recordEnv` |
| `fields`, `offsets` | `Core.RecordEnv.find?` record fields and `Core.fieldOffsets`, in declaration order |
| `tagWidth`, `variants` | Zero and empty for non-sums. Otherwise use `Core.RecordEnv.enumDef?`, `Core.DataDef.tagWidth`, and each instantiated variant in order |
| `variants[i].defn`, `.offsets`, `.items` | `Core.VariantDef`, `Core.variantFieldOffsets` relative to the enum base, `Core.RecordEnv.variantDropItems` |
| `items`, `reset` | `Core.RecordEnv.dropItems`, `Core.RecordEnv.resetOffsets` |
| `heapEnum`, `heapBuf`, `holdsHeap` | `Core.RecordEnv.isHeapEnum`, `Core.RecordEnv.isHeapBuf`, `Core.RecordEnv.holdsHeap` |

[lower_state.clvr](lower_state.clvr) carries the fields of `Lower.St` in order. The enclosing `MfLower` carries reader context, the output body arena and the first error. Fresh local IDs use the original local count during lowering and the maximum declared ID plus one in later passes. Bodies are immutable lists stored children first. The site index of a function and its thunks is shifted by the module's prior site count. `extents`, `loadBounds`, `secretParams`, `musttail`, `preserveNone` and the other function flags are fields on the existing `FFunc`.

## Individual passes

| API | Use |
| --- | --- |
| `mfLowerProgramWith(env,triple,out,notes)` | Pass `&MfEnv`, owned triple, `&mut FModule` and `&mut MfNotes`. Returns error bytes. `env.opts` carries unroll, innermost, assumes, proven and debugLines. Use `MfProven(name,index,key)` for proven clauses. An `invariant ` prefix selects a loop invariant. `notes` contains assumed clauses, unused clauses and GPU loops. |
| `mfLowerProgram(env,triple,out)`, `mfLowerWithLoops(env,triple,out,loops)` | Convenience forms. Lower already calls `mfLocked` and `mfCoro`. |
| `mfLegalizeC(m)`, `mfValidate(m)` | Borrow an exact module. The first also calls `mfCheckMulhi`. |
| `mfLegalize(m,target,shortMulhi)` | Mutate the module. Choose `MfTarget.Interp`, `.C`, `.Wasm` or `.W32`. Target is external to CF04. Other entry points are `mfLegalizeWasmC(m)`, `mfLegalizeWasmDirect(m,keepVec,shortMulhi)`, `mfLegalizeWasmDirectSelective(m,keep,shortMulhi)` and `mfLegalizeCuda(m)`. |
| `mfValidateTarget(m,cfg)`, `mfCleanupTarget(m,cfg)` | `MfValidation(limb,allowVec,allowIdx64)` uses 0 for exact, 1 for interpreter, 64 for Wasm and CUDA, 32 for w32. Cleanup mutates the module. |
| `mfOptimizeFull(m,wasm,opts,log)` | Mutate a module and `MfOptLog`. Set `wasm` for scalar inlining, boolean selects and if-conversion. `mfOptimizeNative` selects false. `mfOptimizeWithLog` returns elisions through an output buffer. `mfOptimize` discards the log. |
| `mfCopySplit(m,promotedOnly)`, `mfDataFold(m)`, `mfScalarize(m,keep)`, `mfUnswitchModule(m,keep)` | Separate target transforms. The scalarizer takes retained function names, unswitch takes retained widths. |
| `mfTailCheck(m)`, `mfTailRec(m,true)`, `mfGraph(mfEdges(m))` | Return all marked-group violations, convert marked self calls into loops, then compute recursion flags by function index. Compact the body arena with `mfCompact(m)` after standalone rewrites. |
| `mfReport(program,m,native)`, `mfVerdicts(program,m,native)`, `mfFreestanding(m)` | Noabort text and status, per-function reachability evidence, and freestanding diagnostics. |
| `mfExtract(m,loops,prefix,kernels)`, `mfGpuWarp(kernel)`, `mfGpuFence(m,stubs)` | Extract into `Buf<MfKernel>`, rewrite warp operations in a kernel, insert synchronization around host launches. Pass the launch names in `stubs`. |
| `mfInputSites(m)`, `mfRun(bs,id,args)`, `mfRunN(bs,id,args)` | Export-dependent guards, straight-line evaluation and nested evaluation with fuel 8. |

## Optimizer integration and remaining work

The standalone preset `mfOptOptions()` disables the three separate release components `Linear`, `Validate` and `Sched`. Use `mfReleaseOptions()` to get the Lean defaults and wire in the following stages. The standalone optimizer reports an error if asked for linear analysis or translation validation. The native convenience driver has no scheduler. `mfValidate` checks structural Flow correctness only.

1. Start with `var plan = mfBeginOptimize(m,wasm,opts)`. This runs the scalar inliner if requested, then module-wide switch folding and parameter analysis. When translation validation is enabled, compute the external `Validate.paramUse` on this module.
2. For each original function index `j`, run `var r = plan.prepare(m,j)`. This runs both inliners, folding, pruning, promotion, shadowing, a second fold and pruning. It preserves `r.pre0`, `r.pre`, the certificates and the inline logs.
3. If `opts.linear && opts.on(b"linear")`, run the external `Linear.runFunc` on `r.func` with `opts.checkElisions`. Keep rewritten bodies in `m.bodies` and pass the result to `r.applyLinear(result)`. [opt_log.clvr](opt_log.clvr) specifies `MfLinearResult`, including removed sites, kept reasons, errors and traces.
4. Run `plan.afterLinear(m,r)` to strip ghost code, fold, prune and remove redundant zero fills. If requested, use `Validate.verdict` on `r.pre0`, `r.pre`, `r.func`, `r.cert`, `r.linSites`, `plan.callees(m,r)`, `r.inl.always`, `r.inl.body`, the validator's parameter maps, `r.shadows`, `r.heads` and `opts.tvLog`. Supply an `MfTV` to `plan.verdict(r,v)`.
5. Call `plan.add(m,r)` once per function, in program order. It restores the original when a non-strict verdict rejects a rewrite, runs the Wasm post-pass when appropriate, shifts each newly cloned site and merges the logs. After the loop, `plan.finish(m,log)` checks errors and strict verdicts, replaces the module and validates it. The validator's saved function pair uses the separate body arena in `log.linear.pairBodies`.
6. On the release C route, run the external `Sched.run` when enabled before `mfLegalizeC`. On relaxed targets, apply the selected legalization path before `mfCleanupTarget`.

The assigned sources have the following limitations. The file table uses **complete** for a port of the executable compiler logic and **partial** where known differences remain. These labels describe implementation coverage. They do not certify byte parity for untested inputs.

- **Lower** has all statement and expression families and the `St` fields. `lowerProgramWith`, `lowerFunc`, `heapTables`, `checkHostValue` and memory helpers depend on the Core transfer described above. Type equality uses interned IDs. `cowSummaries` visits roots in program order, while the reference traverses a Lean hash map. Recursive summaries can depend on that traversal. `firstPos?`, `atLine` and `vswap` are implemented by the expression walker, line blocks and the local primitive printer. The shuffle printer matched 30 distinct saved 8-bit shuffle spellings. General pretty printing and all diagnostic paths have not been verified. The expansion cost helper saturates above the function budget.
- **Legalize** covers exact, interpreter, Wasm, direct, selective, w32 and CUDA entry points. `vInsts`, `validateFunc`, `rdOne`, `legInst` and failure branches in the width and shape helpers can produce different diagnostic strings or order, especially for malformed modules. The CF04 IR has no module target field. The caller retains the target. `LegalizeLimb` is specialized to the Flow emitter.
- **Optimize** implements the staged `optimizeFunc`, `shiftSites`, `optimizeFull`, `optimizeWithLog`, `optimize` and `cleanup` logic. Calls to `Linear.runFunc`, `Validate.paramUse` and `Validate.verdict` require external implementations. The automatic pipeline runs with those components disabled. `promoteCert` collects certificate entries in allocation order, while Lean enumerates a map. The actual slot allocation uses candidate order. The release driver's `Sched.run` and `Core.Native.apply` also lie outside the assigned files.
- **Scalarize** implements both full and selective scalarization. Diagnostics for malformed lane counts and unsupported operand or destination shapes in `prim`, `inst` and lane helpers are abbreviated.
- **BitEval** includes the evaluator and edge grid. The Lean command elaborator `lowered%` and compile-time `#guard` are not CleverLang declarations. The runtime counterparts are `mfBitBody` on typed Core and `checkGrid` in the arithmetic tests.
- Structured recursion uses indexed arenas. Parallel module maps run sequentially in result order. Multiple errors can be reported in a different order when Lean iterates a hash map, including invalid parallel stack-limit programs. `mfAtomicC` and `mfLockedC` construct source text as required by the reference. The mirror declares no external functions.

## File map

Counts include comments and blank lines. Each linked file is followed by its own line count. Shared helper groups are counted once. The tail passes share a reverse walk. The supporting files below the table include the Core bridge, driver, executor, expansion costs and exact primitive evaluation.

| Lean file | Lines | CleverLang files and lines | Lines | Status |
| --- | ---: | --- | ---: | --- |
| Base.lean | 137 | [`base.clvr`](base.clvr) 129 | 129 | Complete |
| Facts.lean | 161 | [`facts.clvr`](facts.clvr) 110 | 110 | Complete |
| Heap.lean | 301 | [`heap.clvr`](heap.clvr) 239 | 239 | Complete |
| HeapEnum.lean | 313 | [`heap_enum.clvr`](heap_enum.clvr) 260 | 260 | Complete |
| Lower.lean | 4230 | [`lower_aggregate.clvr`](lower_aggregate.clvr) 194, [`lower_arithmetic.clvr`](lower_arithmetic.clvr) 177, [`lower_assume.clvr`](lower_assume.clvr) 173, [`lower_buffer.clvr`](lower_buffer.clvr) 225, [`lower_call.clvr`](lower_call.clvr) 207, [`lower_cases.clvr`](lower_cases.clvr) 124, [`lower_chunks.clvr`](lower_chunks.clvr) 116, [`lower_cow.clvr`](lower_cow.clvr) 206, [`lower_env.clvr`](lower_env.clvr) 182, [`lower_expand.clvr`](lower_expand.clvr) 112, [`lower_expr.clvr`](lower_expr.clvr) 262, [`lower_ghost.clvr`](lower_ghost.clvr) 152, [`lower_host.clvr`](lower_host.clvr) 182, [`lower_length.clvr`](lower_length.clvr) 114, [`lower_memory.clvr`](lower_memory.clvr) 148, [`lower_place.clvr`](lower_place.clvr) 143, [`lower_prim.clvr`](lower_prim.clvr) 64, [`lower_program.clvr`](lower_program.clvr) 308, [`lower_slice.clvr`](lower_slice.clvr) 181, [`lower_slots.clvr`](lower_slots.clvr) 104, [`lower_state.clvr`](lower_state.clvr) 185, [`lower_stmt.clvr`](lower_stmt.clvr) 217, [`lower_summary.clvr`](lower_summary.clvr) 202, [`lower_tasks.clvr`](lower_tasks.clvr) 146, [`lower_text.clvr`](lower_text.clvr) 192 | 4301 | Partial |
| Legalize.lean | 1618 | [`legalize.clvr`](legalize.clvr) 319, [`legalize_bin.clvr`](legalize_bin.clvr) 105, [`legalize_expand.clvr`](legalize_expand.clvr) 133, [`legalize_inst.clvr`](legalize_inst.clvr) 217, [`legalize_pair.clvr`](legalize_pair.clvr) 182, [`legalize_sig.clvr`](legalize_sig.clvr) 91, [`legalize_signed.clvr`](legalize_signed.clvr) 68, [`legalize_state.clvr`](legalize_state.clvr) 147, [`legalize_target.clvr`](legalize_target.clvr) 174, [`legalize_words.clvr`](legalize_words.clvr) 173 | 1609 | Partial |
| LegalizeLimb.lean | 195 | [`legalize_limb.clvr`](legalize_limb.clvr) 147 | 147 | Complete |
| Optimize.lean | 2117 | [`opt_facts.clvr`](opt_facts.clvr) 144, [`opt_fold.clvr`](opt_fold.clvr) 248, [`opt_if.clvr`](opt_if.clvr) 169, [`opt_inline.clvr`](opt_inline.clvr) 171, [`opt_ir.clvr`](opt_ir.clvr) 160, [`opt_log.clvr`](opt_log.clvr) 83, [`opt_native.clvr`](opt_native.clvr) 166, [`opt_params.clvr`](opt_params.clvr) 124, [`opt_promote.clvr`](opt_promote.clvr) 131, [`opt_prune.clvr`](opt_prune.clvr) 76, [`opt_roots.clvr`](opt_roots.clvr) 170, [`opt_scalar.clvr`](opt_scalar.clvr) 87, [`opt_shadow.clvr`](opt_shadow.clvr) 210, [`opt_zero.clvr`](opt_zero.clvr) 105 | 2044 | Partial |
| CopySplit.lean | 211 | [`copy_split.clvr`](copy_split.clvr) 135 | 135 | Complete |
| DataFold.lean | 153 | [`data_fold.clvr`](data_fold.clvr) 92 | 92 | Complete |
| Scalarize.lean | 666 | [`scalarize.clvr`](scalarize.clvr) 131, [`scalarize_prim.clvr`](scalarize_prim.clvr) 181, [`scalarize_state.clvr`](scalarize_state.clvr) 194, [`scalarize_table.clvr`](scalarize_table.clvr) 147 | 653 | Partial |
| SwitchFold.lean | 303 | [`switch_bv.clvr`](switch_bv.clvr) 119, [`switch_fold.clvr`](switch_fold.clvr) 168 | 287 | Complete |
| Unswitch.lean | 87 | [`unswitch.clvr`](unswitch.clvr) 73 | 73 | Complete |
| TailRec.lean | 152 | [`tail_rec.clvr`](tail_rec.clvr) 139 | 139 | Complete |
| TailCall.lean | 191 | [`tail_call.clvr`](tail_call.clvr) 102 | 102 | Complete |
| CallGraph.lean | 93 | [`call_graph.clvr`](call_graph.clvr) 85 | 85 | Complete |
| StackLimit.lean | 161 | [`stack_limit.clvr`](stack_limit.clvr) 127 | 127 | Complete |
| NoAbort.lean | 235 | [`no_abort.clvr`](no_abort.clvr) 207 | 207 | Complete |
| Coro.lean | 922 | [`coro.clvr`](coro.clvr) 231, [`coro_body.clvr`](coro_body.clvr) 167, [`coro_call.clvr`](coro_call.clvr) 205, [`coro_frame.clvr`](coro_frame.clvr) 205, [`coro_state.clvr`](coro_state.clvr) 135 | 923 | Complete |
| ParThunk.lean | 190 | [`par_thunk.clvr`](par_thunk.clvr) 106 | 106 | Complete |
| Locked.lean | 124 | [`locked.clvr`](locked.clvr) 142 | 142 | Complete |
| Atomic.lean | 87 | [`atomic.clvr`](atomic.clvr) 75 | 75 | Complete |
| GpuFence.lean | 122 | [`gpu_fence.clvr`](gpu_fence.clvr) 84 | 84 | Complete |
| GpuKernel.lean | 501 | [`gpu_kernel.clvr`](gpu_kernel.clvr) 334, [`gpu_profile.clvr`](gpu_profile.clvr) 143 | 477 | Complete |
| GpuWarp.lean | 192 | [`gpu_warp.clvr`](gpu_warp.clvr) 151 | 151 | Complete |
| BitEval.lean | 172 | [`bit_eval.clvr`](bit_eval.clvr) 161 | 161 | Partial |
| InputDeps.lean | 128 | [`input_deps.clvr`](input_deps.clvr) 100 | 100 | Complete |
| **Assigned total** | **13762** | | **12958** | |

### Supporting sources

- [`core.clvr`](core.clvr) 350 lines
- [`lower_par.clvr`](lower_par.clvr) 370 lines: `mfLowerJobs`, lowering on several threads. Each worker has its own copy of the environment and sends its functions in serial form, eight at a time; the main task joins them in the order of the program while the workers run. Coroutines are rewritten by a second round of tasks. Kernels, GPU loops, actors, locks, stack limits and proven facts are lowered on one thread.
- [`lower_own.clvr`](lower_own.clvr) 182 lines: that copy. A task may not `share()` what it borrows (SPEC-v3 10.2), so everything is copied by value; the declaration of a function only when something calls it.
- [`lower_take.clvr`](lower_take.clvr) 369 lines: `takeExpr`, `takeStmt` and the others, the tree of one function straight from the core arena, also by value.
- [`nat_par.clvr`](nat_par.clvr) 660 lines: `natModuleJobs`, from lowered Flow to the SSA module of `lib/nat`. One task does all steps for a function: Linear, ghost code, zero fills, validation, tail calls, legalization of those with 128-bit integers, NatIR. The parent joins the results in function order; they stay packed until code generation (`packs.clvr` of `lib/nat`).
- [`nat_fold.clvr`](nat_fold.clvr) 377 lines: `natFoldScan`, functions with the same code. One of them is built and called for all. A digest without names and positions, then the coarsest partition in which callees agree too. A function of secrets is never one with a function of public values (`tests/mirror/exe_fold.py`).
- [`nat_incr.clvr`](nat_incr.clvr) 508 lines: `natExecutableIncr`, the same for `exe --cache`: digests of lowered functions, and a plan in which unchanged functions take part with their records (`lib/nat/src/incr.clvr`) and are only declared.
- [`pieces.clvr`](pieces.clvr) 116 lines: `pieceStore`, the optimized functions that `--cache` keeps for `-O3`, the route through LLVM and builds without a snapshot: one compressed file for each build that adds some, at most eight. The most that a cache may have is `CLEVER_CACHE_MAX_MB` (`cacheEvict` in `main.clvr`).
- [`executor.clvr`](executor.clvr) 678 lines
- [`expand_cost.clvr`](expand_cost.clvr) 205 lines
- [`native.clvr`](native.clvr) 64 lines
- Passes since 0.4.0, run by `mfCachedOptimize` (Optimize.lean order): [`opt_kernel.clvr`](opt_kernel.clvr) specialiseKernels, [`linear_decide.clvr`](linear_decide.clvr) decided branches, [`opt_mod.clvr`](opt_mod.clvr) reduceU128Mod, [`opt_cow.clvr`](opt_cow.clvr) CoWHoist, [`opt_push.clvr`](opt_push.clvr) PushStrip, [`opt_bytes.clvr`](opt_bytes.clvr) ByteLoop, [`opt_version.clvr`](opt_version.clvr) LoopVersion, [`opt_agg.clvr`](opt_agg.clvr) SmallAgg, [`opt_slots.clvr`](opt_slots.clvr) StackSlots. PostCheck, SplitVec (wasm) and Relower (incremental builds) are not mirrored.
- [`no_abort_tasks.clvr`](no_abort_tasks.clvr) task roots and stack needs of NoAbort.lean
- [`opt_float.clvr`](opt_float.clvr) 164 lines
- [`opt_nat.clvr`](opt_nat.clvr) 127 lines
- [`opt_words.clvr`](opt_words.clvr) 64 lines

The production module has 89 files and 14610 lines including these supporting sources.

## Verification at the release revision

The reference binary reported `clever 0.4.0` and the read-only source checkout was at `39ce9600`. All 89 module files and all three test programs passed individual `clever check` invocations. A combined check of the production declarations reported 1,288 functions and 78 laws. The corpus, Core and arithmetic test entry points reported 1,020, 1,321 and 407 functions respectively, each with 78 laws. The tests were compiled with `--exe --no-opt`.

### Typed Core comparisons

The Core fixtures construct the typed AST by hand. For `laws` and `sandbox_read` the harness reads the target triple from the golden module. It then lowers, validates, optimizes using the standalone options, checks tails, computes the graph and report, retains the reachable unit, serializes and emits LLVM. All six pairs matched both reference files byte for byte.

| Platform | laws CF04 | laws LLVM | sandbox_read CF04 | sandbox_read LLVM |
| --- | ---: | ---: | ---: | ---: |
| darwin-arm64 | 217 | 488 | 100 | 320 |
| linux-arm64 | 221 | 492 | 104 | 324 |
| linux-x86_64 | 220 | 491 | 103 | 323 |

All six additional LLVM comparisons for the hand-built fixtures matched. The reference invocation was `clever c FILE --backend llvm FLAGS -o OUTPUT`.

| Fixture | Flags | LLVM bytes |
| --- | --- | ---: |
| checked.txt | `--no-opt` | 917 |
| array.txt | `--no-opt` | 1210 |
| array.txt | `--opt-off linear,expand,sched --tv=off` | 1210 |
| suspend.txt | `--no-opt` | 12846 |
| child.txt | `--no-opt` | 16448 |
| expand.txt | `--opt-off linear,sched --tv=off` | 463 |

The Core tests also check a reachable overflow at line 1, column 43, its noabort and freestanding diagnostics, array trap text, ordered site shifting, strict and non-strict injected validation verdicts, metadata round trips, a GPU launch and its fence. Release `clever c --freestanding` accepted both golden source files and rejected the checked fixture with the corresponding diagnostic. The arithmetic harness checks 1,024 generated triples and 196 edge triples per float width across six operations, 160 limb expansion cases, and the BitEval grid including signed desugaring.

### Saved Flow comparisons

The corpus contains 338 CF04 libraries and 25 CX04 executables on each of the three platforms above. The harness checks the application portion of CX04 and preserves the bundled runtime. All five runs exited successfully. Each mode ran native validation, tail checking, loop conversion for marked functions, a recursion comparison with the existing LLVM graph traversal on the same edges, freestanding analysis and an exact application round trip.

| Harness mode | Result on 1,089 files |
| --- | --- |
| `llvm` | 1,089 identical repacked inputs and 1,089 byte-identical LLVM outputs using the verified emitter |
| no mode argument | 1,089 valid native optimizer outputs with stable codec round trips. Reoptimization changed 453 inputs. Cleanup in isolation changed three copies of lib914. |
| `wasm-opt` | 1,089 valid optimizer outputs with stable codec round trips. Reoptimization changed 894 inputs. Cleanup in isolation changed the same three files. |
| `scalar` | 1,089 valid results with no remaining vector locals. 237 changed. |
| `targets` | Wasm C, w32 and CUDA legalization, target validation, cleanup and codec round trips passed on each input, 3,267 combinations. The large target test uses a 3 GiB test heap after a 1 GiB run ran out of memory. |

The saved modules already contain lowered and optimized code. Reapplying the optimizer is a structural test. The saved Flow comparisons cannot establish front-end or optimizer parity from source. Freestanding diagnostics were recorded for every saved application, with independent checks only for the fixtures described above. The target tests do not compare Wasm or CUDA binaries. Neither the reference corpus nor generated output files are committed.

### Reproduction

Run from the worktree root with the release `clever` on the path, `G` set to the golden root containing the three platform directories, and `O` set to a scratch directory. The harness expects a same-stem LLVM file beside each Flow file. The text fixtures are standalone CleverLang inputs.

```sh
D=src/flow
for f in "$D"/*.clvr "$D"/test/main.clvr "$D"/test/core/main.clvr "$D"/test/arith/main.clvr
do
  clever check "$f" || exit 1
done
clever c "$D/test/main.clvr" --exe --no-opt -o "$O/corpus"
clever c "$D/test/core/main.clvr" --exe --no-opt -o "$O/core"
clever c "$D/test/arith/main.clvr" --exe --no-opt -o "$O/arith"
"$O/arith"
"$O/core" "$O/checked.ll" "$O/array.ll" "$O/array-opt.ll"
"$O/core" suspend "$O/suspend.ll" "$O/child.ll" "$O/expand.ll"
for t in darwin-arm64 linux-arm64 linux-x86_64
do
  P="$G/$t"
  "$O/core" golden laws "$P/lib909.flow" "$P/lib909.ll" sandbox_read "$P/lib964.flow" "$P/lib964.ll"
  "$O/corpus" "$P"/*.flow
  for mode in llvm scalar wasm-opt targets
  do
    "$O/corpus" "$mode" "$P"/*.flow
  done
done
```

## Implementation commits

The following commits are in order from the base through the last code and test change. The documentation commit follows them.

| Commit | Change |
| --- | --- |
| `510cab0cc22f0c5490492362dd0ca281f9dd3ce6` | Mirror Flow widths, operand vocabulary, fact propagation and implication order |
| `22301946eba88428f131bc69a533e5359a840ae6` | Build Flow heap, task transfer, host ABI and atomic helpers in reference order |
| `602bac7f89da294303713d0c2b17e945072ab881` | Port continuation-based tail calls, frame checks and Tarjan call graph |
| `bb61e782ec6b346f0455b79917c50adf98737d25` | Check exact native Flow types, signatures, writes and mulhi before LLVM emission |
| `76c4c7964045c5d7629955f5aa6bc7314d5f1b3a` | Define typed Core program and arena interfaces for Flow lowering |
| `33932881015c9c84da1cd0830d607e650c8c4143` | Mirror noabort reachability, strict verdicts and freestanding reports |
| `d1255428116117b2bdb0cc179e5196d7899476dc` | Thread abstract stack counts through recursive callers and duplicate internal entries |
| `7bff94c3e8880c45faf472c92773f6d6e7d35188` | Translate Lower state, trap sites, source text and integer lowering schemes |
| `d6e510002bbdb080e30204c671227c71bffc68e9` | Lower memory accesses and heap scopes and build per-type release and share functions |
| `dafb780f2a3811bee773e9384b6fa23617cd91e8` | Translate scalar expressions, statement loops, places, slice operations and calls |
| `393a9ea970a8c7caf9ed93ea8fe52dbed960c8e3` | Lower typed scalar programs to native Flow and check overflow diagnostics and LLVM output |
| `213447ffb225253dd0d2b88ccdedfa7d6fe23e11` | Mirror Flow reads, writes, operand substitution, postorder rebuilding and bit-vector execution |
| `ffde7d9e536011c3cbf2a88d071cbb8585733ef7` | Expand switches with comparison and disjunction IDs in reference recursion order |
| `b891c88ba2722280875340bde39c3f32d7e83247` | Fold Flow ranges, comparisons, predicates and scalar constants and prune dead instructions |
| `c2a0740cc156c1119cb24490d910afeaaa5f1e93` | Promote disjoint stack fields and track zero fills through address aliases |
| `ef8a359c8af541490e8c8b5a0e937e5052c87067` | Inline native Flow calls with depth budgets, cloned sites and hoisted allocations |
| `d4ed23465f58043578b7e3219d48e11af4f4adfa` | Recover Flow switches from private chains of constant and interval tests |
| `1ee2fbb7bf55b571f54be96323e4ba3f603d22a0` | Compose native optimization passes and bound temporary arena lifetimes by function |
| `4e6c8180977ffe63ba5b208961661b4d1882399a` | Fold constant data loads and split copies with trial promotion and aligned field plans |
| `39a16fa5be8dce2eff44149a67617749fe40c614` | Emit wide pair arithmetic, comparisons and conditional shifts with Flow limb operations |
| `57576bc08c27cfdec21882d6b7c343dd7d290980` | Generate locked member adapters, heap uniqueness checks and lock helpers |
| `ac5635fe4444bb127b0443e2802804683bb510e0` | Lower aggregate results, boxed constructors, field moves, array repeats and case arms |
| `89ffd072f2c2eeb61155831d7fb26e6ee30ffb06` | Lower buffer reservation, append, resize, element moves and swaps |
| `5af8cd929387d6fa2dfdcb07c4195d6541094f22` | Outline parallel thunks, lay out captures and lower sequential and parallel chunks |
| `73066425612a3296521907553ca356274013faec` | Track parameter escapes and shadow fields across calls, branches and loop heads |
| `2213c8bc9b2174a6704ceaac1352968eed1f218d` | Encode checked float conversions and big endian vector shuffles |
| `1430a10bef05227ffa83fe3111412f5f5f5df7be` | Check exported host parameters and extern results through Flow wrappers |
| `385977a33286be0420a1b07bfe8a94d58e24db69` | Compose native lowering, optimization, tail checks and reports and verify two typed Core goldens |
| `2946d63ed4698edc33a6ae55518266429c6e7bc2` | Check library and executable LLVM after native Flow validation and application re-encoding |
| `674801057f1d6accac71125bb06070a81d2b7015` | Propagate exported inputs across memory, direct calls and guarded traps |
| `81ea35a8f5f948ee402e8ef95dbe406a1911b70e` | Propagate pending GPU launches through control flow and insert synchronization calls |
| `1d5562852fef14ca04744b937b7d17d8e5de199e` | Check GPU profiles and rewrite warp reductions and updates to lane operations |
| `96eb51b6d645ae555718d33c3e29ef82cec0cd09` | Expose lowered GPU loops and extract checked kernels with ordered captures and host launch stubs |
| `acfaffd7a78cb47234d765399be9d39fdb901e12` | Scalarize vector locals, primitives, signatures and memory operations in Flow |
| `0cdfe38b34f4a9825027d7dbff3101359423c48c` | Flatten scalar helpers and convert small branches in the WebAssembly optimizer |
| `fbd8f0b93e1505fc4cfcd722fda07085acca0502` | Build the scheduler, channel and actor helpers required by coroutine lowering |
| `61b6869fcb7596842621d5129b8f1ff9e081bf65` | Lower suspend calls and actor operations into resumable frames, entry wrappers and dispatch |
| `6c91f99e633df718dc9767dc4f13a383754331f5` | Carry lowering notes and emit contract assumptions, ghost probes and line blocks |
| `e5d63587ead775654b8af9f17217298e162863d2` | Track copy-on-write summaries, stable buffer lengths and scalar updates of record fields |
| `739af9885622018fadf1646271b34c34366e34e9` | Apply the expansion cost, gain and loop hints during range lowering |
| `1fdffe2a7258498b4a49304e42076347a601de59` | Check expanded range lowering against native LLVM |
| `38d1aaedcc916bee25c207a9256651ff6a47acbb` | Mirror split representations, physical widths, arithmetic and wide division |
| `b9c50a319db1e798c0fdb7a9291f515c4d7a8c44` | Translate instruction and function legalization over Flow body arenas |
| `b43b8c31cdec5cb85c40052b9d459a03a6d85ce0` | Expand scalar, constant-time and limb instructions before signed desugaring |
| `d4c826dd13b6c7d4051a03272948ae975c8f8238` | Wire Wasm, w32 and CUDA legalization, boundary traps and relaxed validation |
| `fd3336a5608c9d3bffa412944b533fee9a78a29b` | Evaluate constant float and limb primitives with exact integer arithmetic |
| `437f1e187eb0083e17d27fa8df14420496ad299c` | Stage optimizer hooks, merge local trap sites, and preserve validation verdicts |
| `2d8512a7398a79ce3227cf6b92255486dce38423` | Thread seed and debug options through lowering and bound recursive label scans |
| `a62411dd9ac1bb0aed0270f076090dde1f06474e` | Exercise per-function trap numbering and strict and fallback validation |
| `8e2d3faae50c544141072733796a51c34d3a5b6e` | Check the BitEval edge grid and expose lowered typed bodies with full signed desugaring |
| `57c2a1124f2414c05383d8f1d0d3aa239ea7a8f7` | Verify secret parameters, alias metadata, bounds and freestanding verdicts |
