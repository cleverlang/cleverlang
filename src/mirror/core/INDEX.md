# Core mirror

The reference is Clever 0.4.0 at `39ce9600`. This directory forms one sibling module in `package cleverc`. Only the unit runners are exported as native entry points. The declarations listed below are available to CleverLang consumers. The elaborator is **partial**. Its checks cover individual operations and programs assembled from syntax trees. They do not establish byte identity for Flow or LLVM.

## Entry points and representation

- `coreArena()` owns the type pool and the label, value, expression, statement and place buffers. Keep it with each `Program`. Construct types with `a.types.intern(t)`, then use `a.addExpr`, `a.addStmt`, `a.addPlace`, `a.addLabels` and `pushValue`. Label 0 is public. A type ID is canonical within its pool. Compare labels with `sameLabels`. Syntax has a separate `syntaxArena()` and independent IDs.
- `elabProgramWith(syntax, program, index, script, platform, h)` returns `Result<ElabOutput,Bytes>`. The output holds `program`, `index` and `arena`. `elabProgram(syntax,program,platform,h)` disables indexing and script mode. `evalMacroCall(syntax,program,e,platform,h)` returns a `MacroResult` containing a value ID and arena.
- Use `ElabContext(initSt(decls,platform),coreArena(),sx)` for individual operations. `resolveTyL` returns a type and label ID. `elabExpr`, `elabBlock` and `elabStmt` append Core nodes. `getData`, `getEnum`, `getSig`, `getConst`, `elabFunc` and `elabLaw` perform on-demand declaration processing. `indexAt` yields entries at a position newest first.
- `a.evalClosed` and `a.runFunction` implement Core evaluation. The latter returns the result and mutable outputs. `foldExpr`, `foldStmt`, `foldPlace` and `foldArg` append ordered expression occurrences, including duplicates, to a caller buffer. `reach`, `reachFrom`, `constsOf` and `interestingNats` operate on the corresponding arena and program.

Lean strings use UTF-8 `Bytes`. Lists and arrays use `Buf`. Recursive fields use `U64` arena IDs, with the constructor order retained. Names that collide with language syntax include `preconditions` for requires, `postconditions` for ensures, `decreaseBy` for decreases, `nativeName`, `isComptime`, `isPartial`, `isSuspend`, `parMode`, `varName`, `sealedNames`, `fallback` and `isOnce`. Numeric literals and word values use `U128`, signed interpretations use `I128`, and positions, counts, indices and sizes use `U64`. The modulus of U128 has an explicit high bit. Arbitrary-precision source literals and sizes outside these ranges remain unverified.

`St` and `FState` replace the Lean state monad. A caught failing computation restores a saved context. Ordered association buffers preserve the lookup winner. The top scope is at the end, and bindings in one scope are newest first. `withFState`, `modifyF`, `withTupleOk`, `withNarrow`, `inLoop` and `withTvars` use direct state changes or paired save and restore functions. `rangeE` uses Lean's compiled `rangeEFast` lookup. The three proof-only results at Elab lines 419, 1591 and 1603 have no executable counterpart. Lean's derived printing, proof and runtime-specific instances are outside the executable port. In Types 457–581, the runtime's pointer-based record cache and memoization are omitted. Lookup and computation follow the pure definitions.

## Integration boundaries

The hook records in [elab_program.clvr](elab_program.clvr) and [elab_resolve.clvr](elab_resolve.clvr) specify exact argument types and ownership. The syntax projection and the adapters are local while the neighboring tracks are separate. Sibling lookup requires no imports yet.

| Provider | Required bindings and order |
| --- | --- |
| `mirror/syntax` | Replace `Pos`, `ModuleOrigin`, `ParMode` in [index.clvr](index.clvr), the syntax nodes and arena in [elab_syntax.clvr](elab_syntax.clvr), and declaration projections in [elab_state.clvr](elab_state.clvr). Preserve declaration IDs, names, origins, source positions, aliases, hidden errors, defaults, loop annotations, privacy and source order. Populate `DeclExtra` for function, law, constant, value class and directive payloads. The ID retains the complete declaration for desugaring. Supply `Syntax.Parser.parseProgram` for generated helper source, `Script.Info.usedLater` and target `Platform` values. |
| `mirror/core_passes` before elaboration | `SyntaxPasses` calls Instantiate.run, Caps.desugar, Actors.desugar, Derive.run and Traits.desugar in sequence. The last step returns trait and impl metadata. This directory then runs `valueNews`. |
| `mirror/core_passes` during elaboration | Supply ParOutline.evE projected to bound and used names, Recursion.measureProblem, and Tasks.checkLending with the spawn table and heap predicate over the supplied data definitions. Local forward helpers cover Ownership writes, Mono.matchTy and instName, trait names, Comptime.notCallable and MapGen name and size rules. |
| `mirror/core_passes` after elaboration | `CorePasses.recursion` first checks generic functions with instance names normalized, then checks concrete functions with identity normalization. Between these checks run Mono.run, Mono.runData, Mono.resolvePlain and Mono.shareBorrowedReads in order. Finish with Strings.eraseStrings. |
| Primitive registry and soft floats | Provide the primitive name list, `EvalPrims.name` and `eval`, SoftFloat.ofDecimal with a positive sign, float relabeling and the FloatOp lookup including fast variants. Core primitive family payloads are registry IDs. |
| Flow | `interp` must lower with Lower.lowerProgramWith, legalize for the interpreter with the Lean flag set, then call InterpFast.runFunctionWith in fast mode with the supplied fuel and no arguments. Return an arena value or a trap, keeping lowering and fuel errors separate. The compile-time budget is 100000000. |

The hook ABI is provisional. The 0.4.0 checker treats lambda bodies as logic, so a provider implemented by a partial function may need a direct call at the binding site. The isolated tests use pass-through neighboring passes and test adapters. The production path supplies no default elaboration result for a missing case.

## Remaining Elab work

The internal fields `exprPending`, `stmtPending`, `checkTemplate`, `templateCall`, `primMixed`, `compareSpecial` and `compareAggregate` mark unfinished elaborator work. They are distinct from neighboring track dependencies. A full program can reach them through the entry points. No parity result is claimed for those paths.

### Partially translated definitions

| Lean lines | Remaining branches |
| --- | --- |
| 3439–3674 | `elabExprCore` delegates stored lambdas, method bodies, vectors, strings, fields, indexing, subject matches, parallel reductions, arenas, optional operators and buffer construction. Typed constructors for records, channels and atomics still need dispatch. |
| 3963–4081 | `elabBinary` delegates buffer, trait, heap and aggregate comparisons plus vector primitives. |
| 4938–5035 | `elabCall` delegates string conversion, parallel lets, tile loads, scopes, spawns, registry primitives, record construction and implicit receiver calls. |
| 5100–5161 | `elabFunCall` delegates template calls. |
| 9654–9943 | `elabStmt` delegates parallel tuple initialization at 9656–9670, chunk loops at 9672–9766 and collection loops at 9837–9862. |

### Definitions still to translate

| Lean lines | Definitions in source order |
| --- | --- |
| 4249–4310 | `elabParComponents`, `parLetLoop`, `elabParLet` |
| 4382–4556 | `hasTaskTyIn`, `hasTaskTy`, `allStmtsOf`, `taskEscapes`, `elabScope`, `elabSpawn` |
| 4563–4797 | `elabActorStart?`, `forbidSharedState`, `elabLockedNew?`, `elabLockedCall?`, `elabActorSend?`, `elabChannelNew`, `elabAtomicNew`, `elabAtomicOp?`, `elabChannelOp?`, `elabAwait?` |
| 4881–4937 | `elabGpuLoadTile` |
| 5076–5099 | `elabThisMethod?` |
| 5162–5386 | `tplParams`, `checkTemplate`, `elabTemplateCall` |
| 5394–5564 | `elabFnArg`, `elabLambda` |
| 5581–5592 | `elabStoredLambda` |
| 5904–6034 | `elabCmpTrait?`, `elabHeapEq?`, `heapEqSyntax` |
| 6158–6212 | `elabTraitMethod?` |
| 6558–6779 | `elabArena`, `elabParReduce` |
| 6865–7134 | `elabRecordCons`, `mkValueNew`, `elabGenericCons`, `elabCopy`, `elabVariantCopy` |
| 7184–7460 | `elabPrimMixed`, `elabPrim`, `elabPrimOn`, `elabBufStatic`, `bufPushInt?`, `elabBufMethod` |
| 7547–7998 | `bufGetInt?`, `elabBufRead?`, `bufCompareSyntax`, `elabBufCompare?`, `bindStrView`, `strOperand`, `elabStrCompare`, `elabStrUtf8?`, `elabStrOfBytes`, `elabStrMethod?`, `elabTemplate` |
| 8074–8085 | `bindMapView` |
| 8113–8727 | `elabMapMethod?`, `elabCodepointsFor`, `elabMapFor`, `elabSliceMethod`, `elabVecAccess`, `elabVecLoad`, `elabVecStore`, `elabVecLoadPartial`, `elabVecStorePartial`, `elabExtMethod?`, `elabFloatMethod?`, `elabMethod`, `elabUserMethod?`, `elabBuiltinMethod` |
| 8936–8972 | `elabVariantCons` |
| 9010–9446 | `elabIs`, `elabElvis`, `elabUnwrap`, `elabTry`, `elabSafeMember`, `fieldEq?`, `recordEq`, `recordEqDef`, `elabArrayCompare`, `adtEq`, `elabWhenS`, `elabEnumMember?`, `elabAdtField`, `elabAdtMethod?` |

## File map and checks

Unqualified line numbers refer to Elab.lean. Ranges overlap where a definition is split across files. Each check invokes the 0.4.0 compiler on that file as its root. Counts include reachable sibling declarations and are not additive.

| File | Clever lines | Lean source | `clever check` |
| --- | ---: | --- | --- |
| [core.clvr](core.clvr) | 718 | Core 1–1001 | `ok: 654 functions, 81 laws` |
| [types.clvr](types.clvr) | 1090 | Types 1–1043 | `ok: 471 functions, 81 laws` |
| [index.clvr](index.clvr) | 23 | Index 1–40 | `ok: 288 functions, 78 laws` |
| [walk.clvr](walk.clvr) | 226 | Walk 1–151 | `ok: 647 functions, 81 laws` |
| [elab_aggregate.clvr](elab_aggregate.clvr) | 134 | 3487–3525, 3664–3674, 4210–4248 | `ok: 1069 functions, 81 laws` |
| [elab_apply.clvr](elab_apply.clvr) | 192 | 4798–4809, 5100–5161, 5689–5727 | `ok: 1069 functions, 81 laws` |
| [elab_args.clvr](elab_args.clvr) | 157 | 6226–6312, 8086–8112 | `ok: 1069 functions, 81 laws` |
| [elab_assign.clvr](elab_assign.clvr) | 172 | 9511–9598, 9767–9800 | `ok: 1069 functions, 81 laws` |
| [elab_binary.clvr](elab_binary.clvr) | 148 | 3926–4081 | `ok: 1069 functions, 81 laws` |
| [elab_block.clvr](elab_block.clvr) | 167 | 4168–4209, 9447–9510 | `ok: 1069 functions, 81 laws` |
| [elab_branch.clvr](elab_branch.clvr) | 225 | 4095–4167, 8728–8738, 8825–8935 | `ok: 1069 functions, 81 laws` |
| [elab_calls.clvr](elab_calls.clvr) | 331 | 1622–1755, 2115–2189 | `ok: 814 functions, 81 laws` |
| [elab_conc.clvr](elab_conc.clvr) | 160 | 2495–2562, 4330–4381, 4557–4562 | `ok: 1071 functions, 81 laws` |
| [elab_const.clvr](elab_const.clvr) | 313 | 2820–2984, 10251–10265 + Comptime | `ok: 1076 functions, 81 laws` |
| [elab_contracts.clvr](elab_contracts.clvr) | 109 | 3258–3315 | `ok: 1069 functions, 81 laws` |
| [elab_decls.clvr](elab_decls.clvr) | 232 | 2985–3028, 3052–3062, 5728–5746, 8739–8824 | `ok: 1069 functions, 81 laws` |
| [elab_diag.clvr](elab_diag.clvr) | 242 | 1202–1209, 1420–1494, 2360–2377 + Syntax.Token | `ok: 813 functions, 81 laws` |
| [elab_dispatch.clvr](elab_dispatch.clvr) | 199 | 3362–3674, 4082–4094 | `ok: 1069 functions, 81 laws` |
| [elab_eval.clvr](elab_eval.clvr) | 474 | 449–878, 1766–1771 | `ok: 810 functions, 81 laws` |
| [elab_eval_bin.clvr](elab_eval_bin.clvr) | 234 | 449–610 + evaluator operators | `ok: 366 functions, 81 laws` |
| [elab_expr.clvr](elab_expr.clvr) | 148 | 2025–2114, 3675–3706 | `ok: 812 functions, 81 laws` |
| [elab_func.clvr](elab_func.clvr) | 232 | 3029–3343 | `ok: 1069 functions, 81 laws` |
| [elab_generic.clvr](elab_generic.clvr) | 142 | 5747–5877 | `ok: 1069 functions, 81 laws` |
| [elab_heap.clvr](elab_heap.clvr) | 230 | 2646–2793, 6510–6538 | `ok: 1069 functions, 81 laws` |
| [elab_ident.clvr](elab_ident.clvr) | 183 | 3707–3815, 5593–5609, 9003–9009 | `ok: 1069 functions, 81 laws` |
| [elab_intrinsic.clvr](elab_intrinsic.clvr) | 119 | 7135–7183, 8973–8992 | `ok: 1069 functions, 81 laws` |
| [elab_invoke.clvr](elab_invoke.clvr) | 236 | 3453–3485, 4938–5075, 5387–5393, 5565–5580, 5610–5625 | `ok: 1069 functions, 81 laws` |
| [elab_loop.clvr](elab_loop.clvr) | 143 | 3891–3905, 9641–9653, 9801–9836, 9863–9920 | `ok: 1069 functions, 81 laws` |
| [elab_map.clvr](elab_map.clvr) | 169 | 7999–8073 + MapGen | `ok: 1069 functions, 81 laws` |
| [elab_operator.clvr](elab_operator.clvr) | 206 | 936, 3846–3890, 3906–3925, 5878–5903, 6035–6058, 7461–7473, 7522–7546 | `ok: 1069 functions, 81 laws` |
| [elab_ownership.clvr](elab_ownership.clvr) | 74 | Ownership 135–181 | `ok: 647 functions, 81 laws` |
| [elab_place.clvr](elab_place.clvr) | 140 | 6780–6864 | `ok: 1069 functions, 81 laws` |
| [elab_place_syntax.clvr](elab_place_syntax.clvr) | 186 | 6313–6419, 7474–7516 | `ok: 1069 functions, 81 laws` |
| [elab_program.clvr](elab_program.clvr) | 519 | 3344–3361, 9949–10250 | `ok: 1078 functions, 81 laws` |
| [elab_range.clvr](elab_range.clvr) | 126 | 314–418 | `ok: 648 functions, 81 laws` |
| [elab_raw.clvr](elab_raw.clvr) | 108 | 4810–4880 | `ok: 1069 functions, 81 laws` |
| [elab_resolve.clvr](elab_resolve.clvr) | 383 | 2378–2494, 2563–2645, 2794–2805, 6213–6225, 8993–9002 | `ok: 1069 functions, 81 laws` |
| [elab_signature.clvr](elab_signature.clvr) | 174 | 3087–3215, 4311–4329 | `ok: 1069 functions, 81 laws` |
| [elab_state.clvr](elab_state.clvr) | 675 | 884–920, 946–1201, 1210–1419, 1515–1609 + syntax declarations | `ok: 816 functions, 81 laws` |
| [elab_stmt.clvr](elab_stmt.clvr) | 178 | 2333–2359, 9599–9943 | `ok: 1069 functions, 81 laws` |
| [elab_syntax.clvr](elab_syntax.clvr) | 344 | Syntax.AST, Syntax.Token, 2061–2068 | `ok: 402 functions, 81 laws` |
| [elab_templates.clvr](elab_templates.clvr) | 221 | 2190–2332 | `ok: 812 functions, 81 laws` |
| [elab_text.clvr](elab_text.clvr) | 95 | 160–213 | `ok: 402 functions, 81 laws` |
| [elab_traits.clvr](elab_traits.clvr) | 304 | 2806–2819, 6059–6157, 10093–10164 + Mono | `ok: 1069 functions, 81 laws` |
| [elab_types.clvr](elab_types.clvr) | 386 | 921–945, 1495–1514, 1772–2024 | `ok: 812 functions, 81 laws` |
| [elab_util.clvr](elab_util.clvr) | 344 | 73–159, 214–313 | `ok: 649 functions, 81 laws` |
| [elab_values.clvr](elab_values.clvr) | 136 | 3816–3845, 5626–5688 | `ok: 1069 functions, 81 laws` |
| [elab_views.clvr](elab_views.clvr) | 152 | 6420–6509, 6539–6557, 7517–7521 | `ok: 1069 functions, 81 laws` |
| [unit.clvr](unit.clvr) | 393 | Executable checks | `ok: 1128 functions, 81 laws` |

### Unit checks

Run `clever run src/mirror/core/unit.clvr <entry>` from the project root.

| Entry | Result |
| --- | --- |
| `mirrorCoreChecks` | `true` |
| `mirrorElabChecks` | `true` |
| `mirrorEvalChecks` | `true` |
| `mirrorResolveChecks` | `true` |
| `mirrorProgramChecks` | `true` |
| `mirrorBlockChecks` | `true` |
| `mirrorCallChecks` | `true` |

## Declaration inventory

The linked files contain the exact signatures, constructors and field order. The first list in each section gives the types and constants, followed by the callable names.

### [core.clvr](core.clvr)

`BorrowMode`, `BinOp`, `UnOp`, `CastKind`, `Intrinsic`, `AtomicOp`, `SliceOp`, `Prim`, `Expr`, `CaseArm`, `CallArg`, `Place`, `TupleBind`, `Stmt`, `ChunkBind`, `CoreArena`, `Param`, `Requires`, `Ensures`, `LoopInv`, `Eff`, `BindLabels`, `Bounds`, `HostSig`, `Func`, `Law`, `Const`, `NetPolicy`, `StackPoint`, `NamedFunc`, `LoopHint`, `NamePair`, `Instance`, `TraitMethod`, `TraitDef`, `GenericImpl`, `PosName`, `Program`, `STACK_POINT_MAX_LIMIT`

`BorrowMode.render`, `BinOp.isComparison`, `BinOp.canTrap`, `BinOp.toSigned`, `BinOp.isShortCircuit`, `BinOp.elide`, `BinOp.render`, `Intrinsic.name`, `intrinsicOfName`, `SliceOp.writes`, `SliceOp.isRaw`, `SliceOp.isAtomic`, `SliceOp.isBuf`, `SliceOp.allocates`, `Expr.typeId`, `Place.typeId`, `Stmt.position`, `coreArena`, `CoreArena.addExpr`, `CoreArena.addStmt`, `CoreArena.addPlace`, `CoreArena.rootPlace`, `CoreArena.root`, `SliceOp.written`, `CoreArena.rootMode`, `CoreArena.isConstRoot`, `CoreArena.rangeRoot`, `CoreArena.elemTy`, `TypePool.sliceOrBuf`, `CoreArena.viaSlice`, `CallArg.mode`, `CoreArena.litW`, `CoreArena.u64`, `CoreArena.boolLit`, `CoreArena.tt`, `CoreArena.ff`, `CoreArena.unitE`, `Eff.render`, `Eff.join`, `implName`, `ensuresName`, `coreFunc`, `coreProgram`, `Program.recordEnv`, `Program.findFunc`, `Program.findConst`, `Program.findData`, `Program.findLaw`, `Program.exports`, `Program.externs`

### [types.clvr](types.clvr)

`Width`, `Ty`, `Labels`, `LineSpan`, `InstanceOf`, `NamedTy`, `FieldDef`, `VariantDef`, `DataDef`, `DropItem`, `Value`, `TypePool`, `Modulus`, `IntType`, `TyPair`, `FieldDrops`

`coreEq`, `coreCat`, `corePart`, `corePrefix`, `coreNum`, `coreNat`, `coreOne`, `corePair`, `coreMax`, `Width.bits`, `Width.bytes`, `widthOfBits`, `allWidths`, `Width.minBits`, `Width.modulus`, `Width.maxVal`, `Width.fits`, `Width.wrap`, `Width.doubleWidth`, `Width.typeName`, `Width.sTypeName`, `Width.sval`, `Width.ofInt`, `Width.sfits`, `Width.lt`, `Width.le`, `typePool`, `coreHash`, `typeHashArgs`, `Ty.hashCode`, `TypePool.slot`, `TypePool.intern`, `tyU8`, `tyU16`, `tyU32`, `tyU64`, `tyU128`, `Ty.width`, `Ty.intType`, `Ty.intWidth`, `Ty.isUInt`, `Ty.isSInt`, `Ty.isBool`, `Ty.isFloat`, `Ty.isUnit`, `Ty.isAdt`, `Ty.isVec`, `Ty.isSlice`, `Ty.isTuple`, `Ty.isBuf`, `Ty.isInt`, `Ty.isFast`, `Ty.isScalar`, `Ty.isAggregate`, `Ty.optionArg`, `Ty.resultArgs`, `tyOption`, `tyResult`, `tupleRecName`, `Ty.isTupleRec`, `Ty.isTupleLike`, `Ty.bufElem`, `Ty.sliceElem`, `Ty.arrayInfo`, `TypePool.components`, `TypePool.isHeap`, `Ty.children`, `TypePool.floatWith`, `TypePool.hasFastWith`, `TypePool.hasFloatWith`, `coreEnclose`, `TypePool.typeList`, `TypePool.render`, `TypePool.hasTvar`, `TypePool.tvarsOf`, `TypePool.subst`, `TypePool.size`, `builtinTy`, `findRecord`, `findField`, `VariantDef.field`, `DataDef.field`, `DataDef.variant`, `DataDef.tagWidth`, `TypePool.substFields`, `TypePool.instantiate`, `TypePool.genericRecord`, `publicField`, `payloadField`, `builtinEnum`, `TypePool.enumDef`, `alignUp`, `TypePool.alignIn`, `TypePool.sizeIn`, `TypePool.payloadAlign`, `TypePool.sizeOf`, `TypePool.alignOf`, `TypePool.payloadOffset`, `TypePool.variantFieldOffsets`, `TypePool.fieldOffsets`, `TypePool.fieldOffset`, `coreAddOffset`, `TypePool.handleOffsets`, `TypePool.resetOffsets`, `TypePool.heapOffsets`, `TypePool.isHeapEnum`, `TypePool.holdsHeap`, `TypePool.fieldHeap`, `TypePool.isHeapBuf`, `DropItem.shift`, `TypePool.dropItems`, `TypePool.variantDropItems`, `TypePool.isHeapRecord`, `TypePool.isHeapAgg`, `TypePool.isHeapTy`, `pushValue`, `TypePool.valueTy`, `TypePool.checkElems`, `TypePool.checkFields`, `TypePool.hasType`, `TypePool.zeroFields`, `TypePool.zero`, `TypePool.asHost`, `srcName`, `coreHex`, `coreFloatText`, `coreJsonString`, `TypePool.valueList`, `TypePool.renderValue`

### [index.clvr](index.clvr)

`Pos`, `ModuleOrigin`, `ParMode`, `IndexEntry`

`indexAt`

### [walk.clvr](walk.clvr)

`CoreArena.foldExpr`, `CoreArena.foldExprs`, `CoreArena.foldArg`, `CoreArena.foldPlace`, `CoreArena.foldStmts`, `CoreArena.foldStmt`, `coreContains`, `coreAddNew`, `addLiteral`, `CoreArena.callees`, `CoreArena.placeConst`, `CoreArena.constRefs`, `CoreArena.literals`, `Func.codeExprs`, `pushNames`, `Program.reach`, `Program.reachFrom`, `Program.constsOf`, `Program.interestingNats`

### [elab_aggregate.clvr](elab_aggregate.clvr)

`ElabContext.elabTuple`, `ElabContext.elabTupleField`, `ElabContext.elabRepeat`, `ElabContext.elabArrayLit`, `ElabContext.zeroOf`

### [elab_apply.clvr](elab_apply.clvr)

`CallSetup`

`FState.forbidUnsafeCtx`, `sameOptName`, `FState.checkCallCtx`, `ElabContext.callOrder`, `hasBorrow`, `argOrderError`, `ElabContext.overlapCall`, `ElabContext.argumentTemp`, `CoreArena.defaultScope`, `TypePool.closedTy`, `missingArgs`, `ElabContext.completeDefaults`, `ElabContext.elabWithDefaults`, `ElabContext.elabFunCall`

### [elab_args.clvr](elab_args.clvr)

`TempFieldRoot`, `TempConsumer`

`ElabContext.tempFieldBase`, `ElabContext.tempFieldRoot`, `ElabContext.elabViaTempRoot`, `ElabContext.lentTempField`, `CoreArena.strBytesPlace`, `ElabContext.outStrArg`, `ElabContext.elabCallArgOpen`, `ElabContext.elabCallArg`, `ElabContext.callArgCore`, `CoreArena.argType`

### [elab_assign.clvr](elab_assign.clvr)

`HoistedPlace`

`fieldNames`, `missingField`, `ElabContext.elabLValue`, `ElabContext.hoistPlace`, `SyntaxBinOp.bitwise`, `ElabContext.elabCompound`, `ElabContext.elabAssign`

### [elab_binary.clvr](elab_binary.clvr)

`CompareKind`

`ElabContext.castOperand`, `SyntaxBinOp.equality`, `SyntaxArena.tupleComparison`, `ElabContext.elabTupleCompare`, `ElabContext.elabCompare`, `ElabContext.elabBinary`

### [elab_block.clvr](elab_block.clvr)

`StmtResult`

`SyntaxStmt.stmtBinds`, `ElabContext.divergingGuard`, `ElabContext.elabStmtListE`, `ElabContext.elabStmtList`, `SyntaxArena.blockTail`, `ElabContext.elabBlock`, `ElabContext.bind`, `ElabContext.elabLet`

### [elab_branch.clvr](elab_branch.clvr)

`VariantLookup`, `NarrowPair`, `Branches`, `BoundTmp`

`ElabContext.enumDefOf`, `ElabContext.variantOf`, `Local.smartCastable`, `ElabContext.narrowName`, `FState.pushNarrow`, `ElabContext.condNarrow`, `ElabContext.bindTmp`, `CoreArena.withLets`, `ElabContext.elabBranch`, `ElabContext.elabBranches`, `ElabContext.elabBranchesN`, `CoreArena.skipBlock`, `ElabContext.elabIf`, `ElabContext.elabWhen`

### [elab_calls.clvr](elab_calls.clvr)

`RootStart`, `RootRange`, `PlaceMode`, `ViewPair`

`Expr.isLitOrConst`, `CoreArena.stableOperand`, `St.hoistExpr`, `CoreArena.probe`, `St.hoistArgPlace`, `CoreArena.scaleExpr`, `CoreArena.addScaled`, `CoreArena.rootStart`, `CoreArena.rootRange`, `CallArg.argPlace`, `CoreArena.viewPairs`, `CoreArena.disjointChecks`, `St.withOverlapChecks`, `coreHasIndex`, `coreJoin`, `parameterHelp`, `matchArgs`, `identsOfText`, `TypePool.tyHead`, `builtinMethod`

### [elab_conc.clvr](elab_conc.clvr)

`plainData`, `ElabContext.atomicData`, `atomicElem`, `concurrencyRecord`, `ElabContext.lockedStateOk`, `ElabContext.lockedData`, `TypePool.taskTag`, `TypePool.taskInlineElement`, `ElabContext.taskLoanOk`, `concCarried`, `St.addConcExtern`, `ElabContext.handleData`, `ElabContext.taskData`, `ElabContext.resolveConcTy`

### [elab_const.clvr](elab_const.clvr)

`CompileOutcome`, `CompileRoot`, `BindingEvents`, `MacroResult`, `ConstInit`

`notCallable`, `St.lookupEdges`, `St.lookupFunDecl`, `St.compileTargets`, `ElabContext.evalAtCompileTime`, `ElabContext.constInit`, `ElabContext.elabConstant`, `ElabContext.getConst`, `ElabContext.bindRoConsts`, `CoreArena.prependLets`, `ElabContext.wrapRoLets`, `evalMacroCall`

### [elab_contracts.clvr](elab_contracts.clvr)

`ContractResult`

`ElabContext.bindParam`, `extraLocal`, `ElabContext.ensuresLocals`, `ElabContext.elabContracts`, `ElabContext.elabMeasures`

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

`St.mkBinary`, `SyntaxArena.needsContext`, `widthHalf`, `convTarget`, `intFits`, `SyntaxBinOp.arithOp`, `isStrictlyIncreasing`, `St.elabIntLit`

### [elab_func.clvr](elab_func.clvr)

`BodyResult`

`St.setSig`, `ElabContext.getSig`, `St.implOf`, `CoreArena.wrapDivergence`, `ElabContext.elabFunBody`, `optName`, `reverseEdges`, `ElabContext.elabFuncCore`, `ElabContext.elabFunc`

### [elab_generic.clvr](elab_generic.clvr)

`GenericArg`

`ElabContext.elabGenericArg`, `boundNames`, `ElabContext.inferredArgs`, `St.addInstance`, `ElabContext.elabGenericCall`

### [elab_heap.clvr](elab_heap.clvr)

`ElabContext.heapFields`, `ElabContext.heapRecE`, `CoreArena.viaIndex`, `CoreArena.bufShare`, `ElabContext.shareOwned`, `TypePool.isHeapTyElab`, `ElabContext.heapTyE`, `ElabContext.heapEnumE`, `ElabContext.lockedIn`, `ElabContext.checkHeapRecUse`, `TypePool.packed`, `ElabContext.fieldWhy`, `ElabContext.plainWhy`

### [elab_ident.clvr](elab_ident.clvr)

`ElabContext.expect`, `ElabContext.elabFloatLit`, `ElabContext.elabNull`, `ElabContext.elabFnRef`, `FState.lookupRo`, `FState.lookupFnParam`, `St.recordLocal`, `ElabContext.elabFieldRecv`, `ElabContext.elabIdent`

### [elab_intrinsic.clvr](elab_intrinsic.clvr)

`namedArgs`, `ElabContext.elabBuiltinCons`, `TypePool.mulHint`, `ElabContext.elabIntrinsic`

### [elab_invoke.clvr](elab_invoke.clvr)

`CoreArena.capArg`, `ElabContext.positionalArgs`, `ElabContext.elabFnParamCall`, `ElabContext.elabStoredCall`, `FunDecl.hasReceiver`, `St.traitHasRecv`, `ElabContext.thisMethodCandidates`, `ElabContext.elabWait`, `ElabContext.elabCall`, `ElabContext.elabTyCall`

### [elab_loop.clvr](elab_loop.clvr)

`ElabContext.elabPair`, `FState.invAt`, `ElabContext.elabLoopInv`, `ElabContext.loopBody`, `ElabContext.elabWhile`, `ElabContext.elabRange`, `Expr.laneBound`, `ElabContext.elabLanes`

### [elab_map.clvr](elab_map.clvr)

`MapInfo`

`mapScalarSize`, `orderedKey`, `mapMangle`, `TypePool.tyText`, `ordPrefix`, `widePrefix`, `TypePool.mapInfo`, `ElabContext.checkMapValue`, `ElabContext.mapTy`, `TypePool.wideMapRec`, `CoreArena.newBuffer`, `CoreArena.emptyMapE`, `ElabContext.elabMapNew`

### [elab_operator.clvr](elab_operator.clvr)

`FloatOp`

`fprimOf`, `SyntaxBinOp.opName`, `SyntaxBinOp.floatOp`, `ElabContext.localViewTy`, `ElabContext.smartCastLocal`, `Ty.tyElem`, `ElabContext.peekTy`, `ElabContext.elemReadSyntax`, `St.hasOperator`, `SyntaxArena.positional`, `ElabContext.operatorFor`, `ElabContext.elabOperator`, `ElabContext.elabSetOperator`, `ElabContext.binary`, `ElabContext.elabUnary`, `ElabContext.elabAmount`

### [elab_ownership.clvr](elab_ownership.clvr)

`CoreArena.ownershipWritesA`, `CoreArena.ownershipWritesStmts`, `CoreArena.ownershipWritesS`, `CoreArena.ownershipWritesP`, `CoreArena.ownershipWritesE`, `CoreArena.ownershipWritesHit`

### [elab_place.clvr](elab_place.clvr)

`Placed`, `VariantFieldRef`

`Placed.writable`, `ElabContext.heapVariantField`, `CoreArena.payloadPlace`, `ElabContext.placeIdent`, `ElabContext.recordForField`, `ElabContext.placeField`, `ElabContext.elabPlaceExpr`, `ElabContext.heapPlace`

### [elab_place_syntax.clvr](elab_place_syntax.clvr)

`ElabContext.rooted`, `CoreArena.viaBufElem`, `ElabContext.probePlace`, `ElabContext.bufFieldSyntax`, `ElabContext.bufPlaceSyntax`, `ElabContext.bufPlaceTy`, `ElabContext.isPlaceSyntax`, `ElabContext.viewCallSyntax`, `ElabContext.subViewSyntax`, `ElabContext.thisSubSyntax`, `ElabContext.heapArrayPlaceSyntax`, `ElabContext.viaSliceSyntax`

### [elab_program.clvr](elab_program.clvr)

`Desugared`, `SyntaxPasses`, `CorePasses`, `ProgramHooks`, `ElabOutput`, `MonoTables`

`TypePool.tyRecords`, `cycleText`, `firstPosition`, `ElabContext.visitRecord`, `ElabContext.checkRecordCycles`, `reservedNames`, `SyntaxArena.valueNews`, `desugarProgram`, `St.checkExtension`, `St.validateDecl`, `collectReal`, `ElabContext.elabLawCore`, `ElabContext.elabLaw`, `ElabContext.elabDecls`, `ElabContext.generateApply`, `funcNames`, `St.orderedFuncs`, `St.cachedConst`, `programLimits`, `CorePasses.runMono`, `ElabContext.assembleProgram`, `reverseAliases`, `elabProgramWith`, `elabProgram`

### [elab_range.clvr](elab_range.clvr)

`Range`, `NamedRange`, `NamedValue`, `RangeEnv`

`rangeFull`, `rangeExact`, `natMin`, `natMax`, `natSub`, `natShr`, `Range.union`, `bitMask`, `sumFits`, `productFits`, `binRange`, `canElide`, `RangeEnv.lookup`, `CoreArena.rangeOf`, `CoreArena.rangeOfL`

### [elab_raw.clvr](elab_raw.clvr)

`rawBuiltin`, `SyntaxArena.blockArg`, `ElabContext.permissionPlace`, `ElabContext.rawElement`, `ElabContext.elabUnsafeBuiltin`

### [elab_resolve.clvr](elab_resolve.clvr)

`ElabContext`, `ResolveHooks`, `Labelled`

`SyntaxTypeExpr.position`, `SyntaxBorrowKind.mode`, `CoreArena.addLabels`, `CoreArena.elemLabels`, `ElabContext.publicTy`, `ElabContext.isDecl`, `tparamNames`, `ElabContext.resolveLen`, `checkPayload`, `TypePool.tyArgOk`, `TypePool.checkTyArg`, `ElabContext.resolveNamed`, `ElabContext.resolveTyL`, `ElabContext.resolveOptional`, `ElabContext.resolveApp`, `ElabContext.resolveTyApp`, `ElabContext.resolveTyTuple`, `ElabContext.resolveTy`, `ElabContext.resolveStoredFn`, `ElabContext.resolveTyAt`

### [elab_signature.clvr](elab_signature.clvr)

`FunDecl.host`, `ElabContext.checkFunBounds`, `SyntaxArena.checkConstFn`, `ElabContext.checkCapParams`, `checkSuspendDecl`, `checkAttributes`, `Ty.variadicOk`, `TypePool.checkVariadic`, `ElabContext.checkExtern`, `checkBodyKind`

### [elab_state.clvr](elab_state.clvr)

`DeclKind`, `SyntaxParam`, `SyntaxField`, `SyntaxVariant`, `SyntaxDecl`, `DeclIndex`, `Platform`, `ScriptInfo`, `TraitInfo`, `ImplInfo`, `Spawn`, `PosAlias`, `LocalKind`, `Local`, `Ctxt`, `TyUse`, `LoopKind`, `Narrow`, `ModeTy`, `Capture`, `FnBind`, `NamedFnBind`, `TplCtx`, `NamedLocal`, `NamePos`, `NamedNarrow`, `NamedConst`, `FState`, `FunSig`, `NamedSig`, `CallEdges`, `FnType`, `St`, `TargetSide`, `TargetTest`

`emptyFState`, `declIndex`, `suffixIndex`, `initSt`, `St.findDecl`, `LocalKind.tag`, `Local.mode`, `Pos.render`, `Pos.errorAt`, `aliasLookup`, `St.hiddenErr`, `St.unknownVar`, `St.capModelOf`, `St.capWorld`, `corePrepend`, `FState.freshFrom`, `FState.freshName`, `FState.freshTemp`, `FState.pushScope`, `FState.popScope`, `St.recordIx`, `FState.lookupScoped`, `FState.lookupLocal`, `St.lookupLocalAt`, `FState.setRange`, `St.rangeE`, `St.setRangeOf`, `St.needCheck`, `SyntaxArena.mentionsSecret`, `St.holdsCapIn`, `St.holdsCapGo`, `St.holdsCap`, `St.isCapBinding`, `St.modelView`, `checkPrivate`, `St.noCapFields`, `St.bindLocal`, `SyntaxArena.addExpr`, `SyntaxArena.addStmt`, `syntaxArena`, `postTemp`, `St.postState`, `St.targetQuery`, `St.targetSide`, `St.targetTest`, `St.staticTarget`

### [elab_stmt.clvr](elab_stmt.clvr)

`SyntaxArena.lanesForbidden`, `SyntaxArena.lanesForbiddenE`, `ElabContext.elabValTuple`, `ElabContext.elabBreak`, `ElabContext.elabReturn`, `ElabContext.elabStmt`, `ElabContext.elabStmtCore`

### [elab_syntax.clvr](elab_syntax.clvr)

`IntSuffix`, `SyntaxBorrowKind`, `SyntaxArrayLen`, `SyntaxUnOp`, `SyntaxBinOp`, `SyntaxFnParam`, `SyntaxTypeExpr`, `SyntaxArg`, `SyntaxWhenArm`, `SyntaxWhenSArm`, `SyntaxChunkSrc`, `SyntaxWhenPat`, `SyntaxExpr`, `SyntaxLValue`, `SyntaxStmt`, `SyntaxArena`, `PosExpr`, `PosNat`, `SyntaxFunBody`, `SyntaxEnsures`, `SyntaxLoopInv`, `SyntaxInv`, `FunDecl`, `LawDecl`, `ConstDecl`, `DeclExtra`, `SyntaxProgram`

`SyntaxBinOp.render`, `SyntaxBinOp.prec`, `SyntaxExpr.position`, `IntSuffix.signed`, `IntSuffix.suffixWidth`, `IntSuffix.suffixTy`, `IntSuffix.render`, `syntaxFunc`, `funcDecl`, `SyntaxArena.addType`

### [elab_templates.clvr](elab_templates.clvr)

`PosMessage`

`SyntaxArena.syntaxRoot`, `describeKind`, `SyntaxArena.simpleLValue`, `SyntaxArena.lvalueExpr`, `SyntaxArena.isTemplate`, `TypePool.fnTyStr`, `sameModes`, `St.fnTypeOf`, `St.fnSig`, `fnApplyName`, `St.fnAddArm`, `onceLoopError`, `SyntaxArena.onceOpt`, `SyntaxArena.onceE`, `SyntaxArena.onceArgs`, `SyntaxArena.onceS`, `SyntaxArena.onceStmt`

### [elab_text.clvr](elab_text.clvr)

`SyntaxArena.exprTexts`, `SyntaxArena.argTexts`, `SyntaxArena.parenText`, `SyntaxArena.exprText`, `SyntaxArena.splitAnd`

### [elab_traits.clvr](elab_traits.clvr)

`St.findTrait`, `St.findSig`, `St.findFunc`, `traitImplName`, `St.closeBounds`, `ElabContext.implHeadTy`, `ElabContext.monoTables`, `CoreArena.sameLabels`, `TypePool.showSig`, `ElabContext.checkImpl`, `lookupTy`, `TypePool.instName`, `TypePool.matchTy`, `TypePool.matchTyList`, `TypePool.implHead`, `St.findImpl`, `St.varHasBound`, `ElabContext.implements`, `arrayImplSource`, `ElabContext.ensureArrayImpl`

### [elab_types.clvr](elab_types.clvr)

`REDUCE_BATCH`, `SliceAccess`

`sliceMsg`, `vecMsg`, `tupleUseMsg`, `sliceLoadStore`, `Ty.isSliceElem`, `TypePool.tyHasVec`, `TypePool.tyHasAdt`, `TypePool.tyHasFn`, `TypePool.hasFnGo`, `TypePool.tyHasConc`, `TypePool.tyHasEnum`, `Ty.hasMapInfo`, `TypePool.tyHasMap`, `St.capInTy`, `Ty.isScalarComponent`, `St.tupleRecTy`, `TypePool.tupleComponentOk`, `TypePool.checkTupleRecComponent`, `TypePool.roConstTy`, `CoreArena.roLitE`, `CoreArena.roLitValue`, `SyntaxArena.roConstSyntax`, `TyUse.hostBoundary`, `St.capTuple`, `St.checkTyUse`, `Ty.intTyName`, `TypePool.mismatchHelp`, `withHelp`, `TypePool.expectTy`, `St.checkNoConsensus`, `floatFmt`

### [elab_util.clvr](elab_util.clvr)

`displayName`, `displayFn`, `CoreArena.divEList`, `CoreArena.divE`, `CoreArena.divA`, `CoreArena.divP`, `CoreArena.divSList`, `CoreArena.divS`, `CoreArena.isPureList`, `CoreArena.isPure`, `CoreArena.writesAnyEList`, `CoreArena.writesAnyE`, `CoreArena.writesAnyA`, `CoreArena.writesAnyP`, `CoreArena.writesAnySList`, `CoreArena.writesAnyS`, `CoreArena.placeExpr`, `builtinCall`, `CoreArena.writesRootStmts`, `CoreArena.writesRootS`, `CoreArena.writesRootP`, `CoreArena.writesRootE`, `CoreArena.writesRootHit`, `CoreArena.retype`, `CoreArena.untypedDiv`, `CoreArena.nestIte`, `CoreArena.nestItePruned`

### [elab_values.clvr](elab_values.clvr)

`HostPath`

`St.valueReq`, `ElabContext.tyHasValueReq`, `ElabContext.hostValuePaths`, `FState.lookupNarrow`, `unqualName`, `DataDef.hasField`, `ElabContext.thisFieldName`, `ElabContext.elabThisField`

### [elab_views.clvr](elab_views.clvr)

`ElabContext.elabOld`, `TypePool.bytesTy`, `CoreArena.strView`, `ElabContext.elabLen`, `ElabContext.checkView`, `ElabContext.elabSub`, `ElabContext.elabRecords`, `ElabContext.elabBorrow`

### [unit.clvr](unit.clvr)

`mirrorTypesCheck`, `mirrorWalkCheck`, `mirrorCoreChecks`, `mirrorElabCheck`, `mirrorElabChecks`, `mirrorEvalCheck`, `mirrorEvalChecks`, `unitResolveHooks`, `mirrorResolveCheck`, `mirrorResolveChecks`, `unitProgramHooks`, `mirrorProgramCheck`, `mirrorProgramChecks`, `mirrorBlockCheck`, `mirrorRecoveryCheck`, `mirrorBlockChecks`, `mirrorCallCheck`, `mirrorCallChecks`
