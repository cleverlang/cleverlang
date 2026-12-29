# Core passes for clever 0.4.0

The reference is `Clever/Core` at `39ce960080cf4888d4a93c2d5ccc2c57409a8288`. All sources in this directory use `package cleverc`. The table follows implementation priority. The [driver order](#driver-order) is different.

## Coverage

Counts use `wc -l` including comments and blank lines. Complete means the executable pass logic has been translated against the interfaces below. Integration with the parser, shared Core, elaborator and driver is pending. The checks here do not establish byte equivalence of Flow or LLVM output.

| Reference | Lean lines | CleverLang files and lines | Status |
|---|---:|---|---|
| `Derive.lean` | 994 | [`derive.clvr`](derive.clvr) 1391 | Complete |
| `MapGen.lean` | 1311 | [`mapgen.clvr`](mapgen.clvr) 1350 | Complete |
| `Mono.lean` | 594 | [`mono.clvr`](mono.clvr) 225, [`mono_data.clvr`](mono_data.clvr) 242, [`mono_map.clvr`](mono_map.clvr) 180, [`mono_share.clvr`](mono_share.clvr) 137, [`mono_types.clvr`](mono_types.clvr) 288 | Complete |
| `Instantiate.lean` | 424 | [`instantiate.clvr`](instantiate.clvr) 494 | Complete |
| `ParOutline.lean` | 671 | [`par_outline.clvr`](par_outline.clvr) 508, [`par_events.clvr`](par_events.clvr) 359 | Complete |
| `Moves.lean` | 638 | [`moves.clvr`](moves.clvr) 597, [`moves_program.clvr`](moves_program.clvr) 311 | Complete |
| `Ownership.lean` | 421 | [`ownership.clvr`](ownership.clvr) 409, [`ownership_eq.clvr`](ownership_eq.clvr) 101 | Complete |
| `Secrecy.lean` | 753 | [`secrecy.clvr`](secrecy.clvr) 571, [`secrecy_labels.clvr`](secrecy_labels.clvr) 180, [`secrecy_run.clvr`](secrecy_run.clvr) 361 | Complete |
| `Caps.lean` | 446 | [`caps.clvr`](caps.clvr) 378, [`caps_run.clvr`](caps_run.clvr) 378 | Complete |
| `Effects.lean` | 236 | [`effects.clvr`](effects.clvr) 216 | Complete |
| `Hints.lean` | 61 | [`hints.clvr`](hints.clvr) 58 | Complete |
| `Native.lean` | 147 | [`native.clvr`](native.clvr) 309 | Complete |
| `Platform.lean` | 49 | [`platform.clvr`](platform.clvr) 16 | Complete |
| `Recursion.lean` | 315 | [`recursion.clvr`](recursion.clvr) 322, [`recursion_graph.clvr`](recursion_graph.clvr) 176 | Complete |
| `StackCost.lean` | 224 | [`stack_cost.clvr`](stack_cost.clvr) 292, [`stack_layout.clvr`](stack_layout.clvr) 109, [`stack_order.clvr`](stack_order.clvr) 54 | Complete |
| `Strings.lean` | 67 | [`strings.clvr`](strings.clvr) 143 | Complete |
| `Tasks.lean` | 191 | [`tasks.clvr`](tasks.clvr) 207 | Complete |
| `Traits.lean` | 526 | [`traits.clvr`](traits.clvr) 351, [`traits_markers.clvr`](traits_markers.clvr) 322, [`traits_syntax.clvr`](traits_syntax.clvr) 234 | Complete |
| `Actors.lean` | 53 | [`actors.clvr`](actors.clvr) 71 | Complete |
| `Arenas.lean` | 207 | [`arenas.clvr`](arenas.clvr) 174 | Complete |
| `RangeProofs.lean` | 809 | [`range_proofs.clvr`](range_proofs.clvr) 166, [`range_spec.clvr`](range_spec.clvr) 173 | Partial |
| `Kernel.lean` | 60 | [`kernel.clvr`](kernel.clvr) 84 | Complete |
| `Ownership.lean` (0.5) | — | [`shares.clvr`](shares.clvr) | Complete |
| `StackCost.lean` (0.5) | — | [`stack_temps.clvr`](stack_temps.clvr) | Complete |
| `Elab.lean`, `badZeros?` | — | [`zeros.clvr`](zeros.clvr) | Complete |
| Parallel checks | — | [`checks.clvr`](checks.clvr) 85 | Support |
| Reading every body on several threads | — | [`scan.clvr`](scan.clvr) 233 | Support |
| Types a pass changes | — | [`keep.clvr`](keep.clvr) 18 | Support |
| Shared interfaces | — | [`common.clvr`](common.clvr) 101, [`core.clvr`](core.clvr) 258 | Support |
| Total | 9197 | 11544 | |

## Driver order

1. During preprocessing, discover map helpers with `mgInstancesOf` and append the corresponding generated source in discovery order. Supply the selected platform to elaboration.
2. In `Elab.lean` lines 10037–10042, apply `mpInstantiateRun` → `mpCapsDesugar` → `mpActorsDesugar` → `mpDeriveRun` → `mpTraitsDesugar`. Project the resulting syntax of each step into the next interface. Continue with the elaborator's value constructors, declaration handling and compilation of tasks. Task capture and lending checks run inside elaboration.
3. At the generic recursion check around line 10165, pass the ordered functions with type parameters as `p.funcs`, plus `p.datas` and a first-match instance-to-generic name list. Save the returned functions in `generics`.
4. At lines 10230–10238, run `mpMonoRun` → `mpMonoRunData` → `mpResolvePlain` → `mpShareBorrowedReads` → `mpRecursionCheck` on concrete functions with an empty name list. Replace `funcs` with its result and run `mpStringsErase`.
5. In `Driver.lean` lines 718–740, check the SystemIO boundary, then run `mpKernelCheck` → `mpHintsEraseClaims` → `mpCapsRun` → `mpEffectsRun` → `mpNativeCheck`. The driver checks reduction combiners here. Run `mpSecrecyCheck`, save the result as `beforeOutline`, then run `mpParRun` → `mpStackRun` → `mpChecksRun`, which checks ownership and then moves and arenas of every function on up to `jobs` threads. Keep the remaining layout, GPU and proof checks in the driver.
6. For the sequential model, after these checks use `mpParSequential(beforeOutline)` → `mpParRun` → `mpParRunGenerics`. The driver removes compile-time functions after selecting the program. Apply `mpNativeApply` only on the optimized C route before lowering.

## Shared Core interface

[core.clvr](core.clvr) defines the complete field order for the local projection of `Core.lean` and `Types.lean`. [common.clvr](common.clvr) defines positions and small buffer helpers. For integration with `mirror/core`, retain source order, repeated entries, names and source positions. A result with a changed arena owns the IDs returned by that pass. Keep the new arena with the output.

- `MpIR(tys, nodes, values)` stores type, node and value IDs starting at 1. ID 0 is absent. Buffer subscripts, field and variant numbers, discriminants and graph vertices are zero-based where the original uses zero-based indices. No pointer identity is required for types or places. Use `mpTyEq` and `mpNodeEq` for structural equality.
- `MpTy(kind, name, w, n, fast, args)` uses Core tags `bool`, `uint`, `sint`, `float`, `unit`, `array`, `record`, `vec`, `slice`, `tuple`, `adt`, `buf`, `tvar`, `str`, `rawPtr`. Use bit widths for `w`, array length or lane count for `n`, and a single argument for array, slice or buffer elements. A vector stores the lane width in `w`. Use empty, false or zero for unused fields. Represent Bytes as a buffer of U8. Keep the names `std$Map`, `std$Set` and the original generic type names.
- `MpValue` uses the value constructor tag, width, scalar bits, name, type ID, ordered children and byte payload as applicable. The recursive cases for data instantiation are `array`, `record` and `variant`. Arrays, buffers and slices carry element types. Preserve buffer and slice payloads during type substitution.
- `MpNode(ty, pos, form, kids)` stores the explicit result type on each expression and place, the declared type on a let and the element type on a chunk binding. Use type ID 0 for all other wrappers and statements. Only constructors with a Lean position carry a position. Others, including blocks, have `MpPos(0, 0)`. `kids` holds up to two IDs in the node itself; read them with `kids[i]` and `kids.len`. `SliceOp` keeps its operation in `ops[0]`, outside the node. Use the original position for statements and for `Binary`, `Call`, `Index`, `SliceOp`, `UnwrapFail`, `PIndex`, `Sub` and `Records`.
- `MpForm` keeps nonrecursive fields. The constructor tags for operators, casts, intrinsics and slice operations retain Lean spelling, including signed and checked variants. `MpOp` packs the width, lane count, endian and element flags, literal bytes, queried type or atomic operation. Borrow modes are `own`, `ref`, `refMut`. Chunk parallelism uses `seq`, `cpu`, `gpu`. Empty names in `LetTuple` discard a component.
- `mpWalk` visits expressions in preorder through every wrapper and statement, following `Walk.foldExpr`. `mpCode` lists preconditions, body if present, then optionally decreases expressions. `mpCallees` deduplicates separately within each root. `mpFuncIdx` and `mpDataIdx` return the first match plus one or 0. The spawn check builds the last-definition table used in Moves.
- `MpFunc` groups attributes in `MpFlags`. `pres`, `posts` and `decreasesList` represent requires, ensures and decreases. `MpBinding.ty` stores a label ID in `bindLabels`. `MpInst(name, generic, args)` records the full instance name, source declaration and ordered type arguments. Keep declaration-level host signatures through subsequent rewrites.
- `MpProgram` carries the fields used by these passes. Keep the other Core fields with the enclosing program, including `warnings`, `heapLimit`, `concSeed`, `codeBudget`, `netPolicy`, `loopHints`, `reduces` and `sealed`. Thread `worldCaps` and `worldModels` through `McWorld`, and `stackLimit` and `stackPoints` through `MpStack`. Copy back those outputs before lowering.
- Error-bearing transformations return `Result<T, String>`. Checks returning `String` use the empty string for success and the original diagnostic on failure. `mpError` formats `line:col: message`. Convert at the driver boundary without adding another position.
- Arena IDs, counts and byte costs use U64. Integer literals and range endpoints use U128. This assumes representable counts and sizes. Lean uses unbounded naturals.

### Recursive edges

| Form | Contents of `kids` in order |
|---|---|
| Ordinary expression or place | Recursive constructor arguments in order. Variable and constant roots have no children. |
| `Call` | One `ValArg`, `RefArg`, `RefMutArg` or `RefTemp` wrapper per argument, each with a single expression or place |
| `SliceOp` | All places, then all argument expressions |
| `Cases` | Scrutinee, one `Arm` per case with its body as only child, then the optional default |
| `Block` | Statements, then the result expression, including Unit |
| `Assign` | Place, then value |
| `ForRange` | Lower bound, upper bound, then body statements |
| `While` | Condition, measure if present, then body statements |
| `ForChunks` | One `Chunk` per source with its place as only child, then body statements |
| `Let`, `LetTuple`, `Ret`, `Expr` | One expression |
| `Brk` | No children |

## Syntax interfaces

Keep unmodified syntax in the caller's arena. In the syntax projections, `source` identifies the original payload including attributes, literals, default arguments, proof text and other fields the pass leaves alone. Rebuild changed fields from the output and retain everything else. Source 0 denotes a new declaration or node with default fields. Keep module origins with their original declarations.

### Instantiate

[instantiate.clvr](instantiate.clvr) uses `MiProgram(nodes, decls, top)`. Node and declaration IDs start at 1, with 0 for absence. The `top` and module `members` lists contain declaration IDs. `MiDecl.kind` distinguishes `module`, `inst`, `typeAlias`, `func`, `const`, `law`, `data`, `enum` and pass-through declarations. Provide module name and position plus expression IDs for instance arguments. Parameter types live on `MiParam`. The declaration's `types` holds the optional return, constant or alias type, or flattened field types in declaration order. The `body` is the function body, constant value or law claim. The precondition, postcondition and loop invariant lists hold expression IDs.

`MiNode` uses the Syntax constructor spelling, with `lvVar` for a variable lvalue, `patName` for a named pattern, `lenLit` and `lenName` for lengths, and `funBlock` for a statement-bodied function. Keep lvalue field and index tags separate from expressions. Use `name` for the identifier, member, declaration binder or qualified variant. The following conventions specify the recursive edges.

| Node | `kids` | `body` and `names` |
|---|---|---|
| Types | Type arguments, element then length for an array, parameter types then result for a function | Empty |
| Expressions and statements | Recursive fields in rename order, including type annotations before values and argument values in source order | Empty unless specified below |
| Method call or field | Receiver first, then arguments. The walker checks arguments before resolving the receiver. | Empty |
| `whenS` | Subject first, then arms containing pattern nodes followed by the arm expression | Optional fallback expression |
| `block`, `funBlock`, `lambda` | Empty | Statement IDs. Lambda names are parameter names, defaulting to `it`. The pass adds `this`. |
| `valTuple` | Initializer | Only named components in `names` |
| Range and lane loops, `forIn`, `whileLoop` | Type if present and bounds, source, or condition and optional measure | Statements with loop variables in `names` |
| `forChunks`, `parReduce` | Sources and sizes in order, then optional grain for a reduction | Statements or reduction expression. Index first in `names`, then source binders. |

### Caps, Actors and Traits

- [caps.clvr](caps.clvr) uses `McDecl` for capability desugaring. The optional model stores name and position. `fields` contains original field handles, and `members` and `memberIds` correspond positionally. A model's fields replace the capability's fields. Member functions follow the class in source order.
- [traits_syntax.clvr](traits_syntax.clvr) defines `TrProgram(nodes, decls)` for both Actors and Traits. Node IDs start at 1 and 0 means absent. A `func` or `law` declaration has a single corresponding method or law. A trait carries its methods, laws and supers. An impl uses the trait name, head type ID, type parameters, bounds, methods and law proofs. For actors use `data` with `isActor`, fields and member methods. `TrOutput` returns the new program, trait metadata and impl metadata for elaboration.
- `TrNode` uses Syntax tags. Type children go in `kids`, with only the element for arrays and parameters then result for function types. Preserve lengths, parameter modes and flags in the original payload. For expressions and statements, store recursive values and statements in syntax order and embedded types in `tys`. Keep patterns in `whenS` as original payload. A method receiver is the first child, followed by `arg` wrappers. Each argument has one value child. Represent a statement-bodied function with `funBlock`. Preserve declaration flags on `TrFun`.

### Derive

[derive.clvr](derive.clvr) consumes `MdProgram(tys, decls)`. Its input type and declaration indices start at **0**. Use `named`, `app`, `array`, `optional`, `tuple`, `fn` and `intArg` for input types. Array lengths use `length` or a nonempty `lenName` with `lenPos`. Supply one field group for a record and one group per variant for an enum. Preserve discriminants, type parameter positions, derive order and positions, value and requires flags, capability status, package and derived-proof role. The roles `own` and `foreign` are distinguished from the remaining roles. Include the standard Eq trait's method and law names for lawful equality.

`mpDeriveRun` yields every `Original(index)` followed immediately by its generated declarations. `mpDerivedDecls` uses the same flat encoding limited to deriving declarations, including an original with no generated declaration for Arbitrary. Each `MdGenerated` owns its own node arena. Generated edges start at **1** with 0 for absence. `InputTy` points back into the zero-based input type table. Use the derive position unless a node carries a more specific position. An empty trait name and a zero head indicate a standalone helper. Rebuild positional arguments, the single pattern of each generated arm and lvalues for assignment targets. `MdFun.exprBody` distinguishes expression from block bodies. A nonempty bound applies to the function's type parameters.

### MapGen

[mapgen.clvr](mapgen.clvr) takes `MgToken(kind, text)` in source order. Recognized tags are `ident`, `intLit` with decimal digits and no suffix, `lt`, `gt`, `shr`, `comma` and `question`. Retain all other tokens in place. Supply declared type names and names with Ord impls as `known` and `ordered`. For each `MgInstance(k, v)`, dispatch as follows.

| Value | Generator |
|---|---|
| Empty or ordinary type name | `mgSource(k, v)`, with empty meaning Set |
| `wide:V` | `mgWideSource(k, V)` |
| `ord:V` | `mgOrdSource(k, V)` |
| `ordset:` | `mgOrdSource(k, "")` |

The generators return source bytes. `mgCoreInfo` and `mgCoreTyText` read type IDs. The lower-level `mgInfo` takes the internal ADT name and arguments in Core's printed spelling. A zero from the scalar size helpers encodes an absent size.

## Checks on several threads

Ownership, moves and the secrecy scan only read the program, so `wireChecksRestore`
(`../wire/passes.clvr`) and `mpSecrecyCheck` run them as tasks. The former turns the program back
into core on the main task at the same time. Each task takes the next block of functions from an atomic
counter. The error of the first function in program order wins, so messages do not depend on
`jobs`. Code that runs in a task must not take a reference to data it borrows: compare strings
with `mpSame`, look names up with `MpNameMap.lookup`, and read `.utf8` of an `mpCopy` only.

## Core pass parameters

- Mono uses `MpMaps(mode, sigma, table)` for the recursive maps over expressions, arguments, statements and places. The modes are `subst`, `inst`, `plain`, `erase` and `hints`. Use `mpBufBad(ir, id, false)` for the outer query. A zero result means no bad element. Keep generic definitions, instance records and concrete functions in their own ordered buffers.
- For expression outlining use `MpParCtx(info, owner, measure, depth, modes, seq)` at depth 0 with empty modes. `measure` contains events from the owner's decreases expressions. Start each owner with `MpParState(mpOne(0), Buf<MpFunc>(), Buf<U64>(), Buf<MpInst>(), Buf<String>())`. Retain helper functions, depths and instances from the mutated state. The program entry points do this internally. `mpMark` returns the first byte position of `$$par` plus one, or zero.
- Boolean type predicates have a false sentinel at index 0, then one entry per type ID. Build the record-aware heap table with `mpHeapEnv`. Use `mtTypeHeap` for the default task heap predicate. Provide the capability predicate to `mpTaskCaptures`. `MtSpawn` records a spawn function name and only its borrowed captures, including exclusivity. Rebuild the predicate buffers when the type arena grows.
- Secrecy and Native use the same label table. Public and secret leaf IDs are 0 and 1. Compound ID `i` reads `labels[i - 2]`. A tuple has one child per component and an element label has one child. Intern primitives by complete Core primitive identity with one-based IDs. Set `MpForm.Prim.expect` for scalar expect. `MsMeta.ctBool` is the ID of ctBool. Each `MsPrim` carries its exact printed primitive name, the corresponding ctSelect ID for a select of that value type, and the classification `declassify`, `ctz`, `clz`, `select`, `sqrNModPM256`, `compress`, `compressWide`, `lookup` or ordinary. Keep both the rewritten program and reports when using `mpSecrecyCheckWithReport`.
- `mpCapsRun` takes the host-mode flag. Keep the returned world mappings. `mpEffectsInfer` computes the effect and shared-state fixed points over the same call edges. `mpEffectsRun` validates the program and writes `eff` on each function. `mpHintsEraseClaims` preserves compiled bodies. `mpHintsErase` also erases their hints.
- `mpRecursionCheck` returns the updated function list. Each `MpPair` in `norm` maps an instance name to a generic name. Missing names map to themselves. `MrGraph` vertices index the function list from 0. An external edge uses the function count. `mpStackRun` uses the optional byte limit and preserves the resulting stack points. `mpStackReport` returns rendered lines and the success flag. Bucket order in [stack_order.clvr](stack_order.clvr) matters for the first recursive callee in an unsupported-stack diagnostic.

## Entry points

The declarations below give the calling conventions for the pass boundaries and shared queries. The linked source files define the input and result structures.

```clever
// Shared
partial fun mpError(p: MpPos, msg: &String): String
partial fun mpFuncIdx(fs: &Buf<MpFunc>, name: &String): U64
partial fun mpDataIdx(ds: &Buf<MpData>, name: &String): U64
partial fun mpCode(f: &MpFunc, measure: Bool): Buf<U64>
partial fun mpCallees(ir: &MpIR, roots: &Buf<U64>): Buf<String>
partial fun mpTyText(ir: &MpIR, id: U64): String
partial fun mpTyEq(ir: &MpIR, a: U64, b: U64): Bool
partial fun mpIsHeap(ir: &MpIR, id: U64): Bool
partial fun mpProp(ir: &mut MpIR, ds: &Buf<MpData>, id: U64, plain: Bool, inEnum: Bool): Bool
partial fun mpEnum(ir: &mut MpIR, ds: &Buf<MpData>, t: &MpTy): MpData?
partial fun mpWalk(ir: &MpIR, id: U64, out: &mut Buf<U64>)

// Derive
partial fun mpDeriveRun(prog: &MdProgram): Result<Buf<MdOut>, String>
partial fun mpDerivedDecls(prog: &MdProgram): Result<Buf<MdOut>, String>

// MapGen
partial fun mgInstancesOf(input: &Buf<MgToken>, known: &Buf<String>, ordered: &Buf<String>): Buf<MgInstance>
partial fun mgSizeOf(t: &String): U64
partial fun mgKeySizeOf(t: &String): U64
partial fun mgByteKey(k: &String): Bool
partial fun mgOrdKey(k: &String): Bool
partial fun mgWide(v: &String): Bool
partial fun mgMangle(v: &String): String
partial fun mgTyText(t: &String): String
partial fun mgCoreTyText(ir: &MpIR, id: U64): String
partial fun mgInfo(name: &String, args: &Buf<String>): MgInfo?
partial fun mgCoreInfo(ir: &MpIR, id: U64): MgInfo?
partial fun mgPrefixOf(k: &String, v: &String): String
partial fun mgWidePrefix(k: &String, v: &String): String
partial fun mgWideRec(k: &String, v: &String): String
partial fun mgOrdPrefix(k: &String, v: &String): String
partial fun mgOrdRec(k: &String, v: &String): String
partial fun mgSource(k: &String, v: &String): Bytes
partial fun mgWideSource(k: &String, v: &String): Bytes
partial fun mgOrdSource(k: &String, v: &String): Bytes

// Mono
partial fun mpMonoRun(p: &MpProgram): Result<MpProgram, String>
partial fun mpMonoRunData(p: MpProgram): Result<MpProgram, String>
partial fun mpResolvePlain(p: MpProgram): MpProgram
partial fun mpShareBorrowedReads(p: MpProgram): MpProgram
partial fun mpInstName(ir: &MpIR, g: &String, args: &Buf<U64>): String
partial fun mpBufBad(ir: &MpIR, id: U64, inner: Bool): U64
partial fun mpMatchTy(ir: &MpIR, vars: &Buf<String>, sigma: &Buf<MpBinding>, pat: U64, id: U64): Buf<MpBinding>?
partial fun mpMaps(mode: String): MpMaps
partial fun mpMapTy(ir: &mut MpIR, ds: &Buf<MpData>, mode: &String, s: &Buf<MpBinding>, id: U64): U64
partial fun mpMapExprX(ir: &mut MpIR, ds: &Buf<MpData>, m: &MpMaps, id: U64): U64
partial fun mpMapFunc(ir: &mut MpIR, ds: &Buf<MpData>, m: &MpMaps, f: &MpFunc, claimsOnly: Bool): MpFunc

// Instantiate
partial fun mpInstantiateRun(p: &MiProgram): Result<MiProgram, String>

// ParOutline
partial fun mpParRun(p: MpProgram, has: &MpHas): Result<MpProgram, String>
partial fun mpParRunGenerics(p: MpProgram): Result<MpProgram, String>
partial fun mpParSequential(p: MpProgram): MpProgram
partial fun mpParRwE(ir: &mut MpIR, st: &mut MpParState, c: &MpParCtx, id: U64): Result<U64, String>
partial fun mpMark(n: &String): U64
partial fun mpIsParBody(ir: &MpIR, ss: &Buf<U64>): Bool
partial fun mpDisplay(n: &String): String
partial fun mpEvents(ir: &MpIR, id: U64, out: &mut Buf<MpEvent>)

// Moves
partial fun mvProgram(p: &MpProgram, env: &Buf<Bool>): MvProgram
partial fun mvFunc(m: &MvProgram, f: &MpFunc, i: U64): String
partial fun mpHeapEnv(p: &MpProgram): Buf<Bool>
partial fun mpMovedByVal(ir: &MpIR, env: &Buf<Bool>, r: &String, id: U64): Bool
partial fun mpHeapExpr(ir: &MpIR, env: &Buf<Bool>, id: U64): Bool
partial fun mpHeapStmt(ir: &MpIR, env: &Buf<Bool>, id: U64): Bool

// Ownership
partial fun ckStart(p: &MpProgram): CkInput
suspend fun ckFinish(p: &MpProgram, c: &CkInput, has: &MpHas, parts: &Buf<Bytes>, jobs: U64): String
partial fun moFunc(p: &MpProgram, funcIx: &MpNameMap, f: &MpFunc): String
partial fun moMentions(ir: &MpIR, r: &String, id: U64): Bool
partial fun moWrites(ir: &MpIR, r: &String, id: U64): Bool
partial fun mpNodeEq(ir: &MpIR, lhs: U64, rhs: U64): Bool

// Secrecy
suspend fun mpSecrecyCheckWithReport(p: MpProgram, meta: &MsMeta, jobs: U64): Result<MsResult, String>
suspend fun mpSecrecyCheck(p: MpProgram, meta: &MsMeta, jobs: U64): Result<MpProgram, String>

// Caps
partial fun mpCapsDesugar(ds: &Buf<McDecl>): Result<Buf<McDecl>, String>
partial fun mpCapsRun(input: McWorld, host: Bool): Result<McWorld, String>
partial fun mpReceivesWorld(w: &McWorld, entry: &MpFunc, name: &String): Bool

// Effects
partial fun mpEffectsInfer(p: &MpProgram): Buf<MeEffect>
suspend fun mpEffectsRun(input: MpProgram, jobs: U64, has: &mut MpHas): Result<MpProgram, String>
partial fun mpEffectsRender(p: &MpProgram): String

// Hints
partial fun mpHintsEraseExpr(ir: &mut MpIR, id: U64): U64
partial fun mpHintedExpr(ir: &MpIR, id: U64): Bool
partial fun mpHintsEraseClaims(p: MpProgram): MpProgram
partial fun mpHintsErase(p: MpProgram): MpProgram

// Native
suspend fun mpNativeCheck(p: &mut MpProgram, ls: &Buf<MsLabel>, has: &MpHas, jobs: U64): String
partial fun mpNativeApply(p: &MpProgram): MpProgram
suspend fun mpNativeApplyMut(p: &mut MpProgram, jobs: U64): Buf<U64>

// Platform
partial fun mpHostFor(os: &String, target: &String): MpPlatform
partial fun mpPlatformHost(): MpPlatform
partial fun mpPlatformWasm(): MpPlatform
partial fun mpPlatformJs(): MpPlatform
partial fun mpPlatformOfCross(p: &String): MpPlatform?

// Recursion
partial fun mpRecursionCheck(p: &MpProgram, norm: &Buf<MpPair>): Result<Buf<MpFunc>, String>
partial fun mpMeasureProblem(ir: &MpIR, ps: &Buf<MpParam>, id: U64): String
partial fun mpSccs(graph: &MrGraph): Buf<Buf<U64>>
partial fun mpPathTo(graph: &MrGraph, within: &Buf<U64>, src: U64, dst: U64): Buf<U64>
partial fun mrGraph(ir: &MpIR, fs: &Buf<MpFunc>, norm: &Buf<MpPair>, requiresToo: Bool): MrGraph
partial fun mrCalls(ir: &MpIR, id: U64, out: &mut Buf<U64>)

// StackCost
partial fun mpLayout(ir: &mut MpIR, ds: &Buf<MpData>, id: U64): MkLayout
partial fun mpSlot(ir: &mut MpIR, ds: &Buf<MpData>, id: U64): U64
partial fun mpFrameCost(ir: &mut MpIR, ds: &Buf<MpData>, f: &MpFunc): U64
partial fun mpStackGraph(p: &MpProgram): MkGraph
partial fun mpStackAnalyze(p: &MpProgram, graph: &MkGraph): Buf<MpStackPoint>
partial fun mpReaching(graph: &MkGraph): Buf<U64>
partial fun mpStackRun(s: &MpStack): Result<MpStack, String>
partial fun mpStackReport(p: &MpProgram, limit: U64?): Result<MpStackReport, String>

// Strings
partial fun mpEraseTy(ir: &mut MpIR, id: U64): U64
partial fun mpHasStr(ir: &MpIR, id: U64): Bool
partial fun mpEraseFunc(ir: &mut MpIR, ds: &Buf<MpData>, old: &MpFunc): MpFunc
partial fun mpStringsErase(p: MpProgram): MpProgram

// Tasks
partial fun mpTaskCaptures(ir: &MpIR, isCap: &Buf<Bool>, body: U64): Result<Buf<MtCapture>, String>
partial fun mpCheckLending(ir: &MpIR, tbl: &Buf<MtSpawn>, body: U64, heap: &Buf<Bool>): String
partial fun mtTypeHeap(ir: &MpIR): Buf<Bool>

// Traits
partial fun mpInstMarkers(p: &TrProgram): Result<TrProgram, String>
partial fun mpTraitsDesugar(input: &TrProgram): Result<TrOutput, String>
partial fun mpImplName(tr: &String, m: &String, h: &String): String

// Actors
partial fun mpActorsDesugar(p: &TrProgram): Result<TrProgram, String>

// Arenas
partial fun mpHasArena(ir: &MpIR, b: U64): Bool
partial fun mpArenaCheckFunc(ir: &MpIR, heap: &Buf<Bool>, f: &MpFunc): String

// RangeProofs
partial fun mpRangeInv(ir: &MpIR, vr: &Buf<MqBound>, vars: &Buf<MqValue>): Bool
partial fun mpOpaque(ir: &MpIR, id: U64): Bool
partial fun mpEvB(ir: &MpIR, id: U64, b: Bool): Bool
partial fun mpEvU(ir: &MpIR, vr: &Buf<MqBound>, cv: &Buf<MqValue>, ws: &Buf<MqWitness>, i: U64): Bool
partial fun mpSetVars(vars: &Buf<MqValue>, n: &String, v: U64): Buf<MqValue>
partial fun mpMkBinarySpec(ir: &mut MpIR, vr: &Buf<MqBound>, cv: &Buf<MqValue>, p: MpPos, op: &String, l: U64, r: U64): U64
partial fun mpAllowed(ir: &MpIR, vr: &Buf<MqBound>, cv: &Buf<MqValue>, e: U64, v: &MpValue): Bool
partial fun mpBinRange(w: U64, a: MpRange, b: MpRange, op: &String): MpRange
partial fun mpCanElide(w: U64, op: &String, a: MpRange, b: MpRange): Bool
partial fun mpRangeOf(ir: &MpIR, vr: &Buf<MqBound>, cv: &Buf<MqValue>, id: U64): MpRange
partial fun mpNeedCheck(ir: &MpIR, vr: &Buf<MqBound>, cv: &Buf<MqValue>, idx: U64, len: U128): Bool

// Kernel
partial fun mpKernelCheck(p: &MpProgram): String
partial fun mpKernelIsCapTy(p: &MpProgram, id: U64): Bool
partial fun mpReach(p: &MpProgram, roots: &Buf<String>): Buf<String>
```

## RangeProofs coverage

The executable definitions are `mpRangeInv`, `mpOpaque`, `mpEvB`, `mpEvU`, `mpSetVars`, `mpMkBinarySpec` and `mpAllowed`. [range_spec.clvr](range_spec.clvr) supplies range and check-elision computations. A bound pairs a name with an inclusive interval. A value binding pairs a name with a one-based value ID. Each `MqWitness` identifies an expression, unsigned value and rule. Child witnesses must precede the parent in the one-based witness table. A variable rule carries its own variable snapshot.

The five laws exercise finite-width statements for loop ranges and index, sub, records and access check elision. The 43 Lean proofs below remain unported. They include propositions about arbitrary evaluator and elaborator states, unbounded naturals and polymorphic computations. The executable witness checks and law tests do not discharge those proofs.

- `run_pure`, `run_fail`, `run_fail_bind`, `run_trap`, `run_ite`
- `bne_self_width`, `modulus_pos`, `maxVal_eq`, `one_lt_modulus`, `evalBin_uint_ok`, `evalBin_uint_lt`, `two_pow_le_two_pow`
- `binRange_sound`, `canElide_sound`, `signedShift_elide_sound`
- `norm_mem`, `ty_cast`, `rangeOf_opaque`, `rangeOf_sound`
- `setVar_run`, `lookup_filter_ne`, `lookup_setVars_self`, `lookup_setVars_ne`, `RangeInv.nil`, `RangeInv.bind`, `RangeInv.set`, `setRangeOf_sound`
- `forRange_sound`, `forRange_bind_sound`, `lanesFor_bind_sound`
- `index_elide_sound`, `sub_elide_sound`, `records_elide_sound`, `records_elide_needs_pos_k`, `access_elide_sound`
- `needCheck_eq`, `elab_get_bind`, `elab_pure`, `elab_ite`
- `mkBinary_eq`, `allowed_of_evU`, `width_beq`, `mkBinary_sound`

## Validation

Using clever 0.4.0, each source passed `clever check` individually. The counts include dependencies loaded by the compiler and should not be summed. A separate check combining all 40 sources with one package declaration returned `ok: 834 functions, 5 laws`.

```text
actors.clvr ok: 317 functions, 0 laws
arenas.clvr ok: 352 functions, 0 laws
caps.clvr ok: 355 functions, 0 laws
caps_run.clvr ok: 392 functions, 0 laws
common.clvr ok: 320 functions, 0 laws
core.clvr ok: 339 functions, 0 laws
derive.clvr ok: 396 functions, 0 laws
effects.clvr ok: 346 functions, 0 laws
hints.clvr ok: 380 functions, 0 laws
instantiate.clvr ok: 340 functions, 0 laws
kernel.clvr ok: 347 functions, 0 laws
mapgen.clvr ok: 372 functions, 0 laws
mono.clvr ok: 388 functions, 0 laws
mono_data.clvr ok: 386 functions, 0 laws
mono_map.clvr ok: 374 functions, 0 laws
mono_share.clvr ok: 371 functions, 0 laws
mono_types.clvr ok: 369 functions, 0 laws
moves.clvr ok: 391 functions, 0 laws
moves_program.clvr ok: 413 functions, 0 laws
native.clvr ok: 438 functions, 0 laws
ownership.clvr ok: 365 functions, 0 laws
ownership_eq.clvr ok: 338 functions, 0 laws
par_events.clvr ok: 355 functions, 0 laws
par_outline.clvr ok: 378 functions, 0 laws
platform.clvr ok: 322 functions, 0 laws
range_proofs.clvr ok: 358 functions, 5 laws
range_spec.clvr ok: 353 functions, 0 laws
recursion.clvr ok: 390 functions, 0 laws
recursion_graph.clvr ok: 342 functions, 0 laws
secrecy.clvr ok: 373 functions, 0 laws
secrecy_labels.clvr ok: 351 functions, 0 laws
secrecy_run.clvr ok: 384 functions, 0 laws
stack_cost.clvr ok: 396 functions, 0 laws
stack_layout.clvr ok: 370 functions, 0 laws
stack_order.clvr ok: 317 functions, 0 laws
strings.clvr ok: 377 functions, 0 laws
tasks.clvr ok: 356 functions, 0 laws
traits.clvr ok: 353 functions, 0 laws
traits_markers.clvr ok: 341 functions, 0 laws
traits_syntax.clvr ok: 330 functions, 0 laws
```

`clever test src/core_passes/range_proofs.clvr --n 1000 --seed 39` passed all five laws with 1,256 inputs each, 0 failed and 0 untested. Temporary fixtures for Core transformations, surface syntax, diagnostics and rewrites each returned `"ok"` on the default interpreter, `--interp=spec` and `--target c`. A generated-source check covering scalar, byte-key, wide and ordered map and set helpers returned `ok: 528 functions, 78 laws`. The temporary fixtures are outside the pass API and were removed after validation.

## Implementation commits

```text
5810db65f75df58b2a83e59e866c3d8c51e68589  Mirror surface derivation of traits, codecs and equality laws
ed2349d456bfdf862ad53c6f15448783a810f909  Mirror map and set helper generation and token instance discovery
c914b38342216e54892ee900c7b9966ac20676d2  Mirror Core monomorphisation, generic data, plain tests and borrowed reads
715a621f4c3bc8a46927c3130e936df6e50ea753  Mirror module instantiation and scoped syntax renaming
6bd0931c934b8bca4ce90cd5fe549984520a3455  Mirror parallel loop capture checks, outlining and sequential expansion
38613ad936a6bc3da66c8d513c6b81ccc5592fdb  Mirror move analysis, arena escape checks and shared write predicates
b2aedc98cc805ee24f01baa50b84582f7f43e877  Mirror ownership scopes, borrow checking and structural disjointness
8e3391161c9901a3beaa556b6b2dedfd3cb9ce99  Mirror secrecy label inference, diagnostics and constant-time rewrites
a6a3923bb83e81754b27723662cf1c299e7b00a3  Mirror capability desugaring, affinity checks and host and model substitution
ad388f706eabb426c9aca04ce79d0b0a713f4a4a  Mirror effect and shared-state inference and branch hint erasure
26205728617bc2472e277f8d7aa4dc9b71f42eb7  Mirror native alternatives, recursive cycle and parallel allocation checks
a6c8be643958c53257799f1b8783bce7c664cd63  Mirror host and cross target platform selection
1bc145916d830990b8dd11b7522cd4f398366ef1  Mirror measure validation and recursive group checking
796769d3721c76fd1d9516500f0dafd0f9171493  Mirror abstract frame costs, stack limits and reports
e08f536a586cbdacad80155803eb71857cb1e2d0  Mirror string and map erasure while preserving host signatures
08698b7699e299780f9a16b8401a709c52d4f2da  Mirror task captures, scope loans and loop iteration checks
9cc54f4036952f52b0143a34460a4b7d0791392b  Mirror trait markers, delegation, method qualification and law instantiation
7aa5ca9ff9f8aa88a0c875e085ab7f8aeac55c28  Mirror actor state and member desugaring
b0cb8bc7267ac2b240fd5b547badc40d9ebd0cfc  Mirror range specifications and evaluation witnesses with bounded elision laws
18f149c30e47ec7c4f129ed9614e8b487dbee00f  Mirror kernel reachability and profile diagnostics
9f87479891c46ccb6d80d8db20d4b1f70fc679d6  Match spawn lookup order and expose value move and heap predicates
9535adc4ab0dc02097cc23380314477b6b9b5c24  Expose Core map metadata, hint erasure and expression outlining entry points
4dad6a80fe4473e6bc28db8f30d3b269febb04a6  Index effect propagation and validation by first function occurrence
```
