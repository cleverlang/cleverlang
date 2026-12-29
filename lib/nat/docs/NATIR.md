# NatIR — the typed SSA IR of clever-nat

NatIR is a typed SSA IR in the style of QBE / Cranelift, kept in one arena record (`M`,
`src/ir.clvr`, structure-of-arrays, every entity a `U32` id). An instruction id is also the
SSA value it defines. Text form (printed by `clever-nat ir FILE.clvr [--opt] [--all]`; the exact, parseable interchange
format read by `clever-nat compile-ir` and written by `clever-nat emit-ir` is docs/NATIR_FORMAT.md):

```
fun @sumU32(i64): i32 {
  b5:
    %41 = param i64 #0
    %47 = load i64 #8 %41          ; buffer length (header field)
    br b6
  b6:
    %988 = phi i64 [b5: %45], [b7: %74]
    %53 = icmp i1 ult %988, %47
    cbr %53, b7, b9
  ...
}
```

## Types

| type | meaning |
|---|---|
| `i1` | Bool (0 / 1) |
| `i8 i16 i32 i64` | integers; signedness lives in operations (`sdiv`, `ashr`, `icmp slt`...) |
| `f32 f64` | IEEE-754 binary32 / binary64 |
| `v16i8 v8i16 v4i32 v2i64 v4f32 v2f64` | 128-bit vectors (NEON / SSE2) |

Pointers are `i64`. Values narrower than 64 bits are kept zero-extended in registers (backend
invariant); arithmetic on `iN` wraps modulo 2^N.

## Operations

| group | ops |
|---|---|
| constants / params | `const` (imm; floats as IEEE bits), `param #k` |
| integer | `add sub mul udiv sdiv urem srem and or xor shl lshr ashr rotl rotr umulh smulh clz ctz popcnt bswap umin umax` |
| carry | `adc a b c` / `adco a b c` (low word / carry out of a+b+c), `sbc` / `sbco` (borrow chains) |
| compare / select | `icmp cc`, `fcmp cc` (cc: eq ne ult ule ugt uge slt sle sgt sge), `select c a b` |
| conversions | `zext sext trunc fpext fptrunc uitofp sitofp fptoui fptosi bitcast` |
| float | `fadd fsub fmul fdiv fneg fsqrt fma fmin fmax fabs` |
| memory | `load T addr #off`, `store v addr #off`, `gaddr #g` (global), `slotaddr #s` (stack slot) |
| pre-SSA variables | `vget #v`, `vset v #v` (removed by mem2reg) |
| calls | `call @f args...`, `calli %fn, args...` (indirect), `faddr @f` (function address), `res2 #k %call` (result register k), `syscall #n args...` |
| control | `br b`, `cbr c b1 b2`, `ret [a [b]]`, `trap #code`, `trapif c #code`, `phi [b: v]...` |
| vectors | lane-wise integer / float ops on vector types, `splat`, `extract #lane`, `insert #lane`, `redadd`, `redxor`, `vcmpeq vcmgt vcmhi vbsl vtbl1 vbitmask` |

Checked Clever arithmetic is lowered to explicit operations plus `trapif` (e.g. `a + b` on
`U32` = `add i32` then `trapif (icmp ult sum a), overflow`). Trap codes: 1 overflow, 2 division
by zero, 3 shift amount, 4 index out of bounds, 5 unreachable, 6 unwrap, 8 precondition.

## Alias model (what makes the optimizer Clever-specific)

Clever's second-class borrows mean: a `&mut` parameter never aliases any other parameter; a
buffer's elements never overlap its header; stack slots and globals are distinct objects;
the runtime allocators return fresh objects. `M.mayAlias` (`src/opt_loop.clvr`) answers "no"
for addresses whose roots are provably distinct objects. This is what lets LICM hoist buffer
headers and lets the vectorizer prove `out[i] = a[i] * k + b[i]` independent — the job
`restrict` does (by programmer promise) in C, here guaranteed by the type system.

## Pipeline (`src/compile.clvr`)

```
.clvr --(src/fe_*.clvr: lexer, single-pass lowering)--> NatIR with vget/vset
  mem2reg (dominators: Semi-NCA; Cytron phi placement)
  -O1+: SCCP, simplify + strength reduction (magic-number udiv), GVN/CSE, DCE,
        CFG simplification, if-conversion, dominating-fact check elimination
  -O2:  inlining (cost model; callees first, in parallel waves) -> SROA -> loops: preheaders, LICM (noalias-aware),
        bounds-check elimination (canonical IVs) -> complete unrolling of small loops
        -> loop vectorizer (VF x UF interleaved, reductions) -> SLP vectorizer
backend (per target): critical-edge splitting, RPO layout, instruction selection to MIR,
  MIR dead-definition elimination, Chaitin-Briggs graph coloring (Briggs/George coalescing),
  frame layout + encoding through the proven encoders (lib/isa/src/*.clvr),
  image writer: Mach-O executable with its own ad-hoc code signature (arm64) or a static
  ELF64 executable (Linux ARM64 or x86-64). No assembler, no linker, no codesign, no clang.
```
