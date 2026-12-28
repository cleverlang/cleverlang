# NatIR to Wasm32

This standalone Clever package depends on the parent `nat` package. From
the repository root, use the existing Clever executable and Node 24.

```sh
node lib/nat/tests/wasm/run.mjs
lib/nat/tests/wasm/.work/clever-nat-wasm lib/nat/tests/wasm/control.natir -o lib/nat/tests/wasm/.work/example.wasm
```

The runner builds the CLI, validates and instantiates the binaries in V8,
checks results and prints timings. Pass `--reuse` to use the last CLI.
To build the CLI separately, run
`.lake/build/bin/clever c lib/nat/src/wasm/main.clvr --exe -o clever-nat-wasm`.
The CLI prints three integers on success, giving parse and SSA time in ns,
emission time in ns, and output bytes. File I/O is outside the timers. The
first integer includes the optimizer.

```js
import { readFileSync } from 'node:fs'
const bytes = readFileSync('lib/nat/tests/wasm/.work/example.wasm')
const { instance } = await WebAssembly.instantiate(bytes)
console.log(instance.exports.fib(12n)) // 144n
```

`bench.mjs` compares size and speed with the LLVM and `--direct` routes on
12 programs. It also checks that all routes return the same bytes:

```sh
node lib/nat/tests/wasm/run.mjs
node lib/nat/tests/wasm/bench.mjs --build
```

## Pipeline

1. `wasmOptimize` (`wasm_opt.clvr`) drops what no export reaches, folds
   identical functions and runs the parent's scalar and loop passes. It
   expands small constant memory calls and copies tiny leaf functions into
   loops. Division by a constant stays a division because V8 has its own
   strength reduction. Last, `wasmVectors` (`wasm_vec.clvr`) turns vector
   constants into `v128.const`, and table lookups with constant indices and
   rotations by half a lane into `i8x16.shuffle`.
2. `wLayout` (`wasm_emit.clvr`) places reachable globals and used stack
   slots. Global addresses do not depend on reachability. Data segments
   leave out long runs of zeros. Leaf functions address their frame below
   the stack pointer without moving it.
3. `wPlace` (`wasm_locals.clvr`) decides for every value: leave it on the
   operand stack, compute it again, `local.tee` it at its first use, or give
   it a local. Locals are shared by values that are not live together.
4. `wFunction` (`wasm_struct.clvr`) nests blocks and loops. Only irreducible
   graphs use a `br_table` dispatcher.

## Contract

* `wasmParse` accepts [NatIR text](../../docs/NATIR_FORMAT.md) into a
  fresh `M`, promotes variables, removes unreachable blocks and verifies SSA.
  `wasmEmit(m, errors)` also accepts a prepared SSA module directly. Check
  the errors buffer before using the returned bytes.
* Mark functions `export` explicitly. There is no automatic process entry.
  Subword values use i32 with zeroed high bits. Pointers stay i64 until
  address checks at memory and table operations. Function addresses are
  nonzero table indices. JavaScript passes i64 values as BigInt. Use scalar
  wrappers for v128 values at the JavaScript boundary.
* An address of 4 GiB or more traps. One check of a pointer serves all the
  accesses that it dominates. Offsets up to 1024 go into the instruction,
  where Wasm does not wrap them.
* Results follow `ret` order. Projections use NatIR's separate integer and
  float/vector register indices. The shared text parser retains only the
  first header result. Definitions recover tuples from their returns. Use
  scalar or void imports. Computed indirect tuple calls need projections
  identifying one result layout among address-taken functions. A direct
  `faddr` operand supplies that layout even without projections.
* Referenced external declarations become `env` imports. Raw system calls
  use `env.syscall_N` with the decimal call number. Supply single-rounding
  `env.fmaf` or `env.fma` for explicit fused multiply-add, including SIMD
  lanes. No host runtime is needed for ordinary arithmetic and memory.
* Declaring `__rt_alloc(i64): i64`, `__wasm_memory_size(): i32` or
  `__wasm_memory_grow(i32): i32` selects built-in implementations. The
  allocator grows memory on demand and never frees. Fresh pages are zeroed.
  Static data starts at 1024. Read-only data relies on producer discipline.
  The private stack pointer grows down within a reserved area of at least
  4 MiB when slots exist. The heap grows up. Memory is exported as `memory`
  with underscores appended on name collisions. Atomics require shared
  memory and Wasm threads.
* Traps terminate the current invocation. As with native NatIR traps,
  discard the instance after a trap because shadow frames unwind on normal
  returns only. The backend assumes well-typed NatIR and engine limits
  apply to module size, nesting and local counts.
