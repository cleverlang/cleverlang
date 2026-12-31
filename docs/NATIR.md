# Direct native compilation with NatIR

In **CleverLang 0.5**, **NatIR (`lib/nat`)** is built directly into the unified self-hosted `bin/clever` binary (`clever build`, `clever exe`, `clever c --exe`, `clever run --native`, `clever wasm --nat`) and is also reachable from the Lean CLI via `clever c --natir --exe`. The executable path needs **no LLVM, no C toolchain, no assembler, no external linker, no system C library, and no external signing tool**.

Highlights in 0.5.0 (NatIR v6 Universal-Crown):
- **Runtime speed:** `0.82×` (`-O2`) and `0.81×` (`-O3`) geometric mean vs LLVM across the 23-program benchmark suite (18–19% faster than LLVM), with 43% smaller binaries (`9.7 MB` vs `17 MB` on the compiler itself).
- **Compile speed:** Self-compiles the entire `~172K LOC` / `9,339`-function compiler in **`1.99 s`** (`--dev`) / **`3.10 s`** (`-O2`), **`36.2 ms`** on 1-line edits (`--page-patch`), and **`1.60 ms`** unchanged — with exact Stage 2 == Stage 3 byte-identical fixpoints on macOS ARM64, Linux x86-64, and Linux ARM64.
- **Full native runtime:** Multi-core threads (`par for`, `spawn`, `Locked`, `Atomic`, `Channel`), `Net` (TCP, Unix sockets, DNS), `Fs`, `Clock`, `Rng`, `Proc`, `--sandbox` (Seatbelt / Landlock+seccomp), ARMv8.4 `DIT`, and secret stack zeroization.
- **Weave verification:** 0 failures across 13,581 functions on ARM64 & x86-64, backed by 169 formally proven ISA decoder laws.

Quick examples:

```sh
clever exe tests/io/hello.clvr -o hello                          # zero-LLVM host binary (-O2)
clever exe tests/io/hello.clvr --dev --cache .cache --page-patch -o hello
clever exe tests/io/hello.clvr --platform linux-x86_64 -o hello-x64   # static x86-64 ELF
clever exe tests/io/hello.clvr --platform linux-arm64 -o hello-arm64  # static ARM64 ELF
clever c tests/cases/adt_boundary.clvr --natir -o library.natir       # inspect text NatIR (via Lean CLI)
```

For standalone Lean CLI usage (`CLEVER_ENGINE=lean clever c --natir --exe`), `clever` builds `nat-core` on first use and keeps it in the build cache:

```sh
lake build clever
export CLEVER="$PWD/.lake/build/bin/clever"
"$CLEVER" c tests/cleverlibc/hello_args.clvr --natir --exe --keep-natir -o hello
RACE_VALUE=bridge ./hello world    # prints world and bridge, exits 17
"$CLEVER" c tests/cleverlibc/hello_args.clvr --backend natir --exe --platform linux-arm64 -o hello-linux
```

`CLEVER_NAT` names another `clever-nat` to run, and `NAT_CORE` another `nat-core`; otherwise the CLI takes
`lib/nat/out/nat-core` if you built it there, else the one in the build cache. `lib/nat`'s runtime is
compiled once per target and level and kept in `NAT_RT_CACHE` (default `~/.cache/clever-nat`). A program linked with it
holds the whole runtime; with `NAT_RT_CACHE=` (empty) the runtime is compiled with the program, which takes
longer and gives a smaller executable.

`--dev` leaves all optimization to `lib/nat` at its fast level (`-O1`), `--release` (the default) runs
the Flow optimizer and `-O2`, and `--no-opt` optimizes nothing. The targets are `darwin-arm64`, `linux-arm64` and
`linux-x86_64`. The default is the host. Use `--target` to select a machine
for text output. Without `--exe`, a source without an Io entry emits its
exported functions and their dependencies. With `--keep-natir` the intermediate
file is OUT.natir. Otherwise the CLI removes it on both success and failure.

I/O errors (SPEC-v3 §4.4) are not reported on this route yet: its runtime belongs to
clever-nat. A program that asks for them (`Out.error`, also through the std writers over `Out`)
is refused with `unsupported host import clever_io_out_error`. `In.error` always answers 0 here,
and an error nobody looked at stays silent.

## Lowering

The emitter uses immutable SSA names and reserves NatIR variables for Flow
slots. Block labels denote continuations and loop labels denote headers.
Counted loops use the less-than comparison on the body edge. Fixed address
offsets stay on loads and stores. Bounds checks use trap code 4. Branches for
Flow assumptions preserve their dominating facts. Functions with Flow
`aliased` parameters use `mayalias` and other functions keep the backend's
borrow guarantees.

Flow's 128-bit limb legalization, vector scalarizer and primitive expansions
cover operations outside the target instruction set. Supported SIMD operations
and carry chains remain native. Large return tuples use caller storage when
they exceed the common result register budget. Floats cross between integer
bit patterns and FP registers at the operation boundary. The runtime implements
Flow heap charges, nested arenas and IO separately from the standalone
frontend's buffer layout. See clever-nat's docs/NATIR_FORMAT.md for the ABI.

The current host adapter covers standard stream reads and writes, arguments,
environment lookup and clocks. Reachable unimplemented imports fail compilation.
Parallel ranges use the sequential thunk convention. This route does not
provide C FFI linking, sandbox installation, debug info, incremental C builds,
DIT or the C backend's secret stack erasure. Functional tests of secret
operations do not establish constant-time behavior.

## x86-64

**CPU level.** `--cpu=x86-64|v3|native` (also `--cpu v3`) belongs to `exe --backend=nat --platform linux-x86_64`.
Without it an image has none of BMI1's and BMI2's VEX-coded instructions. `--cpu=v3` is x86-64-v3 (Haswell, Zen and
later): `andn`, `rorx`, `shlx`, `shrx`, `sarx` and `mulx`, in the runtime as well. Such an image does not test the CPU
it starts on: on an older one it dies of an illegal instruction. `--cpu=native` reads `/proc/cpuinfo` of the Linux
x86-64 machine it runs on and takes v3 when all of its features are there. The level is part of every cache key.
The register forms have laws about their fields in `lib/isa/src/x64.clvr` (`xAndnRR`, `xShxRR`, `xRorxRRI`,
`xMulx64RR`); `andn` and `rorx` of a stack slot are only compared with an independent assembler's bytes, by the encoder
self-test.

**Registers across calls.** As on arm64, functions are compiled callees first, and a caller keeps values in the
caller-saved registers that its callee turned out not to write: `rax rcx rdx rsi rdi r8..r11`, and `xmm8..xmm15` in
pairs. The keep set of each call is in the tables that Weave replays: a caller that relies on a register the callee
did not promise is rejected, and so is a function that writes one it promised.

**Long blocks** (`sched_x64.clvr`, `fit_x64.clvr`). With 15 registers, the rounds of a hash or cipher live on the
stack. A block of 32 instructions or more without calls is put into the order, of a few candidates, that a simulation
of the register file finds cheapest. A block of 40 or more then gets its loads and stores before allocation, giving up
the value whose next use is furthest away. What would write the flags between two links of a carry chain goes before
the chain, so that `add; adc; adc` stays in the flags.

## Differential harness

Pass `--exe --calls FILE` to build an indexed executable. Each nonblank line
contains a function and its arguments in the syntax of `clever run --calls`.
Execute the result with a zero-based row number. The harness packs the arguments,
calls the generated function, and prints the result and mutated arguments.
Traps exit 3. A fresh process per row isolates mutations and traps. The harness
can also pass a `raw:[...]` byte image of a plain exported record or enum to
exercise Flow's boundary validation. It rejects raw heap handles.

```sh
python3 tests/natir/smoke.py
python3 tests/natir/diff.py darwin-arm64
python3 tests/natir/diff.py linux-arm64
python3 tests/natir/diff.py linux-x86_64
python3 tests/natir/score.py > score.jsonl
```

Linux execution uses Docker and Alpine 3.20. The differential runner includes
.native.expect calls. For directives specifying a ULP tolerance it obtains the
interpreter's actual result and still compares bytes. The benchmark runs on
macOS and checks all three targets against the same source compiled with
clang. It also checks the seven handwritten C twins. The JSON includes each
sample and the medians in milliseconds.

## ARM64 JIT

Build from the compiler root on Apple Silicon or Linux ARM64. The bootstrap
requires the paired backend sources, clang, xxd and Lean. Run it again after
changes to the backend, runtime or host. The ordinary Lake build also works
without a paired checkout and reports how to enable the JIT on first use.

```sh
sh tools/build-natir-jit.sh "$NAT"
RACE_VALUE=bridge "$CLEVER" run --jit tests/cleverlibc/hello_args.clvr -- world
"$CLEVER" run --jit tests/heap/arena/exe.clvr --jit-bench 11
python3 tests/natir/jit_smoke.py
python3 tests/natir/diff.py darwin-arm64 --jit
```

The bootstrap statically links the Clever compiler library and embeds its
runtime source. At run time the CLI passes the emitted IR directly through
the Lean FFI. The host relocates into staging bytes using final addresses,
installs the code and pool, flushes the instruction cache and calls
`__nat_start`. The JIT runs trusted programs with process privileges. It has
no subprocess isolation. Each code/pool and data reservation is 64 MiB.
The host rejects a pair outside AArch64 ADRP reach.

`--jit-bench N` lowers the source once, then compiles, relocates, installs
and executes N fresh images, stopping on a nonzero return. Standard streams
are shared across iterations. Timing records go to stderr. The total starts
before mapping and ends after the program returns and its heap is reclaimed.
It excludes source lowering and final image disposal. For whole-command
comparisons use `run --jit`, `run --natir` and `run --clang`. Plain `run`
continues to select the interpreter.

`--jit --calls FILE --jit-all` compiles one indexed harness per source.
The runner resets writable globals and frees heap mappings between rows,
including after traps. Each row emits its output followed by a NUL byte,
decimal exit status and another NUL. The differential driver compares the
complete framed stream directly with AOT before checking the fixture.

For eligible counted buffer loops the emitter checks uniqueness once on
the nonempty path. A single scalar payload store cannot change the handle
or length. The preheader checks a full range by subtraction to avoid wrap.
Unsupported control flow, alias exceptions and other mutations keep the
original checks. Keeping reserve out of line preserves caller alias facts.

To reproduce the paired benchmark, save the previous CLI, backend core and
runtime as `before`, `nat-before` and `rt-before.clvr` in a baseline directory.
Set `CLEVER_NAT` as above and run
`python3 tests/natir/jit_score.py /path/to/native-lab /path/to/baseline`.
