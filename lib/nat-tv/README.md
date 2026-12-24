# clever-nat-tv

A standalone Lean 4.34 translation validator for scalar NatIR SSA and machine-code slices
from ARM64 Mach-O and x86-64 ELF64. The NatIR theorem compares final return values,
faults, and byte memory for all inputs, allowing different numbers of internal CFG steps.
Three kernels have end-to-end proofs from the same unoptimized NatIR to both architectures.
Two additional kernels exercise ARM64 branching and looping.

```lean
theorem validate_sound {pre post : Function}
    (accepted : validate pre post = true) : SemEquiv pre post
```

## Build and reproduce

```sh
export PATH="$PATH:$HOME/.elan/toolchains/leanprover--lean4---v4.34.0/bin"
lake build
./scripts/check.sh
```

The build uses Lean's bundled libraries and the checked-in captures. The audit additionally
uses ripgrep. Run `python3 scripts/capture.py` with the sibling compiler and app checkouts to
reproduce 17 NatIR pairs and eight raw machine-code slices. The capture reads Mach-O
`__TEXT,__text` and ELF64 `.text` directly. Add `--include-disassembly` to also reproduce
the historical LLVM instruction listings.

## NatIR validation

- The block checker proves `PrefixEquiv`, including identical results, faults, and memory
  at every block-fuel bound. It supports cyclic CFGs and ordered, bounds-checked
  little-endian loads and stores when the normalized blocks match.
- Path replay carries symbolic values across blocks and selects phi inputs using the actual
  edge. It discharges cross-block CSE, copy and constant propagation, constant-branch
  folding, jump threading, and dead-block elimination by comparing the resulting symbolic
  return and fault trees. The same method checks pure LICM when every symbolic path
  terminates within the replay budget. The default is the greater of 64 and the block count
  plus one. `validateFlowAt` accepts caller-supplied budgets with the same soundness guarantee.
- Both modes cover scalar `i1`, `i8`, `i16`, `i32`, and `i64`, including wrapping arithmetic,
  high-half multiply, signed and unsigned division and remainder, bitwise operations,
  shifts, rotates, comparisons, byte swap, unsigned min/max, integer width changes,
  select, copy, branches, tuple returns, and traps. Invalid shifts and divisions are
  modeled as undefined-arithmetic faults.

Replay accepts memory-free paths and proves termination when it succeeds. LICM across
symbolically unbounded loops, alias-based rewrites, and CFG changes involving ordered
memory effects are outside replay's coverage. The language model treats global and slot
base addresses and initial bytes as shared inputs. Calls, syscalls, pre-SSA variables,
floating point, SIMD, global initialization, and stack layout are outside the model.
Diagnostic dump parsing checks widths, definitions, branch targets, and phi predecessor
lists. SSA dominance comes from the compiler's verified input.

## Machine-code validation

`natir_pre_to_arm64_bytes_sound` and `natir_pre_to_x64_bytes_sound` compose the optimizer
and byte-checking proofs. Each target's build produces the same checked `-O0` and optimized
NatIR for ChaCha20 `qrs2`, arithmetic `mix`, and SHA-256 `smallSigma1`. Lean checks both
architectures against the common source of each pair.

### ARM64

The decoder reads little-endian A64 words and covers the scalar `W` and `X` forms of
`ADD`, `SUB`, `AND`, `ORR`, `EOR`, `EXTR` and `ROR`, `LSL`, `LSR`, wide moves, and
`RET X30`. The control model adds `CMP`, `B`, comparison-based `B.cond`, and
`CBZ`/`CBNZ`. Signed PC-relative destinations stay inside the byte slice. The terminating
path checker proves the compiled four-iteration `invariantLoop` and Redis's ASCII
`lower` routine preserve the original NatIR observations.
[Arm A64 encoding reference](https://support.arm.com/documentation/ddi0602/2023-12/Index-by-Encoding)

### x86-64

The variable-length decoder covers an optional REX prefix, register and immediate
`MOV`, `ADD`, `SUB`, `XOR`, `OR`, `AND`, `SHL`, `SHR`, `ROL`, `ROR`, address-only
`LEA` with ModR/M and SIB, and near `RET`. A 32-bit register write clears the upper
half. The ChaCha20 function also uses `PUSH`/`POP`, frame-pointer setup, and 64-bit
private stack loads and stores. The checker tracks aligned slots within a 4 KiB
frame below the entry RSP, verifies RSP restoration before return, and compares the
callee-saved registers against their entry values. The ABI is the compiler's internal
SysV-derived convention, including its `r10`/`r11` argument extension and multi-register
tuple returns. [Intel instruction-set reference](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html)

### Machine-state step semantics

`NatIR/Arm64Machine.lean` and `NatIR/X64.lean` define executable machines over general
registers, the stack pointer, the program counter, condition flags, and byte memory. `step`
fetches from that memory, decodes, and executes. For every modeled instruction and state:

- `decode_encode` recovers the instruction from its encoding. The ARM64 statement assumes
  `Instr.Valid`, which excludes reserved W-form fields and duplicate shift aliases. The x86-64
  statement allows arbitrary following bytes.
- `step_sound` equates execution with the NatIR code from `Instr.code`, including registers,
  flags, the next program counter, memory, and faults. `step_decoded_sound` states this for
  whatever `step` fetches.
- `condition_sound` and `compare_branch_sound` relate flags after `CMP` to all ten NatIR
  comparisons.

ARM64 covers shifted-register and immediate `ADD`/`SUB` with optional flags, `AND`/`ORR`/`EOR`/
`ANDS`, variable and immediate shifts, `MADD`, wide moves, unsigned-offset `LDR`/`STR` of 1 to 8
bytes, `B`, `BL`, `B.cond`, `CBZ`/`CBNZ`, and `RET`. x86-64 covers 32- and 64-bit `MOV`,
`ADD`/`OR`/`AND`/`SUB`/`XOR`/`CMP`, `TEST`, two-operand `IMUL`, `SHL`/`SHR`/`SAR`, base plus
displacement loads and stores, `PUSH`/`POP`, `Jcc`, `JMP`, `CALL`, and `RET`.
`NatIR/MachineConformance.lean` checks both decoders against Clang-assembled code.

`Arm64.Machine.prepend_sound` connects machine execution to the lowering used by the ARM64 byte
validator for shifted `ADD`/`SUB`, logical, variable-shift, and wide-move instructions. The byte
validators above keep their own decoders. Their agreement with `Machine.decode`, and the
corresponding connection for the x86-64 validator, are not proven. Alignment faults, page
permissions, PF, and AF are not modeled. OF after a nonzero x86-64 shift is treated as undefined.

The compiler map and container parser establish the provenance of each slice. Proofs
start from the exact bytes and use the Lean decoders. The x86-64 validator covers
straight-line functions with private stack traffic. ARM64 control replay covers
memory-free runs within its instruction budget. General application memory accesses,
calls, relocation, and executable loading are outside the native validators.
[Pass deltas, provenance, and proof audit](RECEIPTS.md)

Released under the MIT license. [LICENSE](LICENSE)
