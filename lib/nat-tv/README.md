# clever-nat-tv

A standalone Lean 4.34 translation validator for scalar NatIR SSA, with a register-only
ARM64 machine-code validator. The main NatIR theorem compares final return values, faults, and
byte memory for all inputs, allowing the two functions to take different numbers of
internal CFG steps.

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
reproduce the NatIR function sections and raw ARM64 byte ranges. The script extracts the
bytes directly from the compiled Mach-O `__TEXT,__text` section. Add
`--include-disassembly` to also reproduce the historical LLVM instruction listings.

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

## ARM64 machine-code validation

`ARM64/Decode.lean` groups the raw little-endian bytes into A64 words and decodes the
instruction fields in Lean. The supported forms are non-flag-setting `ADD` and `SUB`
(immediate and shifted register), `AND`, `ORR`, and `EOR` (logical immediate and shifted
register), `EXTR` and the `ROR` alias, the immediate and register forms of `LSL`, `LSR`,
and `ROR`, `MOVZ`, `MOVN`, `MOVK`, and `RET X30`. Both `W` and `X` forms are
modeled. A `W` write zeroes the upper half of the corresponding `X` register.
[Arm A64 encoding reference](https://support.arm.com/documentation/ddi0602/2023-12/Index-by-Encoding)

`validate_arm64_bytes_sound` proves the decoded leaf agrees with the optimized NatIR.
`natir_pre_to_arm64_bytes_sound` composes that proof with `validate_sound` and equates
the original NatIR's terminal observations with execution of the exact byte sequence.
The three kernel-checked examples are the paired ChaCha20 quarter-rounds, the arithmetic
kernel, and SHA-256 `smallSigma1`.

The leaf model uses the compiler's internal integer calling convention with arguments in
`x0..x7`, results in `x0..x15`, and arbitrary incoming scratch registers. It covers
register-only code with a final return. Stack-pointer operands, flags, other control flow,
memory instructions, linking, and platform execution are outside its scope. The compiler
map and capture script establish where the bytes came from. The byte proofs start with
those exact bytes and run the Lean decoder without disassembler input.
[Pass deltas, provenance, and proof audit](RECEIPTS.md)

Released under the MIT license. [LICENSE](LICENSE)
