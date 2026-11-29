# clever-nat-tv

A standalone Lean 4.34 translation validator for scalar NatIR SSA, with a register-only
ARM64 lowering checker. The main NatIR theorem compares final return values, faults, and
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
reproduce the NatIR function sections and ARM64 instruction rows byte-for-byte. ARM64
capture uses the existing `clever-nat` binary and Apple's `xcrun llvm-objdump`.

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

## ARM64 lowering

`NatIR.Arm64.validate_arm64_sound` equates a one-block NatIR function with a straight-line
AArch64 leaf ending in `RET`, for all arguments and arbitrary incoming scratch registers.
The model covers `ADD`, `SUB`, `EOR`, `ORR`, `AND`, immediate `LSL`/`LSR`/`ROR`,
`MOV`, `MOVZ`, and `MOVK`. It models `W` writes clearing the upper half of `X` and
checks the compiler's internal integer result convention, including all eight
ChaCha20 results.

The lowering checker compares decoded instruction operands. Trusted capture tooling
extracts the function range and disassembles it. Binary decoding, relocation, flags,
stack accesses, calls, and control flow beyond the final return are outside this checker.
[Pass deltas, provenance, and proof audit](RECEIPTS.md)
