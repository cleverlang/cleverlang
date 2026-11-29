# clever-nat-tv

A standalone Lean 4.34 translation validator for scalar NatIR SSA. The checker compares two
compiled functions. When it accepts, Lean proves equality of their return values, faults, and
observable byte memory for every input and block-fuel bound.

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

The build uses Lean's bundled libraries and the checked-in diagnostic dumps. The audit also
uses ripgrep. With the sibling `cleverlang` and `clever-nat` checkouts and the existing
`clever-nat` binary, run `python3 scripts/capture.py` to regenerate the function sections in a
temporary directory and compare them byte-for-byte with the fixtures.

## What the checker covers

- Scalar `i1`, `i8`, `i16`, `i32`, and `i64`. Arithmetic wraps at the result width.
  The model includes add, subtract, multiply, high-half multiply, signed and unsigned
  division and remainder, bitwise operations, shifts, rotates, integer comparisons,
  unsigned min/max, byte swap, select, copy, and integer extensions and truncation.
- Unconditional and conditional branches, simultaneous phi selection from the actual
  predecessor, tuple returns, and explicit traps. The proof covers cyclic CFGs by
  induction on block fuel. It compares the memory state even on a trap or fuel exhaustion.
- Bounds-checked little-endian loads and stores in flat byte memory. Global and slot base
  addresses and the initial memory are shared inputs to the two functions.
- Block-local symbolic substitution handles dead pure definitions, copies, and duplicated
  pure expressions. The checker folds constant arithmetic, comparisons, casts, and selects,
  removes constant-false guards, and normalizes selected algebraic forms. A bitvector lemma
  justifies multiplication by a power of two versus a left shift.

Acceptance requires matching normalized blocks, phi edges, cross-block values, and effect
order. The checker is incomplete for arbitrary bitvector identities, CFG restructuring,
load forwarding, alias-based rewrites, and other memory transformations. Calls, syscalls,
floating point, vectors, pre-SSA variables, global initialization, stack layout, and native
code generation are outside the model. Out-of-range shifts and exceptional divisions are
modeled as an undefined-arithmetic fault. NatIR leaves their target behavior unspecified.

`NatIR.Dump.parseFunction` reads a single function from the compiler's diagnostic `ir --opt`
output and interns its SSA names. It checks operand widths, definitions, block targets, and
phi predecessor lists. SSA dominance is a property of the verified compiler dumps. The
fixture elaborator loads the dump into Lean constructors, and the kernel checks the
validation witness on those constructors. [Pass deltas, provenance, and axiom audit](RECEIPTS.md)
