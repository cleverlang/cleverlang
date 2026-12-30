# Lean 4 checks

Run `proofs/check.sh` with Lean 4.34 on PATH and a built 0.4.0 reference
at `$CLEVER_ROOT` (default `../clvr-04-release`). The script combines the
Flow source files in bytewise filename order, removing package headers,
then runs the reference LeanModel exporter on the entire package. It
builds the unedited model in `out/proofs/` and checks `Equivalence.lean`
against both that model and the reference modules. The script prints the
axiom dependencies for each public theorem.

The widths, option flags, boolean and scalar type encodings, binary
mnemonics, comparison test, LLVM pointer and scalar types, selected vector
types, result shapes and runtime symbols are checked against reference
definitions. `leb64` and `leb128` quantify over all inputs and initial
buffers. Their specification is the two equations of unsigned LEB128 in
`leb`. Lean exposes `Serial.pushNat` as opaque, so there is no equality
theorem with that constant. The vector and operand encoding lemmas
use the same transparent specification for the natural number payload.

The model represents partial functions with opaque definitions. The
decoder, arbitrary aggregate results and prototypes, control flow, facts,
instruction selection, system modules and whole emitter are covered by
differential tests. No whole-backend theorem is asserted. See
`tests/flow/README.md` for the separate byte checks.
