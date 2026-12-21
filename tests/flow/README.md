# Native Flow checks

Build stage one with `./build0.sh`. With Lean 4.34 on PATH, run
`python3 tests/flow/compare.py`. The test accepts `--ref`, `--libs`, `--core`
and repeated `--target` options. It links a test-only oracle against the
reference build. It keeps manifests, rejection logs and paired outputs in
a fresh directory below `out/`. It checks every emitted pair using `cmp`.
The case suite includes deliberately rejected programs. The executable
test also allows the reference rejection of `runtime_gaps.clvr` for
`clever_net_trap_signals`. A missing positive fixture fails the run.

`bin/cleverc flow-roundtrip INPUT.flow -o OUTPUT.flow` decodes and rebuilds
the input. `bin/cleverc flow-llvm INPUT.flow -o OUTPUT.ll` accepts a module
or executable bundle. `bin/cleverc exe INPUT.flow -o PROGRAM` and `build`
use the executable bundle and LLVM tools. Use `--backend c` before the
command to select the existing C driver.

## Wire format

Clever 0.4.0 defines a binary codec for a single function. The round-trip
command also accepts a bare `Serial.encodeFunc id` payload. Primitive text
is opaque in that mode. Module encodings below are local test and
interchange formats. The Lean definitions are in `Golden.lean`.

* `CF04` is followed by the target triple, a sorted string list of the
  primitive table keys, imports, data, sites, limits, secret function
  names and functions, in module order. The dialect is the exact-width
  native target (8-byte pointers). Each function consists of unmodified
  `Serial.encodeFuncInto id primText` bytes followed by its secret parameter
  IDs, which the reference function codec omits. Site numbers are module
  indices. Names and strings use UTF-8 byte counts.
* Imports contain name, module, parameter and result types, optional
  fixed argument count and signedness list. Data contains name, byte
  vector and alignment. Sites contain line, column, text, reason byte
  and inline chain. Limits contain heap, stack and optional abstract stack.
* `CX04` is followed by two length-prefixed CF04 byte vectors (application
  then system), the single-worker flag, an optional pair of sandbox flags
  for filesystem and network, a list of (global name, size, alignment)
  and a list of capability byte vectors. All lists, options, booleans and
  natural numbers use the reference Serial conventions.

The reader targets compiler-produced Flow. It checks framing, UTF-8, tags,
widths, primitive table membership and EOF. It assumes well-typed bodies,
validated tail calls, legal primitive signatures and valid local references.
It uses 64-bit counts and indices, 128-bit immediates, bounds and switch
keys, and a nesting budget of 512. It does not implement arbitrary-precision
Lean naturals or act as a verifier for untrusted IR.
