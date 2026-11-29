# Validation receipts

Each pair below is the complete diagnostic dump of one function emitted by the existing
`clever-nat ir --opt --verify` driver. Line counts include the function header, labels, and
closing brace. The `-O0` dumps are already in SSA after mem2reg, phi simplification, and DCE.

| Kernel | Compiler flags before → after | Blocks | Lines before → after | Observed delta |
| --- | --- | ---: | ---: | --- |
| `mix` | `-O0` → `-O1 --passes 7` | 1 | 18 → 12 | Folds `2 + 6`, replaces multiply by eight with a shift, merges repeated XOR, drops add-zero and dead definitions |
| `signedShift` | `-O0` → `-O1 --passes 7` | 4 | 33 → 26 | Removes two constant-false shift checks and shares the shift constant. Preserves signed comparison, arithmetic shifts, branches, and phi |
| ChaCha20 `qrs2` | `-O0` → `-O1 --passes 7` | 1 | 44 → 40 | Merges four duplicate rotation constants. Checks all eight results from two scalar quarter-rounds |
| SHA-256 benchmark `compress` | `-O0` → `-O1 --passes 2` | 13 | 521 → 522 | Replaces 33 multiplies with shifts across the message schedule, round loop, and state update |
| SHA-256 portable `compress` | `-O2 --passes 64` → `-O2 --passes 66` | 102 | 1000 → 1002 | Replaces 48 multiplies with shifts in the full inlined compression function |

Mask `7` enables SCCP, simplify, and GVN. Mask `2` enables simplify. The portable SHA-256
baseline and candidate both enable inlining via bit `64`. The candidate also enables simplify.
Phi simplification and DCE execute in both pipelines. The receipts certify the resulting pairs
as a whole. Compiler changes before the baseline, including mem2reg and the shared inlining
setup for portable SHA-256, are outside those claims. Copy elimination is a supported symbolic
rule. These dumps contain no explicit `copy` opcode.

## Source provenance

- `cleverlang` checkout `d3da3508d48b6bd44d9d6986a64ea0e2e7914a6e`
  supplied `lib/crypto/chacha20poly1305.clvr` and `lib/crypto/sha256.clvr`.
  The extractor erases the `Secret` type wrappers and adds an empty `main` to each standalone
  compilation unit. It moves the ChaCha return annotation onto the parameter line and omits the
  SHA round helper's source-level contract and proof block. The SHA fixture includes the
  64 constants, schedule, all 64 rounds, and final chaining-state update.
- `clever-nat` checkout `453d7beff7b4f863e6d70cc6650c116fa1fadde6`
  supplied the unmodified `bench/kernels/sha256.clvr` benchmark and the diagnostic implementation
  inspected in `src/ir.clvr`, `src/main.clvr`, and `src/compile.clvr`.
- Existing `out/nat-core` SHA-256
  `31943726bf9d77c3cfa2ab0c7cb903d3bc20ef24a380e7273983f12f3052687b`.
  `rt/natrt.clvr` SHA-256
  `9ea8c5717f0cec0ae863166b1c8bb1839c63776d96b1fb9a7a7963556cf61fca`.
- The two arithmetic functions are from this project's `fixtures/arithmetic.clvr`.

The proofs refer to the parsed scalar SSA. The capture script and dump elaborator connect
compiler output to the Lean terms. Diagnostic dumps carry global and slot identities, while the
semantic theorem quantifies over the shared address bindings and memory contents. The frontend,
crypto specifications, object layout, and the native backend are outside the theorem.

## Kernel audit

The fixture witnesses use `decide +kernel`. The symbolic rewrite rules are justified with Lean's
bitvector lemmas and the interpreter proof. The audit prints the transitive axiom set for the
soundness theorems and each real-pair theorem, and checks all NatIR declarations against an
allowlist of standard Lean axioms.

| Theorems | Axioms from `#print axioms` |
| --- | --- |
| `validate_sound`, `validate_dumps_sound`, all five real-pair theorems | `propext`, `Classical.choice`, `Quot.sound` |
| `Expr.eval_subst`, `Code.run_symbolize`, `Function.run_symbolic` | `propext`, `Classical.choice`, `Quot.sound` |
| `SymExpr.eval_lift` | `propext`, `Quot.sound` |
| `runCFG_map` | `propext` |

Verified with Lean 4.34.0, commit `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b`.
