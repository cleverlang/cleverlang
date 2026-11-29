# Validation receipts

## NatIR optimizer

There are 16 checked compiler pairs. Each fixture is a complete function from
`clever-nat ir --opt --verify`. Line counts include block labels and the function envelope.
The `-O0` baseline runs mem2reg, phi simplification, and DCE before printing the SSA.

| Kernel | Flags before → after | Lines before → after | Observed delta |
| --- | --- | ---: | --- |
| `mix` | `-O0` → `-O1 --passes 7` | 18 → 12 | Folds `2 + 6`, replaces multiply by eight with a shift, and merges repeated XOR |
| `signedShift` | `-O0` → `-O1 --passes 7` | 33 → 26 | Removes two constant-false shift checks and shares the shift constant across a signed branch and phi |
| ChaCha20 `qrs2` | `-O0` → `-O1 --passes 7` | 44 → 40 | Merges four rotation constants. Checks all eight results from the two quarter-rounds |
| SHA-256 benchmark `compress` | `-O0` → `-O1 --passes 2` | 521 → 522 | Replaces 33 multiplies with shifts across the message schedule, round loop, and state update |
| SHA-256 portable `compress` | `-O2 --passes 64` → `-O2 --passes 66` | 1000 → 1002 | Replaces 48 multiplies with shifts in the full post-inlining compression function |
| `domCse` | `-O0` → `-O1 --passes 4` | 19 → 17 | Reuses an entry-block XOR in both dominated arms |
| `constantBranch` | `-O0` → `-O1 --passes 9` | 20 → 7 | Folds a constant test, removes the untaken arm, and bypasses the join |
| `threaded` | `-O0` → `-O1 --passes 8` | 22 → 19 | Threads a short-circuit edge through the boolean phi branch |
| `invariantLoop` | `-O2 --passes 0` → `-O2 --passes 16` | 26 → 26 | Moves the XOR, mask, and constant definitions to the preheader of a four-trip loop |
| SQLite `stLen` | `-O0` → `-O1 --passes 9` | 58 → 44 | Threads a short-circuit edge and if-converts a return-value join |
| SQLite `maskN` | `-O0` → `-O1 --passes 7` | 16 → 15 | Shares a constant and replaces multiply by eight with a shift |
| SQLite `varintLen` | `-O0` → `-O1 --passes 8` | 86 → 80 | Eliminates forwarding blocks in the length decision tree |
| SQLite `vstep` | `-O0` → `-O1 --passes 9` | 14 → 11 | Removes a constant-false shift guard from the decoder step |
| SAT `heapLeft` | `-O0` → `-O1 --passes 2` | 9 → 9 | Replaces multiply by two with a shift in heap index arithmetic |
| SAT `binId` | `-O0` → `-O1 --passes 2` | 7 → 7 | Replaces multiply by two with a shift in binary proof encoding |
| Redis `lower` | `-O0` → `-O1 --passes 8` | 23 → 18 | Threads the ASCII range test and removes the intermediate boolean phi |

The masks use compiler bits `1` for SCCP, `2` for scalar simplify, `4` for GVN,
`8` for CFG simplification and if-conversion, `16` for LICM at `-O2`, and `64` for inlining
at `-O2`. These proofs certify entire before/after pairs. The portable SHA-256 comparison
shares inlining on both sides. The LICM comparison shares the baseline `-O2` pipeline with
only the LICM bit toggled. Its proof quantifies over both 64-bit inputs and replays all four
iterations, while the existing block checker still covers matching cyclic graphs with memory.
Copy propagation is modeled by symbolic substitution across edges and phi bindings. The
captured compiler pairs exercise that substitution without a standalone `copy` pass receipt.

## ARM64 lowering

| Function | Compiler build | Captured instructions | Proven outputs |
| --- | --- | ---: | --- |
| ChaCha20 `qrs2` | `build --target a64 -O1 --passes 7 --verify --map` | 25 | Eight 32-bit words in `w0..w7`, including right rotations implementing NatIR left rotations |
| `mix` | `build --target a64 -O1 --passes 7 --verify --map` | 6 | One 64-bit word in `x0` |

The capture changes the two declarations to export the leaves, checks that their optimized
diagnostic NatIR remains byte-identical to the proved candidate, and uses the compiler's map
to identify the corresponding Mach-O instruction ranges. Each fixture retains the absolute
instruction addresses and machine words beside the LLVM disassembly. The Lean theorem is over
the parsed instructions. The audit also checks rejection of a left-shift mutation and the
32-bit register write behavior after `MOVZ` and `MOVK`.

## Source provenance

- `cleverlang` at `d3da3508d48b6bd44d9d6986a64ea0e2e7914a6e` provided
  `lib/crypto/chacha20poly1305.clvr` and `lib/crypto/sha256.clvr`. Extraction erases `Secret`
  wrappers, places the ChaCha return annotation on the parameter line, omits the SHA round's
  source-level contract and proof block, and adds empty `main` functions. The portable SHA
  capture includes the constants, schedule, 64 rounds, and chaining-state update.
- `clever-nat` at `453d7beff7b4f863e6d70cc6650c116fa1fadde6` provided
  `bench/kernels/sha256.clvr`, the diagnostic format, and the backend driver.
  Existing `out/nat-core` SHA-256 is
  `31943726bf9d77c3cfa2ab0c7cb903d3bc20ef24a380e7273983f12f3052687b`.
  `rt/natrt.clvr` SHA-256 is
  `9ea8c5717f0cec0ae863166b1c8bb1839c63776d96b1fb9a7a7963556cf61fca`.
- `clever-sqlite` at `686a1b8c5cab19cb93c8d7b537cff5895257acc9` provided scalar
  functions from `src/core/serial.clvr` and `src/core/varint.clvr`.
  `clever-sat` at `72534d0255785a46d1e0218acfaa6d23b963fd9c` provided
  `sat/base.clvr`. `clever-redis` at `7bf5a4cf5f4d4b24ad7e64f09ad651c3068ac779`
  provided `src/core/glob.clvr`. The experiment recompiles the selected function bodies
  in standalone units with empty entry points.
- The arithmetic and pass-control functions are from this project's `fixtures/arithmetic.clvr`
  and `fixtures/control.clvr`. Source extraction and automated comparison are in
  `scripts/capture.py`.

## Kernel audit

Lean 4.34.0 commit `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b` checks the fixture witnesses
with `decide +kernel`. `scripts/check.sh` builds the package, searches the Lean sources for
unchecked proof markers, prints the transitive axiom sets, and checks the declared
dependencies of all 1,932 imported NatIR declarations.

| Printed declarations | Axioms |
| --- | --- |
| `validate_sound`, `validate_blocks_prefix`, `validate_flow_sound`, `validate_flow_at_sound`, `validate_dumps_sound`, `validate_arm64_sound`, all 18 fixture theorems, and the other printed simulation theorems | `propext`, `Classical.choice`, `Quot.sound` |
| `SymExpr.eval_lift` | `propext`, `Quot.sound` |
| `runCFG_map`, `runCFG_stable` | `propext` |

The AArch64 captures were regenerated with Apple LLVM 21.0.0.
