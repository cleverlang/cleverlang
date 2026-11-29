# Validation receipts

## NatIR optimizer

There are 17 checked compiler pairs. Each fixture is a complete function from
`clever-nat ir --opt --verify`. Line counts include block labels and the function envelope.
The `-O0` baseline runs mem2reg, phi simplification, and DCE before printing the SSA.

| Kernel | Flags before → after | Lines before → after | Observed delta |
| --- | --- | ---: | --- |
| `mix` | `-O0` → `-O1 --passes 7` | 18 → 12 | Folds `2 + 6`, replaces multiply by eight with a shift, and merges repeated XOR |
| `signedShift` | `-O0` → `-O1 --passes 7` | 33 → 26 | Removes two constant-false shift checks and shares the shift constant across a signed branch and phi |
| ChaCha20 `qrs2` | `-O0` → `-O1 --passes 7` | 44 → 40 | Merges four rotation constants. Checks all eight results from the two quarter-rounds |
| SHA-256 benchmark `compress` | `-O0` → `-O1 --passes 2` | 521 → 522 | Replaces 33 multiplies with shifts across the message schedule, round loop, and state update |
| SHA-256 `smallSigma1` | `-O0` → `-O1 --passes 7` | 16 → 13 | Removes the constant-false shift guard from the SHA-256 schedule helper |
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

## ARM64 machine-code validation

All three images were built with `clever-nat build --target a64 -O1 --passes 7 --verify --map`.
The capture exports the leaf, checks that the exported source emits the same optimized
diagnostic NatIR, then uses adjacent symbols in the compiler's map to identify the byte
range. The Python capture copies that range directly from Mach-O `__TEXT,__text`.

| Function | Bytes | A64 words | SHA-256 of the byte fixture |
| --- | ---: | ---: | --- |
| ChaCha20 `qrs2` | 100 | 25 | `67d09d441ac2ad93cb7f75451990fc658f76e63e743bd9183b03e889c5bf515b` |
| `mix` | 24 | 6 | `79c94bd10ec2c3feba0a99f627a537542773bad7235ef6e00a32f4d77f5fe973` |
| SHA-256 `smallSigma1` | 24 | 6 | `f863904c4671148e08b163e3ab6e36585c980a0468ec21ea730ebb4fa25062ca` |

Lean decodes these bytes and checks the optimizer and lowering witnesses from the unoptimized
SSA. The proofs compare every result word, including all eight ChaCha20 outputs. The
17 optimizer pairs include the full SHA-256 compression proofs from the prior waves.
The SHA-256 byte proof is for the schedule helper.

The framing proof establishes that decoding consumes exactly four bytes per instruction.
The audit tests reserved encodings, a truncated word, reversed byte order, and valid bytes
that change the arithmetic leaf's `LSL` to `LSR`. It also checks representative assembler
words and the register semantics of `EXTR`, `MOVN`, `MOVZ`, and `MOVK`.

The capture script and compiler map are the provenance boundary. The theorem starts at the
byte slice and the parsed NatIR, with no premise about LLVM's reading of the machine words.
The older two assembly fixtures remain available for regression checks.
`python3 scripts/capture.py --include-disassembly` compares those listings and checks that
their displayed machine words serialize to exactly the same bytes. LLVM 21.0.0 was used
for that optional comparison.

## Source provenance

- `cleverlang` at `d3da3508d48b6bd44d9d6986a64ea0e2e7914a6e` provided
  `lib/crypto/chacha20poly1305.clvr` and `lib/crypto/sha256.clvr`. Extraction erases `Secret`
  wrappers, places the ChaCha return annotation on the parameter line, omits the SHA round's
  source-level contract and proof block, and adds empty `main` functions. The portable SHA
  capture includes the constants, schedule, 64 rounds, and chaining-state update.
  The separate schedule-helper capture extracts `smallSigma1` from the same file.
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
dependencies of all 2,114 imported NatIR and ARM64 declarations.

| Printed declarations | Axioms |
| --- | --- |
| `validate_sound`, `validate_blocks_prefix`, `validate_flow_sound`, `validate_flow_at_sound`, `validate_dumps_sound`, `validate_arm64_sound`, `validate_arm64_bytes_sound`, `natir_pre_to_arm64_bytes_sound`, all 22 fixture theorems, and the other printed simulation theorems | `propext`, `Classical.choice`, `Quot.sound` |
| `SymExpr.eval_lift`, `wordLE_toNat` | `propext`, `Quot.sound` |
| `runCFG_map`, `runCFG_stable`, `decodeBytes_size` | `propext` |

The audit printed these end-to-end entries.

```text
'NatIR.Arm64.validate_arm64_bytes_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.Arm64.natir_pre_to_arm64_bytes_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.RealPasses.arithmetic_to_arm64_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.RealPasses.chacha_quarter_round_to_arm64_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.RealPasses.sha256_small_sigma1_to_arm64_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
```
