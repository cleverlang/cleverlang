# Validation receipts

## NatIR optimizer

There are 17 checked compiler pairs and one captured pair, `countedLoop`, checked against ARM64 only. Each fixture is a complete function from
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
| `countedLoop` | `-O2 --passes 0` → `-O2 --passes 16` | 26 → 26 | Moves the XOR, mask, and constant definitions out of a loop whose trip count is an argument. Not checked as a NatIR pair; see ARM64 loops by cutpoints |
| SQLite `stLen` | `-O0` → `-O1 --passes 9` | 58 → 44 | Threads a short-circuit edge and if-converts a return-value join |
| SQLite `maskN` | `-O0` → `-O1 --passes 7` | 16 → 15 | Shares a constant and replaces multiply by eight with a shift |
| SQLite `varintLen` | `-O0` → `-O1 --passes 8` | 86 → 80 | Eliminates forwarding blocks in the length decision tree |
| SQLite `vstep` | `-O0` → `-O1 --passes 9` | 14 → 11 | Removes a constant-false shift guard from the decoder step |
| SAT `heapLeft` | `-O0` → `-O1 --passes 2` | 9 → 9 | Replaces multiply by two with a shift in heap index arithmetic |
| SAT `binId` | `-O0` → `-O1 --passes 2` | 7 → 7 | Replaces multiply by two with a shift in binary proof encoding |
| Redis `lower` | `-O0` → `-O1 --passes 8` | 23 → 18 | Threads the ASCII range test and removes the intermediate boolean phi |

The masks use compiler bits `1` for SCCP, `2` for scalar simplify, `4` for GVN,
`8` for CFG simplification and if-conversion, `16` for LICM at `-O2`, and `64` for inlining
at `-O2`. The proofs certify entire before/after pairs, except for `countedLoop`,
whose unoptimized source is proven directly against the machine code. The portable SHA-256 comparison
shares inlining on both sides. The LICM comparison shares the baseline `-O2` pipeline with
only the LICM bit toggled. Its proof quantifies over both 64-bit inputs and replays all four
iterations, while the existing block checker still covers matching cyclic graphs with memory.
Copy propagation is modeled by symbolic substitution across edges and phi bindings. The
captured compiler pairs exercise that substitution without a standalone `copy` pass receipt.

## Dual-architecture machine-code validation

The three shared kernels use `clever-nat build --target a64|x64 -O1 --passes 7 --verify
--map`. Both targets' exported source is checked against the same `-O0` and optimized
diagnostic SSA. The capture script slices Mach-O `__TEXT,__text` by VM address and
ELF64 `.text` by section-relative offset, using the next function in the compiler
map as the boundary. The proofs compare every result word, including all eight
ChaCha20 outputs. The SHA-256 machine-code proofs cover the schedule helper.

| Function | Target | Bytes | SHA-256 of the byte fixture |
| --- | --- | ---: | --- |
| ChaCha20 `qrs2` | ARM64 | 100 | `67d09d441ac2ad93cb7f75451990fc658f76e63e743bd9183b03e889c5bf515b` |
| ChaCha20 `qrs2` | x86-64 | 160 | `c4fbaf6ab0f730461eb70a273f45208a54d3321d8c6376f7962bc4dcb0cbb841` |
| `mix` | ARM64 | 24 | `79c94bd10ec2c3feba0a99f627a537542773bad7235ef6e00a32f4d77f5fe973` |
| `mix` | x86-64 | 16 | `a6997c5af8542ef67a242c4abea31dad23917a40ac1b12da953683731cc0722d` |
| SHA-256 `smallSigma1` | ARM64 | 24 | `f863904c4671148e08b163e3ab6e36585c980a0468ec21ea730ebb4fa25062ca` |
| SHA-256 `smallSigma1` | x86-64 | 32 | `f4e0504991c06cd2a14d5ba451784f2b607b6bf7feb5b72fb821cd13806d2ee7` |

The x86-64 ranges include 11 bytes of `INT3` padding after the ChaCha20 return and seven
after the SHA-256 helper's return. The decoder checks those suffix bytes after decoding
the final `RET`. The ChaCha20 checker covers the 24-byte frame, including the pushed RBP
and the RBX and R12 save/restore slots. The model assumes private writable stack storage
and observes caller-visible results, unchanged application memory, and callee-saved registers.
The first six integer argument registers and the preserved register set follow SysV AMD64.
The eight-argument and eight-result ChaCha20 case uses `clever-nat`'s internal extensions.

## ARM64 control flow

| Function | Build flags | Bytes | SHA-256 of the byte fixture |
| --- | --- | ---: | --- |
| `invariantLoop` | `-O2 --passes 16` | 40 | `d5c75c5f8b39352558f36f16afad243bb8070386b2a9d59b99fad0c15a082ddf` |
| `countedLoop` | `-O2 --passes 16` | 40 | `9051b0d778a3ea5decead4ff43049b1fecd1cc875bf9d7f6ad61ab0c9e25cbb1` |
| Redis `lower` | `-O1 --passes 8` | 28 | `745dbfd47b2360abd1227e432acbae7e933b7eb5630b62ccf37942508dba3e54` |

The loop contains a signed backward `B` and a `CMP`/`B.HS` exit. Its saved baseline
`-O2 --passes 0` dump is byte-identical to its `-O0` dump, as the capture checks.
The Redis routine branches on the two ASCII range comparisons. The checker replays
all symbolic paths with a budget of at least 128 machine instructions and proves that
each accepted path terminates within that budget.

### Loops by cutpoints

| Function | Source proven | Cutpoints | Trip count | Theorem |
| --- | --- | ---: | --- | --- |
| `invariantLoop` | unoptimized, through the optimized SSA | 1 | 4 | `scalar_licm_cutpoints` |
| `countedLoop` | unoptimized, directly | 1 | third argument | `counted_loop_cutpoints` |

Path replay rejects `countedLoop` at its default budget. The cutpoint checker rejects it with an
empty certificate, without the hoisted-mask invariant, with a false invariant, and after either of
two one-byte changes that still decode (the loop increment and the exit condition).

## Machine-state theorems

`NatIR/MachineKernels.lean` states each result about `Machine.step`, from the unoptimized source.

| Function | ARM64 | x86-64 |
| --- | --- | --- |
| `mix` | `arithmetic_arm64` | `arithmetic_x64` |
| ChaCha20 `qrs2` | `chacha_quarter_round_arm64` | `chacha_quarter_round_x64` |
| SHA-256 `smallSigma1` | `sha256_small_sigma1_arm64` | `sha256_small_sigma1_x64` |
| `invariantLoop` | `scalar_licm_arm64`, `scalar_licm_cutpoints_machine` | |
| Redis `lower` | `redis_ascii_lower_arm64` | |
| `countedLoop` | `counted_loop_arm64` | |

The same file has a concrete entry state for `countedLoop` and for `mix` on x86-64, so the entry
conditions are satisfiable, and runs both: 24 ARM64 steps for three iterations and 5 x86-64 steps,
with the results of the source.

Container parsing and the compiler map establish the byte provenance. Both proofs use
Lean decoders. The optional `--include-disassembly` audit also reproduces the older two
ARM64 listings with Apple LLVM 21.0.0 and compares the displayed words to the raw bytes.
The regression suite checks truncated and unsupported encodings, signed branch
displacements, W-register `CBZ`, a valid arithmetic shift mutation, and rejection of an
x86-64 epilogue that restores the wrong register.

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
- The arithmetic and pass-control functions are from this project's `fixtures/arithmetic.clvr`,
  `fixtures/control.clvr`, and `fixtures/unbounded.clvr`. Source extraction and automated comparison are in
  `scripts/capture.py`.

## Kernel audit

Lean 4.34.0 commit `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b` checks the fixture witnesses
with `decide +kernel`. `scripts/check.sh` builds the package, searches the Lean sources for
unchecked proof markers and machine-specific home paths, prints the transitive axiom
sets, and audits 5,778 declarations in NatIR, ARM64, and X64. Every end-to-end theorem
uses at most `propext`, `Classical.choice`, and `Quot.sound`.

The audit printed these end-to-end entries.

```text
'NatIR.Arm64.validate_arm64_bytes_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.Arm64.natir_pre_to_arm64_bytes_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.Arm64.validate_arm64_control_bytes_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.Arm64.natir_pre_to_arm64_control_bytes_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.X64.validate_x64_bytes_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.X64.natir_pre_to_x64_bytes_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.RealPasses.arithmetic_to_arm64_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.RealPasses.chacha_quarter_round_to_arm64_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.RealPasses.sha256_small_sigma1_to_arm64_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.RealPasses.arithmetic_to_x64_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.RealPasses.chacha_quarter_round_to_x64_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.RealPasses.sha256_small_sigma1_to_x64_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.RealPasses.arithmetic_dual_arch' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.RealPasses.chacha_quarter_round_dual_arch' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.RealPasses.sha256_small_sigma1_dual_arch' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.RealPasses.scalar_licm_to_arm64_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.RealPasses.redis_ascii_lower_to_arm64_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.Arm64.Machine.control_machine_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.X64.Machine.x64_machine_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.X64.Machine.natir_pre_to_x64_machine_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.Cutpoint.cutpoint_sound' depends on axioms: [propext, Quot.sound]
'NatIR.Cutpoint.validate_cutpoints_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.Cutpoint.natir_pre_to_cutpoints_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.MachineKernels.scalar_licm_arm64' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.MachineKernels.redis_ascii_lower_arm64' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.MachineKernels.arithmetic_arm64' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.MachineKernels.chacha_quarter_round_arm64' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.MachineKernels.sha256_small_sigma1_arm64' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.MachineKernels.arithmetic_x64' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.MachineKernels.chacha_quarter_round_x64' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.MachineKernels.sha256_small_sigma1_x64' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.MachineKernels.arithmetic_machines' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.MachineKernels.chacha_quarter_round_machines' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.MachineKernels.sha256_small_sigma1_machines' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.MachineKernels.scalar_licm_cutpoints' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.MachineKernels.scalar_licm_cutpoints_machine' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.MachineKernels.counted_loop_cutpoints' depends on axioms: [propext, Classical.choice, Quot.sound]
'NatIR.MachineKernels.counted_loop_arm64' depends on axioms: [propext, Classical.choice, Quot.sound]
```
