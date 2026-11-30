#!/usr/bin/env bash
# Hardware intrinsics (SPEC-v1 §8.4).
#
#   1. Clever/Tests/Hw.lean: the prelude's `@hw` functions match the C table, no reference
#      body has a trap site after Optimize, the prelude passes the secrecy checker with
#      every value secret, and `@hw` is rejected in user files.
#   2. tests/hw/check.py: every intrinsic built with the instructions, with
#      -DCLEVER_NO_HW and (on an arm64 Mac with Rosetta 2) for x86-64 with AES-NI, PCLMULQDQ and SSE4.2
#      agree with each other and with a Python model on 10,000 seeded random inputs, and with
#      the interpreter on 200 or more; the build log shows which arm each took.
#   2b. tests/hw/keccak.py: lib/crypto/keccak.clv's keccakF1600x2 (the SHA-3 vector
#      primitives) with and without the instructions agrees with the FIPS 202 model on
#      10,000 pairs of states.
#   3. tests/crypto/sha2_kat.py: the NIST SHA-256 / SHA-512 vectors through lib/crypto with
#      the instructions, without them, and on wasm.
#   4. clever prove of the AES kernels: `@noabort(strict)`.
#   5. tools/check_asm.py: the kernels are the expected instruction sequences.
#
#   tests/hw/run.sh            SKIP_BUILD=1 to reuse the compiler binary
set -euo pipefail
cd "$(dirname "$0")/../.."
export PATH="$HOME/.elan/bin:$PATH"

if [[ "${SKIP_BUILD:-0}" != 1 ]]; then
  echo "== lake build clever"
  lake build clever 2>&1 | tail -n 1
fi
echo "== prelude: names, trap sites, secrecy, @hw outside the prelude (Clever/Tests/Hw.lean)"
lake env lean Clever/Tests/Hw.lean
echo "== instruction = reference body = model (tests/hw/check.py)"
python3 tests/hw/check.py
echo "== native C half conversion, packed dot and scaled accumulation = reference"
python3 tests/hw/check_gpu_scalars.py
echo "== keccakF1600x2 with and without the SHA-3 instructions = model (tests/hw/keccak.py)"
python3 tests/hw/keccak.py
echo "== SHA-256 / SHA-512 known answers (tests/crypto/sha2_kat.py)"
python3 tests/crypto/sha2_kat.py
echo "== no trap in the AES kernels (clever prove)"
mkdir -p out/hw
.lake/build/bin/clever prove tests/hw/aes_kernel.clv -o out/hw/aes_kernel.proofs.json
echo "== assembly (tests/asm/sha256_hw.toml, sha512_hw.toml, keccak_x2.toml, clmul.toml, crc32_hw.toml, crc32c_hw.toml, udot_hw.toml, aes_ctr.toml, aes_dec.toml)"
python3 tools/check_asm.py sha256_hw sha512_hw keccak_x2 clmul crc32_hw crc32c_hw udot_hw aes_ctr aes_dec
echo "hw: all checks passed"
