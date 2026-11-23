#!/usr/bin/env bash
# Hardware intrinsics (SPEC-v1 §8.4).
#
#   1. Clever/Tests/Hw.lean: the prelude's `@hw` functions match the C table, no reference
#      body has a trap site after Optimize, the prelude passes the secrecy checker with
#      every value secret, and `@hw` is rejected in user files.
#   2. tests/hw/check.py: every intrinsic built with the instructions and with
#      -DCLEVER_NO_HW agree with each other and with a Python model on 10,000 seeded random
#      inputs, and with the interpreter on 200; the build log shows which arm each took.
#   2b. tests/hw/keccak.py: lib/crypto/keccak.clv's keccakF1600x2 (the SHA-3 vector
#      primitives) with and without the instructions agrees with the FIPS 202 model on
#      10,000 pairs of states.
#   3. tests/crypto/sha2_kat.py: the NIST SHA-256 / SHA-512 vectors through lib/crypto with
#      the instructions, without them, and on wasm.
#   4. tools/check_asm.py: the SHA-2 block functions are the expected instruction sequences.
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
echo "== keccakF1600x2 with and without the SHA-3 instructions = model (tests/hw/keccak.py)"
python3 tests/hw/keccak.py
echo "== SHA-256 / SHA-512 known answers (tests/crypto/sha2_kat.py)"
python3 tests/crypto/sha2_kat.py
echo "== assembly (tests/asm/sha256_hw.toml, sha512_hw.toml, keccak_x2.toml, clmul.toml, crc32_hw.toml, udot_hw.toml)"
python3 tools/check_asm.py sha256_hw sha512_hw keccak_x2 clmul crc32_hw udot_hw
echo "hw: all checks passed"
