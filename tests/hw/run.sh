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
#   2b. tests/hw/keccak.py: lib/crypto/keccak.clvr's keccakF1600x2 (the SHA-3 vector
#      primitives) with and without the instructions agrees with the FIPS 202 model on
#      10,000 pairs of states.
#   2c. tests/hw/i8mm.py, tests/hw/sme2.py: the signed int8 tiles (SMMLA, SDOT, SMOPA) on C with
#      and without the instructions, the interpreter, both wasm routes and JS agree with a model.
#   3. tests/crypto/sha2_kat.py: the NIST SHA-256 / SHA-512 vectors through lib/crypto with
#      the instructions, without them, and on wasm.
#   4. clever prove of the AES kernels: `@noabort(strict)`.
#   5. tools/check_asm.py: the kernels are the expected instruction sequences.
#   6. The run-time choice (§8.6): check.py builds `rt` and `rt-ref` (and x86-64 ones under
#      Rosetta) with no CPU named; tests/hw/rt_pkg through split units, probe and forced.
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
echo "== signed int8 tiles on every backend = model (tests/hw/i8mm.py, tests/hw/sme2.py)"
python3 tests/hw/i8mm.py
python3 tests/hw/sme2.py --sanitize
echo "== SHA-256 / SHA-512 known answers (tests/crypto/sha2_kat.py)"
python3 tests/crypto/sha2_kat.py
echo "== the run-time choice through split units (tests/hw/rt_pkg: clever build --release, no CPU named)"
# SPEC-v1 §8.6: a C compiler that names no AES (as a --platform release build), the probe's
# answer and the reference forced by -DCLEVER_HW_DETECT=0: FIPS 197 C.1 either way, and the
# AES instructions in the binary only when the probe can pick them
mkdir -p out/hw
case "$(uname -m)" in arm64|aarch64) noaes="-march=armv8-a" ;; *) noaes="" ;; esac
want=$'7621463689521726512\n15622344444692710746'
for detect in probe 0; do
  cc=$PWD/out/hw/cc-rt-$detect
  printf '#!/bin/sh\nexec clang %s %s "$@"\n' "$noaes" "$([[ $detect == probe ]] || echo -DCLEVER_HW_DETECT=$detect)" > "$cc"
  chmod +x "$cc"
  rm -rf out/hw/rt_pkg_src && cp -R tests/hw/rt_pkg out/hw/rt_pkg_src
  (cd out/hw/rt_pkg_src && ../../../.lake/build/bin/clever lock --accept > /dev/null &&
     CLEVER_CC=$cc ../../../.lake/build/bin/clever build --release --no-cache -o ../rt_pkg_$detect > /dev/null)
  got=$(out/hw/rt_pkg_$detect/app)
  [[ $got == "$want" ]] || { echo "FAIL rt_pkg ($detect): $got"; exit 1; }
  n=$(objdump -d out/hw/rt_pkg_$detect/app | grep -cE '\b(aese|aesenc)\b' || true)
  if [[ $detect == probe ]]; then [[ $n -gt 0 ]] || { echo "FAIL rt_pkg (probe): no AES instructions"; exit 1; }
  else [[ $n -eq 0 ]] || { echo "FAIL rt_pkg (reference): $n AES instructions"; exit 1; }; fi
  echo "ok   rt_pkg, ${detect/0/reference forced}: FIPS 197 C.1, $n AES instructions"
done
echo "== no trap in the AES kernels (clever prove)"
mkdir -p out/hw
.lake/build/bin/clever prove tests/hw/aes_kernel.clvr -o out/hw/aes_kernel.proofs.json
echo "== assembly (tests/asm/sha256_hw.toml, sha512_hw.toml, keccak_x1.toml, keccak_x2.toml, keccak_32.toml, keccak_64.toml, clmul.toml, crc32_hw.toml, crc32c_hw.toml, udot_hw.toml, smmla_hw.toml, sme2_hw.toml, aes_ctr.toml, aes_dec.toml)"
python3 tools/check_asm.py sha256_hw sha512_hw keccak_x1 keccak_x2 keccak_32 keccak_64 clmul crc32_hw crc32c_hw udot_hw smmla_hw sme2_hw aes_ctr aes_dec
echo "hw: all checks passed"
