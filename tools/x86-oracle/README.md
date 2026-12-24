# Offline oracles: x86-64 encodings and the fused inflate kernel

Both checks run offline, with no network access and no C or C++ code. They need `$CLEVER_BIN`.
The x86 check also needs `llvm-mc` (`$LLVM_MC`, `PATH`, or Homebrew's `llvm`).

## `verify_x64.py`: lib/isa x86-64 encoders

```sh
python3 tools/x86-oracle/verify_x64.py              # 48,624 encodings, ~25 s
python3 tools/x86-oracle/verify_x64.py --mutants    # plus 41 planted bit flips, ~4 min
```

The script covers every register combination of ADD, SUB, ADC, IMUL, ADCX, ADOX, MULX, LEA
(every base, index and scale, with a disp32), CRC32, PCLMULQDQ, AESENC, VPSHUFB (xmm and ymm),
VFMADD231PS/PD (xmm and ymm), LOCK CMPXCHG and LOCK XADD (every base, including rsp, r12, rbp
and r13). PCLMULQDQ is tested with the four selector immediates for every register pair, and
with all 256 imm8 values for pairs both with and without REX.

All encodings come from one `clever run --calls` batch over `lib/isa/src/x64_oracle_laws.clvr`.
That file is built on the proven helpers in `x64.clvr` and returns the bytes and the length
together. Each case must pass three checks:

1. `llvm-mc` assembles the same Intel-syntax instruction to the same bytes and length.
2. `llvm-mc --disassemble` decodes the bytes back into one instruction per case, with the same
   bytes.
3. A separate Python decoder recovers the intended fields and operands. It reads the
   prefixes, LOCK, REX, VEX2/VEX3, the opcode map, ModRM, SIB, disp8/disp32 and imm8.

`--mutants` copies `lib/isa` to a scratch directory and plants single-bit flips in it. The flips
cover the REX W/R/X positions, ModRM mod/rm, SIB scale/index/base, the VEX R̄/B̄/mmmmm/vvvv/L/W
fields and the C4 escape, the 66/F2/F3/F0 prefixes, the 0F/0F38/0F3A escapes, the opcode
bytes, IMUL operand order, the LEA mod and disp32 position, optional REX, the imm8 and the
[rsp]/[rbp] special cases. Every mutant must change at least one case, and every one does.

`lib/isa/src/x64_oracle_laws.clvr` holds 30 `proof by bv` laws for these forms. Besides field
placement, they prove ISA facts:

- CRC32 is Castagnoli (0x82F63B78). It never agrees with IEEE CRC-32 on a nonzero byte, and
  it is linear.
- ADCX and ADOX differ only in their prefix.
- PCLMULQDQ reads only imm8 bits 0 and 4, and carryless products commute and distribute over
  xor.
- PSHUFB zeroes a lane whose bit 7 is set and ignores bits 4..6.
- [rsp] and [r12] need a SIB byte, and [rbp] and [r13] need a zero disp8.

## `inflate/verify_inflate.py`: std's fused inflate and IEEE CRC-32

```sh
python3 tools/x86-oracle/inflate/verify_inflate.py --big 32
```

The script builds `inflate/gunzip.clvr` and `inflate/bench.clvr` with
`--exe --platform darwin-arm64 --cleverlibc --llvm --release` against this checkout's
`lib/std`. It then checks the output byte for byte against Python's `zlib` on:

- real payloads: empty, one byte, random, prose from `docs/`, runs, period 2..7 patterns and
  binary;
- every kind of stream: stored, fixed, dynamic at levels 1, 6 and 9, Huffman-only, RLE,
  full-flush multi-block, one stream mixing dynamic, stored and fixed blocks, two gzip members,
  and all gzip header flags.

Small cases are also run in the reference interpreter. The script confirms that the checks are
live: it feeds a flipped CRC, a wrong ISIZE, a truncated stream, a missing trailer, block type 3
and bad magic, and each one is refused. It confirms that the slicing-by-8 kernel and the
`crc32u64` path both equal `zlib.crc32`. Under `--llvm`, the `crc32u64` path runs as its bitwise
model, because that backend does not lower the CRC32X intrinsic. Finally it reports best-of-7
MB/s next to CPython's `zlib.decompress`.
