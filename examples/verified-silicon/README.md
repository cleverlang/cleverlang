# SHA-256: proven source, checked machine code

One file of CleverLang, [`sha256.clvr`](sha256.clvr), holds a SHA-256 kernel, FIPS 180-4 as a
specification, the proofs that they agree, and a command line. [`verify.sh`](verify.sh) takes it to
native executables without LLVM and checks each stage, down to the bytes of the file on disk.

**This is not a proof about the machine code.** The proofs are about the Lean model of the source.
The machine code is checked for its structure (Weave Stage 2, CPC2) and tested with known answers;
no theorem connects the two. See [What is not](#what-is-not).

```sh
examples/verified-silicon/verify.sh      # 45 to 75 s; exits nonzero if any step fails
```

It needs a built `clever`, the Lean 4.34.0 toolchain, LLVM (only to build the tools), Python 3 and,
for the two Linux executables on a Mac, Docker. Without Docker it prints `NOT RUN` for those.

| Step | What runs | What it establishes |
|---|---|---|
| 1 | `clever check`, `clever checks --fn` | no `unsafe` or `extern`; 0 trap sites in `compress`, `pad`, `sha256` (all `@noabort(strict)`) |
| 2 | `clever prove` from an empty cache, `clever prove --verify` | 10 laws; the committed manifest is reproduced and is of this source |
| 3 | `CLEVER_TV=strict` (`Clever/Flow/Validate.lean`) | the optimized Flow of every function in the build passed translation validation |
| 4 | `clever c --natir --exe`, then [`audit/`](audit/main.clvr) | machine code from `clever-nat`; Weave Stage 2 and CPC2 accept the structure of every function, the runtime's included; a changed file is refused |
| 5 | [`kat.py`](kat.py), `sha256 bench` | NIST CAVP and FIPS known answers; throughput |

## Receipt

Apple M5 Max, macOS 27.4, 2026-12-28, on a shared machine (load average about 10).

| | darwin-arm64 | linux-arm64 | linux-x86_64 |
|---|---:|---:|---:|
| executable | 49,415 B | 37,376 B | 53,760 B |
| Weave Stage 2, functions accepted | 58 / 58 | 58 / 58 | 58 / 58 |
| Weave Stage 2, time | 2.677 ms | 2.741 ms | 2.597 ms |
| CPC2, code bytes checked | 27,700 | 27,268 | 46,865 |
| CPC2, receipt | 527 B | 520 B | 1,122 B |
| CPC2, time (cold, best of 9) | 0.067 ms | 0.066 ms | 0.188 ms |
| receipt digest: bit flips rejected | 64 / 64 | 64 / 64 | 64 / 64 |
| structure alone, receipt bound again: bit flips rejected | 13 / 64 | 11 / 64 | 35 / 64 |
| structure alone, receipt bound again: dropped frame restores rejected | 48 / 48 | 49 / 49 | 70 / 70 |
| known answers | 489 / 489 | 489 / 489 (Docker) | 489 / 489 (Docker) |

- **Known answers:** FIPS examples 3, CAVP ShortMsg 65, LongMsg 64, Monte Carlo 100, and 257 messages
  of 0 to 256 bytes against Python's `hashlib`.
- **Throughput:** 539 MB/s on darwin-arm64 (256 MiB in 497 ms, one core, best of 5). This is the scalar
  kernel, without the SHA-2 instructions. An earlier run under more load gave 389 MB/s.
- **Time:** 45 s in all. The two proof runs take 37 s each, side by side.

## What is proven

- `compress_spec`: the shipped compression function (16-word window, renamed variables) equals the one
  printed in FIPS 180-4 section 6.2.2, for every state and block.
- `sha256_spec`: `sha256` returns, without a trap, the digest that the same function built on the
  specification's compression returns, for every message and any initial contents of its work space.
- Seven bit-vector laws (Ch, Maj, the four sigmas, the message schedule), by the Clever kernel, and the
  `ensures` clause of `round`, by Lean. No `sorry`; the axioms are Lean's three standard ones and,
  for the laws that use it, the kernel's result for `schedule_spec`.

## What is not

- **Padding and block splitting** are shared by both sides of `sha256_spec`. They are tested by the
  vectors, not proven against the standard. `msg.len *% 8` is exact below 2^61 bytes.
- **The steps are separate checks, not one theorem.** Laws are about the Lean model of the source.
  Translation validation covers the Flow optimizer. Weave Stage 2 and CPC2 check the final code's
  decoding, control flow, stack discipline, register definedness and calls; they do not prove that it
  computes SHA-256. They accept most changes that leave the code well-formed: an audit of 0.5-rc1
  flipped single bits of `compress`, bound the receipt again to the changed code, and both checkers
  accepted about 80% of the flips on ARM64 and 50% on x86-64, most of which gave wrong digests. NatIR
  emission and `clever-nat`'s optimizer and instruction selection are covered by the known answers only.
- **The `_start` stub** of the Linux executables (20 and 32 bytes) is outside both checkers.
- **The command line** (`main`, hex parsing) can trap, and nothing is proven about it. Its machine code
  is checked like the rest.
- **Constant time** is not claimed. `lib/crypto` has the `Secret` version of this kernel.
- **Trusted tools:** `clever-nat` and the auditor are themselves built with LLVM. The demo executables
  are not: `verify.sh` builds them with only `sh` and `chmod` on `PATH`.

- **Receipts are not signatures.** A receipt binds to its code by a 64-bit digest without a key, and
  anybody can write a new one (`cp2Resign`). It detects accidents, not an attacker. What refuses a
  changed executable is the byte comparison below, which trusts the kept `.natir`, `clever-nat` and
  the auditor.
- **`lib/nat-tv`** (instruction semantics and validators proven in Lean) is not used here; its
  theorems are about its own fixtures.

## How the audit binds to the file

An image holds no function table, so `audit/` links the kept `.natir` again in its own process, requires
the result to be byte-identical to the executable on disk, and so learns the function boundaries and
call relocations. The checkers then run on those bytes. Any changed byte in the executable fails
the comparison.

The auditor compiles the runtime together with the program, so `verify.sh` builds the executables that way
too (`NAT_RT_CACHE=`, empty). Without that setting `clever c --natir --exe` links a runtime compiled
beforehand, which gives another, larger file: `verify.sh` does not audit that form.

`sha256` takes its work space from the caller. A first version kept the state and the padding block
in stack arrays, and Weave Stage 2 rejected it: it does not follow stack memory written through a
pointer. The checker was left as it is and the code was changed.
