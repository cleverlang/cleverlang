# 6. Constant-Time Cryptography

Clever's cryptographic library (`lib/crypto/`) matches or beats hand-tuned Rust and C libraries while enforcing constant-time discipline and compile-time specialization in the type system.

---

## `Secret<T>` and `declassify`

Wrap sensitive scalars (`Bool`, `U8`..`U128`, `I8`..`I128`) in `Secret<T>` (and fixed arrays like `Array<Secret<U8>, 32>`). The secrecy checker statically guarantees that a `Secret` value can **never**:

- control a branch (`if`, `when`, `while`, `&&`, `||`)
- serve as an array, slice, or buffer index
- appear in a variable-time operation (`/` or `%`) or secret-dependent trap
- control secret-dependent vector lane lookups (`lookup16`/`32`/`64`, `compressLanes`); `tbl16`, a 16-byte table lookup by register or masked selects, takes secret indices

Instead, use wrapping/carry arithmetic (`+%`, `-%`, `*%`, `addCarry`, `subBorrow`), bitwise operations, and `select(cond, whenTrue, whenFalse)` — which emits an opaque barrier (`__asm__ volatile`) to discourage C compilers from turning selects back into branches.

To return a public verdict (such as MAC tag verification), mark the exact boundary with `declassify(...)`:

```clever
fun ctEq32(a: &Array<Secret<U8>, 32>, b: &Array<Secret<U8>, 32>): Secret<Bool> {
  var diff: Secret<U8> = 0
  for (i in 0u32 until 32u32) {
    diff = diff | (a[i] ^ b[i])
  }
  diff == 0
}

export fun cswap4(
  swap: Secret<Bool>,
  x: &mut Array<Secret<U64>, 4>,
  y: &mut Array<Secret<U64>, 4>
) {
  for (i in 0u32 until 4u32) {
    val xi = x[i]
    val yi = y[i]
    x[i] = select(swap, yi, xi)
    y[i] = select(swap, xi, yi)
  }
}

export fun verifyTag(tag: &Array<Secret<U8>, 32>, expected: &Array<Secret<U8>, 32>): Bool =
  declassify(ctEq32(tag, expected))
```

### What the Secrecy Checker Rejects

Branching on a secret condition is a compile error:

```clever compile-fail
export fun leakyCompare(a: Secret<U64>, b: Secret<U64>): U64 {
  if (a < b) { 1u64 } else { 0u64 }   // ERROR: branch on secret condition
}
```

Indexing a table with a secret byte (classic cache-timing attack) is also rejected:

```clever compile-fail
const SBOX: Array<U8, 4> = [0x63u8, 0x7cu8, 0x77u8, 0x7bu8]

export fun leakyLookup(k: Secret<U8>): U8 = SBOX[(k & 3u8).toU32()]
```

### Auditing Secrets (`clever secrets`)

Run `clever secrets F.clvr` to print every function touching `Secret<..>`, every barrier and masked select inserted, and **every `declassify` site with exact file, line, and column**:

```sh
clever secrets lib/crypto/x25519.clvr
```

Remember the boundary documented in [SECURITY.md](../../SECURITY.md): `Secret<T>` checks the source semantics and emits compiler barriers, and the stack a secret computation used is zeroed when it returns (on by default; `--no-zeroize-secrets` turns it off). None of this is a proof about clang's backend or about speculation in the CPU; `clever secrets F --verify-bin` checks the AArch64 code of one build.

---

## Parametric Modules & Compile-Time `const fun`

Real-world cryptography needs one generic implementation specialized across many prime fields and curves with zero runtime overhead (e.g., `lib/crypto/montfield.clvr` serves secp256k1, P-256, BLS12-381, BN254, Pasta, and Ed448 from a single parametric module).

In Clever:
- `module Name(N: U32, M: Array<U64, N>) { ... }` defines a compile-time-parameterized module.
- `const fun` evaluates deterministically at compile time with **zero capabilities** (no `extern`, no `partial`, no I/O) to derive Montgomery constants, inverse words, and shape flags.
- `instance Alias = Name(args)` instantiates the module at compile time with constant folding and dead-branch elimination.

```clever
module ModRing(M: U64) {
  const fun computeMask(m: U64): U64 {
    var v = m -% 1u64
    v = v | (v >> 1)
    v = v | (v >> 2)
    v = v | (v >> 4)
    v = v | (v >> 8)
    v = v | (v >> 16)
    v = v | (v >> 32)
    v
  }

  const MASK: U64 = computeMask(M)

  fun addMod(a: U64, b: U64): U64 {
    val s = (a % M) +% (b % M)
    if (s >= M) { s -% M } else { s }
  }
}

instance KyberField = ModRing(3329u64)

export fun kyberAdd(a: U64, b: U64): U64 = KyberField.addMod(a, b)
export fun kyberMask(): U64 = KyberField.MASK
```

Inspect any compile-time constant directly from the CLI:

```sh
clever const ring.clvr KyberField.MASK
```

---

## Portable SIMD, `@hw` Intrinsics & `@native` Fast Paths

### Portable SIMD (`Vec<T, N>`)

Clever includes fixed-width vectors (`Vec<U8, 16>`, `Vec<U32, 4>`, `Vec<U64, 2>`, etc.) that live in locals (loaded from and stored into byte buffers with `.loadLe` / `.storeLe`). They lower to NEON / SSE / SIMD instructions on C and automatically scalarize lane-by-lane on targets without hardware vectors (like JS `w32` or MVP Wasm):

```clever
export fun xorBlock16(out: &mut Bytes, a: &Bytes, b: &Bytes)
  requires out.len >= 16u64 && a.len >= 16u64 && b.len >= 16u64
{
  val va = Vec<U32, 4>.loadLe(a, 0u64)
  val vb = Vec<U32, 4>.loadLe(b, 0u64)
  (va ^ vb).storeLe(out, 0u64)
}
```

### `@hw` Hardware Intrinsics (Compiler Prelude)

Hardware instructions such as AES rounds on Arm and x86 (`aesEncRound`, `aesEncRound4`, `aesDecRound`, `aesSubWord`, ...), carry-less multiplication (`clmulLo`, `clmulHi`), Arm SHA-256 (`sha256Rounds4`, `sha256Sched4`), Arm SHA-512 (`sha512Rounds2`, `sha512Sched2`), and Arm Keccak (`keccakP1600`) live in [`Clever/Prelude/hw.clvr`](../../Clever/Prelude/hw.clvr) with `@hw("...")`:

- Every `@hw` function carries a **pure Clever reference body**.
- The interpreter, Lean 4 model, Wasm, JS, and `-DCLEVER_NO_HW` C builds execute that exact reference body.
- Optimized native C emits the hardware instruction when the CPU supports it, and `clever trust` explicitly lists each used intrinsic under `assumed intrinsics`.
- Every intrinsic is constant time, checked on its reference body with all values secret, so it takes `Secret<..>` operands directly. One secret operand makes every result secret (and every `&mut` argument must then be secret memory); no `declassify` is needed around the call. A function of your own that wraps an intrinsic still declares its labels.
- `@hw` is reserved for the compiler prelude so user packages cannot quietly smuggle unchecked inline assembly.

```clever
// One AES round of a public counter block under a secret round key: the result is secret.
fun aesStep(block: Vec<U8, 16>, key: Secret<Vec<U8, 16>>): Secret<Vec<U8, 16>> =
  aesEncRound(block, key)
```

### `@native(fastFn)` Alternatives (Standard Library)

Similarly, `@native(alt)` (reserved for the compiler prelude and `lib/std/`) lets a portable scalar reference function (such as UTF-8 validation in `Clever/Prelude/text.clvr`) dispatch to a vectorized SIMD implementation on optimized C builds while keeping the scalar reference for the interpreter, Lean model, Wasm, and JS. Every `@native` substitution used in a build is listed under `assumed native alternatives` in `clever trust`.

---

## Next Steps

Coming from another language? Read [Chapter 7: Coming from Rust, Kotlin, or Lean](07-coming-from-rust-kotlin-lean.md), or jump straight to [Chapter 8: Single-Page Reference (v0.5)](08-v01-reference.md).
