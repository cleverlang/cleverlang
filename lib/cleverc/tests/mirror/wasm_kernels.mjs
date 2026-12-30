// node wasm_kernels.mjs KERNELS.wasm...: run wasm_kernels.clvr modules against JavaScript and
// node:crypto, and check that a failed check traps.
import assert from 'node:assert/strict'
import { createCipheriv, createHash, randomBytes } from 'node:crypto'
import { load } from './wasm_host.mjs'

for (const path of process.argv.slice(2)) {
  const e = load(path)
  let checks = 0
  const same = (a, b) => { assert.deepEqual(a, b); checks++ }
  const u64 = x => BigInt.asUintN(64, x)
  const place = (T, xs) => {
    const p = e.__clever_alloc(BigInt(xs.length * T.BYTES_PER_ELEMENT || 1))
    new T(e.memory.buffer, Number(p), xs.length).set(xs)
    return [p, () => new T(e.memory.buffer, Number(p), xs.length).slice()]
  }
  const word = () => randomBytes(8).readBigUInt64LE()

  // a float argument or result is its IEEE 754 bits
  const cell = new DataView(new ArrayBuffer(8))
  const bits = x => { cell.setFloat64(0, x); return cell.getBigInt64(0) }
  const float = b => { cell.setBigInt64(0, b); return cell.getFloat64(0) }
  const bits32 = x => { cell.setFloat32(0, x); return cell.getInt32(0) }

  const gcd = (a, b) => (b ? gcd(b, a % b) : a)
  for (let i = 0; i < 200; i++) {
    const [a, b] = [word() >> BigInt(i % 60), word() >> BigInt(i % 50)]
    same(u64(e.gcd(a, b)), gcd(a, b))
    same(u64(e.mulHigh(a, b)), a * b >> 64n)
    const n = Number(a & 0xffffffffn) | 0
    same(e.narrow(n), (n << 24 >> 24) * 3)
    const x = Number(a) / 2 ** 60 + 3
    same(float(e.poly(bits(x))), Math.sqrt(((0.5 * x + 1.25) * x - 3) / (x * x + 1)))
  }
  same(e.checkedAdd(1, 2), 3)
  assert.throws(() => e.checkedAdd(-1, 1), WebAssembly.RuntimeError)

  for (let i = 0; i < 400; i++) {
    const [cr, ci] = [-2 + (i % 20) * 0.15, -1.2 + Math.floor(i / 20) * 0.12]
    let [x, y, n] = [0, 0, 0]
    while (n < 500 && x * x + y * y <= 4) { [x, y] = [x * x - y * y + cr, 2 * x * y + ci]; n++ }
    same(e.mandel(bits(cr), bits(ci), 500), n)
  }

  for (const n of [0, 1, 2, 3, 4, 7, 8, 15, 16, 17, 31, 33, 64, 100, 1000]) {
    const xs = Uint32Array.from({ length: n }, () => Number(word() & 0xffffffffn))
    same(u64(e.total(place(Uint32Array, xs)[0], BigInt(n))), xs.reduce((s, x) => s + BigInt(x), 0n))
    const fs = Float32Array.from(xs, x => x / 2 ** 20)
    const gs = Float32Array.from(xs, x => (x % 1000) / 7)
    const [q, after] = place(Float32Array, gs)
    e.axpy(bits32(1.5), place(Float32Array, fs)[0], BigInt(n), q, BigInt(n))
    same(after(), gs.map((g, i) => Math.fround(Math.fround(Math.fround(1.5) * fs[i]) + g)))
    const ws = BigUint64Array.from({ length: n }, word)
    const [r, sorted] = place(BigUint64Array, ws)
    e.isort(r, BigInt(n))
    same(sorted(), ws.slice().sort())
  }
  assert.throws(() => e.axpy(bits32(1), 0n, 1n, 0n, 2n), WebAssembly.RuntimeError)

  const [out, digest] = place(Uint8Array, new Uint8Array(32))
  for (const n of [...Array(200).keys(), 4096, 100000]) {
    const msg = randomBytes(n)
    e.sha256(place(Uint8Array, msg)[0], BigInt(n), out, 32n)
    same(Buffer.from(digest()).toString('hex'), createHash('sha256').update(msg).digest('hex'))
    const [key, nonce, counter] = [randomBytes(32), randomBytes(12), i32()]
    const iv = Buffer.alloc(16)
    iv.writeUInt32LE(counter)
    nonce.copy(iv, 4)
    const [p, cipher] = place(Uint8Array, msg)
    e.chacha20(place(Uint8Array, key)[0], 32n, place(Uint8Array, nonce)[0], 12n, counter, p, BigInt(n))
    same(Buffer.from(cipher()).toString('hex'), createCipheriv('chacha20', key, iv).update(msg).toString('hex'))
  }

  const [block, stream] = place(Uint32Array, new Uint32Array(16))
  for (let i = 0; i < 200; i++) {
    const [key, iv] = [randomBytes(32), randomBytes(16)]
    const words = new Uint32Array(new Uint8Array(Buffer.concat([Buffer.from('expand 32-byte k'), key, iv])).buffer)
    e.chachaBlock(place(Uint32Array, words)[0], 16n, block, 16n)
    same(Buffer.from(stream().buffer).toString('hex'), createCipheriv('chacha20', key, iv).update(Buffer.alloc(64)).toString('hex'))
  }

  const rotl = (x, n) => u64(x << n) | (x >> (64n - n))
  const sar = (x, n) => u64(BigInt.asIntN(64, x) >> n)
  const [last, vectors] = place(BigUint64Array, new BigUint64Array(8))
  const K = [0x0123456789abcdefn, 0xfedcba9876543210n, 7n, 0x8000000000000000n]
  for (let i = 0; i < 300; i++) {
    const xs = BigUint64Array.from({ length: 8 }, word), rounds = i % 40
    let [a, b] = [[...xs.slice(0, 4)], [...xs.slice(4)]]
    for (let r = 0; r < rounds; r++) {
      const s = a.map((x, j) => u64(x + (b[j] ^ K[j])))
      const t = b.map((x, j) => rotl(u64(x - s[j]), 40n) ^ rotl(s[j], 1n) ^ rotl(s[j], 32n) ^ rotl(x, 48n))
      const u = t.map((x, j) => u64(x << 5n) | (s[j] >> 11n) | sar(x, 3n))
      const v = a[1] & 1n ? u.map((x, j) => x ^ u64(~t[j])) : u.map(x => u64(x + BigInt(r)))
      a = [2, 3, 1, 0].map((from, j) => v[from] & (s[j] | t[j]))
      b = [s[1], s[0], t[3], t[2]].map((x, j) => v[j] ^ (x | (s[j] < t[j] ? u64(-1n) : 0n)))
    }
    e.wide(place(BigUint64Array, xs)[0], 8n, last, 8n, BigInt(rounds))
    same([...vectors()], [...a, ...b])
  }
  console.log(`${path}: ${checks} results match`)
  function i32() { return randomBytes(4).readUInt32LE() >>> 1 }
}
