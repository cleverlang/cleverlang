// The host of `cleverc exe --backend=wasm` modules (Node 24): the env.syscall_N imports that
// rt/flow_wasm.clvr documents, and exact env.fma and env.fmaf. As a program: node wasm_host.mjs PROGRAM.wasm [ARGS...]
import { readFileSync, readSync, writeSync } from 'node:fs'
import { pathToFileURL } from 'node:url'

// x*y + z rounded once to `digits` significant bits, exponents down to `least`
function fused(x, y, z, digits, least) {
  const loose = x * y + z
  if (!Number.isFinite(x) || !Number.isFinite(y) || !Number.isFinite(z)) return loose
  const parts = v => {
    const b = new BigUint64Array(new Float64Array([v]).buffer)[0]
    const e = b >> 52n & 2047n, m = b & (1n << 52n) - 1n
    const n = e ? m | 1n << 52n : m
    return [b >> 63n ? -n : n, (e || 1n) - 1075n]
  }
  const [a, i] = parts(x), [b, j] = parts(y), [c, k] = parts(z)
  let e = i + j < k ? i + j : k
  let n = (a * b << i + j - e) + (c << k - e)
  if (n === 0n) return loose // a zero has the sign that the ordinary sum gives it
  const minus = n < 0n
  if (minus) n = -n
  const top = BigInt(n.toString(2).length) + e
  const last = top - digits > least ? top - digits : least
  if (last > e) {
    const d = last - e, half = 1n << d - 1n, rest = n & (1n << d) - 1n
    n >>= d
    if (rest > half || rest === half && n & 1n) n++
    e = last
  }
  // n has at most `digits` bits and the result is representable or overflows
  let r = Number(n)
  for (; e > 0n && r < Infinity; e -= 1n) r *= 2
  for (; e < 0n; e += 1n) r /= 2
  return minus ? -r : r
}
export function host(args = [], { write, read, environment = process.env } = {}) {
  let memory
  const bytes = (p, n) => new Uint8Array(memory.buffer, Number(p), Number(n))
  const words = args.map(a => Buffer.from(a))
  const setting = (p, n) => {
    const v = environment[Buffer.from(bytes(p, n)).toString()]
    return v === undefined ? undefined : Buffer.from(v)
  }
  write ??= (fd, b) => { for (let k = 0; k < b.length;) k += writeSync(fd, b, k) }
  read ??= (fd, b) => { try { return readSync(fd, b) } catch (e) { if (e.code === 'EOF') return 0; throw e } }
  const env = {
    fma: (x, y, z) => fused(x, y, z, 53n, -1074n),
    fmaf: (x, y, z) => fused(x, y, z, 24n, -149n),
    syscall_0: (fd, p, n) => BigInt(read(Number(fd), bytes(p, n))),
    syscall_1: (fd, p, n) => { write(Number(fd), bytes(p, n)); return n },
    syscall_228: () => process.hrtime.bigint(),
    syscall_229: () => BigInt(Date.now()) * 1000000n,
    syscall_1000: () => BigInt(words.length),
    syscall_1001: i => BigInt(words[Number(i)]?.length ?? 0),
    syscall_1002: (i, k) => BigInt(words[Number(i)]?.[Number(k)] ?? 0),
    syscall_1003: (p, n) => BigInt(setting(p, n)?.length ?? -1),
    syscall_1004: (p, n, k) => BigInt(setting(p, n)?.[Number(k)] ?? 0),
  }
  return { env, attach: instance => { memory = instance.exports.memory; return instance.exports } }
}
export function load(path, args, options) {
  const image = readFileSync(path)
  const h = host(args, options)
  return h.attach(new WebAssembly.Instance(new WebAssembly.Module(image), { env: h.env }))
}
if (import.meta.url === pathToFileURL(process.argv[1] ?? '').href) {
  process.exitCode = Number(load(process.argv[2], process.argv.slice(3)).main() & 255n)
}
