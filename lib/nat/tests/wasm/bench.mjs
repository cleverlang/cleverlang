// Size and speed of `clever wasm --nat` against the other wasm routes, in V8.
//
//   node lib/nat/tests/wasm/bench.mjs [--build] [--only=REGEX] [--rounds=N] [--ms=N] [OUT]
//
// OUT (default .work/bench next to this file) has one directory per variant:
// llvm, direct, nat, nat-dev. --build fills them with the compiler of this
// checkout, or CLEVER, and the backend CLI that run.mjs built. BASELINE names
// an older backend CLI to compare with, as variants old and old-dev. Without
// --build every subdirectory of OUT that has modules is a variant.
//
// All variants of a workload run in one process in alternating order. The
// results must agree on several inputs. The table has the median time per call.
import { execFile } from 'node:child_process'
import { promisify } from 'node:util'
import { readFileSync, readdirSync, writeFileSync, mkdirSync, existsSync, statSync } from 'node:fs'
import { resolve, basename } from 'node:path'
import assert from 'node:assert/strict'

const here = import.meta.dirname, root = resolve(here, '../../../..')
const flag = (name, other) => process.argv.find(a => a.startsWith(`--${name}=`))?.split('=')[1] ?? other
const dir = resolve(process.argv.slice(2).find(a => !a.startsWith('--')) ?? resolve(here, '.work/bench'))
const only = new RegExp(flag('only', '.')), rounds = Number(flag('rounds', 7)), ms = Number(flag('ms', 40))
const sources = ['lib/crypto/src/hash/sha256', 'lib/crypto/src/hash/sha512', 'lib/crypto/src/hash/blake2b',
  'lib/crypto/src/hash/keccak', 'lib/crypto/src/aead/chacha20poly1305', 'lib/crypto/src/ec/x25519',
  'lib/crypto/src/ec/ed25519', 'lib/crypto/src/pq/mlkem768', 'bench/hashmap/hashmap', 'bench/vec/vec',
  'examples/poseidon2_lazy', 'examples/poseidon2']

if (process.argv.includes('--build')) {
  const run = promisify(execFile), clever = process.env.CLEVER ?? resolve(root, '.lake/build/bin/clever')
  const now = resolve(here, '.work/clever-nat-wasm'), old = process.env.BASELINE
  const variants = [['llvm', []], ['direct', ['--direct']], ['nat', ['--nat'], now], ['nat-dev', ['--nat', '--dev'], now],
    ...(old ? [['old', ['--nat'], old], ['old-dev', ['--nat', '--dev'], old]] : [])]
  const jobs = sources.flatMap(s => variants.map(v => [s, ...v]))
  for (const [v] of variants) mkdirSync(resolve(dir, v), { recursive: true })
  await Promise.all(Array.from({ length: 6 }, async () => {
    for (let job; (job = jobs.pop());) {
      const [source, variant, options, tool] = job
      await run(clever, ['wasm', source + '.clvr', ...options, '-o', resolve(dir, variant, basename(source) + '.wasm')],
        { cwd: root, env: { ...process.env, ...(tool && { CLEVER_NAT_WASM: resolve(tool) }) } })
    }
  }))
}

const fill = (n, seed) => Uint8Array.from({ length: n }, (_, i) => (i * 131 + seed * 7 + (i >> 8)) & 255)
const vectors = JSON.parse(readFileSync(resolve(root, 'tests/vectors/crypto/rfc8032_ed25519.json')))
const ed = (Array.isArray(vectors) ? vectors : Object.values(vectors).find(Array.isArray)).find(v => v.name === 'SHA(abc)')
const hex = s => Buffer.from(s, 'hex'), MiB = 1 << 20
// Arguments: a number or bigint as it is, {out: n}, {in: bytes}, {slice: bytes}, {saved: name}.
const kem = {}
const work = [
  ['sha256 1 MiB', 'sha256', 'sha256', { out: 32 }, { slice: fill(MiB, 1) }],
  ['sha256 64 B', 'sha256', 'sha256', { out: 32 }, { slice: fill(64, 3) }],
  ['sha512 1 MiB', 'sha512', 'sha512', { out: 64 }, { slice: fill(MiB, 5) }],
  ['blake2b-512 1 MiB', 'blake2b', 'blake2b512', { out: 64 }, { slice: fill(MiB, 12) }],
  ['blake2b-400 x4 suffixes', 'blake2b', 'blake2b400SuffixGroups4', { out: 200 }, { in: fill(64, 22) }, { in: fill(12, 23) }, { in: fill(16, 24) }],
  ['sha3-256 1 KiB', 'keccak', 'sha3_256', { out: 32 }, { slice: fill(1024, 14) }],
  ['chacha20-poly1305 64 KiB', 'chacha20poly1305', 'chacha20poly1305_seal', { outSlice: 65536 }, { out: 16 },
    { in: fill(32, 18) }, { in: fill(12, 19) }, { slice: fill(13, 20) }, { slice: fill(65536, 21) }],
  ['x25519', 'x25519', 'x25519', { out: 32 }, { in: fill(32, 16) }, { in: fill(32, 17) }],
  ['ed25519 verify', 'ed25519', 'ed25519_verify', { in: hex(ed.public) }, { in: hex(ed.sig) }, { slice: hex(ed.msg) }],
  ['ml-kem-768 keygen', 'mlkem768', 'mlkem768Keygen', { out: 1184, save: 'ek' }, { out: 2400, save: 'dk' }, { in: fill(32, 9) }, { in: fill(32, 10) }],
  ['ml-kem-768 encaps', 'mlkem768', 'mlkem768Encaps', { out: 1088, save: 'ct' }, { out: 32 }, { saved: 'ek' }, { in: fill(32, 11) }],
  ['ml-kem-768 decaps', 'mlkem768', 'mlkem768Decaps', { out: 32 }, { saved: 'dk' }, { saved: 'ct' }],
  ['poseidon2 lazy x100', 'poseidon2_lazy', 'perm_chain_xor_fast', 100],
  ['poseidon2 x100', 'poseidon2', 'perm_chain_xor', 100],
  ['HashMap insert 1e4', 'hashmap', 'insert', 10000n, 0n],
  ['HashMap lookup 1e4', 'hashmap', 'lookup', 10000n, 0n],
  ['Map insert 1e4', 'hashmap', 'insert', 10000n, 2n],
  ['Map lookup 1e4', 'hashmap', 'lookup', 10000n, 2n],
  ['Buf<Rec> sortBy 1e4', 'vec', 'recSort', 10000n],
  ['Buf<U64> sort 1e4', 'vec', 'u64Sort', 10000n],
  ['Buf<String> sort 1e4', 'vec', 'strSort', 10000n],
  ['Map<String,Buf> insert 1e4', 'vec', 'mapInsert', 10000n],
  ['Buf<U8> push 1e4', 'vec', 'bytePush', 10000n]
]

const has = v => existsSync(resolve(dir, v)) && statSync(resolve(dir, v)).isDirectory() &&
  readdirSync(resolve(dir, v)).some(f => f.endsWith('.wasm'))
const order = ['llvm', 'direct', 'old', 'nat', 'old-dev', 'nat-dev']
const variants = readdirSync(dir).filter(has).sort((a, b) => (order.indexOf(a) + 99) % 99 - (order.indexOf(b) + 99) % 99)
const path = (v, file) => resolve(dir, v, file + '.wasm')
const median = xs => xs.toSorted((a, b) => a - b)[xs.length >> 1]

// Modules of `cleverc exe --backend=wasm` take addresses as i64, the others as i32.
function wideAddresses(x) {
  try { x.__clever_alloc(1n); return true } catch (e) { if (e instanceof TypeError) return false; throw e }
}
function setup(v, file, name, args) {
  const module = new WebAssembly.Module(readFileSync(path(v, file)))
  const load = () => new WebAssembly.Instance(module,
    { env: new Proxy({}, { get: (_, n) => () => assert.fail(`import ${String(n)}`) }) }).exports
  const pointer = wideAddresses(load()) ? BigInt : Number, x = load()
  // Fresh pages belong to the host on every route. The module's heap only
  // takes memory that it grew by itself.
  let top = x.memory.buffer.byteLength
  x.memory.grow(48)
  const values = [], outs = [], ins = []
  for (const a of args) {
    if (typeof a !== 'object') { values.push(a); continue }
    const bytes = a.saved ? kem[a.saved] : a.in ?? a.slice ?? new Uint8Array(a.out ?? a.outSlice)
    values.push(pointer(top))
    if (a.slice || a.outSlice) values.push(BigInt(bytes.length))
    if (a.out || a.outSlice) outs.push([top, bytes.length, a.save])
    else ins.push([top, bytes])
    top += Math.ceil(bytes.length / 64) * 64 + 64
  }
  const view = (at, n) => new Uint8Array(x.memory.buffer, at, n)
  const write = flip => { for (const [at, b] of ins) { view(at, b.length).set(b); view(at, 1)[0] ^= flip } }
  write(0)
  const call = x[name]
  assert.equal(typeof call, 'function', name)
  return {
    run: () => call(...values),
    result(flip) {
      write(flip)
      const r = String(call(...values))
      const all = [r, ...outs.map(([at, n, save]) => {
        const b = Buffer.from(view(at, n))
        if (save && !flip) kem[save] ??= new Uint8Array(b)
        return b.toString('hex')
      })].join()
      write(0)
      return all
    }
  }
}

const table = []
for (const [title, file, name, ...args] of work) {
  const wanted = only.test(title)
  if (!wanted && !args.some(a => a.save)) continue
  const vs = variants.filter(v => existsSync(path(v, file)))
  const runs = vs.map(v => setup(v, file, name, args))
  for (const flip of [0, 1, 129]) {
    const want = runs[0].result(flip)
    runs.forEach((r, i) => assert.equal(r.result(flip), want, `${title}: ${vs[i]} differs from ${vs[0]}`))
  }
  if (!wanted) continue // ran to save the inputs of later rows
  for (const r of runs) for (const t = performance.now(); performance.now() - t < ms;) r.run()
  const times = vs.map(() => [])
  for (let k = 0; k < rounds; ++k) {
    for (const i of k % 2 ? vs.keys().toArray().reverse() : vs.keys()) {
      let calls = 0, now
      const start = performance.now()
      do { runs[i].run(); ++calls } while ((now = performance.now()) - start < ms)
      times[i].push((now - start) / calls * 1000)
    }
  }
  table.push({ 'µs per call': title, ...Object.fromEntries(vs.map((v, i) => [v, Number(median(times[i]).toPrecision(4))])) })
}
if (table.length) console.table(table)
const ratio = (a, b) => {
  const rs = table.filter(r => r[a] && r[b]).map(r => Math.log(r[a] / r[b]))
  return rs.length ? Math.exp(rs.reduce((x, y) => x + y) / rs.length).toFixed(3) : undefined
}
if (table.length) console.table(variants.map(a => ({ 'geomean time of': a, ...Object.fromEntries(variants.map(b => ['/ ' + b, ratio(a, b)])) })))
const files = [...new Set(variants.flatMap(v => readdirSync(resolve(dir, v)).filter(f => f.endsWith('.wasm'))))].sort()
console.table(files.map(f => ({ 'module bytes': f, ...Object.fromEntries(variants.filter(v => existsSync(resolve(dir, v, f)))
  .map(v => [v, statSync(resolve(dir, v, f)).size])) })))
if (process.env.BENCH_JSON) writeFileSync(process.env.BENCH_JSON, JSON.stringify({ node: process.version, rounds, ms, table }, null, 1))
