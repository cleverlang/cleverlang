// Node 24. Run from any directory. No WAT assembler or npm packages needed.
import { execFileSync, spawnSync } from 'node:child_process'
import { readFileSync, writeFileSync, mkdirSync, statSync } from 'node:fs'
import { resolve } from 'node:path'
import assert from 'node:assert/strict'

process.chdir(import.meta.dirname)
mkdirSync('.work', { recursive: true })
const cli = resolve('.work/clever-nat-wasm')
const root = resolve('../../../..')
const read = name => readFileSync(name, 'utf8')
if (!process.argv.includes('--reuse')) {
  execFileSync(process.env.CLEVER || resolve(root, '.lake/build/bin/clever'),
    ['c', 'lib/nat/src/wasm/main.clvr', '--exe', '-o', cli],
    { cwd: root, stdio: 'inherit' })
}
console.log(process.version, process.platform, process.arch)
const samples = []
function compile(name, src, repeat = 1) {
  const input = '.work/' + name + '.natir'
  const output = '.work/' + name + '.wasm'
  writeFileSync(input, src)
  const times = []
  let bytes
  for (let i = 0; i < repeat; ++i) {
    const stats = execFileSync(cli, [input, '-o', output], { encoding: 'utf8' })
    const [parse, emit, size] = stats.trim().split(' ').map(Number)
    assert.equal(statSync(output).size, size)
    times.push([parse / 1e6, emit / 1e6, (parse + emit) / 1e6])
    const image = readFileSync(output)
    if (bytes) assert.deepEqual(image, bytes)
    bytes = image
  }
  const median = i => times.map(t => t[i]).sort((a,b) => a-b)[repeat >> 1].toFixed(3)
  samples.push({ name, runs: repeat, 'input B': Buffer.byteLength(src), 'parse+SSA ms': median(0),
    'emit ms': median(1), 'total ms': median(2), 'wasm B': bytes.length })
  if (!WebAssembly.validate(bytes)) {
    new WebAssembly.Module(bytes) // throw the detailed V8 diagnostic
    assert.fail(name)
  }
  return bytes
}

async function load(name, env = {}, src = read(name + '.natir'), repeat = 1) {
  const { instance } = await WebAssembly.instantiate(compile(name, src, repeat), { env })
  return instance.exports
}

// Exercise existing native bridge programs unchanged except for declaring
// their runtime dependencies and exporting the entry. Compare exact stdout.
const math = Object.fromEntries(['sin','cos','exp','log','floor','ceil','trunc','sqrt','pow','round']
  .map(name => ['__rt_' + name, Math[name]]))
math.__rt_round = x => x < 0 ? -Math.round(-x) : Math.round(x)
const declarations = `
${Object.keys(math).map(name => 'fun @' + name + '(' + (name.endsWith('pow') ? 'f64, f64' : 'f64') + '): f64').join('\n')}
fun @__rt_alloc(i64): i64
fun @__rt_print_u64(i64, i64): void
fun @__rt_print_i64(i64, i64): void
fun @__rt_print_hex(i64, i64, i64): void
fun @__rt_print_fbits(i64, i64): void
fun @__rt_nl(i64): void
fun @__rt_write(i64, i64, i64): i64
`
for (const name of ['atomics','atomics_wmem','bitmap','byte_shift','globals','indirect',
  'math','math_pow','large_frame','literal_tables','many_args','recurrence','rotate','simd','simplify_mem']) {
  const path = '../bridge/' + name
  const src = declarations + read(path + '.natir').replace('fun @main(): i64 {', 'fun @main(): i64 export {')
  let out = ''
  const e = await load(name, {
    ...math,
    __rt_print_u64(fd, x) { out += BigInt.asUintN(64,x) + '\n' },
    __rt_print_i64(fd, x) { out += x },
    __rt_print_hex(fd, x, n) { out += BigInt.asUintN(64,x).toString(16).padStart(Number(n),'0') },
    __rt_print_fbits(fd, x) {
      const bytes = Buffer.alloc(8)
      bytes.writeBigInt64BE(x)
      out += 'f64:0x' + bytes.toString('hex')
    },
    __rt_nl() { out += '\n' },
    __rt_write(fd, p, n) {
      out += Buffer.from(e.memory.buffer, Number(p), Number(n)).toString()
      return n
    }
  }, src)
  assert.equal(e.main(), 0n, name)
  const expected = read(path + '.expect')
  if (name.startsWith('math')) {
    const limit = BigInt(read(path + '.ulp'))
    const bits = str => str.trim().split('\n').map(line => BigInt(line.slice(4)))
    const actual = bits(out), reference = bits(expected)
    assert.equal(actual.length, reference.length)
    reference.forEach((b,i) => assert(actual[i] >= b-limit && actual[i] <= b+limit, name+' '+i))
  } else assert.equal(out, expected, name)
  console.log('PASS bridge', name)
}

// RFC 8439 section 2.1.1, paired with a zero quarter-round.
for (const stage of ['pre','post']) {
  const src = read('../../../nat-tv/fixtures/chacha-quarter-round.' + stage + '.ssa')
    .replace('): i32 {', '): i32 export {')
  const e = await load('chacha-' + stage, {}, src, 7)
  const x = [0x11111111, 0x01020304, 0x9b8d6f43, 0x01234567]
  const y = [0xea2a92f4, 0xcb1cf8ce, 0x4581472e, 0x5881c4bb]
  const z = [0,0,0,0]
  for (const [input, output] of [[x.concat(z),y.concat(z)],[z.concat(x),z.concat(y)]]) {
    assert.deepEqual(e.qrs2(...input).map(v => v >>> 0), output)
  }
}

// The other four bridge programs exercise native OS services or the native
// allocator. Check linkage and validation without running native side effects.
for (const name of ['alloc','files','process','tcp']) {
  const program = read('../bridge/' + name + '.natir').replace('): i64 {', '): i64 export {')
  const imports = new Map()
  for (const [,ret,sym,args] of program.matchAll(/call (i64 )?@(__rt_\w+)([^;\n]*)/g)) {
    const params = Array.from(args.matchAll(/%\d+/g), () => 'i64')
    imports.set(sym, `fun @${sym}(${params.join(', ')}): ${ret || 'void'}`)
  }
  const src = [...imports.values(),program].join('\n')
  const env = Object.fromEntries([...imports.keys()].map(k => [k, () => assert.fail(k)]))
  await load(name,env,src)
  console.log('LINK bridge', name)
}

const c = await load('control', {}, undefined, 7)
assert.deepEqual([-6,0,1,2,8].map(c.choose),[6,1,0,4,64])
for (let n = 0; n <= 21; ++n) {
  assert.deepEqual(c.swap(7,9,n), n > 20 ? [0,0,0] : n % 2 ? [9,7,7] : [7,9,n ? 9 : 0])
  for (const start of [0,1]) assert.equal(c.dispatch(start,n), start ^ (n & 1))
  let expected = 0
  for (let i = n; i; --i) expected += i * Math.floor(n / i)
  assert.equal(c.nested(n), expected)
}
// Cumulative frames exceed 4 MiB without restoration.
for (let i = 0; i < 4; ++i) assert.equal(c.fib(20n),6765n)

const m = await load('memory')
assert.deepEqual(m.data(0n),[97n,97n])
assert.deepEqual(m.data(3n),[-1n,255n])
assert.deepEqual(m.array(-7n,1.125,Math.PI,0x180fe),[-7n,1.125,Math.PI,0x180fe,-32514,254])
const trap = fn => assert.throws(fn, WebAssembly.RuntimeError)
trap(m.stop)
trap(() => m.data(4n))
trap(() => m.peek(0n))
trap(() => m.peek(0x100000001n))
trap(() => m.peek(BigInt(m.memory.buffer.byteLength)))
const pages = m.__wasm_memory_size()
assert.equal(m.__wasm_memory_grow(1), pages)
assert.equal(m.__wasm_memory_size(), pages + 1)
const p = m.__rt_alloc(1n)
assert.equal(p % 64n,0n)
assert.equal(m.__rt_alloc(200000n),p + 64n)
assert(m.__wasm_memory_size() > pages + 1)
new DataView(m.memory.buffer).setInt32(Number(p),-17,true)
assert.equal(m.peek(p + 1n),-17)
trap(() => m.__rt_alloc(-1n))
assert.equal(m.__rt_alloc(2n),p + 200064n)

const f = await load('float', {
  host: x => x + 1n, syscall_91: x => x * 2n,
  fma(a,b,c) { assert.deepEqual([a,b,c], [1,1,1]); return 2 }
})
assert.deepEqual(f.imports(3n), [8n,2])
assert.deepEqual(f.floats(0.5,10), [3,4,3,4,-4,2,2,0.5,0,0])
assert.deepEqual(f.floats(NaN,1).slice(-2), [1,1])
assert.deepEqual(f.casts(-1,-27n),[2**32,-27,2n**32n,-27,2**32,-27])

// What the optimizer removes, and what it has to keep.
const bytesOf = name => readFileSync('.work/' + name + '.wasm')
const o = await load('optimize') // no import object entries: @unused_import must be gone
const optimized = bytesOf('optimize')
assert.equal(WebAssembly.Module.imports(new WebAssembly.Module(optimized)).length, 0)
assert(!optimized.includes('unreachable text'), 'unused data')
assert(!optimized.includes(0x0e), 'br_table for reducible loops')
assert(optimized.includes(Buffer.from([0x41, 7, 0x78])), 'no rotr')
for (const x of [0n, 1n, 5n, -7n, 2n ** 40n + 9n]) {
  const a = BigInt.asIntN(64, x * 3n), b = x + 3n
  assert.equal(o.order(x), BigInt.asIntN(64, (b - a * 3n) * (a + 3n) - a))
}
for (let n = 0; n < 12; ++n) {
  let sum = 0
  for (let i = 0; i < n; ++i) sum += i * (i + 1) / 2
  assert.equal(o.triangle(n), sum)
}
assert.equal(o.rotate(0x12345678), (0x12345678 >>> 7 | 0x12345678 << 25) | 0)
new Int32Array(o.memory.buffer, 4096, 3).set([50, 8, -3])
assert.equal(o.fields(4096n), -126)
assert.equal(new Int32Array(o.memory.buffer, 4108, 1)[0], -126)
for (const at of [2n ** 32n - 12n, 2n ** 32n - 4n, 2n ** 32n, 2n ** 32n + 4096n, -4n]) trap(() => o.fields(at))
assert.equal(new Int32Array(o.memory.buffer, 4108, 1)[0], -126)

// Differential integer tests, including signed LEB boundaries and carries.
const binary = ['add','sub','mul','udiv','sdiv','urem','srem','and','or','xor',
  'shl','lshr','ashr','rotl','rotr','umulh','smulh','umin','umax']
const unary = ['clz','ctz','popcnt','bswap']
const cond = ['eq','ne','ult','ule','ugt','uge','slt','sle','sgt','sge']
function integers(width) {
  const t = 'i' + width
  const lines = [...binary.map(op => op + ' ' + t + ' %0, %1'),
    ...unary.map(op => op + ' ' + t + ' %0'),
    ...cond.map(cc => 'icmp i1 ' + cc + ' %0, %1'),
    ...['adc','adco','sbc','sbco'].map(op => op + (op.endsWith('o') ? ' i1' : ' ' + t) + ' %0, %1, %2')]
  return `fun @int${width}(${t}, ${t}, i1): ${t} export {
b0:
  %0 = param ${t} #0
  %1 = param ${t} #1
  %2 = param i1 #2
${lines.map((s,i) => '  %' + (i+3) + ' = ' + s).join('\n')}
  ret ${lines.map((_,i) => '%' + (i+3)).join(', ')}
}
`
}
function packed(width) {
  const t = 'i' + width, v = 'v' + (128/width) + t
  const ops = [...binary, ...unary]
  return `fun @packed${width}(${t}, ${t}): ${t} export {
b0:
  %0 = param ${t} #0
  %1 = param ${t} #1
  %2 = splat ${v} %0
  %3 = splat ${v} %1
${ops.map((op,i) => {
  const b = unary.includes(op) ? '' : ['shl','lshr','ashr','rotl','rotr'].includes(op) ? ', %1' : ', %3'
  return `  %${4+2*i} = ${op} ${v} %2${b}
  %${5+2*i} = extract ${t} #1 %${4+2*i}`
}).join('\n')}
  ret ${ops.map((_,i) => '%' + (5+2*i)).join(', ')}
}
`
}
const widths = [8,16,32,64]
const simd = await load('packed', {}, widths.map(packed).join(''))
const ints = await load('integer', {}, widths.map(integers).join(''), 7)
for (const w of widths) {
  const n = BigInt(w), mod = 1n << n, mask = mod - 1n
  const signed = x => BigInt.asIntN(w,x)
  const arg = x => w === 64 ? signed(x) : Number(x)
  const result = x => w === 64 ? signed(x) : Number(w === 32 ? signed(x) : x & mask)
  const run = ints['int' + w]
  trap(() => run(arg(1n),arg(0n),0))
  for (const a of [0n,1n,63n,64n,127n,128n,mod/2n,mask-1n,mask,0x8123abcd98765432n & mask]) {
    for (const b of [1n,3n,n-1n,mod/2n,mask,0xfabc981023457689n & mask]) {
      if (a === mod/2n && b === mask) continue
      const sa = signed(a), sb = signed(b), k = b % n
      const bits = a.toString(2).padStart(w,'0')
      const swap = BigInt('0x' + a.toString(16).padStart(w/4,'0').match(/../g).reverse().join(''))
      const values = [a+b,a-b,a*b,a/b,sa/sb,a%b,sa%sb,a&b,a|b,a^b,a<<k,a>>k,sa>>k,
        (a<<k)|(a>>(n-k)),(a>>k)|(a<<(n-k)),(a*b)>>n,(sa*sb)>>n,a<b?a:b,a>b?a:b,
        BigInt(bits.match(/^0*/)[0].length),BigInt(bits.match(/0*$/)[0].length),
        BigInt(bits.replaceAll('0','').length),swap]
      if (b < n) assert.deepEqual(simd['packed'+w](arg(a),arg(b)),values.map(result), 'packed i'+w)
      const cmp = [a===b,a!==b,a<b,a<=b,a>b,a>=b,sa<sb,sa<=sb,sa>sb,sa>=sb]
      for (const carry of [0n,1n]) {
        const actual = run(arg(a),arg(b),Number(carry))
        const expected = [...values.map(result), ...cmp.map(Number), result(a+b+carry),
          Number(a+b+carry >= mod), result(a-b-carry), Number(a < b+carry)]
        if (b >= n) { actual.splice(10,3); expected.splice(10,3) } // unspecified shifts
        assert.deepEqual(actual, expected, `i${w} ${a} ${b} carry ${carry}`)
      }
    }
  }
}

const literalValues = [-1n,0n,63n,64n,127n,128n,-64n,-65n,-128n,-129n,2n**31n-1n,-(2n**31n),2n**63n-1n,-(2n**63n)]
const literals = await load('leb', {}, [32,64].map(w => `fun @leb${w}(): i${w} export {
b0:
${literalValues.map((v,i) => '  %'+i+' = const i'+w+' #'+v).join('\n')}
  ret ${literalValues.map((_,i) => '%'+i).join(', ')}
}
`).join(''))
assert.deepEqual(literals.leb32(), literalValues.map(v => Number(BigInt.asIntN(32,v))))
assert.deepEqual(literals.leb64(), literalValues)

const tuples = await load('tuple')
assert.deepEqual(tuples.late(7n), [7n,21n,42n])
assert.deepEqual(tuples.project(7n), [16n,2.5,42n])
assert.deepEqual((await load('vector')).vectors(5,1.5,9), [96,24,-2147483648,4.5,-3,144,200])

// Vector constants, byte shuffles from one or two table lookups and rotations by constants, on
// the 32 bytes at @bytes. The result is two i64.
{
  let state = 77
  const next = n => (state = Math.imul(state, 1103515245) + 12345 >>> 0) % 65536 % n
  const lanes = [[8,'v16i8'], [16,'v8i16'], [32,'v4i32'], [64,'v2i64']]
  const word = bytes => bytes.reduceRight((w, b) => w << 8n | BigInt(b), 0n)
  const source = Array.from({ length: 32 }, () => next(256))
  const a = source.slice(0, 16), b = source.slice(16)
  const tests = []
  const constant = (name, bytes) => `
  %l${name} = const i64 #${word(bytes.slice(0,8))}
  %h${name} = const i64 #${word(bytes.slice(8))}
  %s${name} = splat v2i64 %l${name}
  %t${name} = insert v2i64 #1 %s${name}, %h${name}
  %${name} = bitcast v16i8 %t${name}`
  for (let i = 0; i < 60; ++i) {
    // an index of 16 or more reads as zero
    const mask = Array.from({ length: 16 }, () => i % 4 == 0 ? next(16) : i % 4 == 1 ? next(24) : next(32))
    const first = mask.map(x => x < 16 ? x : 255), second = mask.map(x => x >= 16 ? x - 16 : 255)
    if (i % 4 < 2) tests.push([`${constant('m', first)}
  %r = vtbl1 v16i8 %a, %m`, first.map(x => a[x] ?? 0)])
    else if (i % 4 == 2) tests.push([`${constant('m', first)}${constant('n', second)}
  %x = vtbl1 v16i8 %a, %m
  %y = vtbl1 v16i8 %b, %n
  %r = or v16i8 %x, %y`, mask.map(x => source[x])])
    else tests.push([`${constant('m', mask)}
  %r = xor v16i8 %a, %m`, a.map((x, j) => x ^ mask[j])])
  }
  for (const [bits, type] of lanes) for (const op of ['rotl', 'rotr']) for (let n = 0; n < bits; n += bits > 16 ? 4 : 1) {
    const size = bits / 8, left = BigInt(op == 'rotl' ? n : (bits - n) % bits)
    const want = Array.from({ length: 16 / size }, (_, j) => {
      const x = word(a.slice(j * size, (j + 1) * size))
      const y = BigInt.asUintN(bits, x << left | x >> (BigInt(bits) - left))
      return Array.from({ length: size }, (_, k) => Number(y >> BigInt(8 * k) & 255n))
    }).flat()
    tests.push([`
  %w = bitcast ${type} %a
  %n = const ${type.replace(/v\d+/, '')} #${n}
  %z = ${op} ${type} %w, %n
  %r = bitcast v16i8 %z`, want])
  }
  const numbered = text => {
    const ids = new Map()
    return text.replace(/%\w+/g, name => '%' + (ids.has(name) ? ids : ids.set(name, ids.size)).get(name))
  }
  const src = `global mut #0 align 16 str "${source.map(x => '\\x' + x.toString(16).padStart(2, '0')).join('')}"
` + tests.map(([body], i) => `fun @t${i}(): (i64, i64) export {
b0:${numbered(`
  %p = gaddr i64 #0
  %q = const i64 #16
  %o = add i64 %p, %q
  %a = load v16i8 %p
  %b = load v16i8 %o${body}
  %d = bitcast v2i64 %r
  %e = extract i64 #0 %d
  %f = extract i64 #1 %d
  ret %e, %f`)}
}
`).join('')
  const image = compile('vec128', src)
  // rotl by eight on v4i32 permutes bytes within each little-endian lane.
  assert(image.includes(Buffer.from([0xfd, 13, 3,0,1,2, 7,4,5,6, 11,8,9,10, 15,12,13,14])),
    'missing i8x16.shuffle for v4i32 rotl 8')
  const run = new WebAssembly.Instance(new WebAssembly.Module(image)).exports
  tests.forEach(([, want], i) => assert.deepEqual(run['t' + i]().map(x => BigInt.asUintN(64, x)),
    [word(want.slice(0, 8)), word(want.slice(8))], tests[i][0]))
}

// Exercise structural lowering and fallback on reproducible graphs. Each
// node has a countdown phi, exits at zero and otherwise takes one of two
// edges by parity. Compare with an independent walk of the adjacency list.
let seed = 12573
function random(n) {
  seed = (Math.imul(seed,1664525) + 1013904223) >>> 0
  return (seed >>> 8) % n
}
const graphs = []
let cfg = ''
for (let f = 0; f < 64; ++f) {
  const n = 3 + random(10)
  const edges = Array.from({length:n}, () => [random(n),random(n)])
  graphs.push(edges)
  cfg += `fun @walk${f}(i32): i32 export {
b0:
  %0 = param i32 #0
  %1 = const i32 #1
  %2 = const i32 #0
  br b1
`
  edges.forEach(([a,b],j) => {
    const incoming = j === 0 ? ['[b0: %0]'] : []
    edges.forEach((pair,k) => {
      if (pair.includes(j)) incoming.push(`[b${n+k+1}: %${10*k+5}]`)
    })
    const v = 10*j+3
    cfg += `b${j+1}:
  %${v} = ${incoming.length ? "phi i32 " + incoming.join(", ") : "const i32 #0"}
  %${v+1} = icmp i1 eq %${v}, %2
  cbr %${v+1}, b${2*n+j+1}, b${n+j+1}
b${n+j+1}:
  %${v+2} = sub i32 %${v}, %1
  %${v+3} = trunc i1 %${v}
  cbr %${v+3}, b${b+1}, b${a+1}
b${2*n+j+1}:
  %${v+4} = const i32 #${j}
  ret %${v+4}
`
  })
  cfg += '}\n'
}
const walks = await load('graphs', {}, cfg, 7)
graphs.forEach((edges,f) => {
  for (let steps = 0; steps < 32; ++steps) {
    let node = 0
    for (let k = steps; k; --k) node = edges[node][k % 2]
    assert.equal(walks['walk'+f](steps), node, 'walk' + f)
  }
})

// Many small functions stress section lengths, index LEBs and arena sizing.
// A long use chain should stay on the expression stack without more locals.
const batch = Array.from({length:1000}, (_,i) => `fun @f${i}(i64): i64 export {
b0:
  %0 = param i64 #0
  %1 = const i64 #${i-500}
  %2 = add i64 %0, %1
  ret %2
}
`).join('')
const many = await load('batch', {}, batch, 7)
for (let i = 0; i < 1000; ++i) assert.equal(many['f'+i](500n), BigInt(i))
const chain = `fun @chain(i32): i32 export {
b0:
  %0 = param i32 #0
  %1 = const i32 #1
${Array.from({length:10000}, (_,i) => '  %'+(i+2)+' = add i32 %'+(i ? i+1 : 0)+', %1').join('\n')}
  ret %10001
}
`
const long = await load('chain', {}, chain, 7)
assert.equal(long.chain(17), 10017)
assert(statSync('.work/chain.wasm').size < 31000, 'stackification regression')

for (const [src,msg] of [
  ['fun @bad(): i32 {\nb0:\n  ret %0\n}\n', /never defined/],
  ['fun @bad(): void {\n  slot #0 size 4294967296\nb0:\n  ret\n}\n', /stack frame exceeds/],
  ['fun @bad(): i32 {\nb0:\n  %0 = const i64 #0\n  ret %0\n}\n', /return differs/]
]) {
  writeFileSync('.work/bad.natir', src)
  const res = spawnSync(cli, ['.work/bad.natir','-o','.work/bad.wasm'], { encoding: 'utf8' })
  assert.equal(res.status,1)
  assert.match(res.stderr,msg)
}
// Sizes that a change must not give back. The first backend took 30563,
// 26988, 8783, 2714, 751 and 300 bytes.
for (const [name, limit] of Object.entries({ batch: 18000, graphs: 24000, packed: 6500, integer: 1700,
  control: 550, 'chacha-post': 240 })) {
  assert(bytesOf(name).length <= limit, `${name}: ${bytesOf(name).length} bytes, limit ${limit}`)
}
console.table(samples)
console.log('PASS', samples.length, 'modules, including 2048 CFG walks and deterministic benchmarks')
