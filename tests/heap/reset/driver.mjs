// SPEC-v3 §2.4: the steps of driver.c against a wasm build of reset.clvr with `--trap=return`
// (`node driver.mjs reset.wasm builtin`) or with `--trap=return --heap=host`
// (`node driver.mjs reset.wasm host`: this file provides `ext_allocator_malloc_version_1`
// and `ext_allocator_free_version_1`, a first-fit allocator over pages it grows, and checks
// at the end that `clv_reset` gave every block back). Prints the lines of reset.expect.
import { readFileSync } from "node:fs";

const [file, mode] = process.argv.slice(2);
let memory;
const live = new Map(); // address -> size
const free = [];        // [address, size]
let top = 0, end = 0;
const env = {
  ext_allocator_malloc_version_1(size) {
    const n = (size + 15) & ~15;
    const i = free.findIndex(([, s]) => s >= n);
    let p;
    if (i >= 0) { p = free[i][0]; free.splice(i, 1); }
    else {
      if (top === 0) top = end = memory.buffer.byteLength;
      if (end - top < n) {
        const pages = Math.ceil((n - (end - top)) / 65536);
        memory.grow(pages);
        end += pages * 65536;
      }
      p = top;
      top += n;
    }
    live.set(p, n);
    return p;
  },
  ext_allocator_free_version_1(p) {
    const n = live.get(p);
    if (n === undefined) { console.error(`free of ${p}: not a live block`); process.exit(1); }
    live.delete(p);
    free.push([p, n]);
  },
};
const imports = mode === "host" ? { env } : {};
const { instance } = await WebAssembly.instantiate(readFileSync(file), imports);
const x = instance.exports;
memory = x.memory;
const base = x.__heap_base.value;
const out = base, arr = base + 64;
const u64 = () => new DataView(memory.buffer).getBigUint64(out, true);
const show = (what, st, v) => console.log(st === 0 ? `${what}: ok ${v()}` : `${what}: status ${st}`);
const M = (1n << 64n) - 1n;

show("sum 2 3", x.sum(2n, 3n, out), u64);
show("sum max 1", x.sum(M, 1n, out), u64);
show("sum 2 3 before reset", x.sum(2n, 3n, out), u64);
console.log(`trap status: ${x.clv_trap_status()}`);
x.clv_reset();
console.log(`trap status after reset: ${x.clv_trap_status()}`);
show("sum 2 3", x.sum(2n, 3n, out), u64);
show("grow 32768", x.grow(32768n, out), u64);
show("grow 32769", x.grow(32769n, out), u64);
x.clv_reset();
show("grow 32768", x.grow(32768n, out), u64);
{
  const dv = new DataView(memory.buffer);
  [1n, 2n, 3n, 4n].forEach((v, i) => dv.setBigUint64(arr + 8 * i, v, true));
}
show("poke 2", x.poke(arr, 2n), () => new DataView(memory.buffer).getBigUint64(arr + 16, true));
show("poke 4", x.poke(arr, 4n), () => 0);
x.clv_reset();
{
  const st = x.wide(M, M, out);
  const dv = new DataView(memory.buffer);
  const lo = dv.getBigUint64(out, true), hi = dv.getBigUint64(out + 8, true);
  const h = (v) => v.toString(16).padStart(16, "0");
  console.log(`wide max max: ${st === 0 ? "ok" : "status"} ${h(hi)}${h(lo)}`);
}
let good = 0;
for (let k = 0; k < 100; k++) {
  if (x.grow(32769n, out) === 11) {
    x.clv_reset();
    if (x.grow(32768n, out) === 0 && u64() === 32768n) good++;
  }
}
console.log(`cycles: ${good} of 100 trap at 32769 and then fit 32768`);
if (mode === "builtin") {
  // pages the host obtains with `memory.grow` between two allocations stay the host's, also
  // after `clv_reset` (a fresh instance: its heap is still small when the host grows it)
  const y = (await WebAssembly.instantiate(readFileSync(file), {})).instance.exports;
  const o = y.__heap_base.value;
  const ok = (st) => { if (st !== 0) { console.error(`host pages: status ${st}`); process.exit(1); } };
  ok(y.grow(16n, o));
  const at = y.memory.grow(2) * 65536;
  new Uint8Array(y.memory.buffer, at, 131072).fill(0x5a);
  const intact = (when) => {
    if (new Uint8Array(y.memory.buffer, at, 131072).some((b) => b !== 0x5a)) {
      console.error(`the heap wrote to pages of the host (${when})`);
      process.exit(1);
    }
  };
  ok(y.grow(32768n, o));
  intact("after its growth");
  for (let k = 0; k < 3; k++) {
    if (y.sum(M, 1n, o) !== 1) { console.error("host pages: no trap"); process.exit(1); }
    y.clv_reset();
    ok(y.grow(32768n, o));
    intact("after clv_reset");
  }
}
if (mode === "host") {
  x.clv_reset();
  if (live.size !== 0) { console.error(`after clv_reset the host still holds ${live.size} blocks`); process.exit(1); }
}
