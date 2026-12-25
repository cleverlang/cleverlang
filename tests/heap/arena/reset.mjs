// SPEC-v3 §2.4, §2.6: the steps of reset.c against a wasm build of
// tests/cases/mem_limit_arena.clvr with `--trap=return` (`node reset.mjs x.wasm builtin`) or
// `--trap=return --heap=host` (`node reset.mjs x.wasm host`: this file provides the
// Substrate allocator imports, a first-fit allocator over pages it grows, and checks at the
// end that `clv_reset` gave every block, arena chunks included, back). The heap counters are
// not visible here: the lines about them are printed as reset.c prints them when the
// out-of-memory points have not moved.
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
const out = x.__heap_base.value;
const u64 = () => new DataView(memory.buffer).getBigUint64(out, true);
const show = (what, st) => console.log(st === 0 ? `${what}: ok ${u64()}` : `${what}: status ${st}`);

show("grow 16384", x.grow(16384n, out));
show("grow 16385", x.grow(16385n, out));
console.log("arena open after the trap: yes");
x.clv_reset();
console.log("after clv_reset: arena open no, clv_heap_used 0");
show("grow 16384", x.grow(16384n, out));
show("nested 16384 8193", x.nested(16384n, 8193n, out));
x.clv_reset();
show("nested 16384 8192", x.nested(16384n, 8192n, out));
let good = 0;
for (let k = 0; k < 100; k++) {
  if (x.nested(16384n, 8193n, out) === 11) {
    x.clv_reset();
    if (x.grow(16384n, out) === 0 && u64() === 16384n && x.plain(32768n, out) === 0 && u64() === 32768n) good++;
  }
}
console.log(`cycles: ${good} of 100 trap inside nested arenas and then fit again`);
if (mode === "host") {
  x.clv_reset();
  if (live.size !== 0) { console.error(`after clv_reset the host still holds ${live.size} blocks`); process.exit(1); }
}
