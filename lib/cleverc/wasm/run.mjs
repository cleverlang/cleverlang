// cleverc in WebAssembly under node: node wasm/run.mjs [--wasm FILE] COMMAND FILE... -o OUT
// Every FILE (and the files a build reads next to them) is copied into the module's in-memory
// file system under its own path; after the run, the files the core wrote (OUT and the
// runtime files next to it) are written back to the real file system.
import fs from 'node:fs';
import path from 'node:path';
const argv = process.argv.slice(2);
let wasmPath = new URL('../out/wasm/cleverc.wasm', import.meta.url).pathname;
if (argv[0] === '--wasm') { wasmPath = argv[1]; argv.splice(0, 2); }
const bytes = fs.readFileSync(wasmPath);
let mem;
const dec = new TextDecoder();
const out = { 1: [], 2: [] };
class Exit extends Error { constructor(code) { super('exit ' + code); this.code = code; } }
const { instance } = await WebAssembly.instantiate(bytes, {
  env: {
    host_write: (fd, p, n) => { out[fd === 2 ? 2 : 1].push(Buffer.from(new Uint8Array(mem.buffer, p, n))); },
    host_exit: (code) => { throw new Exit(code); },
  },
});
const x = instance.exports;
mem = x.memory;
const put = (b) => { const p = x.w_alloc(b.length); new Uint8Array(mem.buffer, p, b.length).set(b); return p; };
const enc = (s) => Buffer.from(s, 'utf8');
// the input files: the arguments that name existing files, and the .clvr / clever.toml files
// of their directories (a package build reads them)
const seen = new Set();
const addFile = (f) => {
  if (seen.has(f) || !fs.existsSync(f) || !fs.statSync(f).isFile()) return;
  seen.add(f);
  const d = fs.readFileSync(f); const pb = enc(f);
  x.w_fs_put(put(pb), pb.length, put(d), d.length);
};
const addTree = (dir) => {
  if (!fs.existsSync(dir) || !fs.statSync(dir).isDirectory()) return;
  for (const e of fs.readdirSync(dir)) {
    const p = path.join(dir, e);
    const st = fs.statSync(p);
    if (st.isDirectory()) {
      if (e !== '.git' && e !== 'out' && e !== 'node_modules') addTree(p);
    } else if (e.endsWith('.clvr') || e === 'clever.toml') {
      addFile(p);
    }
  }
};
let outFile = null;
for (let i = 0; i < argv.length; i++) {
  const a = argv[i];
  if (a === '-o') { outFile = argv[i + 1]; }
  else if (a === '--std' || a === '--prelude') {
    // a library directory: every source file of it (including nested src/ modules)
    addTree(argv[i + 1]);
  }
  else if (i > 0 && argv[i - 1] !== '-o' && argv[i - 1] !== '--std' && argv[i - 1] !== '--prelude') {
    addFile(a);
    // a package directory (clever.toml in dir or above src/): its files too
    let dir = path.dirname(a);
    let pkgRoot = null;
    for (let depth = 0; depth < 8; depth++) {
      if (fs.existsSync(path.join(dir, 'clever.toml'))) { pkgRoot = dir; break; }
      const parent = path.dirname(dir);
      if (parent === dir) break;
      dir = parent;
    }
    if (pkgRoot) {
      addFile(path.join(pkgRoot, 'clever.toml'));
      const srcDir = path.join(pkgRoot, 'src');
      if (fs.existsSync(srcDir) && fs.statSync(srcDir).isDirectory()) addTree(srcDir);
      else addTree(pkgRoot);
    }
  }
  const ab = enc(a); x.w_arg(put(ab), ab.length);
}
let code = 0;
const t0 = process.hrtime.bigint();
try { code = x.w_main(); } catch (e) { if (e instanceof Exit) code = e.code; else throw e; }
const ms = Number(process.hrtime.bigint() - t0) / 1e6;
process.stdout.write(Buffer.concat(out[1]));
process.stderr.write(Buffer.concat(out[2]));
if (outFile && code === 0) {
  const dir = path.dirname(outFile);
  for (const f of [outFile, path.join(dir, 'clv_prelude.h'), path.join(dir, 'clv_rt.c'), outFile.replace(/\.c$/, '.h')]) {
    const pb = enc(f); const n = x.w_fs_len(put(pb), pb.length);
    if (n > 0) { const p = x.w_fs_get(put(pb), pb.length); fs.mkdirSync(path.dirname(f), { recursive: true }); fs.writeFileSync(f, Buffer.from(new Uint8Array(mem.buffer, p, n))); }
  }
}
if (process.env.CLEVERC_WASM_TIME) process.stderr.write(`wasm run: ${ms.toFixed(1)} ms\n`);
process.exit(code);
