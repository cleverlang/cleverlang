// SPEC-v3 §4.4, §4.9: a wasm host for programs with `main(io: Io)`: the members of the
// standard capabilities as imports of module `env`, as runtime/clever_io.c implements them
// (CLEVER_CLOCK / CLEVER_SEED fix the oracles), standard input from this process.
// `node main.mjs prog.wasm` builds the run's `Io` above `__heap_base` (standard output 1,
// standard error 2, every counter 0), gives every other parameter of `clever_main` a zeroed
// 4 KiB block (the zero model value of a capability), and calls it. The arguments after the
// module are the program's (`Io.args`). Files (`Fs`) are confined to CLEVER_ROOT (else the
// current directory) with the path rules of runtime/clever_io.c; the network (`Net`) is the
// oracle of CLEVER_NET, as in the interpreter: Node has no blocking sockets, so without
// CLEVER_NET every network operation fails. Added 2026-11-15 (SPEC-v3 §4.13): `In.read`,
// `Clock.wallNow`, mode 3, `readAt`/`writeAt`/`seek`/`truncate`/`sync`/`syncDir`/`rename`/
// `mtime` (each handle keeps its own position, as a file descriptor does), the environment
// (`Io.args.env`), the oracle's `listenOn`/`connectTimeout`/`recvTimeout`/`shutdown`/
// `setNoDelay`/`peerAddr`, and the exit status of `main(io: Io): U8`.
import * as fs from "node:fs";
import { readFileSync, writeSync } from "node:fs";
import { join } from "node:path";

const M64 = (1n << 64n) - 1n;
let memory;
const dv = () => new DataView(memory.buffer);
const ld = (p) => dv().getBigUint64(p, true);
const st = (p, v) => dv().setBigUint64(p, BigInt.asUintN(64, v), true);
const input = (() => { try { return readFileSync(0); } catch { return Buffer.alloc(0); } })();
const env = (n) => (process.env[n] ? BigInt(process.env[n]) : null);
const out = (log, bytes, nl) => {
  const fd = ld(log) === 2n ? 2 : 1;
  const b = nl ? Buffer.concat([Buffer.from(bytes), Buffer.from("\n")]) : Buffer.from(bytes);
  if (b.length) writeSync(fd, b);
  st(log + 8, ld(log + 8) + BigInt(b.length));
  st(log + 16, ld(log + 16) + (nl ? 1n : 0n));
};
const bytes = (p, n) => new Uint8Array(memory.buffer, p, Number(n));
function splitmix(seed, n) {
  let z = BigInt.asUintN(64, seed + (n + 1n) * 0x9E3779B97F4A7C15n);
  z = BigInt.asUintN(64, (z ^ (z >> 30n)) * 0xBF58476D1CE4E5B9n);
  z = BigInt.asUintN(64, (z ^ (z >> 27n)) * 0x94D049BB133111EBn);
  return z ^ (z >> 31n);
}
const FAIL = (1n << 64n) - 1n;
const AGAIN = FAIL - 1n;
const progArgs = process.argv.slice(3).map((a) => Buffer.from(a));
const root = process.env.CLEVER_ROOT || ".";
const dirs = [""];
const fdOf = new Map();   // handle -> { fd, mode, pos }
let nextH = 1;
function relPath(dir, p, n) {
  const rel = Buffer.from(bytes(p, n)).toString("utf8");
  if (Number(dir) >= dirs.length || rel.length === 0) return null;
  if (rel.split("/").some((c) => c === "" || c === "." || c === ".." || c.includes("\0"))) return null;
  return dirs[Number(dir)] ? dirs[Number(dir)] + "/" + rel : rel;
}
const host = (rel) => join(root, rel);
// the view's own directory for `.`, else the path below it
const selfOrPath = (o, p, n) => {
  const raw = Buffer.from(bytes(p, n));
  if (raw.length === 1 && raw[0] === 46) return Number(ld(o)) < dirs.length ? dirs[Number(ld(o))] : null;
  return relPath(ld(o), p, n);
};
// up to buf.length bytes at `pos` (as far as the file goes)
const preadAll = (fd, buf, pos) => {
  let got = 0;
  while (got < buf.length) {
    const r = fs.readSync(fd, buf, got, buf.length - got, pos + got);
    if (r === 0) break;
    got += r;
  }
  return got;
};
const fsOp = (o) => { st(o + 16, ld(o + 16) + 1n); return ld(o + 8) !== 0n; };
const statOf = (p) => { try { return fs.statSync(p); } catch { return null; } };
// the network oracle
const peers = (() => {
  const f = process.env.CLEVER_NET;
  if (!f) return null;
  const out = [];
  for (const line of readFileSync(f, "latin1").split("\n")) {
    if (!line) continue;
    const b = [];
    for (let i = 0; i < line.length; i++) {
      const c = line[i];
      if (c === "\\" && i + 1 < line.length) {
        const d = line[i + 1];
        if (d === "n") { b.push(10); i++; }
        else if (d === "x") { b.push(parseInt(line.slice(i + 2, i + 4), 16)); i += 3; }
        else { b.push(d.charCodeAt(0)); i++; }
      } else b.push(c.charCodeAt(0));
    }
    out.push(Buffer.from(b));
  }
  return out;
})();
const netHs = [];   // handle - 1 -> { listener, port } | { data, pos } | null
let nextPeer = 0;
const netOp = (o) => st(o + 8, ld(o + 8) + 1n);
const peer = () => {
  if (!peers || nextPeer >= peers.length) return 0n;
  netHs.push({ data: peers[nextPeer], pos: 0, idx: nextPeer, shut: false });
  nextPeer++;
  return BigInt(netHs.length);
};
const netGet = (h) => (h >= 1n && h <= BigInt(netHs.length) ? netHs[Number(h) - 1] : null);
const escape = (b) => {
  let s = "";
  for (const x of b) {
    if (x === 10) s += "\\n";
    else if (x === 92) s += "\\\\";
    else if (x >= 32 && x < 127) s += String.fromCharCode(x);
    else s += "\\x" + x.toString(16).padStart(2, "0");
  }
  return s;
};
const recv = (o, c, b, n) => {
  netOp(o);
  const h = netGet(c);
  if (!h || h.listener || h.poller || h.udp) return FAIL;
  const k = Math.min(h.data.length - h.pos, Number(n));
  bytes(b, n).set(h.data.subarray(h.pos, h.pos + k));
  h.pos += k;
  return BigInt(k);
};
const envOf = (p, n) => {
  const v = process.env[Buffer.from(bytes(p, n)).toString("utf8")];
  return v === undefined ? null : Buffer.from(v);
};
const imports = { env: {
  ioEnvLen: (p, n) => { const v = envOf(p, n); return v === null ? FAIL : BigInt(v.length); },
  ioEnvByte: (p, n, k) => { const v = envOf(p, n); return v !== null && k < BigInt(v.length) ? BigInt(v[Number(k)]) : 0n; },
  ioArgCount: () => BigInt(progArgs.length),
  ioArgLen: (i) => (i < BigInt(progArgs.length) ? BigInt(progArgs[Number(i)].length) : 0n),
  ioArgByte: (i, k) => {
    const a = i < BigInt(progArgs.length) ? progArgs[Number(i)] : null;
    return a && k < BigInt(a.length) ? BigInt(a[Number(k)]) : 0n;
  },
  clever_fs_open: (o, p, n, mode) => {
    const ro = fsOp(o);
    const rel = relPath(ld(o), p, n);
    if (rel === null) return 0n;
    const s = statOf(host(rel));
    let fd = -1;
    try {
      if (mode === 0n) { if (s && s.isFile()) fd = fs.openSync(host(rel), "r"); }
      else if (!ro && (mode === 1n || mode === 2n || mode === 3n) && !(s && s.isDirectory()))
        fd = fs.openSync(host(rel), mode === 1n ? "w" : mode === 2n ? "a" : s ? "r+" : "w+");
    } catch { fd = -1; }
    if (fd < 0) return 0n;
    fdOf.set(nextH, { fd, mode: Number(mode), pos: 0 });
    return BigInt(nextH++);
  },
  clever_fs_read: (o, h, b, n) => {
    fsOp(o);
    const f = fdOf.get(Number(h));
    if (f === undefined || (f.mode !== 0 && f.mode !== 3)) return FAIL;
    const got = preadAll(f.fd, bytes(b, n), f.pos);
    f.pos += got;
    return BigInt(got);
  },
  clever_fs_write: (o, h, b, n) => {
    fsOp(o);
    const f = fdOf.get(Number(h));
    if (f === undefined || f.mode === 0) return FAIL;
    const buf = bytes(b, n);
    let put = 0;
    while (put < buf.length) put += fs.writeSync(f.fd, buf, put, buf.length - put, f.mode === 2 ? null : f.pos + put);
    if (f.mode !== 2) f.pos += put;
    return BigInt(put);
  },
  clever_fs_close: (o, h) => {
    fsOp(o);
    const f = fdOf.get(Number(h));
    if (f === undefined) return FAIL;
    fs.closeSync(f.fd);
    fdOf.delete(Number(h));
    return 0n;
  },
  clever_fs_read_at: (o, h, off, b, n) => {
    fsOp(o);
    const f = fdOf.get(Number(h));
    if (f === undefined || (f.mode !== 0 && f.mode !== 3)) return FAIL;
    return BigInt(preadAll(f.fd, bytes(b, n), Number(off)));
  },
  clever_fs_write_at: (o, h, off, b, n) => {
    fsOp(o);
    const f = fdOf.get(Number(h));
    if (f === undefined || (f.mode !== 1 && f.mode !== 3)) return FAIL;
    const buf = bytes(b, n);
    let put = 0;
    while (put < buf.length) put += fs.writeSync(f.fd, buf, put, buf.length - put, Number(off) + put);
    return BigInt(put);
  },
  clever_fs_seek: (o, h, off) => {
    fsOp(o);
    const f = fdOf.get(Number(h));
    if (f === undefined || f.mode === 2) return FAIL;
    f.pos = Number(off);
    return off;
  },
  clever_fs_truncate: (o, h, len) => {
    fsOp(o);
    const f = fdOf.get(Number(h));
    if (f === undefined || f.mode === 0) return FAIL;
    try { fs.ftruncateSync(f.fd, Number(len)); return 0n; } catch { return FAIL; }
  },
  clever_fs_sync: (o, h) => {
    fsOp(o);
    const f = fdOf.get(Number(h));
    if (f === undefined) return FAIL;
    try { fs.fsyncSync(f.fd); return 0n; } catch { return FAIL; }
  },
  clever_fs_sync_dir: (o, p, n) => {
    fsOp(o);
    const rel = selfOrPath(o, p, n);
    const s = rel === null ? null : statOf(host(rel));
    if (!s || !s.isDirectory()) return FAIL;
    try { const fd = fs.openSync(host(rel), "r"); fs.fsyncSync(fd); fs.closeSync(fd); return 0n; } catch { return FAIL; }
  },
  clever_fs_rename: (o, p, n, q, m) => {
    const ro = fsOp(o);
    const from = relPath(ld(o), p, n), to = relPath(ld(o), q, m);
    if (from === null || to === null || ro) return FAIL;
    const s = statOf(host(from)), t = statOf(host(to));
    if (!s || !s.isFile() || (t && t.isDirectory())) return FAIL;
    try { fs.renameSync(host(from), host(to)); return 0n; } catch { return FAIL; }
  },
  clever_fs_mtime: (o, p, n) => {
    fsOp(o);
    const rel = selfOrPath(o, p, n);
    if (rel === null) return FAIL;
    try { return BigInt.asUintN(64, fs.statSync(host(rel), { bigint: true }).mtimeNs); } catch { return FAIL; }
  },
  clever_fs_size: (o, p, n) => {
    fsOp(o);
    const rel = relPath(ld(o), p, n);
    const s = rel === null ? null : statOf(host(rel));
    return s && s.isFile() ? BigInt(s.size) : FAIL;
  },
  clever_fs_file_size: (o, p, n) => {
    fsOp(o);
    const rel = relPath(ld(o), p, n);
    if (rel === null) return FAIL;
    try {
      const s = fs.statSync(host(rel), { bigint: true });
      return s.isFile() && s.size >= 0n ? s.size : FAIL;
    } catch (error) {
      if (error.code !== "ENOENT") return FAIL;
    }
    // The name can itself be a dangling symbolic link.
    try { fs.lstatSync(host(rel)); }
    catch (error) { if (error.code === "ENOENT") return FAIL - 1n; }
    return FAIL;
  },
  clever_fs_is_dir: (o, p, n) => {
    fsOp(o);
    const rel = relPath(ld(o), p, n);
    const s = rel === null ? null : statOf(host(rel));
    return s && s.isDirectory() ? 1n : 0n;
  },
  clever_fs_mkdir: (o, p, n) => {
    const ro = fsOp(o);
    const rel = relPath(ld(o), p, n);
    if (rel === null || ro) return FAIL;
    try { fs.mkdirSync(host(rel)); return 0n; } catch { return FAIL; }
  },
  clever_fs_remove: (o, p, n) => {
    const ro = fsOp(o);
    const rel = relPath(ld(o), p, n);
    if (rel === null || ro) return FAIL;
    const s = statOf(host(rel));
    try {
      if (s && s.isDirectory()) fs.rmdirSync(host(rel)); else fs.unlinkSync(host(rel));
      return 0n;
    } catch { return FAIL; }
  },
  clever_fs_entry: (o, p, n, k, nm, m) => {
    fsOp(o);
    const dir = Number(ld(o));
    if (dir >= dirs.length) return FAIL;
    const raw = Buffer.from(bytes(p, n));
    const rel = raw.length === 1 && raw[0] === 46 ? dirs[dir] : relPath(ld(o), p, n);
    if (rel === null) return FAIL;
    let names;
    try { names = fs.readdirSync(rel ? host(rel) : root).map((x) => Buffer.from(x)); } catch { return FAIL; }
    names.sort(Buffer.compare);
    if (k >= BigInt(names.length)) return FAIL;
    const name = names[Number(k)];
    bytes(nm, m).set(name.subarray(0, Math.min(Number(m), name.length)));
    return BigInt(name.length);
  },
  clever_fs_open_dir: (o, p, n) => {
    fsOp(o);
    const rel = relPath(ld(o), p, n);
    const s = rel === null ? null : statOf(host(rel));
    if (!s || !s.isDirectory()) return FAIL;
    dirs.push(rel);
    return BigInt(dirs.length - 1);
  },
  clever_net_connect: (o) => { netOp(o); return peer(); },
  clever_net_listen: (o, port) => {
    netOp(o);
    if (!peers) return 0n;
    netHs.push({ listener: true, port: port === 0n ? 40000n : port });
    return BigInt(netHs.length);
  },
  clever_net_port: (o, l) => { netOp(o); const h = netGet(l); return h && (h.listener || h.udp) ? h.port : 0n; },
  clever_net_accept: (o, l) => { netOp(o); const h = netGet(l); return h && h.listener ? peer() : 0n; },
  clever_net_recv: (o, c, b, n) => recv(o, c, b, n),
  clever_net_recv_timeout: (o, c, b, n) => recv(o, c, b, n),
  clever_net_listen_on: (o, a, an, port) => imports.env.clever_net_listen(o, port),
  clever_net_connect_timeout: (o) => { netOp(o); return peer(); },
  clever_net_shutdown: (o, c) => {
    netOp(o);
    const h = netGet(c);
    if (!h || h.listener || h.poller || h.udp) return FAIL;
    h.shut = true;
    return 0n;
  },
  clever_net_set_nodelay: (o, c, on) => {
    netOp(o);
    const h = netGet(c);
    return !h || h.listener || h.poller || h.udp || on > 1n ? FAIL : 0n;
  },
  clever_net_peer_addr: (o, c, b, n) => {
    netOp(o);
    const h = netGet(c);
    if (!h || h.listener || h.poller || h.udp) return FAIL;
    const t = Buffer.from(`127.0.0.1:${50000 + h.idx}`);
    bytes(b, n).set(t.subarray(0, Math.min(Number(n), t.length)));
    return BigInt(t.length);
  },
  clever_net_send: (o, c, b, n) => {
    netOp(o);
    const h = netGet(c);
    if (!h || h.listener || h.poller || h.udp || h.shut) return FAIL;
    writeSync(2, `net ${c}: ${escape(bytes(b, n))}\n`);
    return n;
  },
  clever_net_listen_on_reuse: (o, a, an, port) => imports.env.clever_net_listen(o, port),
  clever_net_send2: (o, c, h, hn, b, bn) => {
    netOp(o);
    const x = netGet(c);
    if (!x || x.listener || x.poller || x.udp || x.shut) return FAIL;
    const all = Buffer.concat([bytes(h, hn), bytes(b, bn)]);
    writeSync(2, `net ${c}: ${escape(all)}\n`);
    return BigInt(all.length);
  },
  // the file is read as clever_fs_read_at reads it (an operation of the file system view too)
  clever_net_send_file: (o, fo, f, c, off, len) => {
    netOp(o);
    fsOp(fo);
    const fl = fdOf.get(Number(f));
    if (fl === undefined || (fl.mode !== 0 && fl.mode !== 3)) return FAIL;
    const x = netGet(c);
    if (!x || x.listener || x.poller || x.udp || x.shut || off >= 2n ** 63n) return FAIL;
    const size = BigInt(fs.fstatSync(fl.fd).size);
    const avail = off >= size ? 0n : (size - off < len ? size - off : len);
    const buf = Buffer.alloc(Number(avail));
    const got = preadAll(fl.fd, buf, Number(off));
    writeSync(2, `net ${c}: ${escape(buf.subarray(0, got))}\n`);
    return BigInt(got);
  },
  clever_net_close: (o, h) => {
    netOp(o);
    const x = netGet(h);
    if (!x) return FAIL;
    netHs[Number(h) - 1] = null;
    return 0n;
  },
  clever_net_poller: (o) => {
    netOp(o);
    if (!peers) return 0n;
    netHs.push({ poller: true });
    return BigInt(netHs.length);
  },
  clever_net_watch: (o, p, h, i) => {
    netOp(o);
    const x = netGet(p), y = netGet(h);
    if (!x || !x.poller || !y || y.poller || i > 3n) return FAIL;
    y.watch = i === 0n ? 0n : p;
    y.interest = i;
    return 0n;
  },
  clever_net_wait: (o, p, b, n) => {
    netOp(o);
    const x = netGet(p);
    if (!x || !x.poller) return FAIL;
    const max = Number(n / 16n);
    const ev = new DataView(memory.buffer, b, Number(n));
    let k = 0;
    for (let i = 0; i < netHs.length && k < max; i++) {
      const y = netHs[i];
      if (!y || y.watch !== p || !y.interest) continue;
      let fl = 0n;
      if (y.listener) fl = (y.interest & 1n) && nextPeer < peers.length ? 1n : 0n;
      else if (y.udp) fl = ((y.interest & 1n) && nextPeer < peers.length ? 1n : 0n) | (y.interest & 2n);
      else fl = y.interest;
      if (!fl) continue;
      ev.setBigUint64(16 * k, BigInt(i + 1), true);
      ev.setBigUint64(16 * k + 8, fl, true);
      k++;
    }
    return k ? BigInt(k) : FAIL;
  },
  clever_net_pair: (o) => { netOp(o); return 0n; },
  clever_net_udp_bind: (o, a, an, port) => {
    netOp(o);
    if (!peers || port > 65535n) return 0n;
    netHs.push({ udp: true, port: port === 0n ? 40000n : port });
    return BigInt(netHs.length);
  },
  clever_net_udp_port: (o, s) => {
    netOp(o);
    const h = netGet(s);
    return h && h.udp ? h.port : 0n;
  },
  clever_net_udp_send_to: (o, s, host, hn, port, src, sn) => {
    netOp(o);
    const h = netGet(s);
    if (!h || !h.udp || hn === 0n || hn >= 256n || port > 65535n) return FAIL;
    const hb = bytes(host, hn);
    if (hb.includes(0)) return FAIL;
    writeSync(2, `udp ${s} -> ${Buffer.from(hb).toString("latin1")}:${port}: ${escape(bytes(src, sn))}\n`);
    return sn;
  },
  clever_net_udp_recv_from: (o, s, b, bn, p, pn) => {
    netOp(o);
    const h = netGet(s);
    if (!h || !h.udp) return FAIL;
    if (!peers || nextPeer >= peers.length) return AGAIN;
    const idx = nextPeer++;
    const data = peers[idx];
    const cp = Math.min(data.length, Number(bn));
    if (cp > 0) bytes(b, bn).set(data.subarray(0, cp));
    if (pn > 0n) {
      const pb = bytes(p, pn);
      pb.fill(0);
      const t = Buffer.from(`127.0.0.1:${50000 + idx}`);
      pb.set(t.subarray(0, Math.min(Number(pn), t.length)));
    }
    return BigInt(cp);
  },
  clever_net_udp_close: (o, s) => {
    netOp(o);
    const h = netGet(s);
    if (!h || !h.udp) return FAIL;
    netHs[Number(s) - 1] = null;
    return 0n;
  },
  clever_io_write: (o, d, n) => out(o, bytes(d, n), false),
  clever_io_println: (o, d, n) => out(o, bytes(d, n), true),
  clever_io_print_u64: (o, x) => out(o, Buffer.from(BigInt.asUintN(64, x).toString()), true),
  clever_io_read_byte: (o) => {
    const pos = ld(o + 8);
    if (ld(o) !== 0n || pos >= BigInt(input.length)) return 256n;
    st(o + 8, pos + 1n);
    return BigInt(input[Number(pos)]);
  },
  clever_io_clock_now: (o) => {
    const n = ld(o); st(o, n + 1n);
    const t0 = env("CLEVER_CLOCK");
    return t0 !== null ? BigInt.asUintN(64, t0 + n) : process.hrtime.bigint() & M64;
  },
  clever_io_wall_now: (o) => {
    const n = ld(o); st(o, n + 1n);
    const t0 = env("CLEVER_CLOCK");
    return t0 !== null ? BigInt.asUintN(64, t0 + n) : BigInt(Date.now()) * 1000000n;
  },
  clever_io_read: (o, d, n) => {
    const pos = ld(o + 8);
    if (ld(o) !== 0n) return 0n;
    const k = Math.max(0, Math.min(Number(n), input.length - Number(pos)));
    bytes(d, n).set(input.subarray(Number(pos), Number(pos) + k));
    st(o + 8, pos + BigInt(k));
    return BigInt(k);
  },
  clever_io_random: (o) => {
    const n = ld(o); st(o, n + 1n);
    const seed = env("CLEVER_SEED");
    if (seed === null) throw new Error("set CLEVER_SEED");
    return splitmix(seed, n);
  },
} };
const { instance } = await WebAssembly.instantiate(readFileSync(process.argv[2]), imports);
const x = instance.exports;
memory = x.memory;
const base = x.__heap_base.value;
const io = base;
st(io, 1n); st(io + 24, 2n);   // OutLog streams of out and err (the rest of Io is zero)
const args = [io];
for (let k = 1; k < x.clever_main.length; k++) args.push(base + 4096 * k);
const status = x.clever_main(...args);
if (typeof status === "number") process.exitCode = status & 255;
