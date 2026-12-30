#!/usr/bin/env python3
"""Exercise the in-process runtime and optionally cross-run Linux images via Docker."""
import argparse
import os
from pathlib import Path
import socket
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[4]
PROGRAM = r'''
fun main(io: Io): U8 {
  val (out, err, inp, fs, clock, rng, net, args) = io
  if (args.len() != 0) {
    if (args.bytes(0) == b"stderr") {
      err.write(b"one")
      val code = err.error()
      err.write(b"two")
      if (code != 0 && code == err.error() && out.error() == 0) { out.println(b"sticky") }
      return 0u8
    }
    out.write(b"one")
    val first = out.error()
    out.write(b"two")
    if (first != 0 && first == out.error() && err.error() == 0) { err.println(b"sticky") }
    return 0u8
  }
  if (args.cpus() == 0) { return 20u8 }
  val m = fs.withMappedFile(b"data/item") { b -> if (b == b"test") b.len else 0u64 }
  if (!(m is FileMapping.Done) || m.value != 4) { return 1u8 }
  if (!(fs.withMappedFile(b"missing") { b -> b.len } is FileMapping.Missing)) { return 2u8 }
  val big = fs.withMappedFile(b"large") { b -> b[b.len-1].toU64() }
  if (!(big is FileMapping.Done) || big.value != 42) { return 17u8 }
  val empty = fs.withMappedFile(b"empty") { b -> b.len }
  if (!(empty is FileMapping.Done) || empty.value != 0) { return 18u8 }
  val writer = fs.open(b"data/item",3)
  val blocked = fs.withMappedFile(b"data/item") { b -> b.len }
  if (writer == 0 || !(blocked is FileMapping.Failed) || fs.close(writer) != 0) { return 3u8 }
  if (fs.links(b"data/item") != 1 || fs.setMode(b"data/item",384) != 0 ||
      fs.copyOwner(b"data/item",b"data/item") != 0 || fs.syncDir(b"data") != 0) { return 4u8 }
  var buf = Bytes.zeros(4)
  var entries = Bytes.zeros(4096)
  for (i in 0u64 until 4u64) {
    val d = fs.scanOpen(0,b"data")
    if (d >= netAgain) { return 5u8 }
    val n = if (i == 0) fs.scanRead(d,entries) else if (i == 1) fs.scanReadFull(d,entries,1)
      else if (i == 2) fs.scanReadSlim(d,entries,1) else fs.scanReadNames(d,entries)
    if (n == fsFail || (n & 0x1fffffffffffffff) != (if (i < 2) 47u64 else 15u64) || entries[0] != 1u8) { return 6u8 }
    if (fs.scanReadFile(d,b"item",buf) != 4 || buf != b"test" || fs.scanOpenFile(d,b"../item") != fsFail) { return 7u8 }
    val f = fs.scanOpenFile(d,b"item")
    if (fs.close(f) != 0 || fs.scanClose(d) != 0 || fs.scanRead(d,entries) != fsFail) { return 8u8 }
  }
  val l = net.listen(0)
  val port = net.port(l)
  val c = net.connect(b"127.0.0.1",port)
  if (c == 0) { return 9u8 }
  val s = net.accept(l)
  val poll = net.poller()
  if (net.watch(poll,s,1) != 0 || net.send(c,b"PING") != 4 || net.wait(poll,entries,1000) != 1 ||
      entries.loadLe64(0) != s || net.recv(s,buf) != 4 || buf != b"PING") { return 10u8 }
  val file = fs.open(b"data/item",0)
  if (net.sendFile(c,file,0,4) != 4 || net.wait(poll,entries,1000) == 0 ||
      net.recv(s,buf) != 4 || buf != b"test" || fs.close(file) != 0) { return 19u8 }
  net.close(poll)
  net.close(c)
  net.close(s)
  net.close(l)
  val pair = net.pair()
  val a = pair >> 32
  val b = pair & 0xffffffff
  if (net.send2(a,b"PO",b"NG") != 4 || net.recvTimeout(b,buf,1000) != 4 || buf != b"PONG") { return 11u8 }
  net.close(a)
  net.close(b)
  val udp = net.udpBind(b"127.0.0.1",0)
  val dest = net.udpPort(udp)
  if (net.udpSendTo(udp,b"127.0.0.1",dest,b"loop") != 4 ||
      net.udpRecvFrom(udp,buf,entries) != 4 || buf != b"loop" || entries[0] != 49u8) { return 12u8 }
  var msg = Bytes.zeros(32)
  if (net.udpSendTo(udp,b"127.0.0.1",dest,b"pack") != 4 || net.udpRecvBatch(udp,msg,buf) != 1 ||
      net.udpSendBatch(udp,msg,buf) != 1 || net.udpRecvFrom(udp,buf,entries) != 4 || buf != b"pack") { return 13u8 }
  net.udpClose(udp)
  val listener = net.listenUnix(fs,b"sock")
  val client = net.connectUnix(fs,b"sock")
  if (listener == 0 || client == 0) { return 14u8 }
  val server = net.accept(listener)
  if (net.send(client,b"unix") != 4 || net.recv(server,buf) != 4 || buf != b"unix") { return 15u8 }
  net.close(client)
  net.close(server)
  net.close(listener)
  if (fs.scanUnlink(0,b"sock",0) != 0) { return 16u8 }
  out.println(b"ok")
  0u8
}
'''


def build(compiler, source, binary, mode, target):
    cwd = Path(os.path.commonpath([ROOT, source, binary]))
    command = [compiler, "exe", source.relative_to(cwd), "-o", binary.relative_to(cwd),
               "--toolchain", ROOT.relative_to(cwd), "--platform", target, "--backend=nat", mode]
    start = time.perf_counter_ns()
    subprocess.run(command, cwd=cwd, check=True, timeout=180)
    elapsed = time.perf_counter_ns() - start
    print(f"{binary.name} {target} {mode} {elapsed / 1e6:.6f} ms", flush=True)


def ping(binary, work):
    with socket.socket() as temp:
        temp.bind(("127.0.0.1", 0))
        addr = temp.getsockname()
    proc = subprocess.Popen([binary, "--port", str(addr[1]), "--bind", addr[0]], cwd=work)
    try:
        deadline = time.monotonic() + 10
        while True:
            try:
                conn = socket.create_connection(addr, 3)
                break
            except ConnectionRefusedError:
                if proc.poll() is not None or time.monotonic() > deadline:
                    raise
                time.sleep(.025)
        with conn:
            conn.sendall(b"*1\r\n$4\r\nPING\r\n")
            assert conn.makefile("rb").readline(64) == b"+PONG\r\n"
        proc.terminate()
        assert proc.wait(timeout=5) == 0
        print("PASS Redis PING/PONG and SIGTERM", flush=True)
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--linux", action="store_true")
    parser.add_argument("--skip-apps", action="store_true")
    projects = next((d for d in ROOT.parents if (d / "clever-redis").is_dir()), ROOT.parent)
    parser.add_argument("--projects", type=Path, default=projects)
    args = parser.parse_args()
    compiler = args.compiler.resolve()
    targets = ["darwin-arm64"]
    if args.linux:
        targets += ["linux-arm64", "linux-x86_64"]
    with tempfile.TemporaryDirectory(dir=ROOT / "lib/cleverc/out") as tmp:
        work = Path(tmp)
        (work / "data").mkdir()
        (work / "data/item").write_bytes(b"test")
        (work / "large").write_bytes(bytes(65536) + b"*")
        (work / "empty").touch()
        source = work / "runtime.clvr"
        source.write_text(PROGRAM)
        for target in targets:
            for mode in ("--dev", "-O2"):
                binary = work / f"runtime{mode}"
                build(compiler, source, binary, mode, target)
                cmd = [binary]
                if target.startswith("linux"):
                    arch = "amd64" if target.endswith("x86_64") else "arm64"
                    cmd = ["docker", "run", "--rm", "--platform", f"linux/{arch}", "-v", f"{work}:/work",
                           "-w", "/work", "alpine", f"./{binary.name}"]
                r = subprocess.run(cmd, cwd=work, capture_output=True, timeout=30)
                assert (r.returncode, r.stdout) == (0, b"ok\n"), r
                if target == "darwin-arm64":
                    with source.open("rb") as readonly:
                        r = subprocess.run([binary, "sticky"], stdout=readonly, stderr=subprocess.PIPE, timeout=5)
                        assert r.returncode == 1 and b"sticky\n" in r.stderr, r
                        r = subprocess.run([binary, "stderr"], stderr=readonly, stdout=subprocess.PIPE, timeout=5)
                        assert r.stdout == b"sticky\n", r
                # The repository probe covers grow, read/write bounds, stale handles,
                # code rewrites, call4, callMem, VM entry and real fault recovery.
                guard = work / f"guard{mode}"
                build(compiler, ROOT / "tests/jit/guard.clvr", guard, mode, target)
                cmd[-1] = guard if target == "darwin-arm64" else f"./{guard.name}"
                subprocess.run(cmd, cwd=work, check=True, timeout=30)
                if mode == "-O2":
                    poller = work / "poller"
                    build(compiler, ROOT / "tests/io/net_poller.clvr", poller, mode, target)
                    cmd[-1] = poller if target == "darwin-arm64" else f"./{poller.name}"
                    if target.startswith("linux"):
                        cmd[-1:-1] = ["timeout", "25"]
                    r = subprocess.run(cmd, cwd=work, capture_output=True, timeout=30)
                    assert r.returncode == 0 and b"ok   threads" in r.stdout, r
                    print("PASS poller stress", target, flush=True)
                print("PASS runtime and JIT", target, mode, flush=True)
        if not args.skip_apps:
            for app, entry in [("clever-redis", "src/main.clvr"), ("clever-wasm", "cli/src/cli_main.clvr")]:
                for mode in ("--dev", "-O2"):
                    binary = work / (app + mode)
                    build(compiler, args.projects.resolve() / app / entry, binary, mode, "darwin-arm64")
                    if app == "clever-redis":
                        ping(binary, work)
                    else:
                        # (module (func (export "f") (result i32) i32.const 42))
                        wasm = work / "value.wasm"
                        wasm.write_bytes(bytes.fromhex(
                            "0061736d01000000 0105016000017f 03020100 07050101660000 0a06010400412a0b"))
                        for engine in ("--interp", "--jit"):
                            r = subprocess.run([binary, "run", engine, "--invoke", "f", wasm.name],
                                               cwd=work, capture_output=True, timeout=10)
                            assert (r.returncode, r.stdout) == (0, b"42\n"), r
                        print("PASS Wasm interpreter and JIT", flush=True)


if __name__ == "__main__":
    main()
