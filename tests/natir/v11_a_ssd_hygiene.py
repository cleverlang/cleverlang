"""Check publication independently of ticket hits, then exercise the cached path."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time


def stamp(file):
    st = file.stat()
    return st.st_ino, st.st_mtime_ns


cc = Path(sys.argv[1]).resolve()
Path("out").mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir="out") as tmp:
    root = Path(tmp).resolve().relative_to(Path.cwd())
    src, app, cache = root / "main.clvr", root / "app", root / "cache"
    cmd = [cc, "exe", src, "-o", app, "--toolchain", ".", "--backend=nat", "--rt-cache", root / "rt"]

    def edit(n):
        src.write_text(f"partial fun main(io: Io) {{ io.out.printU64({n}u64) }}\n")
        os.utime(src, (time.time()-5, time.time()-5))

    def build(n, flags):
        subprocess.run(cmd + flags, check=True)
        assert subprocess.check_output([app]) == f"{n}\n".encode()
        return stamp(app)

    edit(41)
    flow = root / "test.flow"
    emit = [cc, "flow", src, "-o", flow, "--toolchain", "."]
    subprocess.run(emit, check=True)
    flow_stamp = stamp(flow)
    subprocess.run(emit, check=True)
    assert stamp(flow) == flow_stamp
    first = build(41, ["-O2"])
    assert build(41, ["-O2"]) == first
    print("uncached rebuild preserved inode and mtime_ns", first)
    # Neither the length nor the contents alone are enough.
    original = app.read_bytes()
    app.chmod(0o600)
    assert build(41, ["-O2"]) != first and (app.stat().st_mode & 0o777) == 0o755
    app.write_bytes(original[:-1] + bytes([original[-1] ^ 1]))
    build(41, ["-O2"])
    assert app.read_bytes() == original
    edit(42)
    before = stamp(app)
    assert build(42, ["-O2"])[0] != before[0]
    assert app.read_bytes() != original
    print("mode, byte corruption and source edit repaired")

    flags = ["--dev", "--cache", cache]
    if sys.platform == "darwin":
        flags.append("--page-patch")
    build(42, flags)
    tracked = [app] + [p for p in cache.iterdir() if p.suffix in (".pages", ".pack", ".snap")
                       or p.name.startswith("ticket-")]
    assert len(tracked) >= 4, tracked
    prior = {p: stamp(p) for p in tracked}
    build(42, flags)
    assert prior == {p: stamp(p) for p in tracked}
    print("cached rebuild preserved", [p.suffix or p.name for p in tracked])
    src.write_text(src.read_text() + "// no code change\n")
    assert build(42, flags) == prior[app]
    edit(43)
    assert build(43, flags)[0] != prior[app][0]
