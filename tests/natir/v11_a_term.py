"""Exercise Out.term on independent descriptors and cross-compile both Linux runtimes."""
import fcntl
import os
from pathlib import Path
import pty
import struct
import subprocess
import sys
import tempfile
import termios

cc = Path(sys.argv[1]).resolve()
Path("out").mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir="out") as tmp:
    root = Path(tmp).resolve().relative_to(Path.cwd())
    src, app = root / "main.clvr", root / "app"
    src.write_text("""partial fun main(io: Io) {
  val a = io.out.term()
  val b = io.err.term()
  io.out.printU64(a)
  io.out.printU64(b)
}
""")
    cmd = [cc, "exe", src, "-o", app, "--toolchain", ".", "--backend=nat", "--rt-cache", root / "rt", "-O2"]
    for flags in [[], ["--sandbox"]]:
        subprocess.run(cmd + flags, check=True)
        assert subprocess.check_output([app], stderr=subprocess.PIPE).split() == [b"0", b"0"]
        for rows, cols in [(35, 123), (0, 0)]:
            master, slave = pty.openpty()
            try:
                fcntl.ioctl(slave, termios.TIOCSWINSZ, struct.pack("HHHH", rows, cols, 0, 0))
                size = str(((rows or 24) << 32) | (cols or 80)).encode()
                assert subprocess.check_output([app], stderr=slave).split() == [b"0", size]
                subprocess.run([app], stdout=slave, stderr=subprocess.PIPE, check=True)
                data = os.read(master, 128)
                assert data.split() == [size, b"0"], data
                print(flags, rows, cols, size)
            finally:
                os.close(slave)
                os.close(master)
    for arch in ["linux-arm64", "linux-x86_64"]:
        subprocess.run(cmd + ["--platform", arch, "--sandbox"], check=True)
    # A changed set of host calls must select the same ABI as a clean build.
    terminal = src.read_text()
    plain = terminal.replace("io.out.term()", "1u64").replace("io.err.term()", "2u64")
    for text in [plain, terminal, terminal.replace("io.err.term()", "3u64"), plain]:
        src.write_text(text)
        subprocess.run(cmd + ["--cache", root / "cache"], check=True)
        cached = app.read_bytes()
        subprocess.run(cmd, check=True)
        assert cached == app.read_bytes()
    print("cached and clean runtime selection agree")
