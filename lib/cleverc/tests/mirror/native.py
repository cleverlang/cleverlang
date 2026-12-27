"""Run a deterministic subset of the Darwin differential artifacts."""
from pathlib import Path
import subprocess
import sys
import tempfile


def exercise(stem, name, source, work):
    subprocess.run(["sh", "tests/mirror/link-darwin.sh", stem], check=True)
    sample = source / (name + ".in")
    data = sample.read_bytes() if sample.is_file() else b""
    args = {"wc": ["input"], "copy": ["input", "output"]}.get(name, [])
    if name == "read_some":
        # The first read reaches EOF. The subsequent pair read must return 3.
        data = b"prefix"
    with tempfile.TemporaryDirectory(dir=work) as directory:
        root = Path(directory)
        text = b"alpha beta\nsecond line\n"
        (root / "input").write_bytes(text)
        p = subprocess.run([stem.resolve(), *args], input=data, capture_output=True,
                           cwd=root, timeout=30)
        if name == "copy" and (root / "output").read_bytes() != text:
            raise SystemExit("incorrect copied file")
    if p.returncode != (3 if name == "read_some" else 0):
        raise SystemExit(f"{name} exited {p.returncode}")
    return p.stdout, p.stderr, p.returncode


def compare(name, ref, actual, source):
    a = exercise(ref, name, source, ref.parent)
    b = exercise(actual, name, source, actual.parent)
    if a != b:
        raise SystemExit(f"{name} differs")
    print(name, len(a[0]), len(a[1]), a[2], flush=True)


def main(folder, source):
    wanted = {"hello", "copy", "wc", "async_sim", "ledger", "moves", "print_string", "read_some"}
    for i, row in enumerate((folder / "results.tsv").read_text().splitlines()):
        mode, file, status, _ = row.split("\t")
        name = Path(file).stem
        if mode == "exe" and name in wanted and status == "accepted":
            compare(name, folder / f"ref{i}", folder / f"new{i}", source)
            wanted.remove(name)
    if wanted:
        raise SystemExit(f"missing executables {sorted(wanted)}")


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]) / "tests/io")
