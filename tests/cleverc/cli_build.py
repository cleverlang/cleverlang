#!/usr/bin/env python3
"""Native standard CLI and standalone delegation contract. Run from repository root."""
import itertools
import os
from pathlib import Path
import subprocess
import sys
import tempfile

compiler = Path(sys.argv[1]).resolve()
hello = Path("tests/io/hello.clvr")
os.environ.pop("CLEVER_STD", None)
checks = 0


def invoke(*args, code=0):
    global checks
    env = os.environ.copy()
    if code == 125:
        # With U1 frontdoor wired, DelegateToLean execve's CLEVER_LEAN_BIN directly.
        env["CLEVER_LEAN_BIN"] = "/bin/sh"
        env["CLEVER_ENGINE"] = "auto"
        # Use a tiny wrapper script when verifying delegation so we confirm exact argv passthrough!
        wrapper = Path("lib/cleverc/out/_cli_build_delegate.sh")
        wrapper.parent.mkdir(parents=True, exist_ok=True)
        if not wrapper.exists():
            wrapper.write_text("#!/bin/sh\nprintf 'delegated:%s\\n' \"$*\" >&2\nexit 125\n")
            wrapper.chmod(0o755)
        env["CLEVER_LEAN_BIN"] = str(wrapper.resolve())
    result = subprocess.run([compiler, *args], capture_output=True, text=True, env=env)
    assert result.returncode == code, (args, result.returncode, result.stderr)
    if code == 125:
        assert result.stderr.startswith("delegated:"), result
    checks += 1
    print("ok", *args, flush=True)
    return result


def greeting(result):
    assert result.stdout == "hello, world\n42\n" and result.stderr == "to standard error\n", result


def native(work):
    cache = work / "cache"
    for mode, backend in itertools.product(("--dev", "-O2"), ("--backend=nat", "--llvm")):
        dst = work / "nested" / f"nat{mode}{backend}"
        invoke("build", "lib/nat", "-o", dst, mode, backend, "--cache", cache)
        assert os.access(dst, os.X_OK)
    for backend in ("--natir", "--llvm"):
        dst = work / f"hello{backend}"
        invoke("c", hello, "--exe", "-o", dst, backend)
        greeting(subprocess.run([dst], capture_output=True, text=True, check=True))
    greeting(invoke("run", "--native", hello))
    assert "[time] unchanged" in invoke("run", "--native", hello, "--time").stderr
    args = work / "args.clvr"
    args.write_text("""fun main(io: Io) {
  val (out,err,inp,fs,clock,rng,net,args) = io
  for (i in 0u64 until args.len()) { out.println(args.bytes(i)) }
}
""")
    assert invoke("run", "--native", args, "--cache", cache, "--", "--jit", "a b").stdout == "--jit\na b\n"
    wasm = work / "hello.wasm"
    invoke("wasm", hello, "--nat", "-o", wasm, "--no-opt")
    assert wasm.read_bytes().startswith(b"\0asm")
    assert "total=0\n" not in invoke("cache", "stats", cache).stdout
    invoke("cache", "gc", cache, "--max-mb", "0")
    assert "total=0\n" in invoke("cache", "stats", cache).stdout


def package(work):
    root = work / "app"
    root.mkdir()
    manifest = root / "clever.toml"
    base = '[package]\nname = "demo"\n'
    dep = work / "helper"
    dep.mkdir()
    (dep / "clever.toml").write_text('[package]\nname = "helper"\n')
    (dep / "answer.clvr").write_text("package helper\nfun answer(): U64 = 42\n")
    manifest.write_text(base + 'entry = "app.clvr"\n[dependencies]\nhelper = { path = "../helper" }\n')
    src = root / "app.clvr"
    src.write_text('package demo\nimport helper.answer\n// extern fun in a comment\n'
                   + hello.read_text().replace("printU64(42)", "printU64(answer())"))
    invoke("build", root, "--no-cache", "--backend", "natir")
    assert not (root / ".clever-cache").exists()
    greeting(subprocess.run([root / "build/demo"], capture_output=True, text=True, check=True))
    src.write_text("package demo\n" + hello.read_text())
    manifest.write_text(base + '[[bin]]\nname = "custom"\nentry = "app.clvr"\n')
    invoke("build", root, "--target", "wasm")
    assert (root / "build/custom.wasm").read_bytes().startswith(b"\0asm")
    assert (root / ".clever-cache").is_dir()
    for feature in ("generate foo()", "extern fun foreign(): U64"):
        src.write_text("package demo\n" + feature)
        invoke("build", root, code=125)
    for section in ("[link]\nobjects = []", "[workspace]\nmembers = []"):
        manifest.write_text(base + section)
        invoke("build", root, code=125)


def delegation():
    cases = {
        ("build",): "--via-c --asan -g --tests --all --package --backend=c --target=wasm-c "
                    "--target=c --freestanding --single-tu --tv=on --no-tv --trust-report "
                    "--keep-ll --cpu --no-lock",
        ("c", hello, "--exe"): "--via-c --backend=c --link --asan -g --keep-c --keep-ll --keep-natir "
                               "--freestanding --caps=host --trap=return --heap=host --check-elisions "
                               "--count-checks --trust-report --opt-notes --check-stack --split-units "
                               "--no-opt --opt-off --cpu",
        ("run", hello): "--interp --jit-fast --clang --calls --clock --seed --root --net --env --target --stats",
        ("wasm", hello, "--nat"): "--via-c --direct --keep-natir --wasm-features=mvp",
        ("cache", "gc"): "--proof-max-mb --dry-run",
    }
    for prefix, flags in cases.items():
        for flag in flags.split():
            invoke(*prefix, flag, code=125)
    invoke("c", hello, "-o", "out.c", code=125)
    invoke("wasm", hello, code=125)
    invoke("run", hello, "other", "42", code=125)
    invoke("build", "--backend", "c", code=125)


with tempfile.TemporaryDirectory(dir="lib/cleverc/out") as tmp:
    directory = Path(tmp).relative_to(Path.cwd()) if Path(tmp).is_absolute() else Path(tmp)
    delegation()
    package(directory)
    native(directory)
print(f"cli_build: {checks} passed")
