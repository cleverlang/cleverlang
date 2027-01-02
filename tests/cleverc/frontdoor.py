#!/usr/bin/env python3
"""Run from the checkout root with the path to cleverc-nat."""
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile

compiler = Path(sys.argv[1]).absolute()
env = {k: v for k, v in os.environ.items() if not k.startswith("CLEVER_")}
checks = 0


def check(condition, name, detail=None):
    global checks
    if not condition:
        raise AssertionError((name, detail))
    checks += 1
    print("ok", name)


def run(*args, binary=compiler, **settings):
    return subprocess.run([binary, *args], cwd=work, env=dict(env, **settings),
                          capture_output=True, timeout=30)


def delegate(*args, binary=compiler, **settings):
    data = b"input\0\xff\n"
    with subprocess.Popen([binary, *args], cwd=work, env=dict(env, MARK="present", **settings),
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as p:
        out, err = p.communicate(data, timeout=10)
        # The shell sees the original PID only if the compiler replaced itself.
        want = b"".join(os.fsencode(s) + b"\0" for s in args) + data
        check(p.returncode == 37 and out == want and err == f"{p.pid} present".encode(),
              "exec " + repr(args), (p.returncode, out, err))


with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    src = work / "main.clvr"
    src.write_text('''import std.strings.*
suspend fun main(io: Io): U8 {
  val (out,err,inp,fs,clock,rng,net,args) = io
  for (i in 0u64 until args.len()) { out.println(args.bytes(i)) }
  7
}
''')
    mock = work / "mock lean"
    mock.write_text("""#!/bin/sh
printf '%s' "$$ $MARK" >&2
printf '%s\\0' "$@"
cat
exit 37
""")
    mock.chmod(0o755)
    env["CLEVER_LEAN_BIN"] = str(mock)
    for flag, expected in [("--help", b"CLEVER_ENGINE"), ("--version", b"clever ")]:
        r = run(flag)
        check(r.returncode == 0 and expected in r.stdout, flag, r)
    r = run("check", src.name)
    check(r.returncode == 0, "checkout discovery with std from unrelated cwd", r)
    r = run("exe", src.name, "-o", "program", CLEVER_ENGINE="nat")
    check(r.returncode == 0 and run(binary=work / "program").returncode == 7, "native exe", r)
    r = run("run", src.name, "--", "--interp", "a b", CLEVER_ENGINE="auto")
    check(r.returncode == 7 and r.stdout == b"--interp\na b\n", "native run after --", r)
    delegate("exe", "", "a b", "'$x'", "a\nb", os.fsdecode(b"\xff"), CLEVER_ENGINE="lean")
    delegate("prove", "--help")
    elsewhere = work.parent / f"elsewhere-{os.getpid()}.clvr"
    elsewhere.write_text("fun  twice(x:U64):U64=x+x\n")
    try:
        r = run("fmt", "--stdout", str(elsewhere), CLEVER_ENGINE="nat")
        check(r.returncode == 0 and b"fun twice(x: U64): U64 = x + x" in r.stdout, "fmt outside cwd is native", r)
        r = run("hash", f"../{elsewhere.name}", CLEVER_ENGINE="nat")
        check(r.returncode == 0 and b"twice sha256:" in r.stdout, "hash outside cwd is native", r)
    finally:
        elsewhere.unlink(missing_ok=True)
    delegate("script", "x.clvs", "--root", ".", "--", "a b")
    delegate("script", "--test", "x.clvs")
    r = run("fmt", "--stdout", src.name)
    check(r.returncode == 0 and b"suspend fun main" in r.stdout, "fmt is native", r)
    r = run("hash", src.name)
    check(r.returncode == 0 and b"clever_main sha256:" in r.stdout, "hash is native", r)
    r = run("check", src.name, "--effects")
    check(r.returncode == 0 and b"clever_main: {" in r.stdout, "check --effects is native", r)
    (work / "x.clvs").write_text("val x = 6\nx * 7\n")
    r = run("script", "x.clvs")
    check(r.returncode == 0 and r.stdout == b"42\n", "script is native", r)
    r = run("script", "--test", "x.clvs", CLEVER_ENGINE="nat")
    check(r.returncode == 125 and b"Lean" in r.stderr, "nat refuses script --test", r)
    for cmd, flags in [("run", "--interp --jit --calls --clock --seed=5 --root --net --env"),
                       ("check", "--check-stack --cache")]:
        for flag in flags.split():
            delegate(cmd, src.name, flag)
    for args in [("prove",), ("run", src.name, "--jit"), ("check", src.name, "--check-stack")]:
        r = run(*args, CLEVER_ENGINE="nat")
        check(r.returncode == 2 and b"CLEVER_ENGINE" in r.stderr, "nat refuses " + str(args), r)
    check(run("exe", CLEVER_ENGINE="invalid").returncode == 2, "invalid engine")
    r = run("prove", CLEVER_LEAN_BIN="missing")
    check(r.returncode == 127 and b"CLEVER_LEAN_BIN" in r.stderr, "missing Lean", r)

    master, slave = os.openpty()
    try:
        shell = dict(env, CLEVER_LEAN_BIN="/bin/sh", CLEVER_ENGINE="lean")
        r = subprocess.run([compiler, "-c", "test -t 0 && test -t 1 && test -t 2"],
                           stdin=slave, stdout=slave, stderr=slave, env=shell, timeout=10)
        check(r.returncode == 0, "preserves TTY on all three descriptors")
    finally:
        os.close(slave)
        os.close(master)
    r = run("-c", "kill -TERM $$", CLEVER_LEAN_BIN="/bin/sh", CLEVER_ENGINE="lean")
    check(r.returncode == -signal.SIGTERM, "preserves signal termination")

    del env["CLEVER_LEAN_BIN"]
    root = work / "installed"
    front = root / "bin/clever"
    front.parent.mkdir(parents=True)
    shutil.copy2(compiler, front)
    (root / "toolchain.toml").touch()
    shutil.copytree("lib/std", root / "lib/std")
    shutil.copytree("Clever/Prelude", root / "Clever/Prelude")
    link = work / "shim"
    link.symlink_to(front)
    r = run("check", src.name, binary=link)
    check(r.returncode == 0, "installed through symlink", r)
    check(not (root / "lib/cleverc").exists(), "no writes to installation")
    lean = root / "libexec/clever-lean"
    lean.parent.mkdir()
    shutil.copy2(mock, lean)
    delegate("lsp", binary=link, CLEVER_ENGINE="lean")
    delegate("prove", binary=link)
    lean.rename(front.with_name("clever-lean"))
    delegate("test", binary=front)
    fallback = root / ".lake/build/bin/clever"
    fallback.parent.mkdir(parents=True)
    front.with_name("clever-lean").rename(fallback)
    delegate("gate", binary=compiler, CLEVER_TOOLCHAIN=str(root))
    shutil.rmtree(root / "Clever")
    check(run("check", src.name, binary=front).returncode != 0, "incomplete install fails")
    r = run("check", src.name, binary=front, CLEVER_TOOLCHAIN=str(Path.cwd()))
    check(r.returncode == 0, "explicit toolchain", r)

print(f"frontdoor: {checks} passed")
