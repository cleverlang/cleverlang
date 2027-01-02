#!/usr/bin/env python3
"""Regression test for issue #207: native `clever` CLI reaches paths outside CWD
(relative `../`, absolute `/...`, sibling and absolute `[deps]`, `-o /abs` and
`-o ../rel`, `--cache /abs`, `--rt-cache /abs`, `--toolchain /abs`, and
`fmt`/`hash`/`check --effects`/`script`/`prove`), while ordinary user programs
compiled by `cleverc` keep their capability-sandboxed `Fs` rooted at CWD.

Usage: python3 lib/cleverc/tests/mirror/issue_207_paths.py path/to/cleverc
"""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

COMPILER = Path(sys.argv[1]).resolve()
REPO = Path(__file__).resolve().parents[4]
ENV = {k: v for k, v in os.environ.items() if not k.startswith("CLEVER_")}
ENV["CLEVER_ENGINE"] = "nat"

checks = 0
bad = []


def check(ok, name, detail=""):
    global checks
    checks += 1
    if not ok and isinstance(detail, subprocess.CompletedProcess):
        detail = f"rc={detail.returncode} out={detail.stdout!r} err={detail.stderr!r}"
    print("ok " if ok else "BAD", name, "" if ok else str(detail)[:600], flush=True)
    if not ok:
        bad.append(name)


def run(*args, cwd, binary=COMPILER, extra_env=None):
    env = dict(ENV)
    if extra_env:
        env.update(extra_env)
    return subprocess.run(
        [str(binary), *(str(a) for a in args)],
        cwd=str(cwd),
        env=env,
        capture_output=True,
        text=True,
        timeout=60,
    )


with tempfile.TemporaryDirectory(prefix="clever_issue_207_") as tmp:
    root = Path(tmp)
    util = root / "util"
    app = root / "app"
    out_dir = root / "out_abs"
    util.mkdir()
    app.mkdir()

    (util / "clever.toml").write_text('[package]\nname = "util"\n')
    (util / "util.clvr").write_text("package util\nfun answer(): U64 = 42\n")

    (app / "clever.toml").write_text(
        '[package]\nname = "app"\nentry = "main.clvr"\n\n[deps]\nutil = { path = "../util" }\n'
    )
    (app / "main.clvr").write_text(
        "package app\nimport util.answer\n\nfun main(io: Io) {\n  io.out.printU64(answer())\n}\n"
    )

    # 1. Sibling dependency `../util`: check, build -o /abs, build -o ../rel, rebuild, run
    r = run("check", "main.clvr", cwd=app)
    check(r.returncode == 0 and "ok:" in r.stdout, "sibling dep ../util: clever check", r)

    abs_bin = out_dir / "x"
    r = run("build", "-o", abs_bin, cwd=app)
    check(r.returncode == 0 and abs_bin.is_file(), "build -o /abs (creates parent dir)", r)
    if abs_bin.is_file():
        r_run = run(cwd=app, binary=abs_bin)
        check(r_run.returncode == 0 and r_run.stdout.strip() == "42", "run abs-built binary", r_run)

    rel_bin = root / "x_rel"
    r = run("build", "-o", "../x_rel", cwd=app)
    check(r.returncode == 0 and rel_bin.is_file(), "build -o ../x_rel", r)
    if rel_bin.is_file():
        r_run = run(cwd=app, binary=rel_bin)
        check(r_run.returncode == 0 and r_run.stdout.strip() == "42", "run rel-built binary", r_run)

    # Incremental rebuild over existing external outputs
    r = run("build", "-o", abs_bin, cwd=app)
    check(r.returncode == 0, "incremental rebuild -o /abs", r)
    r = run("build", "-o", "../x_rel", cwd=app)
    check(r.returncode == 0, "incremental rebuild -o ../x_rel", r)

    r = run("run", "main.clvr", "--cache", root / "run_cache", cwd=app)
    check(r.returncode == 0 and r.stdout.strip() == "42", "clever run with ../util and abs --cache", r)

    # 2. Absolute input path from parent and unrelated CWD
    r = run("check", app / "main.clvr", cwd=root)
    check(r.returncode == 0 and "ok:" in r.stdout, "check /abs/path/main.clvr from parent", r)
    r = run("check", app / "main.clvr", cwd=Path("/tmp"))
    check(r.returncode == 0 and "ok:" in r.stdout, "check /abs/path/main.clvr from /tmp", r)

    abs_pkg_bin = out_dir / "from_abs_pkg"
    r = run("build", app, "-o", abs_pkg_bin, "--rt-cache", root / "rt_cache", "--toolchain", REPO, cwd=Path("/tmp"))
    check(r.returncode == 0 and abs_pkg_bin.is_file(), "build /abs/pkg -o /abs --rt-cache /abs --toolchain /abs", r)
    if abs_pkg_bin.is_file():
        r_run = run(cwd=root, binary=abs_pkg_bin)
        check(r_run.returncode == 0 and r_run.stdout.strip() == "42", "run binary built from /abs/pkg", r_run)

    # 3. Absolute dependency path
    (app / "clever.toml").write_text(
        f'[package]\nname = "app"\nentry = "main.clvr"\n\n[deps]\nutil = {{ path = "{util}" }}\n'
    )
    r = run("check", "main.clvr", cwd=app)
    check(r.returncode == 0 and "ok:" in r.stdout, "abs dep path: clever check", r)
    abs_dep_bin = out_dir / "x_absdep"
    r = run("build", "-o", abs_dep_bin, cwd=app)
    check(r.returncode == 0 and abs_dep_bin.is_file(), "abs dep path: clever build", r)
    if abs_dep_bin.is_file():
        r_run = run(cwd=app, binary=abs_dep_bin)
        check(r_run.returncode == 0 and r_run.stdout.strip() == "42", "abs dep path: output == 42", r_run)

    # 4. Transitive sibling dependencies in src/ layout
    leaf = root / "leaf"
    mid = root / "mid"
    top = root / "top"
    for d in (leaf / "src", mid / "src", top / "src"):
        d.mkdir(parents=True)
    (leaf / "clever.toml").write_text('[package]\nname = "leaf"\n')
    (leaf / "src/leaf.clvr").write_text("package leaf\nfun base(): U64 = 40\n")
    (mid / "clever.toml").write_text('[package]\nname = "mid"\n[deps]\nleaf = { path = "../leaf" }\n')
    (mid / "src/mid.clvr").write_text("package mid\nimport leaf.base\nfun plus2(): U64 = base() + 2\n")
    (top / "clever.toml").write_text('[package]\nname = "top"\n[deps]\nmid = { path = "../mid" }\n')
    (top / "src/main.clvr").write_text("package top\nimport mid.plus2\nfun main(io: Io) { io.out.printU64(plus2()) }\n")
    trans_bin = out_dir / "trans"
    r = run("build", "-o", trans_bin, cwd=top)
    check(r.returncode == 0 and trans_bin.is_file(), "transitive src/ sibling deps build", r)
    if trans_bin.is_file():
        r_run = run(cwd=top, binary=trans_bin)
        check(r_run.returncode == 0 and r_run.stdout.strip() == "42", "transitive src/ output == 42", r_run)

    # 5. Native CLI tools outside CWD (fmt, hash, check --effects, prove, script)
    r = run("fmt", "--stdout", util / "util.clvr", cwd=app)
    check(r.returncode == 0 and "fun answer(): U64 = 42" in r.stdout, "fmt --stdout /abs", r)
    r = run("hash", "../util/util.clvr", cwd=app)
    check(r.returncode == 0 and "answer sha256:" in r.stdout, "hash ../util/util.clvr", r)
    r = run("check", "--effects", app / "main.clvr", cwd=root)
    check(r.returncode == 0 and "util::answer" in r.stdout, "check --effects /abs", r)

    law_file = root / "law.clvr"
    law_file.write_text("fun add0(x: U8): U8 = x +% 0\nlaw id(x: U8): add0(x) == x proof by decide\n")
    proof_out = out_dir / "proofs" / "law.proofs.json"
    r = run("prove", "../law.clvr", "-o", proof_out, cwd=app)
    check(r.returncode == 0 and proof_out.is_file(), "prove ../law.clvr -o /abs", r)

    script_file = root / "hello.clvs"
    script_file.write_text("val a = 20\na + 22\n")
    r = run("script", "../hello.clvs", cwd=app)
    check(r.returncode == 0 and r.stdout.strip() == "42", "script ../hello.clvs", r)
    r = run("script", script_file, cwd=app)
    check(r.returncode == 0 and r.stdout.strip() == "42", "script /abs/hello.clvs", r)

    # 6. SECURITY NEGATIVE TEST: ordinary user programs stay strictly CWD-sandboxed
    sec_dir = root / "sec_work"
    sec_dir.mkdir()
    (root / "outside_secret.txt").write_text("top-secret\n")
    (sec_dir / "ok.txt").write_text("inside\n")
    (sec_dir / "escape_link").symlink_to("/etc/passwd")
    (sec_dir / "prog.clvr").write_text(
        """partial fun main(io: Io) {
  val (out,err,inp,fs,clock,rng,net,args) = io
  val hAbs = fs.open(b"/etc/passwd", 0)
  val hPar = fs.open(b"../outside_secret.txt", 0)
  val hLink = fs.open(b"escape_link", 0)
  val hOk = fs.open(b"ok.txt", 0)
  val sAbs = if (fs.stat(b"/etc/passwd") != null) 1u64 else 0u64
  val sPar = if (fs.stat(b"../outside_secret.txt") != null) 1u64 else 0u64
  val sOk = if (fs.stat(b"ok.txt") != null) 1u64 else 0u64
  val dAbs = fs.isDir(b"/tmp")
  val dPar = fs.isDir(b"..")
  val vAbs = if (hAbs == 0) 0u64 else 1u64
  val vPar = if (hPar == 0) 0u64 else 1u64
  val vLink = if (hLink == 0) 0u64 else 1u64
  val vOk = if (hOk != 0) 1u64 else 0u64
  if (hOk != 0) { val _ = fs.close(hOk) }
  out.println("open=${vAbs}${vPar}${vLink}${vOk} stat=${sAbs}${sPar}${sOk} dir=${dAbs}${dPar}".utf8)
}
"""
    )
    sec_bin = out_dir / "sec_prog"
    r = run("exe", "prog.clvr", "-o", sec_bin, cwd=sec_dir)
    check(r.returncode == 0 and sec_bin.is_file(), "compile user Fs sandbox security test", r)
    if sec_bin.is_file():
        r_run = run(cwd=sec_dir, binary=sec_bin)
        check(
            r_run.returncode == 0 and r_run.stdout.strip() == "open=0001 stat=001 dir=00",
            "user Fs sandbox blocks /etc/passwd, ../, symlink escape, and allows CWD file",
            r_run,
        )

print(f"issue_207_paths: {checks - len(bad)}/{checks} passed")
if bad:
    sys.exit(1)
