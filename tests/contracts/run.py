#!/usr/bin/env python3
"""See run.sh. Each check prints `ok` or `FAIL`; the exit code is the number of failures."""
import shutil
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "tools"))
import c_harness  # noqa: E402
import clvsig  # noqa: E402
import difftest  # noqa: E402

CLEVER = os.path.join(ROOT, ".lake", "build", "bin", "clever")
SRC = os.path.join(ROOT, "examples", "goldilocks_contracts.clvr")
OUT = os.path.join(ROOT, "out", "contracts")
fails = 0


def sh(cmd, inp=None, env=None):
    p = subprocess.run(cmd, input=inp, capture_output=True, text=True, cwd=ROOT, env=env)
    return p.returncode, p.stdout, p.stderr


def check(name, good, note=""):
    global fails
    print(f"{'ok  ' if good else 'FAIL'} {name}{': ' + note if note else ''}")
    fails += not good


def traps(cfile):
    return open(cfile).read().count("__builtin_trap()")


def assumes(cfile):
    return len(re.findall(r"CLV_ASSUME\(v", open(cfile).read()))


def compile_c(src, out, manifest=None, flags=()):
    code, so, se = sh([CLEVER, "c", src, "-o", out] + (["--use-proofs", manifest, *flags] if manifest else []))
    if code != 0:
        sys.exit(f"clever c failed: {se}")
    return out


def run_native(cfile, tag, flags):
    """The calls of the .expect file through the C harness; returns the output lines."""
    sigs = clvsig.signatures(open(SRC).read())
    exports = [s for s in sigs.values() if s.kind == "export" and s.native]
    h = os.path.join(OUT, f"harness_{tag}.c")
    open(h, "w").write(c_harness.generate(exports, []))
    exe = os.path.join(OUT, f"run_{tag}")
    code, so, se = sh(["clang", "-std=c11", "-O2", "-w", *flags, h, cfile, "-o", exe])
    if code != 0:
        sys.exit(f"clang failed: {se}")
    calls = difftest.parse_expect(os.path.splitext(SRC)[0] + ".expect")
    code, so, se = sh([exe], inp="".join(f"{fn} {' '.join(a)}\n" for fn, a, _ in calls))
    want = [difftest.native_expect(w) for _, _, w in calls]
    return so.splitlines(), want


def main():
    os.makedirs(OUT, exist_ok=True)
    manifest = os.path.join(OUT, "gc.proofs.json")
    code, so, se = sh([CLEVER, "prove", SRC, "-o", manifest, "--cache", os.path.join(OUT, "cache")])
    check("clever prove: every ensures law is proven (kernel axioms only)",
          code == 0 and so.count("proven  ") >= 3 and "proven-native" not in so and "FAILED" not in so,
          so.strip().splitlines()[-2] if so else se)
    code, so2, _ = sh([CLEVER, "prove", SRC, "-o", manifest, "--cache", os.path.join(OUT, "cache")])
    check("a second run does not start Lean", "was not started" in so2)
    # cached results need no Lean at all; a law that needs Lean says how to get it
    nolean = dict(os.environ, PATH="/usr/bin:/bin", CLEVER_LEAN="clever-no-such-lean")
    code, so3, se3 = sh([CLEVER, "prove", SRC, "-o", os.path.join(OUT, "gc_nolean.json"),
                         "--cache", os.path.join(OUT, "cache")], env=nolean)
    check("cached proofs need no Lean on PATH",
          code == 0 and "was not started" in so3 and
          open(os.path.join(OUT, "gc_nolean.json")).read() == open(manifest).read(), se3.strip())
    empty = os.path.join(OUT, "cache_empty")
    shutil.rmtree(empty, ignore_errors=True)
    code, _, se4 = sh([CLEVER, "prove", SRC, "-o", os.path.join(OUT, "gc_nolean2.json"),
                       "--cache", empty], env=nolean)
    check("without Lean and without a cached result: `lean not found` and how to install it",
          code != 0 and "lean not found" in se4 and "CLEVER_LEAN" in se4, se4.strip())

    plain = compile_c(SRC, os.path.join(OUT, "plain.c"))
    proofs = compile_c(SRC, os.path.join(OUT, "proofs.c"), manifest)
    # (a) both builds agree on all vectors, (f) also with every assumption checked
    for tag, cfile, flags in (("plain", plain, []), ("proofs", proofs, []),
                              ("proofs_checked", proofs, ["-DCLEVER_CHECK_ASSUMES"])):
        got, want = run_native(cfile, tag, flags)
        bad = [i for i, (g, w) in enumerate(zip(got, want)) if g != w]
        check(f"(a/f) build `{tag}` agrees with the expected values on {len(want)} calls",
              len(got) == len(want) and not bad, f"first difference at call {bad[0]}" if bad else "")
    # (b) the trust report lists the discharged preconditions with their justification
    code, rep, _ = sh([CLEVER, "trust", SRC, "--use-proofs", manifest])
    check("(b) trust report: preconditions discharged by a proven ensures",
          "by ensures add.ensures.0 [sha256:" in rep and "(re-verified)" in rep)
    code, rep0, _ = sh([CLEVER, "trust", SRC])
    check("(b) without the manifest no ensures is used", "by ensures" not in rep0)
    # (c) the number of trap sites drops
    check("(c) the proofs remove trap sites", traps(proofs) < traps(plain),
          f"{traps(plain)} without, {traps(proofs)} with --use-proofs")
    # (d) editing one token of `add` makes its entry stop matching: the checks return
    edited = os.path.join(OUT, "edited.clvr")
    # the copy keeps `package examples` (SPEC-v3 §8.1): its directory is that package
    open(os.path.join(OUT, "clever.toml"), "w").write('[package]\nname = "examples"\n')
    text = open(SRC).read()
    assert "if (s < a || s >= P) { s -% P } else { s }" in text
    open(edited, "w").write(text.replace("if (s < a || s >= P) { s -% P } else { s }",
                                         "if (s < a || s >= P) { s -% P } else { s +% 0 }"))
    ed = compile_c(edited, os.path.join(OUT, "edited.c"), manifest, ["--no-verify"])
    ed_plain = compile_c(edited, os.path.join(OUT, "edited_plain.c"))
    check("(d) an edited function invalidates the manifest: no ensures is assumed",
          traps(ed) == traps(ed_plain) and assumes(ed) == assumes(ed_plain),
          f"{traps(ed)} trap sites with the stale manifest, {traps(ed_plain)} without")
    code, _, se = sh([CLEVER, "c", edited, "-o", os.path.join(OUT, "edited_v.c"), "--use-proofs", manifest])
    check("(d) and without --no-verify it is an error", code == 1 and "does not match" in se, se.strip())
    # (e) a forged `proven` under another key is ignored
    forged = os.path.join(OUT, "forged.json")
    open(forged, "w").write(re.sub(r"sha256:[0-9a-f]{8}", "sha256:00000000", open(manifest).read()))
    fz = compile_c(SRC, os.path.join(OUT, "forged.c"), forged, ["--no-verify"])
    check("(e) a manifest with the wrong keys is ignored", traps(fz) == traps(plain) and assumes(fz) == assumes(plain))
    # (g) a `proven-native` entry licenses no assumption
    native = os.path.join(OUT, "native.json")
    open(native, "w").write(open(manifest).read().replace('"status": "proven"', '"status": "proven-native"'))
    nz = compile_c(SRC, os.path.join(OUT, "native.c"), native, ["--no-verify"])
    check("(g) proven-native entries emit no assumption", traps(nz) == traps(plain) and assumes(nz) == assumes(plain))
    # the interpreter checks every assumption of the optimized Flow (a wrong one is an error)
    calls = difftest.parse_expect(os.path.splitext(SRC)[0] + ".expect")[::7]
    bad = 0
    for fn, args, want in calls:
        code, so, se = sh([CLEVER, "run", SRC, fn, *args, "--target", "c", "--use-proofs", manifest,
                           "--no-verify"])
        bad += so.rstrip("\n") != want
    check(f"`clever run --target c --use-proofs`: {len(calls)} calls, no assumption violated", bad == 0)
    # --verify reruns Lean and compares
    code, so, se = sh([CLEVER, "prove", SRC, "--verify", manifest])
    check("clever prove --verify accepts the manifest", code == 0 and "manifest verified" in so, se.strip())
    code, so, se = sh([CLEVER, "prove", SRC, "--verify", native])
    check("clever prove --verify rejects an edited manifest", code == 4)
    print("CONTRACT TESTS PASSED" if fails == 0 else f"{fails} FAILED")
    return fails


if __name__ == "__main__":
    sys.exit(main())
