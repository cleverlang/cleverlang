#!/usr/bin/env python3
"""A proof is keyed on the contract of a function it does not look into, never on less.

    CLEVER=.lake/build/bin/clever tests/kernel/contract_cutoff.py

Each case edits tests/kernel/contract_cutoff.clvr, proves it with the cache of the unedited
program, and looks at the contract key of `rest_ok`, whose proof uses `count` by the law
`count_le`, or of `twice_ok`, whose proof opens `twice`:

* another body of `count` with the same contract: the same key, and the proof object found under
  it is checked by the kernel again, not searched for;
* another contract, secrecy label, effect, attribute or limit: another key at once;
* another body of a function the proof opens: another key;
* a body that breaks the contract: the contract is FAILED, and so is what rests on it;
* a forged or damaged cache: no law it makes true, no true law it makes false.

For every edit the verdicts are those of a run with an empty cache.
"""
import concurrent.futures
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CLEVER = os.path.abspath(os.environ.get("CLEVER", os.path.join(ROOT, ".lake/build/bin/clever")))
BASE = open(os.path.join(ROOT, "tests/kernel/contract_cutoff.clvr")).read()
T = tempfile.mkdtemp(prefix="cutoff.")


class Run:
    def __init__(self, where, text, incremental=False):
        os.makedirs(where, exist_ok=True)
        f = os.path.join(where, "p.clvr")
        open(f, "w").write(text)
        env = dict(os.environ, CLEVER_PROOF_KEYS="1", CLEVER_KERNEL_TIMES="1")
        env.pop("CLEVER_PROVE_CACHE", None)
        p = subprocess.run([CLEVER, "prove", f, "--cache", os.path.join(where, "cache"),
                            *(["--incremental"] if incremental else ["-o", os.path.join(where, "m.json")])],
                           capture_output=True, text=True, env=env)
        self.code, self.out, self.err = p.returncode, p.stdout, p.stderr
        self.status = {m[2]: m[1] for m in
                       re.finditer(r"^(proven \([^)]*\)|proven|unproven|FAILED) +(\S+)", p.stdout, re.M)}
        # law -> (contract key, and whether it is there); the last one said
        self.keys = {m[1]: (m[2], m[3]) for m in
                     re.finditer(r"^contract key: (\S+): (sha256:\w+): (hit|miss|stored)", p.stderr, re.M)}
        self.found = set(re.findall(r"^kernel: (\S+): proof object from the cache", p.stderr, re.M))


# what, [(old, new)], law, the same key?, the laws that are FAILED
LOOP = "if (b[i] == x) { n = n +% 1u64 }"
CASES = [
    ("a new body with the same contract", [(LOOP, "if (b[i] != x) { } else { n = 1u64 +% n }")], "rest_ok", True, []),
    ("another function with the same contract", [(LOOP, "if (b[i] > x) { n = n +% 1u64 }")], "rest_ok", True, []),
    ("a new body and lines around it", [(LOOP, "// a note\n\n    if (x == b[i]) { n = n +% 1u64 }"), ("law count_le", "\n// more\nlaw count_le")],
     "rest_ok", True, []),
    ("another `ensures`", [("ensures result <= b.len", "ensures result <= b.len && true")], "rest_ok", False, []),
    ("another law of the contract", [("count(b, x, salt) <= b.len\n", "count(b, x, salt) <= b.len && salt == salt\n")],
     "rest_ok", False, []),
    # (`a >= b` is `b <= a` to the kernel: one statement)
    ("the same law in other words", [("count(b, x, salt) <= b.len\n", "b.len >= count(b, x, salt)\n"), (LOOP, "if (x == b[i]) { n = 1u64 +% n }")],
     "rest_ok", True, []),
    ("a `Secret` parameter", [("fun count(b: &Buf<U64>, x: U64, salt: U64)", "fun count(b: &Buf<U64>, x: U64, salt: Secret<U64>)")],
     "rest_ok", False, []),
    ("`@noabort`", [("fun count(", "@noabort\nfun count(")], "rest_ok", False, []),
    # (`b[i]` may trap; the new body cannot)
    ("other effects of a new body", [("b[i] == x", "i == x")], "rest_ok", False, []),
    ("a heap limit", [("heap = 64 MiB", "heap = 65 MiB")], "rest_ok", False, []),
    ("a new body of a function the proof opens", [("= b.len +% b.len", "= b.len *% 2u64")], "twice_ok", False, []),
    ("a wrong body of a function the proof opens", [("= b.len +% b.len", "= b.len +% 1u64")], "twice_ok", False, ["twice_ok"]),
    ("a body that breaks the contract", [(LOOP, "n = n +% 2u64")], "rest_ok", False,
     ["count.invariant.0", "count.ensures.0", "count_le", "rest_ok", "twice_ok"]),
]
KERNEL = "proven (clever kernel)"


def edited(pairs):
    s = BASE
    for a, b in pairs:
        assert s.count(a) >= 1, a
        s = s.replace(a, b, 1)
    return s


def case(i, warm):
    what, pairs, law, same, broken = CASES[i]
    bad, text = [], edited(pairs)
    d = os.path.join(T, f"case{i}")
    shutil.copytree(os.path.join(T, "warm"), d)
    r, cold = Run(d, text), Run(os.path.join(T, f"cold{i}"), text)
    if (r.status, r.code) != (cold.status, cold.code):
        bad.append(f"not the verdicts of an empty cache: {r.status}, {cold.status}")
    before, now = warm.keys[law][0], r.keys.get(law, ("none", "none"))
    if same:
        if now != (before, "hit") or law not in r.found:
            bad.append(f"the key of {law} was {before}, now {now}; found: {sorted(r.found)}")
        # the contract itself is of the new body: proven again
        if "count_le" in r.found or r.status.get("count_le") != KERNEL:
            bad.append("the contract was not decided for the new body")
        # `--incremental`: no verdict is taken over, the proof object is checked
        s = Run(os.path.join(T, f"case{i}i"), BASE, True), Run(os.path.join(T, f"case{i}i"), text, True)
        if s[1].status != cold.status or law not in s[1].found or re.search(rf"{law} .*cached", s[1].out):
            bad.append("--incremental: " + s[1].out + s[1].err)
    elif now[0] == before:
        bad.append(f"the key of {law} is still {before}")
    elif law in r.found:
        bad.append(f"the proof of {law} was taken from the cache")
    failed = sorted(n for n, s in r.status.items() if s != KERNEL)
    if failed != sorted(broken):
        bad.append(f"not proven: {failed}, expected {broken}\n{r.out}")
    return f"{what}: {law} {'keeps' if same else 'loses'} its key", bad


def forged(warm):
    """Records that say a proof reads nothing, and proof objects of other laws: whoever can write the
    cache may cost time, not truth."""
    bad = []
    wrong = edited([("= b.len +% b.len", "= b.len +% 1u64")])
    d = os.path.join(T, "forged")
    shutil.copytree(os.path.join(T, "warm"), d)
    c = os.path.join(d, "cache")
    r = Run(os.path.join(T, "forged0"), wrong)
    if r.status.get("twice_ok") != "FAILED":
        bad.append("the wrong law is not refused: " + r.out)
    # `twice` said to be known by its contract, in every record: now the wrong program is looked for
    # under a key that does not have the body the proof opens
    n = 0
    for f in os.listdir(c):
        p = os.path.join(c, f)
        if f.endswith(".reads") and "b twice\n" in open(p).read():
            s = open(p).read()
            open(p, "w").write(s.replace("b twice\n", "n twice\n"))
            n += 1
    if n == 0:
        bad.append("no record says that `twice` is opened")
    shutil.copytree(d, d + "1")
    r = Run(d + "1", wrong)
    asked = re.search(r"^contract key: twice_ok: (sha256:\w+): miss", r.err, re.M)
    if r.status.get("twice_ok") != "FAILED" or not asked:
        bad.append("a forged record makes a false law proven, or is not read: " + r.out + r.err)
    else:
        # the proof of the right program under that key: found, and refused by the kernel
        there = os.path.join(c, warm.keys["twice_ok"][0][7:] + ".contract")
        shutil.copy(there, os.path.join(c, asked[1][7:] + ".contract"))
        r = Run(d, wrong)
        if r.keys.get("twice_ok") != (asked[1], "hit"):
            bad.append("the planted proof is not found: " + r.err)
        if r.status.get("twice_ok") != "FAILED":
            bad.append("a planted proof makes a false law proven: " + r.out)
    proofs = [f for f in os.listdir(c) if f.endswith(".proof")]
    texts = [open(os.path.join(c, f)).read() for f in proofs]
    for f, t in zip(proofs, texts[1:] + texts[:1]):
        open(os.path.join(c, f), "w").write(t)
    r = Run(d, wrong)
    if r.status.get("twice_ok") != "FAILED":
        bad.append("another law's proof makes a false law proven: " + r.out)
    r = Run(d, BASE)
    if r.status != warm.status:
        bad.append(f"damaged proofs lose a law: {r.status}")
    return "forged and exchanged files prove nothing", bad


def main():
    warm = Run(os.path.join(T, "warm"), BASE)
    if set(warm.status.values()) != {KERNEL} or not {"rest_ok", "twice_ok"} <= set(warm.keys):
        print(f"FAIL the program itself\n{warm.out}{warm.err}")
        return 1
    if not re.search(r"^contract key: rest_ok: .*by contract: count;", warm.err, re.M):
        print(f"FAIL `rest_ok` does not use `count` by its contract\n{warm.err}")
        return 1
    fails = 0
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        jobs = [pool.submit(case, i, warm) for i in range(len(CASES))] + [pool.submit(forged, warm)]
        for j in jobs:
            what, bad = j.result()
            fails += bool(bad)
            print(f"FAIL {what}\n  " + "\n  ".join(bad) if bad else f"ok   {what}")
    print(f"contract_cutoff: {len(jobs) - fails} of {len(jobs)} cases ok")
    return 1 if fails else 0


try:
    sys.exit(main())
finally:
    shutil.rmtree(T, ignore_errors=True)
