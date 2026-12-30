#!/usr/bin/env python3
"""Tests of the law tools (SPEC-v1 §11.6). Run through tests/tools/run.sh."""
import json
import os
import shutil
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import receipt_schema

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CLEVER = os.path.join(ROOT, ".lake", "build", "bin", "clever")
OUT = os.path.join(ROOT, "out", "tools")
CASES = "tests/tools/cases"
LAWS = "examples/goldilocks_laws.clvr"
LAZY = "examples/poseidon2_lazy.clvr"

failures = []


def sh(args, timeout=600):
    p = subprocess.run(args, cwd=ROOT, capture_output=True, text=True, timeout=timeout)
    return p.returncode, p.stdout, p.stderr


def check(name, ok, detail=""):
    print(f"  {'ok  ' if ok else 'FAIL'} {name}" + (f"  ({detail})" if detail and not ok else ""))
    if not ok:
        failures.append(name)


def examples_copy(name):
    """A path for a copy of a file of package `examples` (`package examples`): alone in a
    directory whose clever.toml names that package."""
    d = os.path.join(OUT, "examples", os.path.splitext(name)[0])
    os.makedirs(d, exist_ok=True)
    open(os.path.join(d, "clever.toml"), "w").write('[package]\nname = "examples"\n')
    # the round constants poseidon2_lazy.clvr calls are another file of the package
    shutil.copy(os.path.join(ROOT, "examples", "poseidon2_rc.clvr"), d)
    return os.path.join(d, name)


def mutate(src, name, old, new):
    """A copy of `src` with the one line `old` replaced by `new`."""
    text = open(os.path.join(ROOT, src)).read()
    assert text.count(old + "\n") == 1, f"pattern not found exactly once: {old!r}"
    path = examples_copy(name)
    open(path, "w").write(text.replace(old + "\n", new + "\n"))
    return path


# The planted bugs of proofs/check.sh: (file, description, line, replacement, a law that must fail)
PLANTED = [
    (LAWS, "canon keeps p itself", "fun canon(x: U64): U64 = if (x >= P) { x - P } else { x }",
     "fun canon(x: U64): U64 = if (x > P) { x - P } else { x }", "canon_lt"),
    (LAWS, "add carry off by one", "    s + EPSILON", "    s + EPSILON + 1", "add_spec"),
    (LAWS, "sub borrow off by one", "    d - EPSILON", "    d - EPSILON + 1", "sub_spec"),
    (LAWS, "reduce128 drops 2^96 term", "  var t0 = lo -% hiHi", "  var t0 = lo", "reduce128_spec"),
    (LAZY, "exp7Raw computes x^6", "  mulRaw(x3, x4)", "  mulRaw(x2, x4)", "exp7Raw_spec"),
]


def section_test():
    print("== clever test")
    # mlkem768.clvr imports keccak.clvr: `clever test` expands imports like `clever run`
    for src in (LAWS, LAZY, "examples/goldilocks_contracts.clvr", "lib/crypto/src/pq/mlkem768.clvr"):
        code, out, err = sh([CLEVER, "test", src])
        check(f"{src}: every law passes", code == 0 and "FAIL" not in out and "untested law" not in out,
              out[-300:] + err)
    for i, (src, desc, old, new, law) in enumerate(PLANTED):
        path = mutate(src, f"planted{i}.clvr", old, new)
        code, out, _ = sh([CLEVER, "test", path])
        check(f"planted bug `{desc}`: counterexample for {law}",
              code == 4 and f"FAIL law {law}:" in out, out[-300:])
    fx = f"{CASES}/test_laws.clvr"
    code, out, _ = sh([CLEVER, "test", fx])
    check("fixture exits 4", code == 4)
    want = {
        "ok law inc.ensures.0": "an `ensures` whose body traps on some inputs passes",
        "FAIL law divides.ensures.0: evaluating the claim traps (division by zero)":
            "an `ensures` whose clause traps fails",
        "ok law bump.ensures.0": "`old` and the value at exit",
        "FAIL law bump.ensures.1: claim is false": "a false `ensures` fails",
        "untested law narrow.ensures.0: requires too narrow for random testing":
            "a narrow `requires` is reported untested",
        "FAIL law sum_no_overflow: evaluating the claim traps (overflow)": "a law that traps fails",
        "ok law two (1 inputs)": "a law without parameters runs once",
        "ok law first_is_first": "array parameters",
        "FAIL law not_magic: claim is false\n  a = 3735928559": "literal edge values are tried",
    }
    for text, name in want.items():
        check(name, text in out, out)
    # seeds are reproducible, and the rerun line reproduces the failure
    a = sh([CLEVER, "test", fx, "--seed", "7", "--no-cache"])
    b = sh([CLEVER, "test", fx, "--seed", "7", "--no-cache"])
    c = sh([CLEVER, "test", LAWS, "--seed", "7", "--json"])
    d = sh([CLEVER, "test", LAWS, "--seed", "8", "--json"])
    check("the same seed gives the same report", a == b)
    check("--json parses and lists every law", len(json.loads(c[1])["laws"]) == 10)
    check("another seed still passes", json.loads(d[1])["laws"][0]["status"] == "ok")
    code, out, _ = sh([CLEVER, "test", fx, "--law", "bump.ensures.1", "--seed", "7", "--n", "50"])
    check("--law runs one law", code == 4 and out.count(" law ") == 1 and "--seed 7 --n 50" in out, out)
    code, _, err = sh([CLEVER, "test", fx, "--law", "nope"])
    check("an unknown law is a usage error", code == 2 and "no law named" in err)
    code, _, err = sh([CLEVER, "test", "tests/cases/err_parse.clvr"])
    check("a compile error exits 1", code == 1)


def section_insource():
    print("== in-source tests (SPEC-v3 §8.11)")
    f = f"{CASES}/test_insource.clvr"
    code, out, err = sh([CLEVER, "test", f])
    check("two tests fail: exit 4", code == 4, out + err)
    for want in ['ok test "adds small numbers"', 'FAIL test "fails with both values"',
                 f"{f}:22:3: checkEq failed", "  got  10", "  want 11", 'ok test "overflow traps"',
                 'FAIL test "a value that does not trap"', "checkTrap: the expression did not trap (it gave 2)",
                 'ok test "secrets compare without declassify"', 'ok test "property over generated inputs" (',
                 "ok law addComm", "6 tests, 1 laws tested, 0 proven laws skipped: 2 failed"]:
        check(f"report has {want!r}", want in out, out)
    code, out, err = sh([CLEVER, "check", f])
    check("clever check leaves the tests out", code == 0 and "3 functions, 1 laws" in out, out + err)
    os.makedirs(OUT, exist_ok=True)
    cpath = os.path.join(OUT, "insource.c")
    code, out, err = sh([CLEVER, "c", f, "-o", cpath])
    check("the C has no test", code == 0 and "clvtest" not in open(cpath).read(), err)
    code, out, err = sh([CLEVER, "test", f, "--law", "overflow traps"])
    check("--law runs one test", code == 0 and 'ok test "overflow traps"' in out and "adds small" not in out, out + err)
    # both values of a failing check for records, arrays and enums; a test with parameters
    # shrinks its failing input as the law with the same claim does (SPEC-v3 §8.11, §7.2)
    g = f"{CASES}/test_insource_values.clvr"
    code, out, err = sh([CLEVER, "test", g])
    check("aggregate checks fail: exit 4", code == 4, out + err)
    for want in [f"{g}:13:17: checkEq failed\n  got  P(1, 1)\n  want P(1, 3)",
                 f"{g}:18:3: checkEq failed\n  got  [1, 2]\n  want [1, 3]",
                 f"{g}:21:15: checkNe failed\n  left  E.B(1)\n  right E.B(1)",
                 "check failed\n  left  127\n  right 100\n  x = 127", "FAIL law below: claim is false\n  x = 127"]:
        check(f"report has {want!r}", want in out, out)
    code, out, err = sh([CLEVER, "test", f"{CASES}/test_shadow.clvr"])
    check("a program's own `check` is a call", code == 0 and 'ok test "own check is a call"' in out, out + err)
    code, out, err = sh([CLEVER, "fmt", "--check", f, f"{CASES}/test_shadow.clvr", f"{CASES}/test_mutate.clvr"])
    check("clever fmt keeps test blocks as they are", code == 0, out + err)
    code, out, err = sh([CLEVER, "spec-mutate", f"{CASES}/test_mutate.clvr", "--all"])
    check("spec-mutate: a mutant killed by a test only", "killed by a test only 1" in out
          and 'caught by test "clamp keeps small values"' in out, out + err)


def section_heap():
    print("== clever test over heap values")
    # heap values (SPEC-v3 §2.12, §7.2): Bytes, String, records and optionals holding them,
    # recursive enums; the derived codec of a heap record is tested on generated values
    code, out, _ = sh([CLEVER, "test", f"{CASES}/test_heap_laws.clvr", "--n", "200"])
    check("heap fixture exits 4", code == 4, out)
    for law in ("appendLen", "utf8Valid", "namedLen", "mirrorSize"):
        check(f"heap law {law} passes", f"ok law {law} (" in out, out)
    for law in ("Codec<Scale>.roundtrip<Packet>", "Codec<Scale>.canonical<Packet>",
                "Codec<Scale>.roundtrip<Tx>", "Codec<Scale>.canonical<Tx>"):
        code, out2, _ = sh([CLEVER, "test", f"{CASES}/test_heap_codec.clvr", "--law", law, "--n", "300"])
        check(f"derived heap codec law {law} passes", code == 0 and f"ok law {law} (" in out2, out2)
    # the compiled Map (a B+tree, SPEC-v3 §17.1) against the laws the model proves (§2.10),
    # on small maps and on maps with internal nodes
    code, out3, _ = sh([CLEVER, "test", "tests/cases/heap_map_laws.clvr", "--n", "40"])
    check("map laws pass on the compiled map", code == 0 and "8 laws: 8 ok" in out3, out3)
    for law, cex in (("shortBytes", "  b = x\""), ("noEuro", "  s = \""), ("someShort", "  o = Some(x\""),
                     ("smallTree", "  t = Tree.Node("), ("listTotal", "  xs = List.Cons(x\"")):
        check(f"heap law {law} fails with a counterexample",
              f"FAIL law {law}: claim is false\n{cex}" in out, out)


def strip_spec_laws(src, name):
    """A copy of `src` without the laws named `*_spec` (a law runs to the next top-level line)."""
    out, skip = [], False
    for line in open(os.path.join(ROOT, src)).read().split("\n"):
        if line.startswith("law "):
            skip = line.split("(")[0].endswith("_spec")
        elif line and not line[0].isspace():
            skip = False
        if not skip:
            out.append(line)
    path = examples_copy(name)
    open(path, "w").write("\n".join(out))
    return path


def section_arbitrary():
    print("== @derive(Arbitrary), value classes and Map/Set laws under clever test")
    # SPEC-v3 §3.6, §7.2: each law alone (`--law`), since the whole file also runs the
    # prelude's instance laws
    f = f"{CASES}/test_arbitrary.clvr"

    def law(name, n=200):
        code, out, err = sh([CLEVER, "test", f, "--law", name, "--n", str(n)])
        return code, out + err

    for name in ("evenIsEven", "boxedEven", "evensInArray", "treeHasLeaves", "mapSetGet", "mapSorted",
                 "setStrings", "Codec<Json>.roundtrip<Point>", "Codec<Json>.canonical<Point>",
                 "Codec<Json>.roundtrip<Shape>", "Codec<Json>.canonical<Shape>",
                 "Codec<Json>.roundtrip<Tree>", "Codec<Json>.roundtrip<Reply>", "Codec<Json>.canonical<Reply>"):
        code, out = law(name)
        check(f"law {name} passes on generated values", code == 0 and f"ok law {name} (" in out, out)
    # a value class's `requires` holds on every input: the law ran as many inputs as an
    # unfiltered one (the edge phase and 200 random)
    code, out = law("evenIsEven")
    check("value-class inputs are all valid ones", "ok law evenIsEven (2" in out, out)
    code, out = law("magic")
    check("a requires no generated value meets is untested",
          code == 0 and "untested law magic: the requires of `Magic` too narrow" in out, out)
    code, out = law("noNamed")
    check("a false enum law fails with a shrunk named shape",
          code == 4 and "FAIL law noNamed: claim is false\n  s = Shape.Named(" in out, out)
    code, out = law("mapSmall")
    check("a false map law fails with three entries",
          code == 4 and "FAIL law mapSmall: claim is false\n  m = Map{" in out
          and out.split("m = Map{")[1].split("}")[0].count(":") == 3, out)
    code2, out2 = law("mapSmall")
    check("the map counterexample is reproducible", out2 == out, out2)
    code, out = law("mapSorted", 40)
    check("--n 40 runs fewer map inputs", code == 0 and "ok law mapSorted (" in out, out)


def section_mutate():
    print("== clever spec-mutate")
    res = os.path.join(OUT, "goldilocks_laws.mutants.json")
    code, out, err = sh([CLEVER, "spec-mutate", LAWS, "-o", res])
    check("goldilocks_laws: no mutant survives", code == 0 and "SURVIVED" not in out, out[-400:] + err)
    r = json.load(open(res))
    by = {f["name"]: f for f in r["functions"]}
    for fn in ("canon", "add", "sub", "reduce128", "mul"):
        f = by[fn]
        check(f"goldilocks_laws: every non-equivalent mutant of {fn} is killed by a law",
              f["survived"] == 0 and f["killedByVectorOnly"] == 0 and f["killed"] > 0, str(f))
    check("the result file lists what is not pinned", r["unpinned"] == [] and r["laws"] == 10)
    weak = strip_spec_laws(LAWS, "goldilocks_no_spec.clvr")
    code, out, _ = sh([CLEVER, "spec-mutate", weak, "--no-vectors"])
    check("without the _spec laws mutants survive (exit 5)", code == 5 and "SURVIVED" in out, out[-300:])
    check("a survivor comes with an input that tells it apart",
          "differs on: " in out and "original: " in out and "mutant: " in out)
    # every kind of change, on a fixture
    fx = f"{CASES}/mutants.clvr"
    code, out, _ = sh([CLEVER, "spec-mutate", fx, "--all"])
    check("fixture: exit 5", code == 5)
    for change in ["`a +% b` -> `a -% b`", "condition `c && !(a < b)` -> `true`",
                   "condition `c && !(a < b)` -> `false`", "swap the branches of `if (c && !(a < b))`",
                   "`c && !(a < b)` -> `c || !(a < b)`", "`!(a < b)` -> `a < b`", "`a < b` -> `a <= b`",
                   "`x ^ 3` -> `x & 3`", "`x ^ 3` -> `x | 3`", "`3` -> `4`", "`3` -> `2`",
                   "delete `x = ..`", "`rotl(x, 5)` -> `rotl(5, x)`", "`5` -> `6`",
                   "delete `out[..] = ..`", "`x +%= ..` -> `x -%= ..`", "delete `x +%= ..`",
                   "`sub2(x, a)` -> `sub2(a, x)`", "`c && !(a < b)` -> `c`",
                   "`c && !(a < b)` -> `!(a < b)`", "`x ^ 3` -> `x ^ 1`", "`x ^ 3` -> `x ^ 6`",
                   "`rotl(x, 5)` -> `rotr(x, 5)`"]:
        check(f"fixture: mutant {change}", f"  {change}\n" in out, out[:200])
    check("fixture: a pinned function has no survivor",
          "function pick" in out and "mutants 3: killed 3," in out)
    check("fixture: an unpinned function has only survivors", "mutants 28: killed 0," in out)
    code, out, _ = sh([CLEVER, "spec-mutate", fx, "--fn", "pick"])
    check("--fn restricts the run and exits 0 when all are killed",
          code == 0 and "function mix" not in out and "total: 3 mutants" in out)
    a = sh([CLEVER, "spec-mutate", fx, "--max", "10", "--seed", "3"])
    b = sh([CLEVER, "spec-mutate", fx, "--max", "10", "--seed", "3"])
    c = sh([CLEVER, "spec-mutate", fx, "--max", "10", "--seed", "4"])
    check("--max samples, reproducibly per seed",
          a == b and "total: 10 mutants (sampled from 32)" in a[1] and a[1] != c[1], a[1][-200:])
    # a recorded call catches what no law does, and says so
    code, out, _ = sh([CLEVER, "spec-mutate", "examples/goldilocks_contracts.clvr", "--all"])
    check("a mutant only a vector catches is reported apart from the laws",
          code == 0 and "killed by a vector only 6" in out and "no law fails; caught by `addAny" in out,
          out[-300:])


def section_equiv():
    print("== clever equiv")
    fx = f"{CASES}/equiv.clvr"

    def equiv(src, f, g, *extra, timeout="30"):
        return sh([CLEVER, "equiv", src, f, g, "--timeout", timeout, *extra])

    code, out, _ = equiv(fx, "canon", "canonRewritten")
    check("canon against a rewritten canon is proven", code == 0 and out.startswith("proven by "), out)
    check("a kernel-only proof is not reported as native", "native" not in out, out)
    code, out, _ = equiv(fx, "canon", "canonMasked")
    check("canon against a branch-free canon is proven", code == 0 and out.startswith("proven by "), out)
    code, out, _ = equiv(fx, "triple", "tripleShift")
    check("a bv_decide proof is reported as native",
          code == 0 and "(native: the Lean compiler is trusted)" in out, out)
    code, out, _ = equiv(fx, "add", "addRaw")
    check("add against addRaw: counterexample", code == 4 and "counterexample: add and addRaw differ" in out, out)
    code, out, _ = equiv(fx, "twice", "twiceBut")
    check("a difference only the SAT solver finds is confirmed in the interpreter",
          code == 4 and "x = 6148914691236517207" in out, out)
    code, _, err = equiv(fx, "canon", "other")
    check("different signatures are a usage error", code == 2 and "different signatures" in err, err)
    a = equiv(fx, "add", "addRaw", "--seed", "7")
    b = equiv(fx, "add", "addRaw", "--seed", "7")
    check("seeds are reproducible", a == b)
    for f, g in (("perm_chain_out", "perm_chain_out_fast"), ("perm_chain_xor", "perm_chain_xor_fast")):
        code, out, _ = equiv("examples/poseidon2.clvr", f, g, "--n", "200", timeout="20")
        check(f"Poseidon2 {f} against {g}: unknown", code == 6 and out.startswith("unknown: "), out)


CACHE = "out/tools/proof-cache"


def prove_mutate(src, *extra):
    """`clever mutate` with JSON: exit code, the report, the text."""
    path = os.path.join(OUT, os.path.basename(src) + ".mutate.json")
    code, out, err = sh([CLEVER, "mutate", src, "--cache", CACHE, "-o", path, *extra])
    return code, (json.load(open(path)) if code in (0, 5, 6) else None), out + err


def section_prove_mutate():
    print("== clever mutate")
    # a strong specification: every mutant is killed, or proved equal to the original
    code, r, out = prove_mutate(f"{CASES}/mutate_strong.clvr", "--all")
    check("strong laws: exit 0, all killed", code == 0 and r["verdict"] == "all killed" and r["complete"], out)
    c = r["counts"]
    check("strong laws: nothing survives, nothing is open",
          c["survived"] == c["timeout"] == c["undecided"] == c["stillborn"] == 0, str(c))
    check("strong laws: 100% of the mutants that are not equivalent are killed",
          c["killed-disproved"] + c["killed-proof"] == r["mutants_run"] - c["equivalent"] > 20, str(c))
    check("a killed mutant names the law and an input",
          all(m["law"] and " at " in m["detail"] for m in r["mutants"] if m["outcome"] == "killed-disproved"), out)
    eq = [(m["line"], m["change"]) for m in r["mutants"] if m["outcome"] == "equivalent"]
    check("an equivalent mutant is proved, not guessed", (7, "condition `x == 0` -> `false`") in eq or
          any(l == 7 and ch.endswith("-> `false`") for l, ch in eq), str(eq))
    src_of = open(os.path.join(ROOT, CASES, "mutate_strong.clvr")).read().split("\n")
    check("every mutant is at its place", all(1 <= m["line"] <= len(src_of) and "fun " in src_of[m["line"] - 1]
                                              for m in r["mutants"]))
    masks = [m["change"] for m in r["mutants"] if m["function"] == "field"]
    for want in ("& 28u32", "& 56u32", "& 30u32", "& 120u32"):
        check(f"mask mutant {want}", any(want in ch.split("->")[1] for ch in masks), str(masks))
    # a weak specification: the survivor, at its exact place
    weak = f"{CASES}/mutate_weak.clvr"
    code, r, out = prove_mutate(weak)
    check("weak law: exit 5", code == 5 and r["verdict"] == "survivors", out)
    surv = [m for m in r["mutants"] if m["outcome"] == "survived"]
    line = next(i for i, l in enumerate(open(os.path.join(ROOT, weak)), 1) if l.startswith("fun canon"))
    col = open(os.path.join(ROOT, weak)).read().split("\n")[line - 1].index("if (")
    check("weak law: `x >= 251` -> `x > 251` survives at the right place",
          any(m["line"] == line and "`x >= 251" in m["change"] and "`x > 251" in m["change"] for m in surv), str(surv))
    check("weak law: the text names file:line:col and the change, and SURVIVED",
          any(l.startswith(f"{weak}:{line}:") and "`x > 251" in l and "[SURVIVED, in canon]" in l
              for l in out.split("\n")), out)
    check("weak law: a survivor comes with an input that tells it apart",
          "differs on: " in out and all(m["detail"] for m in surv), out)
    check("weak law: some mutants are still killed", r["counts"]["killed-disproved"] > 0, str(r["counts"]))
    check("a law that is not proven is excluded and listed",
          [x["name"] for x in r["excluded_laws"]] == ["canon_open"] and "excluded: canon_open (unproven)" in out, out)
    check("a function no proven law reaches is listed, not run",
          r["not_covered"][0]["function"] == "free" and r["not_covered"][0]["mutants"] > 0 and
          "not covered: free" in out and not any(m["function"] == "free" for m in r["mutants"]), out)
    check("a partial run does not claim to be complete", r["complete"] is False)
    # bounds are printed
    code, r, out = prove_mutate(weak, "--fn", "canon", "--max", "3", "--seed", "2")
    check("--max samples and says what it left out",
          r["mutants_run"] == 3 and r["mutants_not_run"] == r["mutants_in_scope"] - 3 and
          f"not run: {r['mutants_not_run']} of" in out and r["complete"] is False, out)
    code, r, out = prove_mutate(weak, "--fn", "free")
    check("only an uncovered function: nothing decided, exit 6", code == 6 and r["verdict"] == "nothing decided", out)
    code, r, out = prove_mutate(weak, "--fn", "canon", "--timeout", "0", "--n", "0")
    check("out of time is TIMEOUT, not a kill", r["counts"]["timeout"] > 0 and "[TIMEOUT, in canon]" in out and
          all(m["outcome"] != "survived" for m in r["mutants"] if m["outcome"] == "timeout"), out)
    code, out, err = sh([CLEVER, "mutate", weak, "--fn", "nope"])
    check("an unknown function is a usage error", code == 2 and "no function named" in err)
    a = sh([CLEVER, "mutate", weak, "--cache", CACHE, "--json"])
    b = sh([CLEVER, "mutate", weak, "--cache", CACHE, "--json"])
    check("--json is JSON only, and the same twice", a == b and json.loads(a[1])["schema"] == "clever-mutate/1", a[1][:200])
    # the data kernel, and Lean: a proof that breaks is not called a counterexample
    code, r, out = prove_mutate(f"{CASES}/mutate_script.clvr")
    check("laws proved by script are proved again for a mutant",
          r["counts"]["killed-disproved"] > 0 and r["counts"]["undecided"] == 0, out)
    check("a survivor outside the word fragment has an input too",
          any("out of bounds" in m["detail"] for m in r["mutants"] if m["outcome"] == "survived"), out)
    code, r, out = prove_mutate(f"{CASES}/mutate_magic.clvr")
    for fn in ("firstOr", "secondOr"):
        lost = [m["change"] for m in r["mutants"] if m["outcome"] == "killed-proof" and m["function"] == fn]
        check(f"{fn}: a broken proof without a counterexample is `proof no longer holds`, and only that",
              lost == ["`0` -> `1`", "`0u64` -> `1u64`"], str(lost))
    check("an equivalent mutant nothing proves equal is a survivor, and says so",
          "no input that tells it apart was found; it may be equivalent (not proved)" in out, out)


def gate(src, *extra, name=None):
    path = os.path.join(OUT, (name or os.path.basename(src)) + ".receipt.json")
    if os.path.exists(path):
        os.remove(path)
    code, out, err = sh([CLEVER, "gate", src, "-o", path, *extra])
    r = json.load(open(path)) if os.path.exists(path) else None
    return code, r, out + err


def statuses(r):
    return {c["id"]: c["status"] for c in r["checks"]}


def gate_caps():
    """Custom capabilities: shown by `clever check --effects`, refused by the gate until reviewed."""
    src = f"{CASES}/gate_caps.clvr"
    code, out, err = sh([CLEVER, "check", "--effects", src])
    both, wiper, waiver = "cap:DensityWaiver, cap:DestructiveCap", "cap:DestructiveCap", "cap:DensityWaiver"
    check("--effects shows the custom capabilities of the functions that use them, and {} elsewhere",
          code == 0 and dict(l.removeprefix("fun ").split(": ", 1) for l in out.splitlines()) ==
          {"Waivers$waive": "{}", "Deletions$destroy": "{}", "DestructiveCap$twice": "{%s}" % wiper,
           "wipe": "{%s}" % wiper, "idle": "{%s}" % wiper, "relax": "{%s}" % waiver, "mix": "{}",
           "plain": "{}", "clean": "{%s}" % both}, out + err)
    rows = ["gate_caps.clvr DestructiveCap$twice DestructiveCap", "gate_caps.clvr wipe DestructiveCap",
            "gate_caps.clvr idle DestructiveCap", "gate_caps.clvr relax DensityWaiver",
            "gate_caps.clvr clean DensityWaiver,DestructiveCap"]
    # the expectation is found beside the program, in tests/: a directory of its own
    d = os.path.join(OUT, "caps")
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(d)
    mine, exp = os.path.join(d, "gate_caps.clvr"), os.path.join(d, "tests", "caps.expect")
    text = open(os.path.join(ROOT, src)).read()
    open(mine, "w").write(text)
    code, r, out = gate(mine, name="caps_none")
    by = {c["id"]: c for c in r["checks"]}
    check("caps: without an expectation the gate fails, lists every use at its place and says what to do",
          code == 4 and by["caps"]["status"] == "fail" and by["caps"]["count"] == 5 and
          [p["what"] for p in by["caps"]["places"]] == ["not expected: " + x for x in rows] and
          all(p["file"] == "gate_caps.clvr" and p["line"] > 0 for p in by["caps"]["places"]) and
          "tests/caps.expect" in out and "--write-caps" in out and r["caps"] == rows, out)
    code, r, out = gate(mine, "--allow", "caps", name="caps_allow")
    check("caps: --allow relaxes it and the receipt says so",
          code == 0 and r["verdict"] == "pass-relaxed" and r["relaxed"] == ["caps"], out)
    code, r, out = gate(mine, "--write-caps", name="caps_write")
    check("--write-caps writes the inventory", code == 0 and open(exp).read().splitlines() == rows, out)
    code, r, out = gate(mine, name="caps_expected")
    check("caps: the reviewed program passes and the receipt lists the uses",
          code == 0 and r["verdict"] == "pass" and statuses(r)["caps"] == "pass" and r["caps"] == rows and
          receipt_schema.errors(r) == [], out)
    # a function that starts to use a capability, one that uses one more, one that is gone
    for what, old, new, unexpected, missing in (
            ("a new function that uses a capability", "fun mix(", "fun sneaky(d: &mut DestructiveCap): U64 = wipe(d, 1u64)\n\nfun mix(",
             ["sneaky DestructiveCap"], []),
            ("a function that uses one more capability", "relax(w: &mut DensityWaiver, n: U64)", "relax(w: &mut DensityWaiver, d: &DestructiveCap, n: U64)",
             ["relax DensityWaiver,DestructiveCap"], ["relax DensityWaiver"]),
            ("an expected use that is gone", "fun idle(d: &DestructiveCap): U64 = 1u64", "", [], ["idle DestructiveCap"])):
        assert text.count(old) == 1, old
        changed = text.replace(old, new)
        if "relax" in old:
            changed = changed.replace("relax(w, n)", "relax(w, d, n)")
        if "idle" in old:
            changed = changed.replace(" +% idle(d)", "")
        open(mine, "w").write(changed)
        code, r, out = gate(mine, name="caps_changed")
        by = {c["id"]: c for c in r["checks"]}
        check(f"caps: {what} fails, naming exactly that", code == 4 and by["caps"]["status"] == "fail" and
              [p["what"] for p in by["caps"]["places"]] == [f"not expected: gate_caps.clvr {x}" for x in unexpected] +
              [f"missing: gate_caps.clvr {x}" for x in missing], out)
    # another file, named on the command line, with a comment
    named = os.path.join(d, "reviewed")
    open(named, "w").write("# reviewed\n\n" + "\n".join(rows) + "\n")
    open(mine, "w").write(text)
    os.remove(exp)
    for flag in ("--caps", "--caps-expect"):
        code, r, out = gate(mine, flag, named, name="caps_named")
        check(f"caps: {flag} FILE names the expectation", code == 0 and statuses(r)["caps"] == "pass", out)
    # a use in another package is named with its file, as in `clever check --effects`
    code, r, out = gate("tests/packages/lockws/app/main.clvr", name="caps_pkg")
    check("caps: the uses in a dependency are listed", r and
          r["caps"] == ["main.clvr peek dep::Store", "dep/dep.clvr dep::readStore dep::Store"], str(r and r["caps"]) + out)


def section_gate():
    print("== clever gate")
    clean = f"{CASES}/gate_clean.clvr"
    code, r, out = gate(clean)
    check("clean program: exit 0, pass", code == 0 and r["verdict"] == "pass", out)
    st = statuses(r)
    check("clean program: every check that applies passes",
          all(v == "pass" for k, v in st.items() if k not in ("declassify", "caps")) and
          st["declassify"] == st["caps"] == "not-applicable" and r["caps"] == [], str(st))
    check("the receipt conforms to its schema", receipt_schema.errors(r) == [], str(receipt_schema.errors(r)))
    check("the receipt lists the laws", [(l["name"], l["status"]) for l in r["laws"]] ==
          [("satAdd_ge", "proven (clever kernel)"), ("satAdd_exact", "proven (clever kernel)")], str(r["laws"]))
    one = open(os.path.join(OUT, "gate_clean.clvr.receipt.json"), "rb").read()
    gate(clean, name="again")
    two = open(os.path.join(OUT, "again.receipt.json"), "rb").read()
    check("two runs give the same bytes", one == two)
    # the same program somewhere else, by an absolute path
    far = os.path.join(OUT, "far")
    os.makedirs(far, exist_ok=True)
    shutil.copy(os.path.join(ROOT, clean), far)
    gate(os.path.join(far, "gate_clean.clvr"), name="far")
    check("the receipt does not depend on where the program is",
          open(os.path.join(OUT, "far.receipt.json"), "rb").read() == one)
    # the receipt names the very C that `clever c --use-proofs` writes
    m, cfile = os.path.join(OUT, "gate_clean.proofs.json"), os.path.join(OUT, "gate_clean.c")
    sh([CLEVER, "prove", clean, "-o", m, "--cache", CACHE])
    sh([CLEVER, "c", clean, "--use-proofs", m, "-o", cfile])
    import hashlib
    check("the receipt's C hash is that of `clever c --use-proofs`",
          r["c"]["sha256"] == "sha256:" + hashlib.sha256(open(cfile, "rb").read()).hexdigest())
    _, r2, _ = gate(clean, "--stamp", name="stamp")
    check("--stamp adds the time and the path", receipt_schema.errors(r2, stamped=True) == [] and r2["stamp"]["time"])
    code, r, out = gate(clean, "--wasm-route", "direct", name="direct")
    check("the direct wasm route is recorded", r["wasm"]["route"].startswith("direct") and statuses(r)["wasm-imports"] == "pass", out)
    # no clang for wasm: not run, which is not a pass
    env = dict(os.environ, CLEVER_CC="/nonexistent/clang")
    p = subprocess.run([CLEVER, "gate", clean, "--json"], cwd=ROOT, capture_output=True, text=True, env=env)
    r = json.loads(p.stdout)
    check("without a wasm clang the wasm checks are not-run and the gate refuses",
          p.returncode == 4 and r["verdict"] == "fail" and statuses(r)["wasm-imports"] == "not-run" and
          r["wasm"]["built"] is False and receipt_schema.errors(r) == [], p.stdout[-300:])
    # one failing fixture per check
    for src, want in (("gate_traps", {"noabort", "c-traps", "wasm-unreachable"}),
                      ("gate_unproven", {"prove"}),
                      ("gate_heap", {"c-heap"}),
                      ("gate_import", {"wasm-imports"}),
                      ("gate_contract", {"axioms", "wasm-imports"}),
                      ("gate_words", {"unsafe", "sorry", "axiom", "prove"}),
                      ("gate_secret", {"declassify"}),
                      ("gate_caps", {"caps"})):
        code, r, out = gate(f"{CASES}/{src}.clvr")
        bad = {k for k, v in statuses(r).items() if v == "fail"}
        check(f"{src}: refused by {', '.join(sorted(want))}", code == 4 and r["verdict"] == "fail" and want <= bad, f"{bad}\n{out}")
        if src not in ("gate_heap",):
            check(f"{src}: and by nothing else", bad == want, f"{bad}\n{out}")
        check(f"{src}: the receipt conforms", receipt_schema.errors(r) == [], str(receipt_schema.errors(r)))
        by = {c["id"]: c for c in r["checks"]}
        if src == "gate_traps":
            check("a trap site has its source position",
                  any(p["line"] == 5 and p["file"] == "gate_traps.clvr" for p in by["c-traps"]["places"]), str(by["c-traps"]))
        if src == "gate_words":
            check("each word is counted at its place",
                  [[(p["line"], p["what"]) for p in by[k]["places"]] for k in ("unsafe", "sorry", "axiom")] ==
                  [[(4, "in danger")], [(11, "in law ok_id")], [(6, "in axiom"), (8, "in ok")]], str(by))
    # packages: the files of other packages count where their declarations are used
    code, r, out = gate(f"{CASES}/gatepkg/app/plain.clvr")
    check("an unused `unsafe fun` of a dependency does not count", statuses(r)["unsafe"] == "pass", out)
    check("every file of the build is hashed", {s["file"] for s in r["sources"]} ==
          {"plain.clvr", "risk.clvr", "dep/lib.clvr"}, str(r["sources"]))
    code, r, out = gate(f"{CASES}/gatepkg/app/risk.clvr")
    by = {c["id"]: c for c in r["checks"]}
    check("a used one does, at its place", code == 4 and
          [(p["file"], p["line"]) for p in by["unsafe"]["places"]] == [("dep/lib.clvr", 6), ("dep/lib.clvr", 9)], str(by["unsafe"]))
    # relaxing a check is recorded
    code, r, out = gate(f"{CASES}/gate_import.clvr", "--allow", "wasm-imports", name="allow")
    check("--allow relaxes one check and the receipt says so",
          code == 0 and r["verdict"] == "pass-relaxed" and r["relaxed"] == ["wasm-imports"] and
          receipt_schema.errors(r) == [], out)
    code, out, err = sh([CLEVER, "gate", clean, "--allow", "nope"])
    check("--allow of an unknown check is a usage error", code == 2 and "no such check" in err)
    code, out, err = sh([CLEVER, "gate", "tests/cases/err_parse.clvr"])
    check("a compile error exits 1", code == 1)
    # declassify: written, then exact
    exp = os.path.join(OUT, "gate_secret.expect")
    if os.path.exists(exp):
        os.remove(exp)
    sec = f"{CASES}/gate_secret.clvr"
    code, r, out = gate(sec, "--declassify", exp, "--write-declassify", name="write")
    check("--write-declassify writes the inventory", code == 0 and open(exp).read() == "gate_secret.clvr isZero 1\n", out)
    code, r, out = gate(sec, "--declassify", exp, name="expected")
    check("an expected declassify passes", code == 0 and statuses(r)["declassify"] == "pass" and
          r["declassify"] == ["gate_secret.clvr isZero 1"], out)
    open(exp, "w").write("# reviewed\ngate_secret.clvr isZero 2\n")
    code, r, out = gate(sec, "--declassify", exp, name="changed")
    check("another count fails", code == 4 and statuses(r)["declassify"] == "fail" and "missing: gate_secret.clvr isZero 2" in out, out)
    # a method is named with its type: a declassify that moves to another type's method of the
    # same name is a change, whatever the form of the declaration
    def member(kind, body):
        t = "A" if kind.endswith("A") else "B"
        return {"data": f"data {t}(val k: Secret<U64>) {{\n  fun open(&this): U64 {{ {body} }}\n}}\n",
                "generic": f"data {t}(val k: Secret<U64>) {{\n  fun <T> open(&this, x: T): U64 {{ {body} }}\n}}\n",
                "impl": f"data {t}(val k: Secret<U64>)\nimpl {t} {{\n  fun open(&this): U64 {{ {body} }}\n}}\n",
                "extension": f"data {t}(val k: Secret<U64>)\nfun {t}.open(&this): U64 {{ {body} }}\n",
                "trait": f"data {t}(val k: Secret<U64>)\nimpl Op for {t} {{\n  fun open(&this): U64 {{ {body} }}\n}}\n",
                }[kind[:-1]]
    for kind, row in (("data", "A.open"), ("generic", "A.open"), ("impl", "A.open"), ("extension", "A.open"),
                      ("trait", "Op.open<A>")):
        src, mexp = os.path.join(OUT, f"gate_m_{kind}.clvr"), os.path.join(OUT, f"gate_m_{kind}.expect")
        arg = "1u8" if kind == "generic" else ""
        def program(a, b):
            return (("trait Op { fun open(&this): U64 }\n" if kind == "trait" else "") + member(kind + "A", a) +
                    member(kind + "B", b) + f"export fun e(t: Secret<U64>, k: Secret<U64>): U64 = A(t).open({arg}) ^ B(k).open({arg})\n"
                    "law l(x: U64): x == x\n  proof by bv\n")
        if os.path.exists(mexp):
            os.remove(mexp)
        open(src, "w").write(program("declassify(this.k)", "0u64"))
        code, r, out = gate(src, "--declassify", mexp, "--write-declassify", name=f"m_{kind}")
        check(f"{kind}: the inventory names the method with its type",
              code == 0 and f"gate_m_{kind}.clvr {row} 1" in open(mexp).read().splitlines(), out)
        code, r, out = gate(src, "--declassify", mexp, name=f"m_{kind}")
        check(f"{kind}: the reviewed program passes", code == 0 and statuses(r)["declassify"] == "pass", out)
        open(src, "w").write(program("0u64", "declassify(this.k)"))
        code, r, out = gate(src, "--declassify", mexp, name=f"m_{kind}")
        check(f"{kind}: a declassify moved to another type's method fails",
              code == 4 and statuses(r)["declassify"] == "fail", out)
    gate_caps()
    empty = os.path.join(OUT, "gate_nothing.clvr")
    open(empty, "w").write("fun id(x: U8): U8 = x\n")
    code, r, out = gate(empty, name="nothing")
    check("a program with nothing to check does not pass", code == 4 and r["verdict"] == "nothing-checked", out)


SECTIONS = {"insource": section_insource, "prove-mutate": section_prove_mutate, "gate": section_gate, "test": section_test, "heap": section_heap,
            "arbitrary": section_arbitrary, "mutate": section_mutate,
            "equiv": section_equiv}


def main():
    os.makedirs(OUT, exist_ok=True)
    names = sys.argv[1:] or list(SECTIONS)
    for n in names:
        if n not in SECTIONS:
            sys.exit(f"unknown section {n}; sections: {' '.join(SECTIONS)}")
        SECTIONS[n]()
    if failures:
        print(f"FAILED: {len(failures)} check(s)")
        sys.exit(1)
    print("ALL OK")


if __name__ == "__main__":
    main()
