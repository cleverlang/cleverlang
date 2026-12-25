"""Change-based test selection (tests/README.md, SPEC-v3 §0.3): which files a change
touches, and what to run for them.

tests/run.sh has two tiers, `fast` (the default) and `full` (tests/README.md, "Tiers").
Neither looks at what changed, and both are the same every time; `--tier land` and
`--tier quick` are accepted there as the fast tier. What this module selects is used only
by `tools/difftest.py --tier land|quick` (and its path-pattern helper `any_match` by other
parts of difftest). For the files changed since the merge-base with main (committed, staged,
unstaged and untracked), the `land` selection is:
  * every section of tests/run.sh whose inputs changed (`section_selected`; no caller uses
    it since tests/run.sh dropped its land tier);
  * the differential run on every program: `clever check` (every err_ case) and the
    interpreter and C targets always; the Lean model and the wasm / JS routes for a program
    whose own files changed, and for every program when a compiler file those targets
    depend on changed (`difftest_plan`).
A prelude or standard-library file (`LIBRARY`) is not a compiler file: it adds no target and
no section beyond the ones that name it.
The mapping is conservative: a changed file that no rule claims runs everything.
"""
import fnmatch
import os
import subprocess

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

ALL_TARGETS = ("interp", "interp-spec", "c", "wasm", "js", "lean")
LAND_TARGETS = ("interp", "c")
# The quick selection (`tools/difftest.py --tier quick`; once the default of tests/run.sh) skips a section that took longer than this
# unless its own inputs changed.
HEAVY_SECONDS = 30

# Files that change nothing a test runs.
INERT = ("docs/", "bench/", "ports/", "work/", "*.md", ".gitignore")

# The test harness itself and the tools every target shares: a change runs everything.
EVERYTHING = ("tests/run.sh", "tools/run_sections.py", "tools/tiers.py", "tools/difftest.py",
              "tools/c_harness.py", "tools/clvsig.py", "tools/wasm_run.mjs",
              "lakefile.toml", "lake-manifest.json", "lean-toolchain", "Clever.lean")

# Compiler files: every section uses the compiler, so a change runs every section. For the
# differential run the four emitters below only add their own targets (the interpreter and C
# always run); any other compiler file adds every target.
COMPILER = ("Clever/", "Main.lean", "runtime/")
COMPILER_EXCLUDED = ("Clever/Tests/",)  # Lean unit tests: the sections that run them
# Clever source libraries (the prelude and the standard library). A change runs every
# program on the interpreter and C, every target for a program whose own files it is (lib/
# programs, `program_files`), and the sections whose inputs name it; not every section or
# target, as a compiler change does. The full tier, once per batch, runs the rest.
LIBRARY = ("Clever/Prelude/", "lib/std/")
BACKEND_TARGETS = (
    # the reference interpreter checked against the fast one (SPEC-v3 §6.11)
    ("Clever/Flow/Interp.lean", ("interp-spec",)),
    ("Clever/Flow/InterpFast.lean", ("interp-spec",)),
    ("Clever/Backend/C.lean", ("wasm",)),            # the LLVM wasm route prints C
    ("Clever/Backend/Js.lean", ("js",)),
    ("Clever/Backend/LeanModel.lean", ("lean",)),
    ("Clever/Backend/LeanModel/", ("lean",)),
    ("Clever/Backend/LeanKeywords.lean", ("lean",)),
    ("runtime/clever_rt.mjs", ("js", "wasm")),
)


def matches(path, pattern):
    """`pattern` is a directory prefix (ending in /), a glob, or an exact path."""
    if pattern.endswith("/"):
        return path.startswith(pattern)
    if any(ch in pattern for ch in "*?["):
        return fnmatch.fnmatch(path, pattern) or fnmatch.fnmatch(os.path.basename(path), pattern)
    return path == pattern


def any_match(path, patterns):
    return any(matches(path, p) for p in patterns)


def is_compiler(path):
    return (any_match(path, COMPILER) and not any_match(path, COMPILER_EXCLUDED)
            and not any_match(path, LIBRARY))


def git(*args):
    p = subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True)
    if p.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)}: {p.stderr.strip()}")
    return p.stdout


def changed_files(base="main"):
    """Paths changed since the merge-base of HEAD and `base`, including uncommitted and
    untracked files. None when that cannot be computed (then everything runs)."""
    try:
        mb = git("merge-base", "HEAD", base).strip()
        files = set(git("diff", "--name-only", mb).split())
        files |= set(git("ls-files", "--others", "--exclude-standard").split())
        return sorted(files)
    except (RuntimeError, OSError):
        return None


def run_everything(changed):
    """True when the change set cannot be narrowed: unknown, or the harness changed."""
    return changed is None or any(any_match(f, EVERYTHING) for f in changed)


def section_selected(inputs, changed, claimed_by_any, quick=False, heavy=False):
    """Does the land tier run a section with these input patterns? `claimed_by_any` is
    every section's patterns together: a changed file nothing claims runs everything.

    The quick tier runs a heavy section (one that took more than HEAVY_SECONDS last time)
    only when one of its own inputs changed: a compiler or harness change alone does not
    run it. Other sections run as in the land tier."""
    if quick and heavy:
        return changed is None or any(any_match(f, inputs) for f in changed)
    if run_everything(changed):
        return True
    for f in changed:
        if is_compiler(f) or any_match(f, inputs):
            return True
        if (any_match(f, INERT) or any_match(f, claimed_by_any) or any_match(f, DIFFTEST_INPUTS)
                or any_match(f, LIBRARY)):
            continue
        return True  # nobody claims it: when unsure, run everything
    return False


# Files the differential run reads besides compiler files: programs and their expectations.
DIFFTEST_INPUTS = ("tests/cases/", "examples/", "lib/", "tests/crypto/", "tests/sched/",
                   "tests/packages/", "tests/fuzz/regressions/", "tests/vectors/")


# Files only the sections (and the programs' own expectations) read: no target of the
# differential run depends on them as a whole.
SECTION_ONLY = ("tests/", "proofs/", "Clever/Tests/", "tools/check_asm.py", "tools/perf_expect.py",
                "tests/models/", "tools/gen_case_expects.py",
                "tools/gen_lean_keywords.lean", "tools/check_poseidon2_consts.py", "tools/fuzz/")


def program_files(src):
    """Repository paths whose change makes a program `changed` for the land tier: its own
    source and expectation files, and for a library or package program its whole tree."""
    rel = os.path.relpath(src, ROOT)
    stem = os.path.splitext(rel)[0]
    name = os.path.basename(stem)
    pats = [rel, stem + ".*"]
    if rel.startswith("lib/"):
        pats += ["lib/", f"tests/crypto/{name}.*", f"tests/crypto/{name}_*",
                 f"tests/models/crypto/{name}_*"]
    if rel.startswith("tests/packages/"):
        pats += ["tests/packages/", "lib/"]
    if name.startswith("poseidon2"):
        pats += ["tests/vectors/"]
    return pats


def difftest_plan(changed, quick=False):
    """(targets for every program, predicate `src -> True` for programs that run every
    target) for the land tier.

    The quick tier: every program on the interpreter and C, plus the target of an emitter
    that changed (`BACKEND_TARGETS`); a program whose own files changed on every target. A
    harness or other compiler change adds nothing (the full tier runs it)."""
    if quick:
        if changed is None:
            return set(ALL_TARGETS), lambda src: True
        every = set(LAND_TARGETS)
        for f in changed:
            for pat, ts in BACKEND_TARGETS:
                if matches(f, pat):
                    every |= set(ts)
        changed_q = list(changed)
        return every, lambda src: any(any_match(f, program_files(src)) for f in changed_q)
    if run_everything(changed):
        return set(ALL_TARGETS), lambda src: True
    every = set(LAND_TARGETS)
    for f in changed:
        if any_match(f, INERT) or any_match(f, SECTION_ONLY) or any_match(f, LIBRARY):
            continue
        if not is_compiler(f):
            every |= set(ALL_TARGETS)  # nobody claims it: when unsure, run everything
            continue
        hit = [ts for pat, ts in BACKEND_TARGETS if matches(f, pat)]
        if hit:
            for ts in hit:
                every |= set(ts)
        else:
            every |= set(ALL_TARGETS)
    changed_set = list(changed)

    def full(src):
        pats = program_files(src)
        return any(any_match(f, pats) for f in changed_set)
    return every, full
