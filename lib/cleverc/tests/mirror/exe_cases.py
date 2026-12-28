#!/usr/bin/env python3
"""Compile tests/cases with `cleverc exe` and compare the programs with the .expect files.

Each case gets a generated main that calls its exported functions. The arguments are built
from run-time values, so the compiler cannot evaluate the calls. All calls that return run
in one process; each call that traps runs in a process of its own.
"""
import argparse
import collections
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[4]
HOST = Path(__file__).with_name("wasm_host.mjs")
INT = re.compile(r"[UI](8|16|32|64|128)$")
SIG = re.compile(r"^export fun (\w+)\(([^)]*)\)(?:\s*:\s*(\([^)]*\)|[\w<>, ]+?))?"
                 r"(?=\s*(?:=|\{|$|requires|ensures|decreases))", re.M)
SKIP = {
    "has its own main": r"^(suspend )?fun main\(",
    "its memory limit would also count what the generated main prints with": r"^@limits\(",
    "calls functions of a C host": r"^((private|suspend|unsafe|pure) )*extern fun|^@\w+[^\n]* extern fun",
    "imports a package that is not std": r"^import (?!std\b)",
    "has generated source next to it": r"^generate\b",
}
# The mirror's front end is behind the reference compiler here, whatever the backend: a wrong
# result, a crash or a rejected program. The files that need the change are named.
KNOWN = {
    "core/elab_*: evaluation order": "fix2_default_order fix2_eq_order fix2_recv_once fix3_operand_order heap_copy_arg_writes",
    "core/elab_*: `is` test of one value, tuple measure, derived codec": "fix2_is_single fix3_tuple_measure "
        "derive_codec_empty_array fix1_decode_depth",
    "core/elab_*: integer literal as a float": "fix2_float_literals flt_int_lit",
    "core/elab_*: method and overload names": "fix1_trait_contract fix1_trait_unqualified value_class_method_ok w3_flow_version",
    "core/elab_*: time grows with nested calls": "fix2_nested_calls",
    "core/elab_map, core_passes/instantiate and mapgen: maps": "fix1_map_names fix1_module_names map_field_methods "
        "map_index_order map_set_fields shared_locked_once",
    "core_passes/moves_program: heap literal in par": "conc_par_literal",
    "syntax/parser: tuple of measures": "termination_lex",
    "flow/linear_*: check of a sign-extended difference dropped": "fix4_linear_sext",
    "flow/*: the full pipeline of -O3 takes minutes": "fix4_sqrn_fold",
    "flow/lower_*: aggregate `requires`": "value_class_array_requires value_class_heap_requires",
    "bundle: sandbox annotations": "sandbox_read",
}
KNOWN = {case: why for why, cases in KNOWN.items() for case in cases.split()}
FLOAT = {"F32": 32, "F64": 64}


def scalar(t):
    return t == "Bool" or t in FLOAT or INT.match(t)


def element(t):
    """(element type, fixed length or None) of a sequence type."""
    m = re.fullmatch(r"(Array|Slice|Buf)<(\w+)(?:, (\d+))?>", t)
    if m and scalar(m[2]):
        return m[2], int(m[3]) if m[3] else None
    return ("U8", None) if t == "Bytes" else None


def number(t, text):
    if t == "Bool":
        return {"true": 1, "false": 0}[text]
    if t in FLOAT:
        m = re.fullmatch(rf"f{FLOAT[t]}:0x([0-9a-f]+)", text)
        if not m:
            raise ValueError(text)
        return int(m[1], 16)
    return int(text) & ((1 << 128) - 1)


def value(t, x):
    """An expression of type t for the bits x that depends on the run-time zero z."""
    raw = f"({x}u128 ^ z)"
    if t == "Bool":
        return f"({raw} != 0u128)"
    if t in FLOAT:
        return f"{t}.fromBits({raw}.truncU{FLOAT[t]}())"
    return raw if t == "U128" else f"{raw}.trunc{t}()"


def split(text):
    out, depth, quoted, cur = [], 0, False, ""
    for c in text:
        if c == '"' and not cur.endswith("\\"):
            quoted = not quoted
        if not quoted:
            depth += (c in "([") - (c in ")]")
            if c == " " and depth == 0:
                out += [cur] if cur else []
                cur = ""
                continue
        cur += c
    return out + ([cur] if cur else [])


def shown(t, name):
    """Statements that print `name` of type t on one line."""
    if t in FLOAT:
        return f'  zzo.println("${{{name}.toBits()}}")\n'
    if scalar(t):
        return f'  zzo.println("${{{name}}}")\n'
    if t == "String":
        return f"  zzBytes(zzo, {name}.utf8)\n"
    e = element(t)
    show = f"{name}[j].toBits()" if e[0] in FLOAT else f"{name}[j]"
    n = e[1] if e[1] is not None else f"{name}.len"
    return f'  zzo.print("[")\n  for (j in 0u64 until {n}) {{ zzo.print("${{{show}}} ") }}\n  zzo.println("]")\n'


def wanted(t, text):
    if t in FLOAT or t == "Bool":
        return number(t, text) if t in FLOAT else text
    if scalar(t):
        return str(int(text))
    if t == "String":
        return list(json.loads(text).encode())
    m = re.fullmatch(r'x"([0-9a-f]*)"', text)
    if m:
        return list(bytes.fromhex(m[1]))
    if not re.fullmatch(r"\[.*\]", text):
        raise ValueError(text)
    e = element(t)[0]
    return [wanted(e, v) for v in re.split(r", ?", text[1:-1]) if v]


def nan(t, x):
    return x & 0x7FFFFFFF > 0x7F800000 if t == "F32" else x & (2**63 - 1) > 0x7FF0000000000000


def same(t, want, got, ulp=0):
    if t in FLOAT:
        got = int(got)
        return got == want or nan(t, want) and nan(t, got) or 0 < abs(got - want) <= ulp
    if scalar(t):
        return want == got
    got = got[1:-1].split()
    if t == "String":
        return want == [int(v) for v in got]
    e = element(t)[0]
    if e == "U8":
        want = [int(v) for v in want]
        return want == [int(v) for v in got]
    return len(want) == len(got) and all(same(e, a, b) for a, b in zip(want, got))


class Vector:
    """One call of a case: its code, and what each line it prints has to be."""

    def __init__(self, k, line, lines, sigs):
        name, *args = split(line)
        params, result = sigs[name]
        if len(params) != len(args):
            raise ValueError(line)
        self.line, self.trap, self.ulp = line, None, 0
        code, call, muts = f"fun zz{k}(zzo: &mut Out, z: U128) {{\n", [], []
        for i, ((pname, mode, t), a) in enumerate(zip(params, args)):
            if scalar(t) and not mode:
                call.append(value(t, number(t, a)))
                continue
            var = f"a{i}"
            if t == "String" or t == "Bytes":
                m = re.fullmatch(r'x"([0-9a-f]*)"', a)
                xs = bytes.fromhex(m[1]) if m else None
                if xs is None:
                    xs = bytes(json.loads(a)) if a.startswith("[") else json.loads(a).encode()
                code += f"  var {var}b = Bytes()\n"
                code += "".join(f"  {var}b.push({value('U8', x)})\n" for x in xs)
                code += f"  var {var} = " + (f"String({var}b)\n" if t == "String" else f"{var}b\n")
            elif scalar(t):
                code += f"  var {var}: {t} = {value(t, number(t, a))}\n"
            else:
                e, n = element(t)
                xs = [value(e, number(e, x)) for x in a[1:-1].split(",") if x]
                if n is not None:
                    code += f"  var {var}: {t} = [{', '.join(xs)}]\n"
                else:
                    code += f"  var {var} = Buf<{e}>()\n"
                    code += "".join(f"  {var}.push({x})\n" for x in xs)
            call.append(var)
            if mode == "&mut ":
                muts.append((pname, t, var))
        if lines[0].startswith("trap: "):
            self.trap = lines[0]
        run = f"{name}({', '.join(call)})"
        types = result[1:-1].split(", ") if result.startswith("(") else [result] if result != "Unit" else []
        if not all(t == "String" or scalar(t) or element(t) for t in types):
            raise ValueError(result)
        self.want = []
        if not types:
            code += f"  {run}\n"
        elif len(types) == 1:
            code += f"  val r = {run}\n" + shown(types[0], "r")
        else:
            code += f"  val ({', '.join(f'r{i}' for i in range(len(types)))}) = {run}\n"
            code += "".join(shown(t, f"r{i}") for i, t in enumerate(types))
        code += "".join(shown(t, v) for _, t, v in muts)
        self.code = code + "}\n"
        if self.trap:
            return
        lines = [x for x in lines if x]
        if lines[-1].startswith("~ulp "):
            self.ulp = int(lines.pop()[5:])
        if types:
            r = lines.pop(0)
            rs = r[1:-1].split(", ") if len(types) > 1 else [r]
            self.want = [(t, wanted(t, x)) for t, x in zip(types, rs, strict=True)]
        elif lines and lines[0] == "()":
            lines.pop(0)
        if len(lines) != len(muts):
            raise ValueError(lines)
        for (pname, t, _), x in zip(muts, lines):
            left, right = x.split(" = ", 1)
            if left != pname:
                raise ValueError(x)
            self.want.append((t, wanted(t, right)))


def vectors(case, limit, traps):
    src = case.read_text()
    for why, pattern in SKIP.items():
        if re.search(pattern, src, re.M):
            return src, [], why
    sigs = {}
    for m in SIG.finditer(src):
        ps = [re.fullmatch(r"(\w+): (&mut |&)?(.+)", p.strip()) for p in re.split(r", (?=\w+: )", m[2]) if p]
        if all(p and (scalar(p[3]) or p[3] == "String" or element(p[3])) for p in ps):
            sigs[m[1]] = ([(p[1], p[2] or "", p[3]) for p in ps], (m[3] or "Unit").strip())
    groups = collections.OrderedDict()
    for chunk in case.with_suffix(".expect").read_text().split(">>> ")[1:]:
        line, *rest = chunk.rstrip("\n").split("\n")
        name = line.split(" ")[0]
        if name in sigs and rest:
            groups.setdefault((name, rest[0].startswith("trap: ")), []).append((line, rest))
    # an even share for each function and outcome, spread over its list
    out = []
    for trap in (False, True):
        gs = [g for (_, t), g in groups.items() if t == trap]
        share = max(1, (traps if trap else limit) // max(1, len(gs)))
        picked = []
        for g in gs:
            n = min(share, len(g))
            picked += [g[i * len(g) // n] for i in range(n)]
        for line, rest in picked[: traps if trap else limit]:
            try:
                out.append(Vector(len(out), line, rest, sigs))
            except (ValueError, KeyError, TypeError):
                pass
    return src, out, "no calls this test can write"


def program(src, vs):
    # the generated main uses the types of the prelude; a case may have its own of that name
    for name in re.findall(r"^data (Io|In|Out|Err|Fs|Clock|Rng|Net|Args)\b", src, re.M):
        src = re.sub(rf"\b{name}\b", f"ZzCase{name}", src)
    code = src + "\nfun zzBytes(zzo: &mut Out, b: &Bytes) {\n  zzo.print(\"[\")\n"
    code += '  for (j in 0u64 until b.len) { zzo.print("${b[j]} ") }\n  zzo.println("]")\n}\n'
    code += "".join(v.code for v in vs)
    code += "fun main(io: Io) {\n  val (out, err, inp, fs, clock, rng, net, args) = io\n"
    code += "  val z = if (args.len() > 1000) 1u128 else 0u128\n"
    code += "  val a = args.bytes(0)\n  var k = 0u64\n"
    code += "  for (j in 0u64 until a.len) { k = k * 10 + (a[j] - 48u8).toU64() }\n"
    code += "  if (k == 0) {\n" + "".join(f"    zz{i}(out, z)\n" for i, v in enumerate(vs) if not v.trap) + "  }\n"
    code += "".join(f"  if (k == {i + 1}) {{ zz{i}(out, z) }}\n" for i, v in enumerate(vs) if v.trap)
    return code + "}\n"


def run(cmd, seconds=60, **kw):
    try:
        p = subprocess.run(cmd, capture_output=True, timeout=seconds, **kw)
        return p.returncode, p.stdout.decode(errors="replace"), p.stderr.decode(errors="replace")
    except subprocess.TimeoutExpired:
        return 124, "", "timeout"


def check(case, o):
    src, vs, why = vectors(case, o.vectors, o.traps)
    if not vs:
        return case.stem, "skip", 0, 0, why
    path = o.work / f"{case.stem}.clvr"
    path.write_text(program(src, vs))
    results = []
    for flag in o.levels:
        out = o.work / f"{case.stem}{flag}{'.wasm' if o.backend == 'wasm' else ''}"
        out.unlink(missing_ok=True)
        cmd = [o.compiler, "exe", path.relative_to(ROOT), "-o", out.relative_to(ROOT), "--toolchain", ".",
               f"--backend={o.backend}", flag, "--rt-cache", o.work.relative_to(ROOT)]
        cmd += ["--platform", o.platform] if o.backend == "nat" else []
        if o.backend == "reference":
            cmd = [o.compiler, "c", path.relative_to(ROOT), "--exe", "--dev", "-o", out.relative_to(ROOT)]
        code, _, err = run(cmd, 25, cwd=ROOT)
        if code == 0 and o.backend == "llvm":
            code, _, err = run(["sh", HOST.with_name("link-darwin.sh"), out.relative_to(ROOT)], cwd=ROOT)
        if code != 0:
            return case.stem, "build", 0, 0, f"{flag}: {err.strip()[:300]}"
        exe = ["node", HOST, out] if o.backend == "wasm" else [out]
        if o.docker:
            exe = ["docker", "exec", o.docker, f"/work/{out.name}"]
        bulk = [(v, t, w) for v in vs if not v.trap for t, w in v.want]
        calls = [("0", None, bulk)] + [(str(i + 1), v, []) for i, v in enumerate(vs) if v.trap]
        for arg, v, want in calls:
            code, text, err = run([*exe, arg])
            if v:
                # lib/nat prints the reason on standard output and ends with status 3
                told = code == 3 and v.trap + "\n" in (text, err) if o.backend == "nat" else code != 0 and not text
                if not told:
                    return case.stem, "fail", 0, 0, f"{flag}: {v.line[:120]}: expected {v.trap}, got exit {code} {(text + err)[:120]}"
                continue
            lines = text.split("\n")
            if code != 0 or len(lines) != len(want) + 1:
                return case.stem, "fail", 0, 0, f"{flag}: exit {code}, {len(lines) - 1} of {len(want)} lines, {(lines[-1] or err or text[-80:])[:200]!r}"
            for (v, t, w), got in zip(want, lines):
                if not same(t, w, got, v.ulp):
                    return case.stem, "fail", 0, 0, f"{flag}: {v.line[:120]}: expected {str(w)[:120]}, got {got[:120]}"
        out.unlink()
    ok = sum(not v.trap for v in vs)
    return case.stem, "pass", ok * len(o.levels), (len(vs) - ok) * len(o.levels), ""


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("compiler", type=Path)
    ap.add_argument("--backend", default="nat", choices=("nat", "wasm", "llvm", "reference"),
                    help="llvm links on macOS; reference takes the path of `clever` as the compiler")
    ap.add_argument("--platform", default="darwin-arm64")
    ap.add_argument("--docker", help="running container of the platform, with the work directory at /work")
    ap.add_argument("--levels", default="-O0,-O1,-O2,-O3", type=lambda s: s.split(","))
    ap.add_argument("--vectors", type=int, default=48, help="calls that return, for each case")
    ap.add_argument("--traps", type=int, default=6, help="calls that trap, for each case")
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 4) // 2))
    ap.add_argument("--work", type=Path, default=ROOT / "lib/cleverc/out/exe-cases")
    ap.add_argument("--only", default="")
    ap.add_argument("--skipped", action="store_true", help="list the skipped cases")
    o = ap.parse_args()
    o.compiler, o.work = o.compiler.resolve(), o.work.resolve()
    o.work.mkdir(parents=True, exist_ok=True)
    cases = [p.with_suffix(".clvr") for p in sorted((ROOT / "tests/cases").glob("*.expect"))]
    cases = [p for p in cases if p.exists() and re.search(o.only, p.stem)]
    with ThreadPoolExecutor(o.jobs) as pool:
        rows = list(pool.map(lambda c: check(c, o), cases))
    known = [r for r in rows if r[0] in KNOWN and r[1] in ("fail", "build")]
    rows = [r for r in rows if r not in known]
    count = collections.Counter(r[1] for r in rows)
    for name, _, _, _, why in known:
        print(f"known {name} ({KNOWN[name]}): {why.strip().splitlines()[0][:110]}")
    for name, status, _, _, why in rows:
        if status == "pass" and name in KNOWN and o.backend == "nat" and "-O3" in o.levels:
            print(f"fixed {name}: passes now, remove it from KNOWN")
        if status in ("fail", "build") or o.skipped and status == "skip":
            print(f"{status} {name}: {why}")
    print(f"{o.backend} {'wasm32' if o.backend == 'wasm' else o.platform} {' '.join(o.levels)}: "
          f"{count['pass']} cases pass, {count['fail']} fail, {count['build']} do not build, "
          f"{len(known)} known front-end gaps, {count['skip']} skipped; {sum(r[2] for r in rows)} results and {sum(r[3] for r in rows)} traps compared")
    sys.exit(bool(count["fail"] or count["build"]))


if __name__ == "__main__":
    main()
