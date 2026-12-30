"""Check a `clever gate` receipt against the schema of SPEC-v3 §6.14. Run as a script on
receipt files, or call `errors(receipt)` (a list of messages, empty when it conforms).

    python3 tests/tools/receipt_schema.py receipt.json ...
"""
import json
import re
import sys

CHECKS = ["noabort", "prove", "axioms", "c-traps", "c-heap", "wasm-imports", "wasm-unreachable",
          "unsafe", "sorry", "axiom", "declassify", "caps"]
STATUS = {"pass", "fail", "not-applicable", "not-run"}
SHA = re.compile(r"sha256:[0-9a-f]{64}$")
KEYS = ["schema", "verdict", "relaxed", "entry", "sources", "core", "compiler", "proofs", "c", "wasm",
        "checks", "laws", "declassify", "caps", "not_checked"]


def errors(r, stamped=False):
    e = []

    def need(ok, what):
        if not ok:
            e.append(what)

    need(list(r) == KEYS + (["stamp"] if stamped else []), f"keys: {list(r)}")
    if e:
        return e
    need(r["schema"] == "clever-trust-receipt/1", "schema")
    need(r["verdict"] in {"pass", "pass-relaxed", "fail", "nothing-checked"}, "verdict")
    need(isinstance(r["entry"], str) and "/" not in r["entry"], "entry is a base name")
    need(r["sources"] and all(set(s) == {"file", "sha256"} and SHA.match(s["sha256"]) and
                              not s["file"].startswith("/") for s in r["sources"]), "sources")
    need(SHA.match(r["core"]), "core")
    need(set(r["compiler"]) == {"version", "sha256", "lean"} and SHA.match(r["compiler"]["sha256"]), "compiler")
    need(set(r["proofs"]) == {"lean", "lean_verdicts", "kernel_verdicts"}, "proofs")
    for part in ("c", "wasm"):
        need(isinstance(r[part]["built"], bool), f"{part}.built")
        need((SHA.match(r[part]["sha256"]) is not None) if r[part]["built"] else r[part]["sha256"] is None,
             f"{part}.sha256")
    need([c["id"] for c in r["checks"]] == CHECKS, "check ids and their order")
    for c in r["checks"]:
        need(c["status"] in STATUS, f"{c['id']}: status")
        need(isinstance(c["relaxed"], bool) and isinstance(c["count"], int), f"{c['id']}: relaxed, count")
        need(isinstance(c["summary"], str) and c["summary"], f"{c['id']}: summary")
        need(all(set(p) == {"file", "line", "col", "what"} for p in c["places"]), f"{c['id']}: places")
        need(not (c["status"] in {"pass", "not-applicable"} and (c["count"] or c["places"])),
             f"{c['id']}: counts something and does not fail")
        need((c["status"] == "fail") == (c["count"] > 0), f"{c['id']}: fails without a count, or the reverse")
        need(not c["relaxed"] or c["status"] in {"fail", "not-run"}, f"{c['id']}: relaxed although it holds")
    need(r["relaxed"] == [c["id"] for c in r["checks"] if c["relaxed"]], "relaxed")
    open_ = [c for c in r["checks"] if c["status"] in {"fail", "not-run"}]
    if any(not c["relaxed"] for c in open_):
        need(r["verdict"] == "fail", "a check fails and the verdict does not")
    else:
        need(r["verdict"] != "fail", "no check fails and the verdict does")
        need(r["verdict"] != "pass" or not open_, "relaxed checks need pass-relaxed")
    for l in r["laws"]:
        need(set(l) == {"name", "kind", "function", "status", "axioms", "message"}, f"law {l.get('name')}")
    need(all(isinstance(x, str) for x in r["declassify"]), "declassify")
    need(all(isinstance(x, str) for x in r["caps"]), "caps")
    need(len(r["not_checked"]) > 0, "not_checked")
    if not stamped:
        def absolute(v):
            if isinstance(v, dict):
                return any(absolute(x) for x in v.values())
            if isinstance(v, list):
                return any(absolute(x) for x in v)
            return isinstance(v, str) and re.search(r"(^|[\s(`:])/(Users|home|tmp|private|opt|usr|var)/", v) is not None
        need(not absolute(r), "an absolute path in an unstamped receipt")
    return e


if __name__ == "__main__":
    bad = False
    for path in sys.argv[1:]:
        for m in errors(json.load(open(path))):
            print(f"{path}: {m}")
            bad = True
    sys.exit(1 if bad else 0)
