"""Check the DAG counterexamples independently before comparing printed results.

Shrinking has a time budget. Validate the actual assignment in the manifest,
including when a busy host returns a valid but nonminimal witness.
"""
import json
from pathlib import Path
import sys

laws = {law["name"]: law for law in json.loads(Path(sys.argv[1]).read_text())["laws"]}


def witness(name, keys):
    law = laws[name]
    values = law["witness"]
    if (law["status"] != "failed" or law["witness_kind"] != "false"
            or set(values) != set(keys)
            or any(type(x) is not int or not 0 <= x < 2**64 for x in values.values())):
        sys.exit(f"invalid U64 counterexample for {name}")
    return (values[k] for k in keys)


a, b = witness("chain_bounded_false", "ab")
# Starting at zero, all ten two-bit events must increment the counter.
if not all((word >> shift) & 3 for word in (a, b) for shift in range(0, 10, 2)):
    sys.exit("counterexample does not reach ten")

s, e = witness("loop_bounded_false", "se")
# Each set bit among the low twelve triggers one saturating increment.
start = s & 0xffffffff
if start > 1000 or start + bin(e & 0xfff).count("1") < 1000:
    sys.exit("counterexample does not reach the limit from a valid state")

expected = Path(__file__).with_name("let_dag.expect").read_text()
sys.stdout.write(expected.format(a=a, b=b, s=s, e=e))
