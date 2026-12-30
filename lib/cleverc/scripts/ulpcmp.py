#!/usr/bin/env python3
"""ulpcmp.py GOT WANT: exit 0 when GOT matches WANT. WANT may start with a line `~ulp N`
(the reference's tools/difftest.py: floats f32:/f64:0x.. may differ by up to N ulps, two NaNs
match, every other character must match exactly)."""
import re, sys
_FLT = re.compile(r"f(32|64):0x([0-9a-f]+)")
def ordered(w, b):
    sign = 1 << (w - 1)
    return -(b & (sign - 1)) if b & sign else b
def within(got, want, n):
    gs, ws = _FLT.split(got), _FLT.split(want)
    if len(gs) != len(ws): return False
    for i in range(0, len(ws), 3):
        if gs[i] != ws[i]: return False
        if i + 2 < len(ws):
            w = int(ws[i + 1])
            if gs[i + 1] != ws[i + 1]: return False
            a, b = int(gs[i + 2], 16), int(ws[i + 2], 16)
            inf = 0x7F800000 if w == 32 else 0x7FF0000000000000
            nan = lambda x: x & ((1 << (w - 1)) - 1) > inf
            if nan(a) or nan(b):
                if not (nan(a) and nan(b)): return False
            elif abs(ordered(w, a) - ordered(w, b)) > n: return False
    return True
got = open(sys.argv[1]).read().rstrip("\n")
want = open(sys.argv[2]).read()
if want.startswith("~ulp "):
    first, _, rest = want.partition("\n")
    sys.exit(0 if within(got, rest.rstrip("\n"), int(first.split()[1])) else 1)
sys.exit(0 if got == want.rstrip("\n") else 1)
