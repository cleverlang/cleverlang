#!/usr/bin/env python3
"""Rewrite `if (C) { continue }` lines into `if (!(C)) {` wrapping the rest of the enclosing loop
body (CleverLang has no `continue`)."""
import re, sys
pat = re.compile(r'^(\s*)if \((.*)\) \{ continue \}\s*$')
for path in sys.argv[1:]:
    lines = open(path).read().split('\n')
    changed = True
    while changed:
        changed = False
        for idx, ln in enumerate(lines):
            mt = pat.match(ln)
            if not mt: continue
            ind = mt.group(1)
            # the loop body ends at the first later line that is a `}` with less indentation
            j = idx + 1
            while j < len(lines):
                l2 = lines[j]
                if l2.strip() and len(l2) - len(l2.lstrip()) < len(ind): break
                j += 1
            lines[idx] = '%sif (!(%s)) {' % (ind, mt.group(2))
            lines.insert(j, ind + '}')
            changed = True
            break
    open(path, 'w').write('\n'.join(lines))
