#!/usr/bin/env python3
"""Hoist nested mutating calls out of argument lists (Clever's call-borrow rule):
   this.f(m, this.g(m, ..)) -> val __hN = this.g(m, ..) ; this.f(m, __hN)
Only arguments that themselves contain a call on `this.` or `m.` are hoisted, in order."""
import re, sys

RECV = re.compile(r'\b(this|m|mf|o|fe|lx|g|sel)\.(?!to[UIF]|trunc|len\b)[A-Za-z_][A-Za-z0-9_]*\(')
counter = [0]

def match_paren(s, i):
    d = 0
    j = i
    instr = False
    while j < len(s):
        c = s[j]
        if instr:
            if c == '\\': j += 1
            elif c == '"': instr = False
        elif c == '"': instr = True
        elif c in '([{': d += 1
        elif c in ')]}':
            d -= 1
            if d == 0: return j
        j += 1
    return -1

def split_args(s):
    out, d, cur, instr, k = [], 0, '', False, 0
    while k < len(s):
        c = s[k]
        if instr:
            cur += c
            if c == '\\': cur += s[k+1]; k += 1
            elif c == '"': instr = False
        elif c == '"': instr = True; cur += c
        elif c in '([{': d += 1; cur += c
        elif c in ')]}': d -= 1; cur += c
        elif c == ',' and d == 0: out.append(cur); cur = ''
        else: cur += c
        k += 1
    out.append(cur)
    return out

def process_line(line):
    """returns (prelude_lines, new_line) or None"""
    for mt in RECV.finditer(line):
        recv = mt.group(1)
        op = mt.end() - 1
        cl = match_paren(line, op)
        if cl < 0: return None
        args = split_args(line[op+1:cl])
        # the call mutably borrows its receiver and any `m` argument
        names = {recv} | set(a.strip() for a in args if a.strip() in ('m', 'mf', 'o', 'this', 'fe'))
        def conflicts(a):
            if a.strip() in ('m', 'lx', 'mf', 'o', 'fe'): return False
            if not re.search(r'\b(this|m|mf|o|fe|lx|g|sel)\.(?!to[UIF]|trunc)[A-Za-z_]\w*\(', a): return False
            for n in names:
                if n == 'this' and re.search(r'\bthis\.[A-Za-z_]\w*\(', a): return True
                if n != 'this' and re.search(r'\b%s\b' % n, a): return True
            return False
        bad = [i for i, a in enumerate(args) if conflicts(a)]
        if not bad: continue
        pre = []
        indent = re.match(r'\s*', line).group(0)
        new_args = list(args)
        for i in range(len(args)):
            a = args[i]
            if a.strip() in ('m', 'lx', 'mf', 'o', 'fe'): continue
            if re.search(r'\b(this|m|mf|o|fe|lx|g|sel)\.(?!to[UIF]|trunc)[A-Za-z_]\w*\(', a) and i <= max(bad):
                counter[0] += 1
                nm = '__h%d' % counter[0]
                pre.append('%sval %s = %s' % (indent, nm, a.strip()))
                lead = re.match(r'\s*', a).group(0)
                new_args[i] = lead + nm
        newline = line[:op+1] + ','.join(new_args) + line[cl:]
        return pre, newline
    return None

def main(path):
    lines = open(path).read().split('\n')
    changed = True
    warn = []
    while changed:
        changed = False
        out = []
        for ln in lines:
            r = process_line(ln)
            if r:
                pre, nl = r
                if re.search(r'\bif \(|&&|\|\|', ln.split('=',1)[-1] if ' = ' in ln else ln):
                    warn.append(ln.strip())
                out.extend(pre); out.append(nl); changed = True
            else:
                out.append(ln)
        lines = out
    open(path, 'w').write('\n'.join(lines))
    for w in warn: print('CHECK', path, ':', w)

for p in sys.argv[1:]: main(p)
