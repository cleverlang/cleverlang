#!/usr/bin/env python3
"""src/js/harness.js -> src/wasm/wir_harness.clvr (appendHarnessJs: the same text, line by line)."""
import os
here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
js = open(os.path.join(here, 'src/js/harness.js')).read().split('\n')
out = ['package cleverc', '', '// Generated from src/js/harness.js by scripts/gen_harness.py. Do not edit.',
       '// The host side of the direct backends\' harness: argument parsing, value rendering.',
       'partial fun appendHarnessJs(out: &mut Buf<U8>) {']
for l in js:
    if l.startswith('//') or not l.strip():
        continue
    e = l.replace('\\', '\\\\').replace('"', '\\"')
    out.append('  out.append(b"%s\\n")' % e)
out += ['}', '']
open(os.path.join(here, 'src/wasm/wir_harness.clvr'), 'w').write('\n'.join(out))
