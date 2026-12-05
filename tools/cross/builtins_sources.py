"""The compiler-rt builtins sources of a Linux (non-Android, non-Fuchsia, non-MSVC) build, from
compiler-rt/lib/builtins/CMakeLists.txt, one per line, paths relative to lib/builtins:

    python3 tools/cross/builtins_sources.py CMakeLists.txt x86_64|aarch64

It reads the unconditional lists (GENERIC_SOURCES, GENERIC_TF_SOURCES, BF16_SOURCES,
x86_80_BIT_SOURCES) from the file and adds what the file's conditions add on Linux with clang:

  GENERIC_SOURCES   + emutls.c enable_execute_stack.c eprintf.c (not bare-metal), atomic.c
                    (clang has _Atomic), clear_cache.c (not Fuchsia); not gcc_personality_v0.c
                    (only with <unwind.h>; Clever has no C++ exceptions)
  x86_64            GENERIC + TF + cpu_model/x86.c i386/fp_mode.c + x86_64/floatdidf.c
                    x86_64/floatdisf.c x86_64/floatundidf.S x86_64/floatundisf.S + the 80-bit
                    sources + x86_64/floatdixf.c x86_64/floatundixf.S
  aarch64           TF + GENERIC + cpu_model/aarch64.c aarch64/fp_mode.c; not
                    aarch64/emupac.cpp (C++) nor the outline-atomics helpers (the packs build
                    with -mno-outline-atomics)
  both              + BF16_SOURCES (clang 22 has __bf16 on both)

then, as filter_builtin_sources does, drops a generic file when an architecture file of the
same name replaces it. It fails if a list is missing or a listed file does not exist, so a
change upstream stops the build instead of dropping a function.
"""
import os
import re
import sys


def lists(text):
    """The first unconditional `set(NAME ...)` of each list, by name."""
    out = {}
    for m in re.finditer(r'^set\((\w+)\s*\n(.*?)\n\s*\)', text, re.S | re.M):
        name, body = m.group(1), m.group(2)
        if name in out:
            continue
        items = []
        for line in body.splitlines():
            line = line.split('#', 1)[0].strip()
            if line and not line.startswith('${'):
                items.extend(line.split())
        out[name] = items
    return out


def main():
    cmake, arch = sys.argv[1], sys.argv[2]
    text = open(cmake).read()
    ls = lists(text)
    for need in ('GENERIC_SOURCES', 'GENERIC_TF_SOURCES', 'BF16_SOURCES', 'x86_80_BIT_SOURCES'):
        if not ls.get(need):
            sys.exit(f'builtins_sources: no {need} in {cmake}')
    generic = ls['GENERIC_SOURCES'] + ['emutls.c', 'enable_execute_stack.c', 'eprintf.c',
                                        'atomic.c', 'clear_cache.c']
    tf, bf16 = ls['GENERIC_TF_SOURCES'], ls['BF16_SOURCES']
    if arch == 'x86_64':
        srcs = (generic + tf + ['cpu_model/x86.c', 'i386/fp_mode.c', 'x86_64/floatdidf.c',
                'x86_64/floatdisf.c', 'x86_64/floatundidf.S', 'x86_64/floatundisf.S']
                + ls['x86_80_BIT_SOURCES'] + ['x86_64/floatdixf.c', 'x86_64/floatundixf.S'])
    elif arch == 'aarch64':
        srcs = tf + generic + ['cpu_model/aarch64.c', 'aarch64/fp_mode.c']
    else:
        sys.exit(f'builtins_sources: unknown arch {arch}')
    srcs += bf16
    # an architecture file replaces the generic file of the same name (filter_builtin_sources)
    arch_names = {os.path.splitext(os.path.basename(s))[0] for s in srcs if '/' in s}
    seen, result = set(), []
    for s in srcs:
        stem = os.path.splitext(os.path.basename(s))[0]
        if '/' not in s and stem in arch_names:
            continue
        if s in seen:
            continue
        seen.add(s)
        result.append(s)
    base = os.path.dirname(cmake)
    missing = [s for s in result if not os.path.isfile(os.path.join(base, s))]
    if missing:
        sys.exit(f'builtins_sources: listed but missing: {" ".join(missing)}')
    print('\n'.join(result))


if __name__ == '__main__':
    main()
