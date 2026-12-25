#!/usr/bin/env bash
# The CPU runtime of `par for` (SPEC-v1 §10.7): runtime/clever_rt.c on its own
# (tests/par/rt_test.c), and examples/par_hash.clvr on 50 seeded sizes from 0 to 2^20 bytes
# of leaves, built with the runtime, with -DCLEVER_RT_SEQUENTIAL, with ThreadSanitizer,
# and with the pthread pool (-DCLEVER_RT_FORCE_PTHREAD, the default off macOS) with and
# without ThreadSanitizer, each run with CLEVER_THREADS unset, 1, 2 and 16. Every output
# must equal the one tests/par/check.py computes with hashlib, and TSan must stay silent
# (halt_on_error: a report fails the run). On macOS TSan does not report races between
# dispatch_apply iterations (a deliberate race is reported in the pthread build only), so
# the pthread-tsan build is the one that checks the runtime and the loop bodies for races.
# The same builds run tests/cases/conc_nested.clvr through tests/par/nested_driver.c
# (recursive fork-join, nested `par for` and parallel `let`, SPEC-v3 §10.4): every output
# must equal the sequential build's. tests/par/unsafe_threads.clvr (threads of unsafe code,
# SPEC-v3 §11.4) runs as an executable with each CLEVER_THREADS and must print ok; its C must
# define CLV_HEAP_TASKS (its components allocate at once).
#
#   tests/par/run.sh            (needs lake build; CC, default clang)
set -euo pipefail
cd "$(dirname "$0")/../.."
CC=${CC:-clang}
OUT=out/par
mkdir -p "$OUT"
export TSAN_OPTIONS="halt_on_error=1 exitcode=66"

.lake/build/bin/clever c examples/par_hash.clvr -o "$OUT/par_hash.c"
read -r -a sizes <<<"$(python3 tests/par/check.py sizes)"
python3 tests/par/check.py expect > "$OUT/expect.txt"
.lake/build/bin/clever c tests/cases/conc_nested.clvr -o "$OUT/conc_nested.c"
$CC -std=c11 -w -O2 -DCLEVER_RT_SEQUENTIAL tests/par/nested_driver.c "$OUT/conc_nested.c" runtime/clever_rt.c -o "$OUT/nested_ref"
"$OUT/nested_ref" > "$OUT/nested_expect.txt"

builds=("threads|-O2" "sequential|-O2 -DCLEVER_RT_SEQUENTIAL" "tsan|-O1 -g -fsanitize=thread"
        "pthread|-O2 -DCLEVER_RT_FORCE_PTHREAD" "pthread-tsan|-O1 -g -fsanitize=thread -DCLEVER_RT_FORCE_PTHREAD")
fail=0
for b in "${builds[@]}"; do
  name=${b%%|*}
  read -r -a flags <<<"${b#*|}"
  $CC -std=c11 -w "${flags[@]}" tests/par/rt_test.c runtime/clever_rt.c -o "$OUT/rt_$name" -lpthread
  $CC -std=c11 -w "${flags[@]}" tests/par/driver.c "$OUT/par_hash.c" runtime/clever_rt.c -o "$OUT/hash_$name" -lpthread
  $CC -std=c11 -w "${flags[@]}" tests/par/nested_driver.c "$OUT/conc_nested.c" runtime/clever_rt.c -o "$OUT/nested_$name" -lpthread
  for threads in "" 1 2 16; do
    label="$name, CLEVER_THREADS=${threads:-unset}"
    if [[ -n $threads ]]; then export CLEVER_THREADS=$threads; else unset CLEVER_THREADS; fi
    if ! r=$("$OUT/rt_$name" 2>&1) || [[ $r != ok ]]; then
      echo "FAIL runtime unit test ($label): $r"; fail=1
    fi
    if ! "$OUT/hash_$name" "${sizes[@]}" > "$OUT/got.txt" 2> "$OUT/err.txt"; then
      echo "FAIL par_hash ($label): exit $?"; head -20 "$OUT/err.txt"; fail=1
    elif ! cmp -s "$OUT/got.txt" "$OUT/expect.txt"; then
      echo "FAIL par_hash ($label): digests differ from hashlib"; fail=1
    elif ! "$OUT/nested_$name" > "$OUT/nested_got.txt" 2> "$OUT/err.txt"; then
      echo "FAIL conc_nested ($label): exit $?"; head -20 "$OUT/err.txt"; fail=1
    elif ! cmp -s "$OUT/nested_got.txt" "$OUT/nested_expect.txt"; then
      echo "FAIL conc_nested ($label): differs from the sequential build"; fail=1
    else
      echo "ok   $label: runtime unit test ok, $(( ${#sizes[@]} / 2 )) sizes match hashlib, conc_nested matches"
    fi
  done
done
unset CLEVER_THREADS
# threads of unsafe code (SPEC-v3 §11.4): atomic words through an alias, a futex wait
.lake/build/bin/clever c tests/par/unsafe_threads.clvr --exe --via-c -o "$OUT/unsafe_threads"
.lake/build/bin/clever c tests/par/unsafe_threads.clvr -o "$OUT/unsafe_threads.c"
if ! grep -q "^#define CLV_HEAP_TASKS 1" "$OUT/unsafe_threads.c"; then
  echo "FAIL unsafe_threads: the module does not get the thread-safe heap"; fail=1
fi
for threads in "" 1 2 16; do
  if [[ -n $threads ]]; then export CLEVER_THREADS=$threads; else unset CLEVER_THREADS; fi
  if r=$(timeout 60 "$OUT/unsafe_threads" 2>&1) && [[ $r == ok ]]; then
    echo "ok   unsafe_threads, CLEVER_THREADS=${threads:-unset}"
  else
    echo "FAIL unsafe_threads (CLEVER_THREADS=${threads:-unset}): $r"; fail=1
  fi
done
unset CLEVER_THREADS
[[ $fail -eq 0 ]] && echo "ALL OK" || { echo "FAILED"; exit 1; }
