#!/bin/sh
# 5-round interleaved shootout: clever-nat vs clang -O0 / -O2 / -O3 (see bench/shootout.py)
cd "$(dirname "$0")/.." && exec python3 bench/shootout.py "$@"
