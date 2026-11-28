# clever-nat shootout (1 interleaved rounds, Apple M5 Max)

Runtime: wall time of the whole process (data generation included), milliseconds, median (min).
Ratio = clever-nat / clang -O3 (< 1.00 means clever-nat is faster).

| kernel | clang -O0 | clang -O2 | clang -O3 | clever-nat | nat / O3 | nat / O2 | nat / O0 |
|---|---:|---:|---:|---:|---:|---:|---:|
| field | 1860.5 (1860.5) | 89.0 (89.0) | 53.9 (53.9) | 85.8 (85.8) | 1.59 | 0.96 | 0.05 |

Compile time: source to a runnable native executable, milliseconds, median (min); "ok" = the executable printed the reference output.

| kernel | clever-nat | clever c --exe (Lean) + clang -O2 | cleverc + clang -O2 |
|---|---:|---:|---:|
| field | 60.2 (60.2) | 44.0 (44.0) FAIL: /Users/betterclever/projects/clever-nat/bench/kernels/field.clvr:10:7: `val (..) = e` needs a tuple-valued expression or | 55.3 (55.3) FAIL: Users/betterclever/projects/clever-nat/bench/kernels/field.clvr:10:7: `val (..) =` needs a tuple or a record |
