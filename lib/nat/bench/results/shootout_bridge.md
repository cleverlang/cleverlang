# clever-nat shootout (5 interleaved rounds, Apple M5 Max)

Runtime: wall time of the whole process (data generation included), milliseconds, median (min).
Ratio = clever-nat / clang -O3 (< 1.00 means clever-nat is faster).

| kernel | clang -O0 | clang -O2 | clang -O3 | clever-nat | nat / O3 | nat / O2 | nat / O0 |
|---|---:|---:|---:|---:|---:|---:|---:|
| vec | 1515.0 (1013.1) | 119.6 (103.9) | 115.3 (110.8) | 112.3 (105.4) | 0.97 | 0.94 | 0.07 |
| bytes | 1286.7 (891.5) | 108.5 (81.5) | 106.5 (81.6) | 82.7 (64.8) | 0.78 | 0.76 | 0.06 |
| field | 3059.1 (2181.0) | 134.1 (103.8) | 85.3 (66.3) | 81.8 (58.8) | 0.96 | 0.61 | 0.03 |
| chacha | 1595.9 (1173.4) | 240.7 (201.9) | 236.0 (199.3) | 246.7 (202.5) | 1.05 | 1.03 | 0.15 |
| sha256 | 425.3 (376.6) | 148.9 (130.0) | 145.8 (127.9) | 158.9 (142.4) | 1.09 | 1.07 | 0.37 |
| control | 2696.2 (2283.8) | 1269.9 (824.6) | 1042.8 (617.7) | 1153.9 (815.9) | 1.11 | 0.91 | 0.43 |
| matmul | 499.5 (334.4) | 26.6 (20.0) | 25.2 (19.3) | 26.2 (19.8) | 1.04 | 0.98 | 0.05 |

Compile time: source to a runnable native executable, milliseconds, median (min); "ok" = the executable printed the reference output.

| kernel | clever-nat | clever c --exe (Lean) + clang -O2 | cleverc + clang -O2 |
|---|---:|---:|---:|
| vec | 181.1 (168.8) | 620.2 (380.1) | 676.5 (571.6) |
| bytes | 187.8 (153.2) | 409.4 (367.9) | 625.6 (553.5) |
| field | 222.9 (169.2) | 446.7 (410.0) | 727.3 (584.2) |
| chacha | 305.9 (174.8) | 570.5 (406.9) | 605.7 (507.1) |
| sha256 | 213.3 (148.5) | 675.6 (448.0) | 720.3 (512.1) |
| control | 179.8 (152.1) | 415.3 (357.7) | 585.0 (513.8) |
| matmul | 155.1 (147.8) | 496.9 (336.5) | 579.0 (536.9) |
