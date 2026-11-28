# clever-nat shootout (5 interleaved rounds, Apple M5 Max)

Runtime: wall time of the whole process (data generation included), milliseconds, median (min).
Ratio = clever-nat / clang -O3 (< 1.00 means clever-nat is faster).

| kernel | clang -O0 | clang -O2 | clang -O3 | clever-nat | nat / O3 | nat / O2 | nat / O0 |
|---|---:|---:|---:|---:|---:|---:|---:|
| vec | 763.1 (755.4) | 69.4 (68.7) | 70.0 (69.2) | 76.8 (75.6) | 1.10 | 1.11 | 0.10 |
| bytes | 657.2 (650.0) | 67.0 (65.2) | 65.7 (65.2) | 110.8 (103.5) | 1.69 | 1.65 | 0.17 |
| field | 1843.3 (1837.7) | 93.7 (89.7) | 57.6 (56.0) | 87.6 (85.4) | 1.52 | 0.93 | 0.05 |
| chacha | 731.5 (730.8) | 134.4 (132.9) | 135.5 (134.9) | 135.4 (133.6) | 1.00 | 1.01 | 0.19 |
| sha256 | 264.9 (261.7) | 85.3 (82.6) | 86.1 (81.0) | 107.3 (105.5) | 1.25 | 1.26 | 0.41 |
| control | 1340.6 (1314.1) | 412.9 (391.2) | 399.8 (389.5) | 498.1 (485.7) | 1.25 | 1.21 | 0.37 |
| matmul | 254.9 (251.7) | 16.1 (15.8) | 15.8 (15.5) | 20.8 (20.5) | 1.32 | 1.29 | 0.08 |

Compile time: source to a runnable native executable, milliseconds, median (min); "ok" = the executable printed the reference output.

| kernel | clever-nat | clever c --exe (Lean) + clang -O2 | cleverc + clang -O2 |
|---|---:|---:|---:|
| vec | 180.5 (132.6) | 633.0 (576.9) | 882.2 (824.7) |
| bytes | 191.3 (102.8) | 654.2 (322.9) | 848.3 (396.4) |
| field | 141.5 (69.9) | 583.6 (285.0) | 779.2 (393.4) |
| chacha | 179.9 (80.4) | 708.0 (362.6) | 814.6 (373.6) |
| sha256 | 139.5 (68.5) | 815.3 (413.8) | 815.2 (385.1) |
| control | 142.4 (75.6) | 669.6 (333.2) | 843.0 (441.0) |
| matmul | 152.3 (73.4) | 596.9 (324.3) | 802.2 (402.4) |
