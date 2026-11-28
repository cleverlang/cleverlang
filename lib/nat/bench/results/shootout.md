# clever-nat shootout (5 interleaved rounds, Apple M5 Max)

Runtime: wall time of the whole process (data generation included), milliseconds, median (min).
Ratio = clever-nat / clang -O3 (< 1.00 means clever-nat is faster).

| kernel | clang -O0 | clang -O2 | clang -O3 | clever-nat | nat / O3 | nat / O2 | nat / O0 |
|---|---:|---:|---:|---:|---:|---:|---:|
| vec | 752.0 (750.5) | 67.3 (66.0) | 68.3 (67.3) | 68.3 (66.6) | 1.00 | 1.02 | 0.09 |
| bytes | 640.9 (638.1) | 63.9 (63.7) | 64.7 (63.8) | 51.1 (49.5) | 0.79 | 0.80 | 0.08 |
| field | 1824.7 (1818.2) | 90.0 (88.4) | 55.8 (54.7) | 52.9 (49.4) | 0.95 | 0.59 | 0.03 |
| chacha | 968.7 (723.7) | 133.5 (131.9) | 132.5 (131.4) | 139.4 (131.9) | 1.05 | 1.04 | 0.14 |
| sha256 | 261.3 (259.3) | 84.8 (81.5) | 87.5 (80.4) | 96.8 (93.5) | 1.11 | 1.14 | 0.37 |
| control | 1366.2 (1323.2) | 622.5 (385.3) | 413.0 (396.0) | 431.9 (424.7) | 1.05 | 0.69 | 0.32 |
| matmul | 250.5 (248.7) | 14.8 (14.7) | 14.8 (14.6) | 15.0 (14.7) | 1.01 | 1.02 | 0.06 |

Compile time: source to a runnable native executable, milliseconds, median (min); "ok" = the executable printed the reference output.

| kernel | clever-nat | clever c --exe (Lean) + clang -O2 | cleverc + clang -O2 |
|---|---:|---:|---:|
| vec | 113.7 (63.2) | 570.8 (306.0) | 711.1 (387.6) |
| bytes | 105.1 (59.1) | 556.6 (308.5) | 720.1 (371.0) |
| field | 114.6 (55.0) | 523.7 (287.4) | 709.6 (374.3) |
| chacha | 121.9 (62.4) | 643.5 (324.4) | 745.1 (371.8) |
| sha256 | 115.2 (55.1) | 715.1 (398.5) | 723.5 (378.1) |
| control | 115.4 (63.7) | 539.0 (310.6) | 709.6 (373.4) |
| matmul | 105.7 (54.5) | 520.7 (286.6) | 661.5 (362.1) |
