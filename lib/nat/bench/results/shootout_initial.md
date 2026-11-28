identical output on all 4 builds: vec      1128005632 2118516736 1172526705
identical output on all 4 builds: bytes    5901 4180650557737795584 524288
identical output on all 4 builds: field    23275145193731282 15609656013639515187 18172293974777031941 4417022301499663355
identical output on all 4 builds: chacha   3840405776 1312575650 1646368416
identical output on all 4 builds: sha256   3989627783 3476056721 2833704811 3962086728 3344847665 3720275030 2164339056 665894461
identical output on all 4 builds: control  932398 8276382862553352150 16126502690294080512 1270607
identical output on all 4 builds: matmul   160422672
# clever-nat shootout (5 interleaved rounds, Apple M5 Max)

Runtime: wall time of the whole process (data generation included), milliseconds, median (min).
Ratio = clever-nat / clang -O3 (< 1.00 means clever-nat is faster).

| kernel | clang -O0 | clang -O2 | clang -O3 | clever-nat | nat / O3 | nat / O2 | nat / O0 |
|---|---:|---:|---:|---:|---:|---:|---:|
| vec | 781.3 (771.3) | 35.6 (34.3) | 34.7 (34.6) | 224.5 (222.9) | 6.46 | 6.31 | 0.29 |
| bytes | 654.9 (648.5) | 65.5 (64.1) | 65.2 (63.9) | 434.4 (428.6) | 6.66 | 6.63 | 0.66 |
| field | 1858.1 (1843.8) | 91.6 (89.2) | 54.4 (53.4) | 85.5 (82.6) | 1.57 | 0.93 | 0.05 |
| chacha | 745.4 (734.0) | 134.9 (131.5) | 133.3 (132.8) | 133.3 (132.5) | 1.00 | 0.99 | 0.18 |
| sha256 | 261.5 (259.0) | 85.8 (81.8) | 85.5 (83.5) | 108.0 (105.4) | 1.26 | 1.26 | 0.41 |
| control | 1426.2 (1374.4) | 416.6 (407.8) | 440.8 (398.0) | 727.5 (718.1) | 1.65 | 1.75 | 0.51 |
| matmul | 257.7 (250.2) | 15.4 (14.7) | 15.4 (14.8) | 112.8 (109.6) | 7.30 | 7.34 | 0.44 |

Compile time: source to a runnable native executable, milliseconds, median (min); "ok" = the executable printed the reference output.

| kernel | clever-nat | clever c --exe (Lean) + clang -O2 | cleverc + clang -O2 |
|---|---:|---:|---:|
| vec | 54.2 (51.2) | 308.7 (304.3) | 424.3 (395.1) |
| bytes | 51.8 (48.5) | 334.1 (307.8) | 407.9 (390.1) |
| field | 54.7 (52.2) | 320.1 (286.2) | 398.7 (369.5) |
| chacha | 54.8 (50.1) | 344.3 (336.0) | 391.2 (379.1) |
| sha256 | 52.3 (50.9) | 415.8 (413.9) | 400.2 (379.6) |
| control | 52.9 (50.4) | 315.3 (306.5) | 413.8 (386.9) |
| matmul | 51.2 (50.1) | 324.0 (283.2) | 397.3 (369.5) |

