# CPU time (user + sys via wait4), 11 interleaved runs, median ms; load average ~29 during the run

| kernel | clang -O3 | clever-nat | ratio |
|---|---:|---:|---:|
| vec | 84.3 | 87.0 | 1.032 |
| bytes | 80.4 | 63.6 | 0.791 |
| field | 62.0 | 57.8 | 0.933 |
| chacha | 148.6 | 148.1 | 0.997 |
| sha256 | 97.4 | 110.8 | 1.138 |
| control | 559.8 | 578.6 | 1.034 |
| matmul | 25.5 | 25.7 | 1.009 |
geomean CPU-time ratio clever-nat / clang -O3: 0.985
