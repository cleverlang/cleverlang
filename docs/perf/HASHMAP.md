# HashMap and Buf growth: measurements (2026-11-17, stream `std-alloc-hashmap`)

Host: Apple M5 Max, macOS, 1 thread. The host bench lock was held for every table here. The
load average was 17–48 throughout (other streams were building). It stayed above 10 for
well over 10 minutes, so the tables were measured anyway, as the benchmark rules allow.
Absolute times are inflated against quiet runs (about 1.8x for the HashMap rows compared
with SPEC-v3 §17.11's 2026-11-15 table); the ratios are same-session and alternate the
implementations. A difference under 5% is a tie. The specification's summary is in
SPEC-v3 §2.4 ("Uninitialized capacity") and §17.11 ("Benchmark after private fields and
the rebuild").

Before = main at 2187d47 (its compiler and `lib/std`); after = branch
`work/std-alloc-hashmap`. Clever: `clever c` + clang -O3. Rust 1.98.1, `cargo --release`.
The HashMap bench uses fat LTO and one codegen unit.

## HashMap, same-session A/B against hashbrown + FxHash

`bench/hashmap` ops at `HashMap<U64, U64>` with FoldHasher (mode 0). Each cell is the best
of 7 runs per process over 4 rounds, alternating before, after and Rust (hashbrown 0.16 crate
with `rustc_hash::FxBuildHasher`).

```
 2:02  up  6:36, 1 user, load averages: 16.86 47.63 77.64
insert        10000 | before     0.318ms after     0.232ms rust     0.186ms | after/before  0.73 before/rust  1.71 after/rust  1.25
insert       100000 | before     3.438ms after     2.383ms rust     2.037ms | after/before  0.69 before/rust  1.69 after/rust  1.17
insert      1000000 | before    49.377ms after    35.614ms rust    30.692ms | after/before  0.72 before/rust  1.61 after/rust  1.16
lookup        10000 | before     0.421ms after     0.293ms rust     0.237ms | after/before  0.70 before/rust  1.78 after/rust  1.24
lookup       100000 | before     4.911ms after     3.721ms rust     3.054ms | after/before  0.76 before/rust  1.61 after/rust  1.22
lookup      1000000 | before    68.195ms after    47.725ms rust    38.825ms | after/before  0.70 before/rust  1.76 after/rust  1.23
remove        10000 | before     0.487ms after     0.410ms rust     0.277ms | after/before  0.84 before/rust  1.76 after/rust  1.48
remove       100000 | before     5.836ms after     5.117ms rust     3.210ms | after/before  0.88 before/rust  1.82 after/rust  1.59
remove      1000000 | before    79.057ms after    58.512ms rust    46.342ms | after/before  0.74 before/rust  1.71 after/rust  1.26
iterate       10000 | before     0.475ms after     0.349ms rust     0.448ms | after/before  0.73 before/rust  1.06 after/rust  0.78
iterate      100000 | before     4.185ms after     3.169ms rust     4.503ms | after/before  0.76 before/rust  0.93 after/rust  0.70
iterate     1000000 | before    68.333ms after    54.975ms rust    57.624ms | after/before  0.80 before/rust  1.19 after/rust  0.95
bytes         10000 | before     0.600ms after     0.507ms rust     0.470ms | after/before  0.84 before/rust  1.28 after/rust  1.08
bytes        100000 | before     8.164ms after     6.532ms rust     5.370ms | after/before  0.80 before/rust  1.52 after/rust  1.22
bytes       1000000 | before   196.448ms after   171.862ms rust   123.205ms | after/before  0.87 before/rust  1.59 after/rust  1.39
reserved      10000 | before     0.094ms after     0.071ms rust     0.039ms | after/before  0.76 before/rust  2.41 after/rust  1.82
reserved     100000 | before     1.065ms after     0.844ms rust     0.461ms | after/before  0.79 before/rust  2.31 after/rust  1.83
reserved    1000000 | before    12.705ms after    10.618ms rust     6.432ms | after/before  0.84 before/rust  1.98 after/rust  1.65
 2:03  up  6:37, 1 user, load averages: 29.79 44.45 74.17
```

## HashMap, `bench/hashmap/run.sh 7` (after), every competitor configuration

`best` is the fastest of Rust std with foldhash, ahash and FxHash, and the hashbrown crate
with foldhash and FxHash. The sip lookup row at 10^6 (281 ms) is a load spike; the A/B above
and the instruction counts below are the ones to read.

```
 2:03  up  6:37, 1 user, load averages: 29.79 44.45 74.17
op              n |      fold       sip       Map |  rust-sip  foldhash     ahash        fx   hb-fold     hb-fx | fold/best sip/rs Map/fold
insert       1000 |   0.021ms   0.040ms   0.065ms |   0.046ms   0.016ms   0.023ms   0.016ms   0.020ms   0.016ms |   1.31   0.87   3.10
insert      10000 |   0.170ms   0.390ms   0.934ms |   0.421ms   0.142ms   0.194ms   0.158ms   0.193ms   0.151ms |   1.20   0.93   5.49
insert     100000 |   1.879ms   3.070ms  14.612ms |   4.438ms   1.661ms   1.832ms   1.572ms   1.696ms   1.613ms |   1.20   0.69   7.78
insert    1000000 |  26.514ms  56.766ms 314.967ms |  71.870ms  24.810ms  27.202ms  24.724ms  25.389ms  25.676ms |   1.07   0.79  11.88
lookup       1000 |   0.024ms   0.057ms   0.106ms |   0.058ms   0.021ms   0.027ms   0.021ms   0.025ms   0.021ms |   1.14   0.98   4.42
lookup      10000 |   0.227ms   0.535ms   1.607ms |   0.614ms   0.205ms   0.253ms   0.200ms   0.231ms   0.187ms |   1.21   0.87   7.08
lookup     100000 |   3.443ms   4.684ms  23.942ms |   7.077ms   2.401ms   2.905ms   2.415ms   2.636ms   2.564ms |   1.43   0.66   6.95
lookup    1000000 |  44.375ms 280.949ms 485.249ms |  92.080ms  30.470ms  37.049ms  31.526ms  32.583ms  31.618ms |   1.46   3.05  10.94
remove       1000 |   0.033ms   0.060ms   0.215ms |   0.062ms   0.025ms   0.030ms   0.024ms   0.028ms   0.024ms |   1.38   0.97   6.52
remove      10000 |   0.336ms   0.515ms   3.448ms |   0.621ms   0.234ms   0.306ms   0.204ms   0.250ms   0.203ms |   1.66   0.83  10.26
remove     100000 |   3.942ms   6.108ms  50.163ms |   6.619ms   2.602ms   2.987ms   2.568ms   2.544ms   2.571ms |   1.55   0.92  12.73
remove    1000000 |  58.433ms 107.988ms 947.127ms | 128.898ms  41.141ms  54.689ms  38.112ms  39.262ms  37.430ms |   1.56   0.84  16.21
iterate      1000 |   0.044ms   0.069ms   0.108ms |   0.088ms   0.036ms   0.061ms   0.032ms   0.059ms   0.036ms |   1.38   0.78   2.45
iterate     10000 |   0.291ms   0.620ms   1.447ms |   0.838ms   0.396ms   0.535ms   0.436ms   0.505ms   0.416ms |   0.73   0.74   4.97
iterate    100000 |   3.188ms   4.542ms  18.983ms |   7.736ms   4.402ms   4.432ms   4.184ms   4.595ms   4.411ms |   0.76   0.59   5.95
iterate   1000000 |  50.102ms  98.629ms 342.526ms | 101.407ms  49.583ms  64.649ms  51.671ms  52.213ms  57.646ms |   1.01   0.97   6.84
bytes        1000 |   0.046ms   0.070ms   0.202ms |   0.096ms   0.056ms   0.062ms   0.061ms   0.061ms   0.059ms |   0.82   0.73   4.39
bytes       10000 |   0.460ms   0.677ms   2.743ms |   0.878ms   0.426ms   0.462ms   0.429ms   0.447ms   0.427ms |   1.08   0.77   5.96
bytes      100000 |   7.210ms  10.149ms  51.946ms |   9.902ms   4.651ms   5.264ms   4.693ms   4.752ms   4.610ms |   1.56   1.02   7.20
bytes     1000000 | 168.937ms 354.641ms 1836.497ms | 184.099ms 104.356ms 143.515ms 113.357ms 102.710ms  96.140ms |   1.76   1.93  10.87
reserved     1000 |   0.005ms   0.009ms   0.009ms |   0.008ms   0.003ms   0.003ms   0.003ms   0.003ms   0.003ms |   1.67   1.12   1.80
reserved    10000 |   0.050ms   0.090ms   0.090ms |   0.135ms   0.029ms   0.034ms   0.028ms   0.030ms   0.028ms |   1.79   0.67   1.80
reserved   100000 |   0.569ms   0.953ms   0.950ms |   1.436ms   0.327ms   0.417ms   0.319ms   0.367ms   0.327ms |   1.78   0.66   1.67
reserved  1000000 |   6.434ms  10.635ms  10.486ms |  18.806ms   5.280ms   5.585ms   5.100ms   5.871ms   5.042ms |   1.28   0.57   1.63
fold/best: Clever FoldHasher over the fastest Rust fast-hasher configuration of the row;
sip/rs: both SipHash-1-3 (std's default); Map/fold: the B+tree over the HashMap; 1 thread
 2:05  up  6:38, 1 user, load averages: 31.99 42.69 70.60
```

Instructions retired and cycles over 5 runs at 10^6 (`/usr/bin/time -l`; instructions do
not depend on the load):

| op | before instr | after instr | Rust foldhash instr | Rust FxHash instr |
|---|---|---|---|---|
| reserved | 919 M | 728 M | 405 M | 390 M |
| insert | 2069 M | 1347 M | 795 M | 755 M |
| lookup | 2391 M | 1645 M | 1009 M | 963 M |
| remove | 2552 M | 1849 M | 1119 M | 1083 M |

With every bounds and overflow trap of the generated C replaced by `__builtin_unreachable()`
(an experiment only), instructions fall by about 11% and cycles by less than 5%. The table
is memory-bound, and the checks are not what is left.

## Buf growth (`bench/vec`), first run of a fresh process

Each cell is the best of 15 processes of one run each, alternating before, after and Rust
`Vec`. Growth happens once per process, as it does in a program.

```
 1:44  up  6:18, 1 user, load averages: 47.63 74.15 120.42
u64Push       10000 | before    0.096ms after    0.087ms rust    0.021ms | after/before 0.91 before/rust 4.57 after/rust 4.14
u64Push      100000 | before    0.293ms after    0.202ms rust    0.142ms | after/before 0.69 before/rust 2.06 after/rust 1.42
u64Push     1000000 | before    1.776ms after    1.267ms rust    1.253ms | after/before 0.71 before/rust 1.42 after/rust 1.01
u64Push    10000000 | before   19.570ms after    9.191ms rust    8.921ms | after/before 0.47 before/rust 2.19 after/rust 1.03
recPush       10000 | before    0.197ms after    0.144ms rust    0.033ms | after/before 0.73 before/rust 5.97 after/rust 4.36
recPush      100000 | before    0.745ms after    0.619ms rust    0.366ms | after/before 0.83 before/rust 2.04 after/rust 1.69
recPush     1000000 | before    5.254ms after    3.282ms rust    2.138ms | after/before 0.62 before/rust 2.46 after/rust 1.54
recPush    10000000 | before   65.429ms after   31.422ms rust   21.015ms | after/before 0.48 before/rust 3.11 after/rust 1.50
bytePush      10000 | before    0.162ms after    0.166ms rust    0.013ms | after/before 1.02 before/rust 12.46 after/rust 12.77
bytePush     100000 | before    0.288ms after    0.274ms rust    0.078ms | after/before 0.95 before/rust 3.69 after/rust 3.51
bytePush    1000000 | before    1.121ms after    0.935ms rust    0.647ms | after/before 0.83 before/rust 1.73 after/rust 1.45
bytePush   10000000 | before    8.527ms after    7.087ms rust    6.380ms | after/before 0.83 before/rust 1.34 after/rust 1.11
capPush       10000 | before    0.018ms after    0.019ms rust    0.016ms | after/before 1.06 before/rust 1.12 after/rust 1.19
capPush      100000 | before    0.132ms after    0.153ms rust    0.157ms | after/before 1.16 before/rust 0.84 after/rust 0.97
capPush     1000000 | before    1.014ms after    0.994ms rust    1.425ms | after/before 0.98 before/rust 0.71 after/rust 0.70
capPush    10000000 | before   10.924ms after   10.944ms rust   13.084ms | after/before 1.00 before/rust 0.83 after/rust 0.84
strPush       10000 | before    0.420ms after    0.395ms rust    0.526ms | after/before 0.94 before/rust 0.80 after/rust 0.75
strPush      100000 | before    2.535ms after    2.491ms rust    4.305ms | after/before 0.98 before/rust 0.59 after/rust 0.58
strPush     1000000 | before   27.292ms after   27.022ms rust   43.621ms | after/before 0.99 before/rust 0.63 after/rust 0.62
strPush    10000000 | before  267.038ms after  255.147ms rust  393.270ms | after/before 0.96 before/rust 0.68 after/rust 0.65
 1:45  up  6:19, 1 user, load averages: 32.99 67.57 116.16
```

The same ops in one process, best of 7 repetitions, 4 rounds. Here the large rows lose
because macOS `realloc` maps fresh pages. The copying version reused the pages that the
previous repetition freed: 3,878 page reclaims against 1,350 at u64Push 10^6 over 7 runs.

```
 1:42  up  6:16, 1 user, load averages: 17.84 79.38 130.52
u64Push       10000 | before     0.019ms after     0.009ms rust     0.010ms | after/before  0.47 before/rust  1.90 after/rust  0.90
u64Push      100000 | before     0.166ms after     0.084ms rust     0.212ms | after/before  0.51 before/rust  0.78 after/rust  0.40
u64Push     1000000 | before     1.236ms after     1.543ms rust     1.929ms | after/before  1.25 before/rust  0.64 after/rust  0.80
u64Push    10000000 | before    15.717ms after    15.428ms rust    16.669ms | after/before  0.98 before/rust  0.94 after/rust  0.93
bytePush      10000 | before     0.009ms after     0.008ms rust     0.007ms | after/before  0.89 before/rust  1.29 after/rust  1.14
bytePush     100000 | before     0.087ms after     0.078ms rust     0.047ms | after/before  0.90 before/rust  1.85 after/rust  1.66
bytePush    1000000 | before     0.658ms after     0.614ms rust     0.544ms | after/before  0.93 before/rust  1.21 after/rust  1.13
bytePush   10000000 | before     5.016ms after     5.247ms rust     5.307ms | after/before  1.05 before/rust  0.95 after/rust  0.99
capPush       10000 | before     0.005ms after     0.004ms rust     0.003ms | after/before  0.80 before/rust  1.67 after/rust  1.33
capPush      100000 | before     0.047ms after     0.041ms rust     0.154ms | after/before  0.87 before/rust  0.31 after/rust  0.27
capPush     1000000 | before     0.517ms after     0.478ms rust     1.360ms | after/before  0.92 before/rust  0.38 after/rust  0.35
capPush    10000000 | before     5.785ms after     5.303ms rust    14.837ms | after/before  0.92 before/rust  0.39 after/rust  0.36
recPush       10000 | before     0.032ms after     0.020ms rust     0.012ms | after/before  0.63 before/rust  2.67 after/rust  1.67
recPush      100000 | before     0.378ms after     0.289ms rust     0.156ms | after/before  0.76 before/rust  2.42 after/rust  1.85
recPush     1000000 | before     3.834ms after     4.772ms rust     3.987ms | after/before  1.24 before/rust  0.96 after/rust  1.20
recPush    10000000 | before    44.137ms after    46.163ms rust    35.104ms | after/before  1.05 before/rust  1.26 after/rust  1.32
strPush       10000 | before     0.338ms after     0.308ms rust     0.608ms | after/before  0.91 before/rust  0.56 after/rust  0.51
strPush      100000 | before     3.332ms after     3.051ms rust     6.233ms | after/before  0.92 before/rust  0.53 after/rust  0.49
strPush     1000000 | before    29.526ms after    27.975ms rust    55.807ms | after/before  0.95 before/rust  0.53 after/rust  0.50
strPush    10000000 | before   304.169ms after   331.366ms rust   815.761ms | after/before  1.09 before/rust  0.37 after/rust  0.41
 1:43  up  6:17, 1 user, load averages: 84.20 83.17 126.42
```

## Rerun, 2026-11-17 07:00 (same binaries, every Rust configuration in each round)

Bench lock held. The script waited 10 minutes for the 1-minute load to fall under 10; it
did not (other streams building), so this was measured anyway at load 170–190. Before =
main 2187d47 (compiler from the `std-alloc-hashmap-base` worktree, its `lib/std`), after =
this branch at 5839309. HashMap: best of 7 runs per process, 4 rounds, the order of the
ten implementations alternating forward and reverse; `cfg` names the fastest Rust
fast-hasher configuration of the row (`fold`, `ahash`, `fx`: std HashMap with foldhash,
ahash, FxHash; `hb`, `hbfx`: the hashbrown 0.16 crate with foldhash, FxHash; fat LTO, one
codegen unit). The last four columns are SipHash-1-3 on both sides (Clever `hashMapSip`,
std's default). Buf: as in the sections above. 1 thread throughout.

```
== start Tue Nov 17 07:00:39 IST 2026
 7:00  up 11:34, 1 user, load averages: 187.28 109.44 90.53
== HashMap A/B (best of 7 per process, 4 rounds)
op              n |    before     after   best-rs   cfg | aft/bef bef/rs aft/rs |   sip-bef   sip-aft    rs-sip aft/rs
insert      10000 |    0.279m    0.172m    0.139m  hbfx |    0.62   2.01   1.24 |    0.361m    0.358m    0.416m   0.86
insert     100000 |    2.668m    1.822m    1.547m  fold |    0.68   1.72   1.18 |    3.455m    2.990m    4.144m   0.72
insert    1000000 |   39.493m   26.281m   23.538m    hb |    0.67   1.68   1.12 |   50.203m   41.563m   74.798m   0.56
lookup      10000 |    0.349m    0.284m    0.179m  fold |    0.81   1.95   1.59 |    0.541m    0.490m    0.565m   0.87
lookup     100000 |    3.683m    2.889m    2.245m    fx |    0.78   1.64   1.29 |    5.079m    4.593m    6.478m   0.71
lookup    1000000 |   52.667m   38.237m   31.681m  hbfx |    0.73   1.66   1.21 |   77.931m   65.759m  104.276m   0.63
remove      10000 |    0.397m    0.332m    0.203m    fx |    0.84   1.96   1.64 |    0.627m    0.575m    0.599m   0.96
remove     100000 |    4.517m    3.650m    2.231m  hbfx |    0.81   2.02   1.64 |    5.933m    5.478m    6.133m   0.89
remove    1000000 |   61.193m   47.053m   36.544m  hbfx |    0.77   1.67   1.29 |   88.483m   77.856m  107.280m   0.73
iterate     10000 |    0.370m    0.257m    0.353m  hbfx |    0.69   1.05   0.73 |    0.444m    0.380m    0.666m   0.57
iterate    100000 |    3.651m    2.828m    3.510m    fx |    0.77   1.04   0.81 |    4.410m    3.998m    6.073m   0.66
iterate   1000000 |   67.838m   55.249m   53.432m    fx |    0.81   1.27   1.03 |   78.126m   70.476m   99.007m   0.71
bytes       10000 |    0.596m    0.512m    0.468m    fx |    0.86   1.27   1.09 |    1.035m    0.963m    0.870m   1.11
bytes      100000 |    9.847m    8.749m    5.435m  hbfx |    0.89   1.81   1.61 |   13.140m   11.676m   10.872m   1.07
bytes     1000000 |  208.474m  181.142m  127.253m  hbfx |    0.87   1.64   1.42 |  261.166m  262.940m  255.960m   1.03
reserved    10000 |    0.137m    0.102m    0.057m  hbfx |    0.74   2.40   1.79 |    0.210m    0.180m    0.201m   0.90
reserved   100000 |    1.466m    1.204m    0.585m  hbfx |    0.82   2.51   2.06 |    2.182m    1.987m    2.728m   0.73
reserved  1000000 |   26.692m   16.288m   10.409m  hbfx |    0.61   2.56   1.56 |   31.253m   35.520m   56.464m   0.63
cfg: the fastest Rust fast-hasher configuration of the row (fold/ahash/fx: std HashMap; hb/hbfx: hashbrown 0.16 with foldhash/FxHash); 1 thread
 7:05  up 11:39, 1 user, load averages: 170.60 137.12 108.51
== Buf growth, fresh process (best of 15 processes, REPS=1)
u64Push       10000 | before    0.155ms after    0.130ms rust    0.038ms | after/before 0.84 before/rust 4.08 after/rust 3.42
u64Push      100000 | before    0.436ms after    0.288ms rust    0.216ms | after/before 0.66 before/rust 2.02 after/rust 1.33
u64Push     1000000 | before    2.276ms after    1.463ms rust    1.611ms | after/before 0.64 before/rust 1.41 after/rust 0.91
u64Push    10000000 | before   28.436ms after   14.817ms rust   13.129ms | after/before 0.52 before/rust 2.17 after/rust 1.13
recPush       10000 | before    0.197ms after    0.165ms rust    0.046ms | after/before 0.84 before/rust 4.28 after/rust 3.59
recPush      100000 | before    0.923ms after    0.799ms rust    0.562ms | after/before 0.87 before/rust 1.64 after/rust 1.42
recPush     1000000 | before    7.768ms after    4.896ms rust    3.656ms | after/before 0.63 before/rust 2.12 after/rust 1.34
recPush    10000000 | before  103.709ms after   50.073ms rust   39.315ms | after/before 0.48 before/rust 2.64 after/rust 1.27
bytePush      10000 | before    0.106ms after    0.124ms rust    0.014ms | after/before 1.17 before/rust 7.57 after/rust 8.86
bytePush     100000 | before    0.220ms after    0.192ms rust    0.069ms | after/before 0.87 before/rust 3.19 after/rust 2.78
bytePush    1000000 | before    0.976ms after    0.899ms rust    0.551ms | after/before 0.92 before/rust 1.77 after/rust 1.63
bytePush   10000000 | before   11.119ms after    9.134ms rust    6.917ms | after/before 0.82 before/rust 1.61 after/rust 1.32
capPush       10000 | before    0.027ms after    0.027ms rust    0.024ms | after/before 1.00 before/rust 1.12 after/rust 1.12
capPush      100000 | before    0.167ms after    0.189ms rust    0.195ms | after/before 1.13 before/rust 0.86 after/rust 0.97
capPush     1000000 | before    1.390ms after    1.420ms rust    1.815ms | after/before 1.02 before/rust 0.77 after/rust 0.78
capPush    10000000 | before   14.606ms after   14.661ms rust   16.716ms | after/before 1.00 before/rust 0.87 after/rust 0.88
strPush       10000 | before    0.594ms after    0.623ms rust    0.803ms | after/before 1.05 before/rust 0.74 after/rust 0.78
strPush      100000 | before    4.542ms after    4.472ms rust    7.660ms | after/before 0.98 before/rust 0.59 after/rust 0.58
strPush     1000000 | before   39.665ms after   38.204ms rust   60.840ms | after/before 0.96 before/rust 0.65 after/rust 0.63
strPush    10000000 | before  459.043ms after  393.805ms rust  712.173ms | after/before 0.86 before/rust 0.64 after/rust 0.55
 7:07  up 11:40, 1 user, load averages: 179.91 149.37 116.12
== Buf growth, one process (best of 7 per process, 4 rounds)
u64Push       10000 | before     0.022ms after     0.013ms rust     0.012ms | after/before  0.59 before/rust  1.83 after/rust  1.08
u64Push      100000 | before     0.175ms after     0.103ms rust     0.150ms | after/before  0.59 before/rust  1.17 after/rust  0.69
u64Push     1000000 | before     1.416ms after     1.993ms rust     1.930ms | after/before  1.41 before/rust  0.73 after/rust  1.03
u64Push    10000000 | before    13.442ms after    17.912ms rust    17.353ms | after/before  1.33 before/rust  0.77 after/rust  1.03
recPush       10000 | before     0.042ms after     0.025ms rust     0.020ms | after/before  0.60 before/rust  2.10 after/rust  1.25
recPush      100000 | before     0.357ms after     0.281ms rust     0.215ms | after/before  0.79 before/rust  1.66 after/rust  1.31
recPush     1000000 | before     3.629ms after     4.605ms rust     3.839ms | after/before  1.27 before/rust  0.95 after/rust  1.20
recPush    10000000 | before    42.584ms after    48.333ms rust    40.002ms | after/before  1.14 before/rust  1.06 after/rust  1.21
bytePush      10000 | before     0.009ms after     0.009ms rust     0.007ms | after/before  1.00 before/rust  1.29 after/rust  1.29
bytePush     100000 | before     0.086ms after     0.090ms rust     0.058ms | after/before  1.05 before/rust  1.48 after/rust  1.55
bytePush    1000000 | before     0.858ms after     0.880ms rust     0.550ms | after/before  1.03 before/rust  1.56 after/rust  1.60
bytePush   10000000 | before     9.065ms after     9.066ms rust     6.619ms | after/before  1.00 before/rust  1.37 after/rust  1.37
capPush       10000 | before     0.010ms after     0.008ms rust     0.006ms | after/before  0.80 before/rust  1.67 after/rust  1.33
capPush      100000 | before     0.081ms after     0.085ms rust     0.078ms | after/before  1.05 before/rust  1.04 after/rust  1.09
capPush     1000000 | before     0.836ms after     0.766ms rust     0.631ms | after/before  0.92 before/rust  1.32 after/rust  1.21
capPush    10000000 | before     6.389ms after     5.891ms rust    13.412ms | after/before  0.92 before/rust  0.48 after/rust  0.44
strPush       10000 | before     0.301ms after     0.274ms rust     0.560ms | after/before  0.91 before/rust  0.54 after/rust  0.49
strPush      100000 | before     2.943ms after     2.718ms rust     5.223ms | after/before  0.92 before/rust  0.56 after/rust  0.52
strPush     1000000 | before    29.505ms after    28.575ms rust    55.304ms | after/before  0.97 before/rust  0.53 after/rust  0.52
strPush    10000000 | before   383.750ms after   335.502ms rust   616.449ms | after/before  0.87 before/rust  0.62 after/rust  0.54
 7:08  up 11:42, 1 user, load averages: 190.65 160.65 123.61
== end Tue Nov 17 07:08:24 IST 2026
```

Instructions at 10^6, one run each (`/usr/bin/time -l`), separating the phases (lookup and
remove include building the map): Clever after / hashbrown + FxHash / std + foldhash.

| op | Clever | hb-fx | std fold |
|---|---|---|---|
| insert | 308 M | 189 M | 200 M |
| lookup (build + 10^6 lookups) | 368 M | 231 M | 246 M |
| remove (build + 10^6 removals) | 407 M | 248 M | 263 M |
| reserved | 170 M | 100 M | 108 M |

The checks, one run at 10^6 on edited copies of the generated C (experiments only):

| op | as built | no bounds traps | no copy-on-write tests | neither | neither, no overflow traps |
|---|---|---|---|---|---|
| reserved | 170 M | 159 M | 166 M | 147 M | 142 M |
| insert | 309 M | 264 M | 293 M | 249 M | 238 M |
| lookup | 366 M | 316 M | 357 M | 307 M | 291 M |
| remove | 404 M | 341 M | 381 M | 327 M | 312 M |

Reserved insertion over 5 runs: Clever 728 M instructions, 258 M cycles; hashbrown + FxHash
369 M, 132 M (2,484 and 2,492 page reclaims). **Correction (review):** this does not
show that the code is instruction-bound. 728/369 = 1.97 and 258/132 = 1.95, but those are 5-run
totals of a whole process; per insertion phase the ratio is 170 M / 99 M = 1.72. An independent
5-run check gave Clever IPC 2.5–3.7 and Rust 1.9–2.8, with cycle ratios of 1.0–1.9.
Insert with growth: 1,345 M / 425 M cycles against 728 M / 399 M: mostly memory.
Forcing `HashMap.set` and `findOrFree` inline into the caller (`always_inline` on the C)
changed reserved from 171 M to 168 M instructions: the call is not the cost.

## Buf growth policy after review, 2026-11-17 08:16–08:54

The review found that plain `realloc` growth made repeated large growth in one process 1.33–1.41×
slower than main's copying version. Variants of the generated C of `bench/vec` (`hrealloc`'s
large-block path edited by hand; bench lock held, load 6–13; best of 7 repetitions ×
4 rounds in one process, or best of 9–11 fresh processes; times in ms):

- `vec_c<T>`: always malloc + copy + free for growth to T bytes or more.
- `vec_hy<T>`: copy only once a malloc'd block of at least the new size has been freed
  (the final policy at T); `vec_k256`/`vec_m1`: the same with T = 256 KiB and 1 MiB on the
  final build.

```
-- always copy vs realloc (08:16, load 6-11)
in one process (best of 7 reps, 4 rounds)
u64Push     1000000 | vec_before 0.656 vec_after 0.900 vec_c0 0.773 vec_c65536 0.767 vec_c1048576 0.704 rust 1.151
u64Push    10000000 | vec_before 9.597 vec_after 10.709 vec_c0 8.062 vec_c65536 8.132 vec_c1048576 7.836 rust 12.085
recPush     1000000 | vec_before 2.399 vec_after 3.126 vec_c0 2.206 vec_c65536 2.234 vec_c1048576 2.190 rust 2.453
recPush    10000000 | vec_before 25.116 vec_after 25.765 vec_c0 21.559 vec_c65536 21.460 vec_c1048576 21.485 rust 16.852
fresh process (best of 9)
u64Push     1000000 | vec_before 1.398 vec_after 0.907 vec_c0 1.357 vec_c65536 1.339 vec_c1048576 1.321 rust 0.889
u64Push    10000000 | vec_before 16.926 vec_after 7.464 vec_c0 16.848 vec_c65536 16.990 vec_c1048576 17.045 rust 7.532
recPush    10000000 | vec_before 55.277 vec_after 25.696 vec_c0 55.302 vec_c65536 55.201 vec_c1048576 55.323 rust 17.007
-- history-based copy (08:17, load 7)
in one process
u64Push     1000000 | vec_before 0.557 vec_after 0.751 vec_c65536 0.500 vec_hy65536 0.501 vec_hy1048576 0.475 rust 0.835
u64Push    10000000 | vec_before 6.514 vec_after 7.484 vec_c65536 5.591 vec_hy65536 5.512 vec_hy1048576 5.500 rust 7.753
recPush    10000000 | vec_before 25.359 vec_after 25.943 vec_c65536 22.328 vec_hy65536 22.184 vec_hy1048576 22.212 rust 17.927
fresh process
u64Push     1000000 | vec_before 1.438 vec_after 0.978 vec_c65536 1.473 vec_hy65536 1.006 vec_hy1048576 0.987 rust 0.948
u64Push    10000000 | vec_before 16.498 vec_after 7.697 vec_c65536 16.692 vec_hy65536 7.754 vec_hy1048576 7.710 rust 7.925
recPush    10000000 | vec_before 57.286 vec_after 26.338 vec_c65536 57.875 vec_hy65536 26.345 vec_hy1048576 26.334 rust 17.719
-- thresholds on the final build (08:50, load 12-13); vec_new = 64 KiB
in one process
u64Push      100000 | vec_before 0.106 vec_after 0.051 vec_new 0.100 vec_k256 0.096 vec_m1 0.064 rust 0.097
u64Push     1000000 | vec_before 0.841 vec_after 1.120 vec_new 0.731 vec_k256 0.782 vec_m1 0.715 rust 1.160
u64Push    10000000 | vec_before 6.481 vec_after 6.874 vec_new 5.295 vec_k256 5.479 vec_m1 5.578 rust 8.246
fresh process (best of 11)
u64Push      100000 | vec_before 0.274 vec_after 0.191 vec_new 0.184 vec_k256 0.202 vec_m1 0.210 rust 0.131
u64Push    10000000 | vec_before 16.978 vec_after 7.252 vec_new 7.363 vec_k256 7.350 vec_m1 7.268 rust 7.323
```

Always copying wins in one process and loses the fresh-process gain. Copying only after a
large block was freed keeps both. A 1 MiB threshold beats 64 KiB at 10^5 in one process
(0.064 against 0.100 ms; plain realloc 0.051) and ties elsewhere, so it is the final value
(`CLV_BIG_COPY` in `runtime/clever_heap.h`).

## Final run, 2026-11-17 08:51 (final runtime; bench lock held, load 7–14)

HashMap: as in the rerun above, `after` = this branch with the final runtime. Buf: five
builds alternating: `vec_before` (main), `vec_after` (plain realloc), `vec_new` (final
policy), Rust `Vec` with `cargo --release` defaults (`vec_rs_default`) and with fat LTO,
one codegen unit and `panic = "abort"` (`vec_rs_lto`, now `bench/vec/rust`'s profile).
1 thread throughout.

```
== start Tue Nov 17 08:51:21 IST 2026
 8:51  up 13:25, 1 user, load averages: 7.34 24.30 55.09
== HashMap A/B (best of 7 per process, 4 rounds); after = hm_new
op              n |    before     after   best-rs   cfg | aft/bef bef/rs aft/rs |   sip-bef   sip-aft    rs-sip aft/rs
insert      10000 |    0.167m    0.104m    0.090m  hbfx |    0.62   1.86   1.16 |    0.217m    0.179m    0.282m   0.63
insert     100000 |    1.596m    1.109m    0.949m    fx |    0.69   1.68   1.17 |    2.049m    1.782m    2.811m   0.63
insert    1000000 |   22.477m   14.904m   14.268m  hbfx |    0.66   1.58   1.04 |   27.814m   23.478m   37.909m   0.62
lookup      10000 |    0.197m    0.133m    0.104m  hbfx |    0.68   1.89   1.28 |    0.281m    0.243m    0.357m   0.68
lookup     100000 |    2.132m    1.696m    1.416m  hbfx |    0.80   1.51   1.20 |    3.047m    2.733m    3.771m   0.72
lookup    1000000 |   28.441m   20.215m   17.423m    fx |    0.71   1.63   1.16 |   39.137m   33.423m   51.571m   0.65
remove      10000 |    0.220m    0.152m    0.121m  hbfx |    0.69   1.82   1.26 |    0.305m    0.266m    0.365m   0.73
remove     100000 |    2.679m    2.197m    1.326m  hbfx |    0.82   2.02   1.66 |    3.538m    3.226m    3.731m   0.86
remove    1000000 |   33.753m   25.178m   20.252m    fx |    0.75   1.67   1.24 |   46.046m   40.751m   59.281m   0.69
iterate     10000 |    0.220m    0.154m    0.206m  fold |    0.70   1.07   0.75 |    0.267m    0.234m    0.367m   0.64
iterate    100000 |    2.170m    1.674m    2.193m    fx |    0.77   0.99   0.76 |    2.626m    2.373m    3.998m   0.59
iterate   1000000 |   40.622m   32.702m   34.342m    fx |    0.81   1.18   0.95 |   46.481m   42.314m   59.280m   0.71
bytes       10000 |    0.360m    0.299m    0.281m  hbfx |    0.83   1.28   1.06 |    0.490m    0.443m    0.520m   0.85
bytes      100000 |    4.190m    3.624m    3.116m  fold |    0.86   1.34   1.16 |    5.527m    5.062m    5.656m   0.89
bytes     1000000 |  124.690m  105.864m   70.270m    fx |    0.85   1.77   1.51 |  152.328m  149.300m  124.853m   1.20
reserved    10000 |    0.062m    0.047m    0.024m    fx |    0.76   2.58   1.96 |    0.093m    0.082m    0.105m   0.78
reserved   100000 |    0.659m    0.550m    0.306m    fx |    0.83   2.15   1.80 |    0.992m    0.904m    1.386m   0.65
reserved  1000000 |    7.732m    6.199m    3.771m  hbfx |    0.80   2.05   1.64 |   11.099m    9.678m   12.768m   0.76
cfg: the fastest Rust fast-hasher configuration of the row (fold/ahash/fx: std HashMap; hb/hbfx: hashbrown 0.16 with foldhash/FxHash); 1 thread
 8:52  up 13:26, 1 user, load averages: 11.79 21.23 50.79
== Buf growth, one process (best of 7 reps, 4 rounds): before after(realloc) new(hybrid) rs_default rs_lto
u64Push      100000 | vec_before 0.072 vec_after 0.035 vec_new 0.042 vec_rs_defau 0.077 vec_rs_lto 0.107
u64Push     1000000 | vec_before 0.561 vec_after 0.758 vec_new 0.479 vec_rs_defau 0.903 vec_rs_lto 0.856
u64Push    10000000 | vec_before 6.917 vec_after 7.389 vec_new 5.607 vec_rs_defau 8.032 vec_rs_lto 7.152
recPush      100000 | vec_before 0.217 vec_after 0.163 vec_new 0.172 vec_rs_defau 0.082 vec_rs_lto 0.072
recPush     1000000 | vec_before 2.092 vec_after 2.601 vec_new 1.952 vec_rs_defau 1.646 vec_rs_lto 1.638
recPush    10000000 | vec_before 25.298 vec_after 25.801 vec_new 22.012 vec_rs_defau 16.933 vec_rs_lto 15.558
bytePush     100000 | vec_before 0.043 vec_after 0.040 vec_new 0.040 vec_rs_defau 0.029 vec_rs_lto 0.026
bytePush    1000000 | vec_before 0.392 vec_after 0.372 vec_new 0.379 vec_rs_defau 0.330 vec_rs_lto 0.287
bytePush   10000000 | vec_before 4.064 vec_after 4.096 vec_new 4.005 vec_rs_defau 3.901 vec_rs_lto 3.422
capPush      100000 | vec_before 0.037 vec_after 0.033 vec_new 0.032 vec_rs_defau 0.120 vec_rs_lto 0.118
capPush     1000000 | vec_before 0.384 vec_after 0.354 vec_new 0.354 vec_rs_defau 0.913 vec_rs_lto 0.304
capPush    10000000 | vec_before 3.810 vec_after 3.507 vec_new 3.525 vec_rs_defau 7.934 vec_rs_lto 4.847
strPush      100000 | vec_before 1.761 vec_after 1.629 vec_new 1.643 vec_rs_defau 3.117 vec_rs_lto 2.969
strPush     1000000 | vec_before 17.545 vec_after 16.639 vec_new 16.372 vec_rs_defau 33.664 vec_rs_lto 30.356
strPush    10000000 | vec_before 177.306 vec_after 168.924 vec_new 164.595 vec_rs_defau 335.898 vec_rs_lto 321.909
 8:53  up 13:27, 1 user, load averages: 14.35 19.90 48.25
== Buf growth, fresh process (best of 15 processes, REPS=1)
u64Push      100000 | vec_before 0.325 vec_after 0.219 vec_new 0.222 vec_rs_defau 0.132 vec_rs_lto 0.128
u64Push     1000000 | vec_before 1.595 vec_after 1.059 vec_new 1.134 vec_rs_defau 1.119 vec_rs_lto 1.059
u64Push    10000000 | vec_before 19.036 vec_after 8.575 vec_new 8.294 vec_rs_defau 8.095 vec_rs_lto 7.869
recPush      100000 | vec_before 0.588 vec_after 0.497 vec_new 0.502 vec_rs_defau 0.283 vec_rs_lto 0.273
recPush     1000000 | vec_before 4.404 vec_after 2.808 vec_new 2.932 vec_rs_defau 1.929 vec_rs_lto 1.768
recPush    10000000 | vec_before 56.228 vec_after 26.974 vec_new 26.627 vec_rs_defau 18.465 vec_rs_lto 16.774
bytePush     100000 | vec_before 0.147 vec_after 0.152 vec_new 0.145 vec_rs_defau 0.041 vec_rs_lto 0.038
bytePush    1000000 | vec_before 0.620 vec_after 0.543 vec_new 0.561 vec_rs_defau 0.411 vec_rs_lto 0.379
bytePush   10000000 | vec_before 5.349 vec_after 4.372 vec_new 4.455 vec_rs_defau 4.184 vec_rs_lto 3.721
capPush      100000 | vec_before 0.107 vec_after 0.090 vec_new 0.102 vec_rs_defau 0.127 vec_rs_lto 0.133
capPush     1000000 | vec_before 0.760 vec_after 0.716 vec_new 0.746 vec_rs_defau 1.030 vec_rs_lto 0.756
capPush    10000000 | vec_before 7.234 vec_after 7.533 vec_new 7.492 vec_rs_defau 9.488 vec_rs_lto 7.655
strPush      100000 | vec_before 2.312 vec_after 2.232 vec_new 2.259 vec_rs_defau 3.823 vec_rs_lto 3.594
strPush     1000000 | vec_before 23.289 vec_after 23.036 vec_new 22.833 vec_rs_defau 38.073 vec_rs_lto 35.057
strPush    10000000 | vec_before 223.297 vec_after 209.206 vec_new 215.409 vec_rs_defau 363.320 vec_rs_lto 331.208
 8:54  up 13:28, 1 user, load averages: 11.87 18.63 46.65
== end Tue Nov 17 08:54:26 IST 2026
```

## Field shadows, 2026-11-18 (stream `perf/field-facts`)

The optimizer's field shadows (SPEC-v3 §2.13, `docs/guides/OPTIMIZER.md`) keep the fields a
function stores to, of a stack record lent to calls, in locals. Host: Apple M5 Max, 1
thread, the heavy lock held. Before = main's compiler and `lib/std` at the time of each
run (`24c56b80` for the final one), after = branch `perf/field-facts`. `bench/hashmap` at
`HashMap<U64, U64>` FoldHasher, best of 7 per process, 4 alternating rounds, against std +
FxHash (`fx`) and hashbrown 0.16 + FxHash (`hbfx`); the ratio after each time is to `hbfx`.
Instructions: `/usr/bin/time -l` of one process doing 20 runs at 10^6, per item.

Final pass (01:20, load 12–15 from other sessions' compiles):

```
reserved    10000 | before 0.041ms 1.58x | after 0.041ms 1.58x | fx 0.026ms 1.00x | hbfx 0.026ms 1.00x
reserved   100000 | before 0.493ms 1.64x | after 0.491ms 1.64x | fx 0.309ms 1.03x | hbfx 0.300ms 1.00x
reserved  1000000 | before 5.818ms 1.47x | after 5.826ms 1.47x | fx 4.154ms 1.05x | hbfx 3.953ms 1.00x
instr before: 134.3 per item   after: 134.3   fx: 73.3   hbfx: 68.2
insert    10000 | before 0.092ms 1.03x | after 0.093ms 1.04x | fx 0.092ms 1.03x | hbfx 0.089ms 1.00x
insert   100000 | before 0.991ms 1.04x | after 0.975ms 1.02x | fx 0.939ms 0.98x | hbfx 0.956ms 1.00x
insert  1000000 | before 14.998ms 0.99x | after 15.000ms 0.99x | fx 15.259ms 1.01x | hbfx 15.148ms 1.00x
instr before: 249.9 per item   after: 249.8   fx: 142.6   hbfx: 136.5
lookup    10000 | before 0.115ms 1.06x | after 0.113ms 1.05x | fx 0.107ms 0.99x | hbfx 0.108ms 1.00x
lookup   100000 | before 1.486ms 1.05x | after 1.487ms 1.05x | fx 1.377ms 0.97x | hbfx 1.420ms 1.00x
lookup  1000000 | before 21.981ms 1.11x | after 22.073ms 1.12x | fx 19.505ms 0.99x | hbfx 19.720ms 1.00x
instr before: 303.4 per item   after: 303.7   fx: 185.9   hbfx: 179.9
remove    10000 | before 0.136ms 1.13x | after 0.133ms 1.11x | fx 0.121ms 1.01x | hbfx 0.120ms 1.00x
remove   100000 | before 2.046ms 1.50x | after 2.042ms 1.50x | fx 1.357ms 1.00x | hbfx 1.362ms 1.00x
remove  1000000 | before 23.533ms 1.11x | after 23.844ms 1.13x | fx 20.903ms 0.99x | hbfx 21.123ms 1.00x
instr before: 342.8 per item   after: 343.3   fx: 203.2   hbfx: 197.4
```

(These instruction counts are whole processes: `lookup` and `remove` include building the
map, and every count includes the driver. The per-phase table above is the one to compare
with hashbrown.) The pass does not change the HashMap: in `set`, `findOrFree`, `insertFree`
and `eraseAt` the record is the `&mut this` parameter (not a stack buffer of the function,
and clang forwards a `restrict` parameter's fields across stores through freshly loaded
handles itself), and in the benchmark loops the record's fields are never stored to.

Two earlier variants of the pass did change it, for the worse, and were replaced:

| variant | insert | lookup | remove | reserved | cause |
|---|---|---|---|---|---|
| a reload right after every call given the record (23:25, load 15–26) | 249.0 → 256.1 | 302.9 → 310.0 | 342.4 → 347.5 | 134.2 → 134.2 | `for (..) { m.set(k, v) }` reloaded `m`'s fields after every call, for the one read after the loop |
| lazy reloads, handles shadowed too (23:40, load 7) | 249.7 → 256.9 | 303.4 → 310.5 | 343.2 → 354.9 | 134.6 → 134.4 | in `rebuild`, clang reloads `this.ctrl` each time round: a handle in a local merged from several definitions is no longer provably distinct from the `restrict` parameter's object (a handle just loaded from a stack slot was) |
| lazy reloads, no handles, every loaded cell (00:00, load 5) | 249.3 → 249.2 | | 342.9 → 352.1 | | `erase`: `m`'s `k0`, `k1`, `mode` reloaded after `findSlot`, which only reads them |

Instructions per item at 10^6, before → after. Times moved with them by 0–7% (insert at
10^6 13.97 → 15.00 ms in the second variant's run).

## HashMap hot path (2026-11-18, `perf/hashmap-hot`)

Apple M5 Max, Apple clang 21.0.0 at `-O3`, Rust 1.98.1 with fat LTO, host lock
held, load 4.10–6.60. Both Clever binaries use the worktree compiler. Before
uses `lib/std` archived from the branch base `9bc6b433ed16`, the merge base with
main at `43dc4840`. The native driver ran each implementation five times per
process across four rounds, alternating run order and keeping the fastest
time. Both hashbrown 0.16 configurations ran in every round. The checksums
agreed. Timings and retired instructions include construction for lookup,
removal, iteration and byte-key lookup. The instructions are from
`/usr/bin/time -l` with one repetition at 10^6.

| Workload | Clever ms at 10^5, before → after | Clever / best hashbrown at 10^5 | Clever ms at 10^6, before → after | Clever / best hashbrown at 10^6 | Instructions at 10^6 (M), before → after / fastest hashbrown |
|---|---:|---:|---:|---:|---:|
| Insert | 0.979 → 0.875 | 1.038 → 0.928 | 13.538 → 13.007 | 0.911 → 0.875 | 300.6 → 249.5 / 187.4 |
| Reserved insert | 0.501 → 0.368 | 1.637 → 1.203 | 6.023 → 4.165 | 1.556 → 1.076 | 164.5 → 120.3 / 101.2 |
| Lookup | 1.630 → 1.618 | 1.094 → 1.086 | 21.922 → 22.120 | 1.099 → 1.109 | 351.6 → 294.4 / 230.8 |
| Remove | 1.954 → 1.998 | 1.434 → 1.466 | 25.613 → 23.953 | 1.131 → 1.058 | 390.5 → 325.9 / 248.1 |
| Iterate | 1.541 → 1.492 | 0.693 → 0.671 | 32.113 → 31.037 | 0.929 → 0.898 | 453.7 → 408.2 / 335.4 |
| Byte keys | 3.769 → 3.698 | 0.904 → 0.887 | 122.589 → 118.627 | 1.292 → 1.250 | 923.1 → 864.5 / 1105.1 |

FxHash was the faster hashbrown configuration in each row except byte keys at
10^6, where foldhash won. Insert and iterate meet the 1.05× target at both
sizes, as do byte keys at 10^5. Removal at 10^5 (1.466×) and byte keys at 10^6
(1.250×) have the largest remaining gaps. Lookup at 10^6 retired 16.3% fewer
instructions while elapsed time rose by 0.9%. Removal at 10^5 slowed by 2.3%.

The same driver supports `shared`. It reserves and fills the table once, then
takes four snapshots and alternates insertion and removal. The original stays
live, insertion detaches both buffers, and removal detaches the control buffer.
At 10^5 the workload took 0.553 → 0.428 ms. At 10^6 it took 7.302 → 5.742 ms
and retired 193.8 → 145.5 M instructions.

The experiments used the same runs as the table. The geomean covers insert,
reserved, lookup and remove at both sizes, relative to before.

| Candidate | Time geomean vs. before | Reserved at 10^6 / hashbrown | Reserved instructions at 10^6 (M) |
|---|---:|---:|---:|
| Before | 1.000 | 1.556 | 164.5 |
| One uniqueness check via a common header store | 1.046 | 1.748 | 171.5 |
| Common header store and peeled first group | 1.005 | 1.552 | 153.5 |
| Scalar counters without peeling | 0.976 | 1.484 | 157.8 |
| Scalar counters and peeled first group | 0.932 | 1.344 | 141.3 |
| Scalar counters, peeling and returning the control word with the slot | 0.916 | 1.226 | 134.7 |
| Byte control buffer with a stored group mask | 0.900 | 1.118 | 131.3 |
| Byte control buffer with group count from the buffer length | 0.904 | 1.156 | 130.7 |
| Byte control buffer, group count from the length, inlined `set` | 0.897 | 1.076 | 120.3 |

The common header store alone lost 12.3% on reserved insertion at 10^6. Scalar
fields removed the header accesses entirely. Returning the word alongside the
slot improved reserved insertion over the peeled word-buffer version, while
removal at 10^6 rose from 1.078× to 1.096× hashbrown. Byte stores removed the
word read-modify-write. Inlining `set` improved reserved insertion at 10^6
from 4.475 to 4.165 ms and reduced shared-mutation instructions at 10^6 from
161.6 to 145.5 M compared to the same byte layout without inlining.

## Small-`Buf` cold-start allocator fix (2026-11-21, `perf/heap-small-alloc`)

**Root cause.** Previously, `clv_slab_refill` in `runtime/clever_heap.h` eagerly
reserved `32 × 2^sh` bytes of virtual address space (`64 GiB` under
`@limits(heap = 2048 MiB)`) with `mmap(..., PROT_NONE)` on the very first small
allocation (`1..512 B`), and called `mprotect(..., 1 MiB, PROT_READ | PROT_WRITE)`
the first time each size class was touched. A single growing `Buf` (`u64Push`,
`bytePush`, `recPush`) starts at `64 B` or `80 B` and doubles across four distinct
size classes (`64 → 96 → 160 → 288 B` or `80 → 128 → 224 → 416 B`) before leaving
the slab at `544 B`/`800 B` — triggering 1 `mmap`, 4 `mprotect` VMA splits, 4 page
faults (with separate L2/L3 kernel page-table allocations across 2 GiB-apart spans),
and 4 slab-to-slab/slab-to-malloc copies, only to abandon those 4 blocks immediately.
`capPush` avoided this because its single `withCapacity(n)` allocation exceeded
`512 B`; `strPush` amortized it across 10k–10M allocations in one class (class 2).

**Fix.** `runtime/clever_heap.h` now activates slabs lazily per size class after
`CLV_SLAB_WARM = 32` allocations in that class (`clv_slab_warm[32]`). Earlier small
blocks come from `calloc`/`malloc` and grow in place via `realloc` without any
`mmap`, `mprotect`, or slab-to-malloc copy. Once a class crosses `CLV_SLAB_WARM`
(e.g., `strPush`, `mapInsert`, `HashMap<Bytes>`), the slab reservation and that hot
class's 1 MiB step activate on demand while cold classes stay on `malloc`/`realloc`.
Early `malloc` blocks lie outside `[clv_slab_base, clv_slab_base + clv_slab_size)`
and coexist cleanly with slab blocks of the same class; `CLV_HEAP_LIMIT` accounting,
`align > 16`, `CLEVER_HEAP_POISON` (`0xA5`), strict-aliasing safety, and
`CLV_HEAP_ATOMIC` are unchanged.

**Measurements.** Host: Apple Silicon Linux aarch64 VM (18 cores, kernel 7.2.12),
clang 23.1.5 `-O3 -mcpu=native`, rustc 1.98.1 (`opt-level=3`, `lto=fat`,
`codegen-units=1`, `panic=abort`, `target-cpu=native`), 1 thread, load 9.5–16.8.
Before = `main` `23dee9a7`, after = `perf/heap-small-alloc` (both built with the
worktree `.lake/build/bin/clever`). Exact checksums agreed on every row.

```
== Buf growth, fresh process (best of 15 processes, REPS=1) ==
op                n |     before      after       rust | aft/bef  bef/rs  aft/rs
u64Push       10000 |    0.029ms    0.015ms    0.013ms |    0.52    2.23    1.15
u64Push      100000 |    0.130ms    0.125ms    0.104ms |    0.96    1.25    1.20
u64Push     1000000 |    1.567ms    1.583ms    1.449ms |    1.01    1.08    1.09
u64Push    10000000 |   20.693ms   21.434ms   20.429ms |    1.04    1.01    1.05
bytePush      10000 |    0.025ms    0.011ms    0.006ms |    0.44    4.17    1.83
bytePush     100000 |    0.071ms    0.058ms    0.044ms |    0.82    1.61    1.32
bytePush    1000000 |    0.611ms    0.587ms    0.499ms |    0.96    1.22    1.18
bytePush   10000000 |    9.030ms    8.716ms    8.134ms |    0.97    1.11    1.07
recPush       10000 |    0.039ms    0.024ms    0.024ms |    0.62    1.62    1.00
recPush      100000 |    0.289ms    0.256ms    0.244ms |    0.89    1.18    1.05
recPush     1000000 |    2.449ms    2.469ms    2.626ms |    1.01    0.93    0.94
recPush    10000000 |   25.476ms   25.220ms   26.707ms |    0.99    0.95    0.94
capPush       10000 |    0.012ms    0.011ms    0.008ms |    0.92    1.50    1.38
capPush      100000 |    0.095ms    0.097ms    0.081ms |    1.02    1.17    1.20
capPush     1000000 |    1.605ms    1.446ms    1.390ms |    0.90    1.15    1.04
capPush    10000000 |   18.217ms   17.601ms   17.581ms |    0.97    1.04    1.00
strPush       10000 |    0.160ms    0.153ms    0.373ms |    0.96    0.43    0.41
strPush      100000 |    1.492ms    1.411ms    3.703ms |    0.95    0.40    0.38
strPush     1000000 |   14.281ms   14.682ms   36.883ms |    1.03    0.39    0.40
strPush    10000000 |  148.155ms  146.417ms  368.704ms |    0.99    0.40    0.40

== Buf growth, one process (best of 7 per process, 4 rounds) ==
op                n |     before      after       rust | aft/bef  bef/rs  aft/rs
u64Push       10000 |    0.006ms    0.005ms    0.004ms |    0.83    1.50    1.25
u64Push      100000 |    0.093ms    0.076ms    0.036ms |    0.82    2.58    2.11
u64Push     1000000 |    1.003ms    1.017ms    1.227ms |    1.01    0.82    0.83
u64Push    10000000 |   21.223ms   20.206ms   17.169ms |    0.95    1.24    1.18
bytePush      10000 |    0.005ms    0.005ms    0.004ms |    1.00    1.25    1.25
bytePush     100000 |    0.047ms    0.047ms    0.038ms |    1.00    1.24    1.24
bytePush    1000000 |    0.632ms    0.575ms    0.379ms |    0.91    1.67    1.52
bytePush   10000000 |    6.150ms    5.553ms   10.899ms |    0.90    0.56    0.51
recPush       10000 |    0.008ms    0.007ms    0.009ms |    0.88    0.89    0.78
recPush      100000 |    0.168ms    0.174ms    0.176ms |    1.04    0.95    0.99
recPush     1000000 |    1.432ms    1.351ms    2.068ms |    0.94    0.69    0.65
recPush    10000000 |   30.303ms   27.211ms   26.646ms |    0.90    1.14    1.02
capPush       10000 |    0.005ms    0.005ms    0.003ms |    1.00    1.67    1.67
capPush      100000 |    0.049ms    0.049ms    0.034ms |    1.00    1.44    1.44
capPush     1000000 |    1.527ms    1.272ms    1.274ms |    0.83    1.20    1.00
capPush    10000000 |   17.859ms   18.033ms   17.985ms |    1.01    0.99    1.00
strPush       10000 |    0.117ms    0.117ms    0.339ms |    1.00    0.35    0.35
strPush      100000 |    1.203ms    1.198ms    3.705ms |    1.00    0.32    0.32
strPush     1000000 |   11.587ms   11.878ms   37.773ms |    1.03    0.31    0.31
strPush    10000000 |  100.275ms   99.995ms  306.158ms |    1.00    0.33    0.33

== HashMap A/B (FoldHasher, best of 7 per process, 4 rounds) ==
op                n |     before      after | aft/bef
insert        10000 |    0.087ms    0.087ms |    1.00
insert       100000 |    0.965ms    0.968ms |    1.00
insert      1000000 |   16.263ms   16.424ms |    1.01
lookup        10000 |    0.109ms    0.110ms |    1.01
lookup       100000 |    1.548ms    1.531ms |    0.99
lookup      1000000 |   25.546ms   24.748ms |    0.97
remove        10000 |    0.129ms    0.121ms |    0.94
remove       100000 |    2.022ms    2.052ms |    1.01
remove      1000000 |   30.205ms   30.268ms |    1.00
iterate       10000 |    0.140ms    0.141ms |    1.01
iterate      100000 |    1.619ms    1.604ms |    0.99
iterate     1000000 |   34.818ms   34.617ms |    0.99
bytes         10000 |    0.296ms    0.300ms |    1.01
bytes        100000 |    4.524ms    4.301ms |    0.95
bytes       1000000 |  128.527ms  129.851ms |    1.01
reserved      10000 |    0.030ms    0.030ms |    1.00
reserved     100000 |    0.370ms    0.372ms |    1.01
reserved    1000000 |    5.535ms    5.672ms |    1.02
```

Fresh-process `10k` `Buf` growth improves by 1.62–2.27× (`bytePush` 4.17× → 1.83×
Rust, `u64Push` 2.23× → 1.15× Rust, `recPush` 1.62× → 1.00× Rust; on macOS, where
`mmap` + 4× `mprotect` + 4× 16 KiB page faults previously cost ~100–150 µs, the same
syscalls are eliminated completely). `strPush` retains its 2.5–3.2× advantage over
Rust (`0.31–0.41×`) and even speeds up 4–5% on fresh `10k`/`100k` runs, and all
`HashMap` workloads show zero regression (`0.94–1.02×`).

## Branch-free erase (2026-11-22, `feat/v01-sweep`)

Apple M5 Max, Apple clang 21.0.0 at `-O3`, Rust 1.98.1 (fat LTO, one codegen unit), one
`tools/heavy.sh` session holding the host lock, load 5.11 at the start and 5.27 at the end.
Before = f2cd19cb's `lib/std`, after = the branch (d8c0671e's `hashmap.clv`), both through
the same compiler. A fresh process per sample (best of 5 inside it), 11 rounds in an order
reversed every round, hashbrown 0.16 with FxHash and with foldhash in every round; medians,
the median of the per-round paired ratios, and the rounds won. Checksums agreed. "best hb"
is the faster hashbrown median (FxHash in every row).

**The change.** `eraseAt` grew `growth` (the slot's group still has an `EMPTY` byte, so the
slot becomes `EMPTY`) or `tombs` (a tombstone) under a branch on the table's contents,
which was mispredicted often enough to cost about 6 ns per removal at 10^5 keys. Both
counters now move, by `e` and `1 - e`, and clang emits two `cinc` instead of a branch;
the linear engine removes the underflow check on `1 - e`. Only `erase` and `mutateShared`
change in the generated C. xctrace's CPU Counters: mispredicted work in `remove` (10^5
keys, 30 reps) fell from 32.5 of 70.1 ms to 15.0 of 47.7 ms, about what the build phase
alone has.

| Workload | n | before → after (ms) | after / before (won) | best hb (ms) | before / hb | after / hb (won) | after vs hashbrown |
|---|---:|---:|---:|---:|---:|---:|---|
| Insert | 10^5 | 0.887 → 0.902 | 1.012 (4/11) | 0.959 | 0.927 | 0.938 (10/11) | **win** |
| Insert | 10^6 | 13.603 → 13.549 | 0.989 (9/11) | 14.786 | 0.916 | 0.916 (11/11) | **win** |
| Lookup | 10^5 | 1.458 → 1.489 | 1.018 (3/11) | 1.477 | 0.990 | 1.009 (5/11) | tie |
| Lookup | 10^6 | 21.448 → 21.380 | 0.998 (6/11) | 19.941 | 1.075 | 1.067 (0/11) | loss |
| Remove | 10^5 | 2.000 → 1.426 | **0.712 (11/11)** | 1.374 | 1.458 | 1.038 (0/11) | tie (was a 1.46 loss) |
| Remove | 10^6 | 27.718 → 27.501 | 0.997 (6/11) | 24.175 | 1.149 | 1.142 (0/11) | loss |
| Reserved insert | 10^5 | 0.372 → 0.384 | 1.027 (2/11) | 0.315 | 1.185 | 1.221 (0/11) | loss |
| Reserved insert | 10^6 | 4.238 → 4.177 | 1.007 (5/11) | 3.913 | 1.078 | 1.070 (0/11) | loss |
| Byte keys | 10^5 | 4.049 → 4.383 | 0.976 (7/11) | 3.282 | 1.260 | 1.296 (0/11) | loss |
| Byte keys | 10^6 | 120.700 → 118.618 | 0.983 (6/11) | 76.756 | 1.573 | 1.587 (0/11) | loss |
| Iterate | 10^5 | 1.503 → 1.671 | 1.126 (0/11), placement | 2.234 | 0.672 | 0.752 (11/11) | **win** |
| Iterate | 10^6 | 31.300 → 31.047 | 0.994 (6/11) | 34.582 | 0.897 | 0.896 (11/11) | **win** |

Every row but removal at 10^5 runs code identical to before. Iterate at 10^5 (1.126)
is placement: `_iterate` moved because `erase` shrank, and with both binaries built with
`-falign-functions=64` the same C ties (iterate 0.999 at 10^5 (7/11) and at 10^6, insert
1.003 and 1.000; the aligned after-build against the default before-build: iterate 0.963,
10/11). Byte keys at 10^5 are bimodal in this run: the medians move the other way from
the paired ratio. Removal at 10^5 goes from a 1.46 loss to a tie at the edge, and SipHash
removal at 10^5 was 0.80× (9 rounds, the task branch).

Tried and rejected (paired runs on the task branch): swapping heap entries in `rebuild`
(`swapWith`, as the sorts do) instead of share-and-drop, byte keys 1.071 at 10^5 (3/9)
and 1.009 at 10^6; branch-free counters in `insertFree` (a churn workload: remove the
oldest, insert a new key) 1.008 at 10^5 and 1.023 at 10^6; `ctz(m | 1 << 63) >> 3` as a
range hint so clang merges `eraseAt`'s reload of the group word with `findSlot`'s (no merge
in the assembly, one more `orr` per match; not timed). Upper bounds from editing the
generated C, not library changes: without any bounds trap in lookup 0.985 at 10^5 and 0.976
at 10^6; FoldHasher alone, without the hasher's mode branch, 1.004 and 0.985; both 1.011
and 0.978 (all-hit lookups at 10^6: 0.972 and 0.959). The two surviving `ctrl` checks and
the mode branch are worth at most about 4% on lookups; removing the checks needs the two
loads of `ctrl.len` unified in the compiler.

What is left. Lookup and removal at 10^6 are memory stalls, not instructions: a hit costs
36.8 cycles against hashbrown's 20.8 and a miss 15.2 against 10.2, at 48.6 instructions
against 39.1 per hit (per-phase cycles, the fewest of 7 processes). Reserved insertion at
10^5 retires about 110 instructions per insert against 81: the map record is reloaded after
every byte store (the C's `uint8_t *` stores alias everything) and each insert makes two
copy-on-write checks, both compiler- or language-level. Byte keys at 10^6 are at parity
for reserved insertion (220–230 M cycles against 214 M); the gap is growth (407 M
against 282 M cycles): inside `rebuild` about 6 ms fills the new table, 35 ms moves the
entries and 6 ms drops the old table, and with every reference count removed from the C the
move still took about 35 ms (about 23 ms without the key dereference), so rehashing heap
keys and the mandated fill and drop of heap slots cost it, not reference counts.

Outside `lib/std` (not investigated further): with `REPS=3`, reserved insertion of 10^6
`Bytes` keys takes 40 ms on the first repetition and about 115 ms on each later one
(hashbrown: 42 and 32 ms). A likely cause is that `runtime/clever_heap.h` puts freed slab
blocks on a LIFO list in table order, so later allocations land on scattered cache lines.
The bench's best-of-N hides it; a program that churns heap keys would pay it.

## 64 KiB chunked slab reuse (`feat/overnight-compiler-speed`, `700ddf29`, 2026-11-23)

**Root cause & fix.** In `runtime/clever_heap.h`, freed `1..512 B` slab blocks previously
went onto a per-class global LIFO list (`clv_slab_free[c]`), so freeing a large batch of
`Bytes` keys and re-allocating pushed pops back in scattered cache-line order across pages.
`700ddf29` partitions each warm slab span into 64 KiB chunks (`CLV_CHUNK_SIZE`, 64-byte
`clv_chunk_t` header at chunk base): `clv_slab_free_block` keeps partial frees on the chunk's
own `free_list` / `clv_slab_partial[c]` and resets completely empty chunks (`ch->used == 0`)
onto `clv_slab_empty[c]` (`bump_off = CLV_CHUNK_HDR`), so subsequent allocations bump sequentially
in L1-friendly address order (`clv_chunk_take`, using `clean_off` to skip zeroing fresh
kernel-zeroed tails).

**Churn & RSS measurements (`REPS=3`, 10^6 16-byte `Bytes` keys, one process, 5 alternating rounds).**
Host: Apple M5 Max, macOS, clang `-std=c11 -O3`, host lock held (`tools/heavy.sh`), load `3.89`:

| Workload | Build | rep 1 | rep 2 | rep 3 | Max RSS | Notes |
|---|---|---:|---:|---:|---:|---|
| Reserved `HashMap<Bytes, U64>` insert (`10^6`) | `main` (`1e23a4d5`) | 40.23 ms | 111.95 ms | 109.53 ms | 96.8 MiB | 2.78× rep2/3 churn slowdown |
| Reserved `HashMap<Bytes, U64>` insert (`10^6`) | `HEAD` (`3da3acc6`) | 50.46 ms | **47.38 ms** | **47.62 ms** | 96.8 MiB | **2.36× faster rep2**, zero RSS growth |
| `bench/hashmap` `bytes` (`10^6`, `2 * 10^6` keys) | `main` (`1e23a4d5`) | 106.88 ms | 190.77 ms | 190.31 ms | 127.2 MiB | 1.78× rep2/3 churn slowdown |
| `bench/hashmap` `bytes` (`10^6`, `2 * 10^6` keys) | `HEAD` (`3da3acc6`) | 121.44 ms | **115.70 ms** | **115.56 ms** | 127.2 MiB | **1.65× faster rep2**, zero RSS growth |

In isolated `/usr/bin/time -l` ablation on `bytes 10^5 × 5`, swapping `700ddf29`'s
`runtime/clever_heap.h` into `main` left instructions essentially unchanged (`364.2M → 363.8M`);
on reserved `10^6 Bytes × 3`, the chunked heap adds `~10` insns/alloc (`981.9M → 1012.9M`)
while Flow/std `Bytes` inlining adds `+18.7` insns/key (`1012.9M → 1069.0M`), explaining why
cold `rep1` is slower (`40.23 → 50.46 ms`) before rep2/rep3 win heavily. `tests/heap/poison/run.sh`,
`tests/heap/reset/run.sh` (plain, ASan+UBSan, wasm, `--heap=host`), and `bench/hashmap` under
ASan+UBSan all pass.

## Compiler Flow/C aliasing & HashMap fast paths (`8af9ca73`, `fee12532`, 2026-11-23)

**Changes.**
1. **`Clever/Backend/C.lean`:** Added `CLV_NOESC` (`__attribute__((noescape))`) on `uint8_t *restrict` pointer parameters via `Validate.keptParams` (`signature`/`declareParam`), `CLV_COLD` on `Heap.reserveFn`, the `({base} + 32u)` `Buf` payload split in `addrExpr`, and `clv_ldptr`/`clv_stptr`, so LLVM/clang keeps `HashMap` header fields in registers across `uint8_t` control-byte stores.
2. **`Clever/Flow/{Lower,Optimize,Validate,Linear}.lean`:** CoW-specialized callee clones (`cowSpecName`/`cowCallTarget`) and extended CoW uniqueness tracking (`cowS`, `cowAddsKeep`, `cowResultEst`), range/shadow forwarding, and translation-validator support verified under `CLEVER_TV=strict`.
3. **`lib/std/{hash,hashmap}.clv`:** Added NEON/SIMD `Vec<U8, 8>` tag matching (`matchTagVec`, tested against `matchByte` via `match_tag_vec_spec`), single-lookup probe/insert/erase structure (`findOrFreeMore`, `insertFree`, `fillEnts`), inline `HashMap.{get,contains,remove,eraseAt}`, and split short `<= 16 B` `hashFoldBytes` / out-of-line `hashFoldBytesLong` + inline `foldHash`/`foldHashKeyed`.

**11-round paired benchmark (`main` `1e23a4d5` vs `HEAD` `3da3acc6` and `hashbrown 0.16`).**
Apple M5 Max, Apple clang `21.0.0 -std=c11 -O3`, `tools/heavy.sh`, load `4.83 → 3.98`,
fresh process per sample (`REPS=5`), alternating & reversing order each round, `best hb` =
faster of `hashbrown` + `foldhash` and `hashbrown` + `FxHash` per round. Checksums agreed on
every row.

| Workload | n | `main` → `HEAD` (ms) | `HEAD` / `main` (won) | best hb (ms) | `main` / hb | `HEAD` / hb (won) | Verdict vs hashbrown |
|---|---:|---:|---:|---:|---:|---:|---|
| Insert | 10^5 | 0.946 → 0.960 | 1.045 (3/11) | 0.989 | 0.944 | 0.966 (9/11) | tie (`< 1.00×`) |
| Insert | 10^6 | 13.040 → 13.701 | 1.039 (0/11) | 14.761 | 0.893 | **0.929 (11/11)** | **win** |
| Lookup | 10^5 | 1.477 → 1.428 | 0.973 (9/11) | 1.443 | 1.012 | 0.992 (7/11) | tie |
| Lookup | 10^6 | 21.563 → 20.662 | **0.962 (9/11)** | 20.056 | 1.072 | **1.030 (2/11)** | **tie** *(was 1.07× loss)* |
| Remove | 10^5 | 1.427 → 1.369 | 0.953 (11/11) | 1.387 | 1.028 | 0.983 (9/11) | tie |
| Remove | 10^6 | 25.006 → 23.442 | **0.934 (11/11)** | 22.244 | 1.116 | **1.039 (2/11)** | **tie** *(was 1.12–1.14× loss)* |
| Iterate | 10^5 | 1.619 → 1.623 | 0.997 (6/11) | 2.244 | 0.720 | **0.727 (11/11)** | **win** |
| Iterate | 10^6 | 30.720 → 31.045 | 1.013 (1/11) | 34.673 | 0.886 | **0.897 (11/11)** | **win** |
| Reserved insert | 10^5 | 0.385 → 0.306 | **0.802 (11/11)** | 0.316 | 1.188 | **0.966 (9/11)** | **tie** *(was 1.19–1.22× loss)* |
| Reserved insert | 10^6 | 3.988 → 3.248 | **0.817 (11/11)** | 3.749 | 1.061 | **0.866 (11/11)** | **win** *(was 1.06–1.07× loss)* |
| Byte keys | 10^5 | 3.697 → 4.134 | 1.100 (0/11) | 3.253 | 1.143 | 1.261 (0/11) | **loss** |
| Byte keys | 10^6 | 106.541 → 114.753 | 1.066 (2/11) | 68.112 | 1.615 | 1.704 (0/11) | **loss** |

All 10 `HashMap<U64, U64>` rows now beat or tie the fastest `hashbrown 0.16` configuration
(`0.727–1.039×`, zero losses; `reserved 10^6` drops from `492.1M` to `348.3M` instructions retired,
`-29.2%`). The honest remaining gap is cold single-run `HashMap<Bytes, U64>` (`1.100×` at `10^5`,
`1.066×` at `10^6` vs `main`, where `bytesLookup` / `Bytes` inlining adds `+16.6M` instructions
on `10^5 × 5`), though repeated `REPS=3` workloads at `10^6` are `1.65–2.36×` faster thanks to the
chunked slab reuse above.
