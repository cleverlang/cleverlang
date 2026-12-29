# Track 3B edit measurements

The page-patch wall times were 10.124 ms for SHA-256, 40.606 ms for nat, and 129.565 ms for cleverc. Both larger cases remain above the requested ranges. On cleverc, the patch and publish stages took 2.429 and 0.803 ms respectively, with a further 4.203 ms for pack, map and image input including the clone. Each case hashed one code page. The compiler fixture still compiled a 779,044-byte slice, including 270 functions. Snapshot and pack validation, reachability, live function declarations, image validation, and cache publication still scale with program size.

## Method

Measured on Darwin arm64 at source revision `8987054d` with the original and rebuilt single-module LLVM compilers. Each build uses a frozen copy of the original sources, a separate cache for each mode and compiler, and `exe --time --jobs 12`. The edit alternates between two versions of a single line. The first build and first edit warm the caches. Each column represents the median wall-clock run of the following five edits. Wall time includes process startup and exit. All timings are in milliseconds. The total row gives the compiler’s own timer. These local baselines differ from the supplied quiet-machine reference. Cache sizes are logical file bytes at the end of each series.

* SHA-256 uses `lib/nat/bench/kernels/sha256.clvr` with a shift of 3 or 4 in `compress`.
* nat uses `lib/nat/src/main.clvr` with the `xcc` return value for equality changed between XC_E and XC_NE in `isel_x64.clvr`.
* cleverc uses `lib/cleverc/src/main.clvr` with the `parseCgu` limit changed between 1000000 and 1000001.

The modes are compact `--dev`, `--dev --page-patch`, and `-O2`. A dash means that the stage was skipped or the compiler did not report it. Timers overlap. Slice times include front-end phases, input_keys and pack_open are part of incr_keys, patch_reloc_sign is part of nat_join, and pages_snap_encode and snap_write are part of incr_save. With more than one job and an available source index, snapshot encoding overlaps backend_wall. In that case pages_snap_encode covers page map publication and any outstanding metadata work. The selective path does its relocation and signing inside nat_join. Its zero nat_link means the full linker was skipped.

Cache directories are independent. Use `cleverc cache-stats DIR` for the logical bytes held by recognized cache files and `cleverc cache-gc DIR --max-mb N` to evict oldest files by modification time until at most N MiB remain. This does not measure APFS shared physical blocks. GC does not traverse subdirectories. Tickets can be absent because these measurements start immediately after writing the source, within the timestamp safety window.

## SHA-256

| Stage or size | Dev before | Dev after | Page before | Page after | O2 before | O2 after |
|---|---:|---:|---:|---:|---:|---:|
| wall | 12.502166 | 9.991916 | 11.864459 | 10.123625 | 11.815750 | 10.107292 |
| load | 0.131000 | 0.128000 | 0.172000 | 0.119000 | 0.131000 | 0.110000 |
| preludes | 2.142000 | 1.717000 | 1.953000 | 1.613000 | 1.942000 | 1.594000 |
| parse+resolve | 0.514000 | 0.456000 | 0.510000 | 0.446000 | 0.511000 | 0.424000 |
| elab | 0.645000 | 0.437000 | 0.376000 | 0.333000 | 0.363000 | 0.319000 |
| core_passes | 0.255000 | 0.172000 | 0.196000 | 0.173000 | 0.182000 | 0.160000 |
| lower | 0.436000 | 0.330000 | 0.373000 | 0.332000 | 0.439000 | 0.380000 |
| flow_opt | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |
| flow_linear | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |
| sched | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |
| legalize | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |
| emit | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |
| snap_open | 0.486000 | 0.434000 | 0.673000 | 0.416000 | 0.515000 | 0.387000 |
| slice_split | 0.063000 | 0.054000 | 0.074000 | 0.054000 | 0.068000 | 0.050000 |
| slice_old | 0.002000 | 0.002000 | 0.002000 | 0.002000 | 0.002000 | 0.003000 |
| slice_new | 3.941000 | 3.064000 | 3.341000 | 2.851000 | 3.375000 | 2.831000 |
| nat_runtime (cached) | 0.308000 | 0.286000 | 0.391000 | 0.308000 | 0.348000 | 0.289000 |
| incr_keys | 0.118000 | 0.107000 | 0.139000 | 0.122000 | 0.103000 | 0.097000 |
| incr_flow | 0.119000 | 0.100000 | 0.116000 | 0.110000 | 0.112000 | 0.102000 |
| nat_build | 0.133000 | 0.116000 | 0.133000 | 0.121000 | 0.445000 | 0.414000 |
| nat_prep | 0.198000 | 0.124000 | 0.196000 | 0.126000 | 0.193000 | 0.124000 |
| nat_opt | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.320000 | 0.287000 |
| nat_inline | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.032000 | 0.027000 |
| nat_codegen | 0.453000 | 0.356000 | 0.393000 | 0.368000 | 0.429000 | 0.396000 |
| nat_join | 0.042000 | 0.010000 | 0.015000 | 0.049000 | 0.012000 | 0.009000 |
| nat_link | 0.452000 | 0.428000 | 0.188000 | 0.000000 | 0.451000 | 0.417000 |
| write | 0.358000 | 0.331000 | 0.407000 | 0.330000 | 0.384000 | 0.347000 |
| incr_save | 0.589000 | 0.366000 | 0.762000 | 0.527000 | 0.423000 | 0.344000 |
| ticket | 0.436000 | 0.314000 | 0.360000 | 0.382000 | 0.340000 | 0.333000 |
| total | 8.105000 | 6.472000 | 7.656000 | 6.447000 | 7.913000 | 6.770000 |
| functions compiled | 3 | 3 | 3 | 3 | 3 | 3 |
| input_keys | — | 0.005000 | — | 0.007000 | — | 0.004000 |
| pack_read_clone | — | 0.066000 | — | 0.414000 | — | 0.060000 |
| backend_wall | — | 1.259000 | — | 0.902000 | — | 1.886000 |
| pack_open | — | 0.020000 | — | 0.021000 | — | 0.015000 |
| patch_reloc_sign | — | 0.000000 | — | 0.042000 | — | 0.000000 |
| pages_snap_encode | — | 0.033000 | — | 0.183000 | — | 0.029000 |
| snap_write | — | 0.157000 | — | 0.160000 | — | 0.155000 |
| pages hashed | — | — | 1 | 1 | — | — |
| snap bytes | 91496 | 91496 | 91496 | 91496 | 93665 | 93665 |
| pack bytes | 10552 | 10568 | 10552 | 10568 | 10164 | 10180 |
| pages bytes | 0 | 0 | 792 | 2384 | 0 | 0 |
| nco bytes | 99088 | 100704 | 99088 | 100704 | 112016 | 114424 |
| img bytes | 700014 | 700014 | 700014 | 700014 | 700014 | 700014 |
| tickets bytes | 0 | 938 | 0 | 0 | 0 | 0 |
| cache bytes | 901150 | 903720 | 901942 | 905166 | 915859 | 918283 |
| executable bytes | 82247 | 82247 | 82727 | 82727 | 98663 | 98663 |

## nat

| Stage or size | Dev before | Dev after | Page before | Page after | O2 before | O2 after |
|---|---:|---:|---:|---:|---:|---:|
| wall | 45.555750 | 42.567709 | 41.133000 | 40.605708 | 52.923625 | 53.637166 |
| load | 0.815000 | 1.148000 | 0.879000 | 0.860000 | 1.038000 | 1.399000 |
| preludes | 1.943000 | 2.331000 | 1.932000 | 2.125000 | 1.973000 | 2.333000 |
| parse+resolve | 7.753000 | 8.589000 | 7.392000 | 8.557000 | 7.161000 | 9.011000 |
| elab | 3.999000 | 4.237000 | 3.783000 | 4.598000 | 3.619000 | 3.944000 |
| core_passes | 2.624000 | 2.456000 | 2.385000 | 2.554000 | 2.172000 | 2.669000 |
| lower | 2.346000 | 2.346000 | 1.906000 | 2.488000 | 2.138000 | 2.782000 |
| flow_opt | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |
| flow_linear | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |
| sched | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |
| legalize | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |
| emit | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |
| snap_open | 2.527000 | 1.745000 | 2.338000 | 1.960000 | 2.426000 | 1.777000 |
| slice_split | 1.367000 | 1.286000 | 1.342000 | 1.181000 | 1.263000 | 1.810000 |
| slice_old | 0.038000 | 0.042000 | 0.034000 | 0.043000 | 0.034000 | 0.076000 |
| slice_new | 17.353000 | 18.731000 | 16.110000 | 19.252000 | 15.850000 | 18.946000 |
| nat_runtime (cached) | 0.453000 | 0.304000 | 0.301000 | 0.403000 | 0.300000 | 0.320000 |
| incr_keys | 2.480000 | 1.685000 | 1.924000 | 1.887000 | 2.332000 | 1.986000 |
| incr_flow | 1.038000 | 1.093000 | 0.981000 | 0.971000 | 1.153000 | 1.155000 |
| nat_build | 0.443000 | 0.501000 | 0.466000 | 0.475000 | 0.819000 | 1.044000 |
| nat_prep | 1.329000 | 0.922000 | 1.349000 | 0.759000 | 1.421000 | 0.786000 |
| nat_opt | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.954000 | 1.054000 |
| nat_inline | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.460000 | 0.526000 |
| nat_codegen | 0.183000 | 0.206000 | 0.178000 | 0.188000 | 1.427000 | 1.690000 |
| nat_join | 1.029000 | 0.705000 | 1.268000 | 0.759000 | 1.746000 | 1.233000 |
| nat_link | 4.042000 | 4.691000 | 1.087000 | 0.000000 | 7.475000 | 8.791000 |
| write | 0.562000 | 0.673000 | 0.888000 | 0.677000 | 0.724000 | 1.228000 |
| incr_save | 2.928000 | 1.584000 | 3.049000 | 2.106000 | 4.429000 | 1.760000 |
| ticket | 3.081000 | — | 3.397000 | — | 2.861000 | — |
| total | 41.113000 | 37.597000 | 37.002000 | 35.154000 | 48.169000 | 48.362000 |
| functions compiled | 3 | 3 | 3 | 3 | 4 | 4 |
| input_keys | — | 0.433000 | — | 0.585000 | — | 0.418000 |
| pack_read_clone | — | 0.402000 | — | 1.232000 | — | 0.588000 |
| backend_wall | — | 9.950000 | — | 5.112000 | — | 18.687000 |
| pack_open | — | 0.449000 | — | 0.458000 | — | 0.591000 |
| patch_reloc_sign | — | 0.000000 | — | 0.288000 | — | 0.000000 |
| pages_snap_encode | — | 0.001000 | — | 0.391000 | — | 0.000000 |
| snap_write | — | 0.856000 | — | 0.923000 | — | 0.801000 |
| pages hashed | — | — | 1 | 1 | — | — |
| snap bytes | 5337413 | 5337413 | 5337413 | 5337413 | 5496032 | 5496032 |
| pack bytes | 2186140 | 2186156 | 2186140 | 2186156 | 3931132 | 3931148 |
| pages bytes | 0 | 0 | 24936 | 15776 | 0 | 0 |
| nco bytes | 99088 | 100704 | 99088 | 100704 | 112016 | 114424 |
| img bytes | 700014 | 700014 | 700014 | 700014 | 700014 | 700014 |
| tickets bytes | 0 | 0 | 0 | 0 | 0 | 0 |
| cache bytes | 8322655 | 8324287 | 8347591 | 8340063 | 10239194 | 10241618 |
| executable bytes | 1280615 | 1280615 | 1469735 | 1469735 | 2413319 | 2413319 |

## cleverc

| Stage or size | Dev before | Dev after | Page before | Page after | O2 before | O2 after |
|---|---:|---:|---:|---:|---:|---:|
| wall | 191.561750 | 158.643125 | 183.008167 | 129.564875 | 276.565875 | 218.569917 |
| load | 3.822000 | 4.183000 | 3.831000 | 3.912000 | 4.259000 | 3.891000 |
| preludes | 2.780000 | 2.959000 | 2.795000 | 2.949000 | 2.829000 | 3.039000 |
| parse+resolve | 25.637000 | 25.010000 | 25.588000 | 25.972000 | 26.304000 | 24.906000 |
| elab | 8.383000 | 8.430000 | 8.181000 | 8.638000 | 8.669000 | 8.636000 |
| core_passes | 5.189000 | 5.900000 | 5.164000 | 4.976000 | 5.077000 | 5.197000 |
| lower | 4.985000 | 4.954000 | 5.164000 | 5.221000 | 6.170000 | 5.896000 |
| flow_opt | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |
| flow_linear | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |
| sched | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |
| legalize | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |
| emit | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |
| snap_open | 12.177000 | 8.403000 | 12.519000 | 8.226000 | 13.547000 | 7.845000 |
| slice_split | 6.801000 | 6.185000 | 6.822000 | 6.452000 | 6.756000 | 6.144000 |
| slice_old | 0.062000 | 0.072000 | 0.060000 | 0.071000 | 0.069000 | 0.067000 |
| slice_new | 40.504000 | 41.341000 | 40.366000 | 41.598000 | 42.578000 | 41.806000 |
| nat_runtime (cached) | 0.316000 | 0.297000 | 0.272000 | 0.322000 | 0.291000 | 0.293000 |
| incr_keys | 17.285000 | 16.127000 | 17.386000 | 16.981000 | 25.117000 | 18.649000 |
| incr_flow | 9.261000 | 8.902000 | 9.725000 | 8.887000 | 9.807000 | 8.460000 |
| nat_build | 3.831000 | 3.348000 | 3.790000 | 3.506000 | 4.224000 | 3.765000 |
| nat_prep | 9.885000 | 4.938000 | 9.894000 | 5.348000 | 10.838000 | 4.841000 |
| nat_opt | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 1.123000 | 0.901000 |
| nat_inline | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 4.904000 | 4.071000 |
| nat_codegen | 0.407000 | 0.398000 | 0.389000 | 0.373000 | 0.814000 | 0.764000 |
| nat_join | 8.886000 | 6.077000 | 11.824000 | 5.505000 | 19.817000 | 11.171000 |
| nat_link | 31.259000 | 31.469000 | 8.750000 | 0.000000 | 82.893000 | 75.935000 |
| write | 1.530000 | 1.753000 | 4.485000 | 0.803000 | 2.793000 | 2.747000 |
| incr_save | 19.003000 | 6.445000 | 22.958000 | 6.645000 | 16.966000 | 6.856000 |
| ticket | 14.076000 | — | 15.827000 | — | 14.839000 | — |
| total | 185.619000 | 152.294000 | 177.093000 | 122.528000 | 270.354000 | 212.342000 |
| functions compiled | 3 | 3 | 3 | 3 | 3 | 3 |
| input_keys | — | 3.744000 | — | 4.031000 | — | 3.395000 |
| pack_read_clone | — | 1.687000 | — | 4.203000 | — | 3.793000 |
| backend_wall | — | 72.371000 | — | 40.722000 | — | 129.348000 |
| pack_open | — | 4.049000 | — | 4.150000 | — | 5.498000 |
| patch_reloc_sign | — | 0.000000 | — | 2.429000 | — | 0.000000 |
| pages_snap_encode | — | 0.001000 | — | 0.302000 | — | 0.001000 |
| snap_write | — | 4.059000 | — | 4.089000 | — | 3.111000 |
| pages hashed | — | — | 1 | 1 | — | — |
| snap bytes | 33199537 | 33199537 | 33199537 | 33199537 | 35827325 | 35827325 |
| pack bytes | 18114236 | 18114252 | 18114236 | 18114252 | 41561900 | 41561916 |
| pages bytes | 0 | 0 | 175864 | 90416 | 0 | 0 |
| nco bytes | 99088 | 100704 | 99088 | 100704 | 112016 | 114424 |
| img bytes | 728776 | 728776 | 728776 | 728776 | 728776 | 728776 |
| tickets bytes | 0 | 0 | 0 | 0 | 0 | 0 |
| cache bytes | 52141637 | 52143269 | 52317501 | 52233685 | 78230017 | 78232441 |
| executable bytes | 9931847 | 9931847 | 11310887 | 11310887 | 25034567 | 25034567 |

## Verification

The incremental suite printed 362 passing cases, including 31 page builds. Each page build ran strict codesign verification and compared execution with a clean build. The suite checked code hashes independently, old inode contents, BRK padding, overflow growth and retirement, compaction, invalid cache files, an invalid output image, multiple edits and a changed literal. The fold suite printed 109 passes, the programs suite passed 32 of 32 checks and the tickets suite printed 42 passes.

A native compiler built by the LLVM compiler also produced a strictly signed SHA-256 edit with cloning. A compatibility build using the earlier cleverlibc, which rejects clone mode, produced a byte-identical signed edit through the copy path. All nine final benchmark executables passed strict codesign verification.
