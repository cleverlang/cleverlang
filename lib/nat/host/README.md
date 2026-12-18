# NatIR ARM64 host

The CLI build in the paired Clever tree runs `tools/build-natir-jit.sh`.
To build a standalone host on Darwin or Linux ARM64 from this root, set
`CLEVER` to the path of the Lean compiler and run the following commands.

```sh
sh scripts/jit-source.sh
xxd -i -n runtime rt/natrt.clvr > out/jit/runtime.inc
clang -std=gnu11 -O3 -ffp-contract=off -pthread -Iout/jit host/*.c -o out/natir-jit
out/natir-jit tests/bridge/globals.natir
```

Only run trusted code. The process shares the caller's privileges. The
library build substitutes an exported entry for the CLI in a temporary
package, sharing the frontend, optimizer, instruction selector, allocator
and AArch64 relocation code. The compiler knows the final virtual addresses
as integers. It patches branches, ADRP pairs and three host veneers in a
staging buffer. Code and literals share a mapping. Mutable globals live
in a separate non-executable reservation. Darwin uses MAP_JIT and toggles
thread write protection only during installation. Linux changes RW to RX.
Both paths invalidate the instruction cache before entry.

Runtime I/O and argument handling use normal NatIR functions. Host symbols
for exit, heap mapping and unmapping delimit each invocation. A trap prints
its usual message and returns status 3 through the exit boundary. The
runner reclaims live mappings after both normal and non-local returns.
The compiler library is single-threaded. The code/pool and writable image
each have a 64 MiB limit, independent of the program heap.

For optimizer diagnostics, use `compile-ir FILE -o OUT --verify --stats --opt`.
The two bridge fixtures `literal_tables` and `recurrence` exercise the pooled
table, escaping writable table, zero-trip seed and unsigned min recurrence.
On ARM64 the latter should report one forwarded load and one reassociated
chain. Mask bit 4096 controls the ARM64 recurrence pass.
