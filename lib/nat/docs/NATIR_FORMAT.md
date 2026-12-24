# NatIR text format (`.natir`) and the clever-nat runtime ABI

This is the contract between a NatIR producer (Track B: `cleverc --backend=nat`) and the
clever-nat backend. `clever-nat compile-ir` accepts exactly this grammar; `clever-nat emit-ir`
writes it. When this document and the parser (`src/ir_text.clvr`) disagree, that is a bug in one
of them.

```sh
bin/clever-nat compile-ir IN.natir -o OUT [--target darwin-arm64|linux-arm64|linux-x86_64] [-O0|-O1|-O2] [--stats] [--long-branches]
bin/clever-nat emit-ir F.clvr [-o OUT.natir] [--harness] [--target darwin-arm64|linux-arm64|linux-x86_64]   # stdout without -o
```

- `compile-ir` first lowers the runtime `rt/natrt.clvr` into the module. Then it parses the
  text and links it against the runtime by name. It optimizes the whole module and writes a
  signed Mach-O (`darwin-arm64`, also `a64`, the default) or a static ELF64
  (`linux-arm64` or `linux-x86_64`, also `x64` for the latter).
- `emit-ir` writes the frontend's NatIR before optimization, in pre-SSA form with `var`,
  `vget` and `vset`. It leaves out the runtime's own `__rt_*` functions and prints only their
  declarations. Feeding its output to `compile-ir` gives the same program
  (`scripts/roundtrip_ir.sh`, `scripts/run_cases.py --via-ir`).

## 1. Lexical structure

- **One instruction per line.** Inside a function body, the end of a line ends an instruction.
  Elsewhere, newlines are whitespace.
- `;` starts a comment that runs to the end of the line. It is allowed everywhere except inside
  `"..."`.
- **Numbers:** decimal or `0x` hex. `_` is allowed as a digit separator. A leading `-` means
  two's complement in 64 bits. Floating-point constants are written as their IEEE bit pattern:
  `#0x3FF0000000000000` is `1.0`.
- **Names:**

  | name | form | scope |
  |---|---|---|
  | value | `%N` (decimal) | per function |
  | block | `bN` | per function |
  | function | `@name` (characters `[A-Za-z0-9_.$]`) | module |
  | global, slot, variable | `#N` | global: module; slot and variable: per function |

- **Forward references.** Values and blocks can be used before the line that defines them, as
  phis and loops need. Functions and globals can be used before their declaration, because the
  parser makes two passes.

## 2. Types

| type | meaning |
|---|---|
| `i1` | Bool (0 / 1) |
| `i8 i16 i32 i64` | integers; signedness is in the operation (`sdiv`, `ashr`, `icmp slt`) |
| `f32 f64` | IEEE-754 binary32 / binary64 |
| `v16i8 v8i16 v4i32 v2i64 v4f32 v2f64` | 128-bit vectors |
| `ptr` | an alias of `i64`, accepted on input |
| `void` | no value (function results only) |

- Pointers are `i64`.
- Integer arithmetic wraps modulo 2^N.
- A value narrower than 64 bits is kept zero-extended in its register.
- **Shift amounts must be less than the width.** `shl` / `lshr` / `ashr` of an `iN` by `N` or
  more give an unspecified value (the constant folder and the two targets disagree). Rotates
  take the amount modulo `N`. A producer that cannot prove the bound must check it, as
  CleverLang does with `trapif #3`.
- `udiv` / `urem` / `sdiv` / `srem` by zero, and `sdiv` / `srem` of the most negative value by
  -1, are unspecified (x86-64 faults); check with `trapif #2` / `#1`.

## 3. Module grammar

```
module   := (global | fundecl | fundef)*
global   := 'global' ['mut'] '#'G ['mut'] ['align' A] init
init     := 'hex' '"' (hexbyte | ' ' | '_')* '"'
          | 'str' '"' chars-with-escapes '"'        ; \n \t \r \0 \\ \" \xNN, no NUL added
          | 'zero' N
fundecl  := 'fun' '@'name '(' [type (',' type)*] ')' ':' rettype attr*
fundef   := fundecl '{' NL (slot | var)* block+ '}'
rettype  := type | '(' type (',' type)* ')'         ; several results: see 5.3
attr     := 'noinline' | 'alloc' | 'mayalias' | 'export'
slot     := 'slot' '#'S 'size' N ['align' A]          ; S = 0, 1, 2, .. in order
var      := 'var' '#'V type                           ; V = 0, 1, 2, .. in order
block    := 'b'N ':' NL (inst NL)*                     ; the first block is the entry
```

### Globals

- `G` is any number, unique in the module. `A` is a power of two up to 4096; the default is 16.
- **Read-only globals** (no `mut`) go to `__TEXT,__const` / `.rodata`.
- **Writable globals** (`global mut`) go to the writable data segment (`__DATA,__data` / `.data`):
  - an initialized one (`hex` / `str`) takes its bytes from the file;
  - `mut ... zero N` costs no file bytes: it lies in the segment's zero-filled tail (Mach-O
    `vmsize > filesize`, ELF `p_memsz > p_filesz`). An 8 MiB table is tested.

### Functions

- **A declaration without a body** names a function that some other place defines: the text
  later on, or the runtime. Every declaration of a name must give the same signature as the
  definition, including the runtime's.
- **Defining a function the runtime already defines** is an error. Runtime functions are linked
  automatically.
- **Attributes:**

  | attribute | effect |
  |---|---|
  | `noinline` | never inlined |
  | `alloc` | the result is a fresh object that aliases nothing (allocator-like) |
  | `mayalias` | the conservative alias model applies (section 7) |
  | `export` | kept and marked as exported |

### The entry point

Linux images have two PT_LOAD segments, RX and RW. The ARM64 entry reads argc
from the initial stack, passes SP + 8 as argv, calls `__nat_start` and issues
`exit_group` with its result. Linux returns negative errno directly. The runtime
maps path operations to the *at calls, fork to clone with SIGCHLD and poll to
ppoll with a timespec on ARM64.

The process entry is `@__nat_start(i64 argc, i64 argv): i64`, and its result is the exit code.
If the text does not define it, `compile-ir` synthesizes one when there is a `@main`.
`@main` may take no parameters or `(i64 argc, i64 argv)`, and may return `void` or an integer.
The synthesized entry calls `@__rt_init(argc, argv)`, then `@main`, then exits with `main`'s
result (0 for `void`).

A text that defines its own `@__nat_start` should call `@__rt_init(%argc, %argv)` first.
Without that call, `__rt_argc`, `__rt_argv` and `__rt_getenv` return 0.

## 4. Instructions

```
inst := ['%'N '=' ] op [type] operands
```

- An instruction that produces a value is written `%N = op type ...`.
- `store`, `vset`, `br`, `cbr`, `ret`, `trap`, `trapif`, `fence` and `atst` produce no value and
  take no type (`atst` stores at its value's type).
- `call`, `calli` and `syscall` take a type when they produce a value. A call of a `void`
  function is written `call @f %a` with no type.
- Operands are comma-separated; `#n` is an immediate.

| operation | syntax | meaning |
|---|---|---|
| constant | `%v = const T #imm` | `imm` (floats: IEEE bits) |
| parameter | `%v = param T #k` | parameter `k` (type must match the signature) |
| integer | `%v = add T %a, %b` (also `sub mul udiv sdiv urem srem and or xor shl lshr ashr rotl rotr umulh smulh umin umax`) | lane-wise on vectors where meaningful |
| unary | `%v = clz T %a` (also `ctz popcnt bswap fneg fsqrt fabs copy`) | |
| carry | `%v = adc T %a, %b, %c` / `adco` / `sbc` / `sbco` | low word / carry (borrow) out of `a ± b ± c`, `c` in {0, 1} |
| compare | `%v = icmp i1 CC %a, %b`, `fcmp` | `CC`: `eq ne ult ule ugt uge slt sle sgt sge` (fcmp: ordered compares; `ne` is true on NaN) |
| select | `%v = select T %c, %a, %b` | `c ? a : b` |
| conversion | `%v = zext T %a` (also `sext trunc fpext fptrunc uitofp sitofp fptoui fptosi bitcast`) | the source type is the operand's |
| float | `%v = fadd T %a, %b` (also `fsub fmul fdiv fmin fmax`), `%v = fma T %a, %b, %c` | `fma` = `a*b+c`, one rounding; nothing is contracted implicitly |
| load | `%v = load T [#off] %addr` | `T` at `addr + off` |
| store | `store [#off] %val, %addr` | |
| addresses | `%v = gaddr i64 #G`, `%v = slotaddr i64 #S`, `%v = faddr i64 @f` | global, stack slot, function |
| variables | `%v = vget T #V`, `vset #V %val` | pre-SSA locals (mem2reg turns them into SSA) |
| call | `[%v =] call [T] @f %a, %b, ..` | `T` must equal `@f`'s result type and the argument count must match |
| indirect call | `[%v =] calli [T] %fn, %a, %b, ..` | `fn` = an address from `faddr` (or any code address of a function with this convention) |
| more results | `%v = res2 T #k %call` | result register `k` of the call's class (section 5.3) |
| system call | `[%v =] syscall [T] #n %a, ..` | raw: Darwin `svc #0x80`, `x16 = n`; Linux ARM64 `svc #0`, `x8 = n`, Linux x86-64 `syscall`, `rax = n`; ≤ 6 arguments; errors come back as `-errno` on both systems |
| control | `br bN`, `cbr %c, bT, bF`, `ret`, `ret %a`, `ret %a, %b, ..` | each block ends with exactly one of `br cbr ret trap` |
| traps | `trap #code`, `trapif #code %c` | prints `trap: <reason>` and exits with status 3. Codes: 1 overflow, 2 division by zero, 3 shift amount, 4 index out of bounds, 5 unreachable, 6 unwrap, 8 precondition, 9 loop measure, 10 out of memory, 11 overlapping borrows, 12 recursion measure, 13 deadlock, 14 invalid boundary value, 15 stack overflow |
| atomics | `%v = atadd T %addr, %x` (also `atsub atand ator atxor atxchg`), `%v = atcas T %addr, %expected, %desired`, `%v = atld T %addr`, `atst %addr, %x`, `fence` | sequentially consistent; `T` (for `atst`, the type of `x`) is `i8 i16 i32 i64`; read-modify-writes and `atcas` yield the old value (zero-extended), `atst` yields nothing. ARM64: LSE `LDADDAL{B,H,}` `LDCLRAL` `LDSETAL` `LDEORAL` `SWPAL` `CASAL{B,H,}`, `LDAR` / `STLR`, `DMB ISH`; x86-64: `LOCK XADD`, `XCHG`, `LOCK CMPXCHG` (a loop for `and or xor`), `MFENCE`, a plain load for `atld` and `XCHG` for `atst`. Section 7.1 gives their order |
| phi | `%v = phi T [bA: %x], [bB: %y]` | one entry per predecessor edge; phis come first in a block |
| vector | `%v = splat V %scalar`, `%v = extract T #lane %vec`, `%v = insert V #lane %vec, %x`, `%v = redadd T %vec`, `%v = redxor T %vec` | |
| SIMD compare | `%v = vcmpeq V %a, %b`, `vcmgt` (signed `>`), `vcmhi` (unsigned `>`) | all-ones or 0 per lane (integer lanes) |
| bit select | `%v = vbsl V %mask, %a, %b` | `(mask & a) \| (~mask & b)` |
| table lookup | `%v = vtbl1 v16i8 %table, %idx` | lane k = `table[idx[k]]`, or 0 when `idx[k] >= 16` (NEON `tbl`; on x86-64 `pshufb` after a saturating `+0x70`) |
| lane mask | `%v = vbitmask i64 %vec` | bit k = the top bit of lane k (`pmovmskb` / `movmskps` / `movmskpd`; on AArch64 `ushr` and one multiply per half) |

The parser checks the following and reports the first failure as `natir:LINE: message`:

- values are defined once, and every used value or block is defined;
- every block is terminated, and phis are well placed (their incoming blocks are exactly the
  predecessors);
- `param` indices and types match the signature;
- `call` result types and argument counts match the callee, and `faddr` is `i64`;
- slots and variables are numbered in order;
- the entry block holds the parameters (the parser moves them there, in index order);
- functions that are used but never defined are reported;
- atomics have their operand count (`atld` 1, `atcas` 3, the others 2) and an `i8`..`i64` type.

## 5. Calling convention (internal to clever-nat; direct and indirect calls are the same)

### 5.1 Arguments

Arguments are assigned in order. Integer arguments (`i1`..`i64`) take the next free general
register; float and vector arguments take the next free vector register. Once a class runs out,
its arguments go to the stack.

| | integer registers | float / vector registers |
|---|---|---|
| AArch64 | `x0..x7` | `v0..v7` |
| x86-64 | `rdi rsi rdx rcx r8 r9 r10 r11` | `xmm0..xmm7` |

**Stack arguments**, of either class:

- They occupy the caller's outgoing area in argument order: 8 bytes per scalar, and 16 bytes,
  16-aligned, per vector. The area is a multiple of 16 bytes.
- The caller stores them at `[sp + off]` (`[rsp + off]` on x86-64) just before the call.
- The callee reads them at `[x29 + 16 + off]` (`[rbp + 16 + off]`).
- Tested: 12 integers, 20 mixed floats and integers plus two `i32`s, 10 vectors, and a
  14-argument function that makes a 12-argument call itself. All of them are tested direct and
  through `calli`.

### 5.2 Registers

| | callee-saved | caller-saved |
|---|---|---|
| AArch64 | `x19..x28`, `v8..v15` | everything else |
| x86-64 | `rbx`, `r12..r15` | everything else |

- AArch64 keeps `x16`/`x17` as scratch, `x18` is reserved, and `x29`/`x30` are the frame
  pointer and link register.
- The stack is 16-byte aligned at every call.

### 5.3 Results

- A function's results are listed by `ret %a, %b, ..`. Each result goes to the next register of
  its class:

  | | integer results | float / vector results |
  |---|---|---|
  | AArch64 | `x0..x15` | `v0..v15` |
  | x86-64 | `rax rdx rcx rsi rdi r8 r9 r10 r11` | `xmm0..xmm7` |

- The call instruction's own value is result 0. `res2 T #k %call` reads result register `k` of
  `T`'s class, so in `ret %i0, %f0, %i1` the result `%i1` is `res2 i64 #1`.
- A multi-result signature may be written `: (i64, i64, f64)`; only the first type is recorded
  as the function's type.

### 5.4 Frames

- Frames of up to and beyond 1 MiB are supported. Large offsets are materialized into
  `x17` / disp32.
- Functions with stack parameters always get a frame pointer.
- AArch64 conditional branches (±1 MiB) are relaxed automatically to `b.!cc +8; b target` when
  a function grows past their range.
- `--long-branches` forces that relaxed form everywhere, so it can be tested.
- Calls are `bl` / `call rel32` (±128 MiB / ±2 GiB).
- Addresses use `adrp+add` / `lea [rip]`.
- A generated 1,000-function image with 1.2 MB of `__text` is tested.

## 6. The runtime ABI (`rt/natrt.clvr`, linked into every program)

All runtime functions are ordinary NatIR functions, called with `call`.

- **Argument and result types.** `U64` is `i64`, `I64` is `i64`, `Bool` is `i1`, and `F64` is
  `f64`.
- **Errors.** System-call wrappers return a value `>= 0`, or `-errno` as a `U64`. A result is
  an error exactly when `__rt_is_err(r)`, that is when `r >= 2^64 - 4095`.
- **Paths and strings** are `(pointer, length)` pairs. They need no NUL terminator; the runtime
  copies them.
- **Open flags use the Linux values on both systems:**

  | flag | value |
  |---|---|
  | `O_RDONLY` | 0 |
  | `O_WRONLY` | 1 |
  | `O_RDWR` | 2 |
  | `O_CREAT` | 0x40 |
  | `O_EXCL` | 0x80 |
  | `O_TRUNC` | 0x200 |
  | `O_APPEND` | 0x400 |

### Memory

Blocks are 64-byte aligned.

- **Blocks up to 64 MiB** come from 32 size classes, each with its own free list, carved from
  64 MiB arenas. The classes are 64 B to 1 KiB in steps of 64, then powers of two up to 64 MiB.
- **Blocks of 128 KiB and more** also get a cache colour: their start is offset within the
  page, so that big arrays used together do not collide in the cache.
- **Larger blocks** (over 64 MiB) are mapped directly with `mmap` and returned with `munmap`.
- **Freed memory is reused.** A 1,000,000-iteration alloc/free stress test keeps peak RSS at
  about 3.5 MB.

| function | |
|---|---|
| `__rt_alloc(i64 n): i64` | `n` bytes, **not** zeroed |
| `__rt_calloc(i64 n): i64` | zeroed |
| `__rt_free(i64 p, i64 n)` | `n` = the size it was allocated with (sized free; `p = 0` is a no-op) |
| `__rt_realloc(i64 p, i64 old, i64 n): i64` | contents kept up to `min(old, n)`; same block when the size class is unchanged |
| `__rt_heap_used(): i64`, `__rt_heap_peak(): i64` | live / peak bytes (class sizes) |
| `__rt_heap_limit(i64 n)` | 0 = unlimited; exceeding it traps with code 10 `trap: out of memory` |
| `__rt_memcpy(d, s, n): i64`, `__rt_memmove(d, s, n): i64`, `__rt_memset(d, byte, n): i64` | return `d` |
| `__rt_memcmp(a, b, n): i64` | -1 / 0 / 1 (unsigned bytes) |

### Flow producers

A Flow module calls `__rt_flow_init(heapLimit)` once at entry. Its heap ABI is
`__rt_flow_alloc(size)`, `__rt_flow_resize(ptr, size)` and `__rt_flow_free(ptr)`.
The allocation charge is the payload rounded up to 16 plus 16. Resizing first
charges the new block while the old block is live. `__rt_flow_enter(): i32`
opens a nested arena and `__rt_flow_exit(depth)` releases its entire list.
A block resized in a nested scope stays in its original arena.

Flow handles point at a reference count followed by length, capacity, a reserved
word and inline elements at byte 32. Flow itself implements copy-on-write.
The standalone frontend uses the separate header below.

### Buffers

A buffer is the frontend's `Buf<T>` / `Bytes`, identified by its header `h`.

- **Header layout:**

  | offset | field |
  |---|---|
  | 0 | data pointer |
  | 8 | length |
  | 16 | capacity (bit 63 set: the data has its own allocator block) |
  | 24 | reference count |
  | 32 | header bytes |

- `__rt_buf_new` makes a 64-byte header with the first elements inline at `h + 64`.
- Literal headers that the frontend builds on the stack are 24 bytes long. Only `__rt_buf_push`
  may touch them; it never frees data it does not own.

| function | |
|---|---|
| `__rt_buf_new(i64 n, i64 esz): i64` | `n` zeroed elements of `esz` bytes |
| `__rt_buf_push(i64 h, i64 esz): i64` | the address of a new last element (grows ×2 and frees the old block) |
| `__rt_buf_free(h, esz)` | |
| `__rt_buf_clone(h, esz): i64` | |
| `__rt_buf_append(h, src, n, esz)` | |
| `__rt_buf_resize(h, n, esz, fill)` | |
| `__rt_buf_retain(h)` | |
| `__rt_buf_release(h, esz): i64` | 1 when freed |
| `__rt_buf_cow(h, esz): i64` | `h` when it is the only reference, else a private copy (one reference less on `h`) |

### Reference-counted blocks

The payload is preceded by a 64-byte header holding the count and the size.

| function | |
|---|---|
| `__rt_rc_alloc(i64 n): i64` | count 1, zeroed |
| `__rt_rc_inc(p)` | |
| `__rt_rc_dec(p): i64` | 1 when freed |
| `__rt_rc_count(p): i64` | |

### Process

| function | |
|---|---|
| `__rt_init(i64 argc, i64 argv)` | called by the entry |
| `__rt_argc(): i64` | |
| `__rt_argv(i64 i): i64` | NUL-terminated, 0 when out of range |
| `__rt_envp(): i64` | |
| `__rt_getenv(name, n): i64` | value C string or 0 |
| `__rt_getcwd(p, cap): i64` | length |
| `__rt_getpid(): i64` | |
| `__rt_system(cmd, n): i64` | `/bin/sh -c`, via fork + execve + wait4: exit status, `128 + signal`, or `-errno` |
| `__rt_exit(i64 code)` | |
| `__rt_maxrss(): i64` | bytes |
| `__rt_cstrlen(s): i64` | |

### Files

| function | |
|---|---|
| `__rt_open(path, plen, flags, mode): i64` | fd |
| `__rt_close(fd)` | |
| `__rt_read(fd, p, n)` | one read; restarts on EINTR |
| `__rt_read_full(fd, p, n)` | |
| `__rt_write(fd, p, n)` | writes everything; the count |
| `__rt_lseek(fd, off, whence)` | |
| `__rt_fstat_size(fd)` | |
| `__rt_unlink(path, plen)` | |
| `__rt_rename(a, alen, b, blen)` | |
| `__rt_mkdir(path, plen, mode)` | |
| `__rt_rmdir(path, plen)` | |
| `__rt_fsync(fd)` | |
| `__rt_ftruncate(fd, n)` | |
| `__rt_mmap_file(fd, n)` | read-only, private |
| `__rt_munmap(p, n)` | |
| `__rt_exists(path, plen)` | 1 / 0 |
| `__rt_read_file(path, plen)` | a new byte buffer header, or `-errno` |
| `__rt_write_file(path, plen, p, n)` | create / truncate with mode 0644 |

### Time and entropy

| function | |
|---|---|
| `__rt_clock_mono_ns(): i64` | AArch64: `CNTVCT_EL0` / `CNTFRQ_EL0`; Linux: `clock_gettime(CLOCK_MONOTONIC)` |
| `__rt_clock_wall_ns(): i64` | `gettimeofday` / `clock_gettime(CLOCK_REALTIME)` |
| `__rt_getrandom(p, n): i64` | `getentropy` in 256-byte chunks / `getrandom` |

### Network (IPv4 TCP)

`ip` is a host-order `u32` such as `0x7F000001`.

| function | |
|---|---|
| `__rt_tcp_socket(): i64` | |
| `__rt_socket(domain, type, proto)` | |
| `__rt_set_reuseaddr(fd)` | |
| `__rt_setsockopt(fd, level, name, p, n)` | |
| `__rt_sockaddr_in(sa, ip, port)` | 16 bytes, OS-specific layout |
| `__rt_bind_inet(fd, ip, port)`, `__rt_bind(fd, sa, len)` | |
| `__rt_connect_inet(fd, ip, port)`, `__rt_connect(fd, sa, len)` | |
| `__rt_listen(fd, backlog)` | |
| `__rt_accept(fd)` | |
| `__rt_local_port(fd)` | |
| `__rt_send(fd, p, n)` | |
| `__rt_recv(fd, p, n)` | 0 at end of stream |
| `__rt_shutdown(fd, how)` | |
| `__rt_poll(fds, nfds, timeout_ms)` | `struct pollfd {i32 fd; i16 events; i16 revents}` |
| `__rt_poll1(fd, events, timeout_ms)` | the `revents`, 0 on timeout. Events: `POLLIN` 1, `POLLOUT` 4, `POLLERR` 8, `POLLHUP` 16 |

### Math

There is no libm. Every function takes and returns `f64`.

| function | accuracy |
|---|---|
| `__rt_floor`, `__rt_ceil`, `__rt_trunc`, `__rt_round` (ties away from zero) | exact |
| `__rt_sqrt`, `__rt_fabs` | exact (hardware) |
| `__rt_exp`, `__rt_log` | ≤ 1 ulp (fdlibm) |
| `__rt_sin`, `__rt_cos` | ≤ 1 ulp for `\|x\| < 2^20·π/2` (Cody–Waite reduction, no Payne–Hanek) |
| `__rt_pow` with an integer `\|y\| ≤ 64` | binary powering |
| `__rt_pow` otherwise | `exp(y·log x)`: relative error about `\|y ln x\|·2^-53` (measured ≤ 11 ulp) |

Of 151 checked results, 150 are bit-identical to the host libm.

### Printing

| function |
|---|
| `__rt_print_u64(fd, x)` (with newline) |
| `__rt_print_u64_raw(fd, x)` |
| `__rt_print_i64(fd, x)` |
| `__rt_print_bool(fd, b)` |
| `__rt_print_hex(fd, x, digits)` |
| `__rt_print_fbits(fd, bits)` (`f64:0x…`) |
| `__rt_nl(fd)` |
| `__rt_write_buf(fd, h, nl)` |
| `__rt_trap(code)` |

## 7. The alias model (what the optimizer assumes)

clever-nat optimizes with Clever's guarantees.

Two different pointer **parameters** of a function never alias. A buffer's elements never
overlap its header. Stack slots, globals and `alloc` results are distinct objects.

A producer must either guarantee these properties or mark the function `mayalias`, which makes
every alias query answer "may alias" in that function. The mark spreads to callers that inline
it. Runtime functions (`__*`) are always treated conservatively.

Writable globals (`global mut`, and runtime data) are assumed reachable through any pointer
value.

### 7.1 Shared memory (WMem)

Every instruction has a shared-memory effect (`wmemOf` in `src/ir.clvr`): none, read (`load`),
write (`store`), call (`call`, `calli`, `syscall`), or sync (every atomic and `fence`). Call and
sync are **barriers** (`wmemBarrier`): no pass moves a memory operation across one, forwards a
stored value over one, or reuses a load from before one after it. That holds whatever the alias
model says about the addresses, because another thread may write any shared location between two
atomics. Concretely, GVN and store-to-load forwarding restart their memory state at a barrier,
LICM and the bounds-check hoister do not hoist out of a loop that contains one, and the loop and
vector passes treat it as a call. The barriers make `atld` / `atst` and the read-modify-writes
sequentially consistent at the IR level; the instruction choice above makes them so in hardware.

## 8. Example

```
global #0 str "sum = "
global mut #1 align 8 zero 8                 ; a counter

fun @sq(i64): i64 {
  b0:
    %0 = param i64 #0
    %1 = mul i64 %0, %0
    ret %1
}

fun @main(): i64 {
  b0:
    %0 = const i64 #0
    %1 = const i64 #1
    %2 = const i64 #10
    %3 = faddr i64 @sq
    br b1
  b1:
    %4 = phi i64 [b0: %0], [b2: %7]          ; i
    %5 = phi i64 [b0: %0], [b2: %8]          ; sum
    %6 = icmp i1 ult %4, %2
    cbr %6, b2, b3
  b2:
    %9 = calli i64 %3, %4
    %8 = add i64 %5, %9
    %7 = add i64 %4, %1
    br b1
  b3:
    %10 = gaddr i64 #0
    %11 = const i64 #6
    %12 = call i64 @__rt_write %1, %10, %11
    call @__rt_print_u64 %1, %5               ; sum = 285
    ret %0
}
```

More examples: `tests/bridge/*.natir`, run by `scripts/test_bridge.py`.
