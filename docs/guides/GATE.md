# `clever gate` and `clever mutate`

Two commands for the question "is this program in the state it claims to be?": `clever gate`
runs every check once and writes a receipt; `clever mutate` shows what the laws leave open.

## `clever gate`

```sh
clever gate F.clvr -o receipt.json
```

It makes one build of `F` with the laws it proves in this run, the build of
`clever c --use-proofs` and `clever wasm --use-proofs`, and checks:

| Check | Passes when | Not applicable when |
|---|---|---|
| `noabort` | every `@noabort` and `@noabort(strict)` obligation holds on the C build | no function is `@noabort` |
| `prove` | every law, `ensures` and invariant is proven | there are none |
| `axioms` | the proofs rest on `propext`, `Classical.choice`, `Quot.sound` only (no native evaluation, no extern contract) | nothing is proven |
| `c-traps` | the emitted C has no identifier that ends the program (`__builtin_trap`, `abort`, ...) | no export |
| `c-heap` | the emitted C has no identifier that allocates or frees (`malloc`, `clv_halloc`, `clv_par_for`, ...) | no export |
| `wasm-imports` | the wasm module imports nothing | no export |
| `wasm-unreachable` | no `unreachable` that is not dead code | no export |
| `unsafe`, `sorry`, `axiom` | the word is not a token of any source file (a proof's text included) | never |
| `declassify` | the inventory equals the expectation file | no `declassify` and no expectation |
| `caps` | the inventory of custom capabilities equals the expectation file | no function uses one and none is expected |

Comments, strings and inactive macros do not count: the C and the sources are read as
tokens, the wasm as a module. The text report lists the first ten places of a failing check,
the receipt all of them, with source positions where there are any.

**Verdicts and exit codes.** `pass` and `pass-relaxed` exit 0. `fail` (a check fails, or could
not run) and `nothing-checked` (none of `noabort`, `prove` and `c-traps` applies) exit 4. A
compile error exits 1, a usage or file error 2. A check that cannot run, for example the wasm
checks without a clang that has the wasm32 target, is `not-run`, which is not a pass.

**Relaxing a check.** A program that allocates, or one that calls the host, can say so:

```sh
clever gate F.clvr --allow c-heap,wasm-imports
```

The check still runs and its findings are still listed; the verdict is `pass-relaxed`, and the
receipt names the checks that were relaxed.

**Wasm.** `--wasm-route c` (the default) is the route of `clever wasm`, wasm32 C through clang;
`--wasm-route direct` is Clever's own emitter, which needs no clang. An `unreachable` counts
unless the structure of the code shows it dead: code after an unconditional branch, or in a
function no export reaches. Conditions are not evaluated and a call is taken to return, so a
counted one may be dead in fact; it is never the other way round.

**Declassifications.** The inventory has one line `FILE FUNCTION COUNT` per function that
calls `declassify`, in source order. A method is named with its type (`A.open`; `Op.open<A>` in an
`impl Op for A`), so moving a `declassify` to another type's method is a change. It covers every file of the entry's package, and of other packages
the declarations the program uses (`PACKAGE/FILE`). The expectation is `--declassify FILE`, else
the first of `F.declassify.expect`, `declassify.expect`, `tests/declassify.expect` and
`../tests/declassify.expect` beside the entry. After a review, `--write-declassify` writes it.

**Custom capabilities.** A `cap class` of your own (`DensityWaiver`, `DestructiveCap`) marks an
authority. The inventory has one line `FILE FUNCTION CAP,CAP` per function that uses one: it
takes or returns the capability (also in a tuple, or captured by a lambda), calls a member of
it, or calls a function that does. `clever check --effects` shows the same names:
`fun wipe: {abort, cap:DestructiveCap}`. A function that starts to use a capability, uses one
more, or no longer uses one fails the check until someone has reviewed it:

```sh
clever gate F.clvr --write-caps      # after a review: writes tests/caps.expect
```

The expectation is `--caps FILE` (or `--caps-expect FILE`), else the first of `F.caps.expect`,
`caps.expect`, `tests/caps.expect` and `../tests/caps.expect` beside the entry. Commit it, so
that a change to it shows in the diff: whoever can run `--write-caps` can also approve. The
standard capabilities (`Out`, `Fs`, `Net`, ..) are not listed, nor are functions the build
leaves out (a generic function without an instance, an unused one of a dependency).

**Proofs.** Lean checks every Lean proof again and the kernel every certificate; `--cache DIR`
accepts the Lean verdicts an earlier run wrote there, and the receipt says which of the two it
was.

### The receipt

A JSON object (`clever-trust-receipt/1`): the verdict, the relaxed checks, the SHA-256 of
every source file, of the Core program, of the C and of the wasm, the compiler (version and
SHA-256) and Lean, the route and compiler of the wasm, every check with its status, count and
places, every law with its status and axioms, the `declassify` and `caps` inventories, and `not_checked`,
what no check is about. It holds no time and no path of the machine: the same sources,
compiler and tools give the same bytes. `--stamp` adds the time, the path and the directory.
`tests/tools/receipt_schema.py` checks a receipt against the schema.

The C hash is the hash of the file `clever c F.clvr --use-proofs M` writes when `M` is the
manifest of `clever prove F.clvr`. Without `--use-proofs` the compiler keeps checks the proofs
remove, so a build without them can have traps this receipt does not know of.

## `clever mutate`

```sh
clever mutate F.clvr                     # every function of F a proven law reaches
clever mutate F.clvr --fn reduce --json
```

It changes one thing in one function at a time (a comparison, an operator, a literal, a mask,
one side of a guard, a deleted assignment; SPEC-v1 §11.2 has the list), and asks whether the
laws still prove. A mutant that survives is a place the laws do not pin down:

```text
F.clvr:4:28: `x >= 251u8` -> `x > 251u8`  [SURVIVED, in canon]
    differs on: x = 251 (original: 0; mutant: 251)
```

The fix is a stronger law. What else can happen to a mutant:

| Outcome | Meaning |
|---|---|
| `KILLED (disproved)` | an input makes a law false: found by the inputs of `clever test`, or by the solver and checked by evaluating the claim |
| `KILLED (proof no longer holds)` | a proof does not check any more and no counterexample was found; whether the law is false is not known |
| `EQUIVALENT` | the same Core program, or proved equal to the original for every argument |
| `SURVIVED` | every law is still proven |
| `TIMEOUT` | no verdict within `--timeout` seconds (60), or a proof step ran out of its budget |
| `UNDECIDED` | the prover ended without a verdict |
| `STILLBORN` | the mutant does not compile |

A law whose proof breaks while `bv` proves its claim on the mutant still holds and does not
kill. Equivalence is decided for functions over words and Booleans; elsewhere an equivalent
mutant is reported as `SURVIVED`, with the note that no input telling it apart was found.

Laws that are not proven on the program as written are excluded and listed; so are functions
no proven law reaches, functions without a body or for compile time only, and the members of
`impl` and `module` declarations. `--max N` runs a sample (`--seed`), and the number left out is printed.

Exit 0: every mutant run was killed or is equivalent. 5: one survived. 6: none survived, but
some were not decided or none was killed. `--json` prints the report, `-o FILE` writes it
(`clever-mutate/1`; `complete` is true only when nothing was excluded, left out or undecided).
`clever spec-mutate` is the older, quicker question, with tests instead of proofs.
