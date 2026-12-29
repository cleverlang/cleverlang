# bench/compile_speed

Time from a source file to an executable or a wasm module, for `clever` (through LLVM and through
`lib/nat`) and `cleverc exe`.

```sh
lake build clever
python3 bench/compile_speed/run.py                              # hello and sha256, 7 rounds, about a minute
python3 bench/compile_speed/run.py --programs nat --rounds 3    # lib/nat itself, about 30,000 lines
```

The routes take turns within each round, so the load of the machine falls on all of them. "Cold" starts
with an empty build cache; the tools written in CleverLang (`nat-core`, `natwasm`, `cleverc`) and `lib/nat`'s compiled
runtime are ready. The outputs are run and compared at the end. Results: [docs/COMPILE_SPEED_05.md](../../docs/COMPILE_SPEED_05.md).
