import Clever.Cli.Opts
import Clever.Backend.NatIR
import Clever.Pkg.Build

/-!
# Clever.Cli.NatIR — `clever c --natir` and `clever wasm --nat`

Both compile to NatIR text (`Backend.NatIR`) and hand it to a program of `lib/nat`:

* `nat-core` (`lib/nat/src/main.clvr`) writes an executable, with the runtime it keeps compiled in
  `~/.cache/clever-nat`;
* `natwasm` (`lib/nat/src/wasm/main.clvr`) writes a wasm32 module.

Each is taken from where `CLEVER_NAT` / `CLEVER_NAT_WASM` says, else from `lib/nat/out` of this
checkout, else built from the checkout's sources by this compiler into the build cache.
-/

namespace Clever.Cli.NatIR

open System (FilePath)

/-- `CLEVER_BUILD_TIMING=1`: the time of one step on standard error, as `Pkg.Build.phase`, but in
hundredths: the steps here are short. -/
def phase {α} (name : String) (act : IO α) : IO α := do
  unless (← IO.getEnv "CLEVER_BUILD_TIMING") == some "1" do return ← act
  let t ← IO.monoNanosNow
  let r ← act
  let c := ((← IO.monoNanosNow) - t) / 10000
  let two := toString (c % 100)
  IO.eprintln s!"  [time] {name}: {c / 100}.{if two.length < 2 then "0" else ""}{two} ms"
  return r

/-! ## The levels

`lib/nat` optimizes NatIR itself. A development build leaves the optimizing to it, at its fast level
(`-O1`: one pass over each function, registers by linear scan); a release keeps the Flow
optimizer, which knows what NatIR does not say (borrows, proven bounds, the translation
validator), and takes `-O2`. `--no-opt` optimizes nothing anywhere: it is the reference. -/

/-- Does this build run the Flow optimizer? `--dev` does not, except for `--require-noabort`,
whose obligations it discharges. (As direct LLVM's dev level: `Cli.Pkg.buildTargets`.) -/
def flowOptimizes (o : Opts) : Bool :=
  o.optimizes && !(o.profile == some "dev" && !o.requireNoabort)

def level (o : Opts) : String :=
  if !o.optimizes then "-O0" else if o.profile == some "dev" then "-O1" else "-O2"

/-- Why these options cannot be had with `--natir` / `--nat`, if they cannot. -/
def conflict? (command : String) (o : Opts) : Option String :=
  let host := o.host.caps || o.host.trapReturn || o.host.heapHost || o.host.freestanding ||
    o.host.sandbox || o.host.dit
  let common := o.keepC || o.debug || o.splitUnits || o.cache || o.cleverlibc || !o.links.isEmpty ||
    host || o.printSandbox || o.countChecks || o.checkStack ||
    o.profile.any (fun p => p != "release" && p != "dev")
  if command == "wasm" then
    if common || o.exe || o.direct || o.viaC || o.calls.isSome || o.target.isSome || o.platform.isSome then
      some "use clever wasm FILE --nat [--dev|--release|--no-opt] -o OUT.wasm without another route, host runtime, debug or cache options"
    else none
  else if command != "c" || common || (o.target.isSome && o.platform.isSome) then
    some "use clever c FILE --natir [--exe -o OUT] [--dev|--release] with one target and no C runtime, linking, debug or cache options"
  else none

/-! ## The tools -/

private def nonempty (v : Option String) : Option String := v.filter (!·.isEmpty)

/-- `lib/nat` of this compiler's checkout. -/
def natDir? : IO (Option FilePath) := do
  let some root ← Toolchain.root | return none
  let d := root / "lib" / "nat"
  if ← (d / "src" / "main.clvr").pathExists then
    return some (← try IO.FS.realPath d catch _ => pure d)
  return none

/-- The program of `lib/nat` with the entry file `entry`: `lib/nat/out/<name>` if somebody built it
there, else `<name>` in the build cache, which this compiler makes (again, when a source changed:
`clever c` answers for an unchanged program before it starts). `error`: why it cannot be had. -/
def tool (nat : FilePath) (name : String) (entry : FilePath) : IO (Except String FilePath) := do
  let built := nat / "out" / name
  if ← built.pathExists then return .ok built
  let root ← Pkg.Build.cacheRoot
  let out := root / "nat" / (← Pkg.Build.compilerId root) / name
  if let some d := out.parent then IO.FS.createDirAll d
  let out ← IO.FS.realPath (out.parent.getD ".")
  let out := out / name
  unless ← out.pathExists do
    IO.eprintln s!"clever: building {name} from {nat / entry} (once)"
  let r ← IO.Process.output { cmd := (← IO.appPath).toString,
                              args := #["c", (nat / entry).toString, "--exe", "-o", out.toString],
                              env := #[("CLEVER_BUILD_TIMING", none), ("CLEVER_TV", none)] }
  if r.exitCode != 0 then return .error s!"cannot build {name}: {(r.stderr ++ r.stdout).trimAscii}"
  return .ok out

/-- The absolute path of `p` with the links of its directory resolved, and no leading `/`:
the file system of a `lib/nat` tool started in `/` follows no links. -/
private def fromRoot (p : FilePath) : IO FilePath := do
  let abs ← if p.isAbsolute then pure p else do pure ((← IO.currentDir) / p)
  let some name := abs.fileName | throw (IO.userError s!"{p}: not a file name")
  let dir ← IO.FS.realPath (abs.parent.getD "/")
  return ((dir / name).toString.dropWhile (· == '/')).toString

/-- Where `nat-core` keeps the runtime it compiled: `NAT_RT_CACHE` (empty: nowhere), else
`~/.cache/clever-nat`, made if missing, as `bin/clever-nat` does. -/
private def runtimeCache? : IO (Option FilePath) := do
  let dir ← match ← IO.getEnv "NAT_RT_CACHE" with
    | some d => pure (nonempty (some d))
    | none => pure ((nonempty (← IO.getEnv "HOME")).map (· ++ "/.cache/clever-nat"))
  let some dir := dir | return none
  try
    let fresh := !(← (dir : FilePath).isDir)
    IO.FS.createDirAll dir
    -- (what is in it is executable code: nobody else's to write)
    if fresh then IO.setAccessRights dir { user := { read := true, write := true, execution := true } }
    return some dir
  catch _ => return none

/-- `ir` (kept at `keep` if given) as the executable `out`. The image is written beside `out` and
takes its place, so a running program or a signature the system remembers is never written over. -/
def link (ir : String) (keep : Option FilePath) (out : FilePath) (target level : String) :
    IO UInt32 := do
  let run (path : FilePath) : IO UInt32 := do
    phase "write NatIR" (IO.FS.writeFile path ir)
    let report (r : IO.Process.Output) : IO Unit := do IO.eprint r.stderr; IO.print r.stdout
    let wrapper (cmd : String) : IO UInt32 := do
      try
        let r ← phase "clever-nat" (IO.Process.output {
          cmd, args := #["compile-ir", path.toString, "-o", out.toString, "--target", target, level] })
        report r
        return r.exitCode
      catch e =>
        IO.eprintln s!"clever: cannot run {cmd} (set CLEVER_NAT): {e}"
        return 2
    if let some cmd := nonempty (← IO.getEnv "CLEVER_NAT") then return ← wrapper cmd
    let some nat ← natDir? | return ← wrapper "clever-nat"
    let core ← match nonempty (← IO.getEnv "NAT_CORE") with
      | some c => pure (.ok (c : FilePath))
      | none => phase "find nat-core" (tool nat "nat-core" ("src" / "main.clvr"))
    let core ← match core with
      | .ok c => IO.FS.realPath c
      | .error why => IO.eprintln s!"clever: {why}"; return 2
    let rt := (nonempty (← IO.getEnv "NAT_RT")).map FilePath.mk |>.getD (nat / "rt" / "natrt.clvr")
    let cache ← match ← runtimeCache? with
      | some d => pure #["--rt-cache", (← fromRoot (d / "rt")).parent.getD "" |>.toString]
      | none => pure #["--no-rt-cache"]
    let image ← fromRoot (out.toString ++ (← Pkg.Build.tmpSuffix))
    let r ← phase s!"nat-core {level}" (IO.Process.output {
      cmd := core.toString, cwd := some "/",
      args := #["compile-ir", (← fromRoot path).toString, "-o", image.toString, "--target", target, level,
                "--rt", (← fromRoot rt).toString] ++ cache })
    report r
    let image : FilePath := "/" ++ image.toString
    if r.exitCode != 0 then
      try IO.FS.removeFile image catch _ => pure ()
      return r.exitCode
    let all : IO.AccessRight := { read := true, execution := true }
    IO.setAccessRights image { user := { all with write := true }, group := all, other := all }
    IO.FS.rename image out
    return 0
  try
    match keep with
    | some p => run p
    | none => IO.FS.withTempDir fun d => run (d / "program.natir")
  catch e =>
    IO.eprintln s!"clever: --natir: {e}"
    return 2

/-- The checked program without what only the Lean model reads (`Driver.sealPackages`). -/
def front (src : String) (platform : Core.Platform) : IO (Except String Core.Program) := do
  match ← phase "parse+resolve" (IO.lazyPure fun _ => Driver.parseResolved src) with
  | .error e => return .error (Pkg.relocate src e)
  | .ok (ast, _) =>
    return (← phase "check" (IO.lazyPure fun _ => Driver.checkAst ast (platform := platform))).mapError
      (Pkg.relocate src)

/-- The NatIR of `clever c --natir` for `target`, with what `clever run --jit` runs. -/
def compile (src target : String) (o : Opts) (proven : List (String × Nat × String))
    (opts : Flow.Optimize.Options) (calls : Option (List String)) : IO (Except String String) := do
  let core ← match ← front src ((Core.Platform.ofCross? target).getD Core.Platform.host) with
    | .ok c => pure c
    | .error e => return .error e
  let m ← match ← phase "flow" (IO.lazyPure fun _ => do
      let m ← Driver.toFlow core .c (flowOptimizes o) proven opts
      if o.requireNoabort then Driver.checkNoAbortBuild core m
      pure m) with
    | .ok m => pure m
    | .error e => return .error e
  phase "emit NatIR" (IO.lazyPure fun _ => Backend.NatIR.emit core m calls o.exe)

/-! ## `clever wasm --nat` -/

/-- Core → Flow as for `clever wasm` through C (`Driver.toFlowWasmC`: no vectors in a program
without `Vec`), but not legalized: NatIR has the widths wasm lacks. -/
def wasmFlow (core : Core.Program) (optimize : Bool) (proven : List (String × Nat × String))
    (opts : Flow.Optimize.Options) : Except String Flow.Module := do
  let core := { core with concSeed := opts.seed }
  let (m, _) ← Flow.Lower.lowerProgramWith core (optimize && opts.on "expand") false optimize
    (if optimize then proven else [])
  let m ← if optimize then Flow.Optimize.optimize m false (Driver.wasmOpts m opts) else pure m
  let m ← Flow.Legalize.legalize .c m optimize
  let m := if optimize then Flow.StackSlots.run m else m
  pure (Flow.TailCall.loops m)

/-- `Backend.NatIR.softFma`, compiled as the program that needs it is. -/
def softFma (optimize : Bool) (opts : Flow.Optimize.Options) : Except String Flow.Module := do
  let (ast, _) ← Driver.parseResolved Backend.NatIR.softFma
  let m ← wasmFlow (← Driver.checkAst ast (platform := .wasm)) optimize [] opts
  return Backend.NatIR.reachable m (m.exports.map (·.2.name))

/-- The unsigned LEB128 number at `i`, and the index after it. -/
private def uleb? (b : ByteArray) (i : Nat) : Option (Nat × Nat) := Id.run do
  let mut n := 0
  for k in [0:10] do
    let some x := b[i + k]? | return none
    n := n + (x.toNat % 128) * 2 ^ (7 * k)
    if x < 128 then return some (n, i + k + 1)
  return none

private def putUleb (b : ByteArray) (n : Nat) : ByteArray :=
  (Backend.WasmDirect.Enc.uleb n).foldl (·.push ·) b

private def badWasm {α} : Except String α :=
  throw "internal error: natwasm wrote a module of an unknown shape"

private def need {α} : Option α → Except String α | some a => pure a | none => badWasm

/-- The sections of a wasm module: id and the range of the contents. -/
private def sections (wasm : ByteArray) : Except String (Array (UInt8 × Nat × Nat)) := do
  unless wasm.size ≥ 8 && (wasm.extract 0 8).data == #[0, 0x61, 0x73, 0x6d, 1, 0, 0, 0] do badWasm
  let mut out := #[]
  let mut i := 8
  while i < wasm.size do
    let (n, j) ← need (uleb? wasm (i + 1))
    unless j + n ≤ wasm.size do badWasm
    out := out.push (wasm[i]!, j, j + n)
    i := j + n
  return out

/-- What engines and `wasm-validate` accept in one function. -/
def maxLocals : Nat := 50000

/-- The most locals a function of the module declares. -/
def mostLocals (wasm : ByteArray) : Except String Nat := do
  let some (_, a, _) := (← sections wasm).find? (·.1 == 10) | return 0
  let (count, p) ← need (uleb? wasm a)
  let mut p := p
  let mut most := 0
  for _ in [0:count] do
    let (size, q) ← need (uleb? wasm p)
    let (groups, r) ← need (uleb? wasm q)
    let mut r := r
    let mut n := 0
    for _ in [0:groups] do
      let (k, t) ← need (uleb? wasm r)
      n := n + k
      r := t + 1
    most := max most n
    p := q + size
  return most

/-- The module `natwasm` wrote with what a host of `clever wasm` expects besides: the globals
`__heap_base`, the first address that is the host's, and `__data_end`, both constant `i32`s, and
at least 64 KiB of memory above `__heap_base`. `natwasm` ends the memory it needs with its shadow
stack, whose top is the first value of its two globals. -/
def withHostExports (wasm : ByteArray) (dataEnd : Nat) : Except String ByteArray := do
  let sections ← sections wasm
  -- `(global (mut i64) (i64.const top))` twice
  let some (_, g, gEnd) := sections.find? (·.1 == 6) | badWasm
  let (count, g) ← need (uleb? wasm g)
  unless count == 2 && (wasm.extract g (g + 3)).data == #[0x7e, 1, 0x42] do badWasm
  -- (positive, so its signed form reads the same unsigned)
  let (top, e) ← need (uleb? wasm (g + 3))
  unless wasm[e]? == some 0x0b && top < 2 ^ 31 && dataEnd ≤ top do badWasm
  let mut out := wasm.extract 0 8
  for (id, a, b) in sections do
    let body ← match id with
      | 5 =>
        -- one memory: flags, the least number of pages, and the most if the flags say so
        let (_, p) ← need (uleb? wasm (a + 2))
        pure (putUleb (wasm.extract a (a + 2)) ((top + 65535) / 65536 + 1) ++ wasm.extract p b)
      | 6 =>
        let const (v : Nat) : List UInt8 := [0x7f, 0, 0x41] ++ Backend.WasmDirect.Enc.sleb v ++ [0x0b]
        pure ((const top ++ const dataEnd).foldl (·.push ·) (putUleb .empty 4 ++ wasm.extract g gEnd))
      | 7 =>
        let (n, p) ← need (uleb? wasm a)
        let glob (s : String) (k : Nat) := Backend.WasmDirect.Enc.name s ++ [3] ++ Backend.WasmDirect.Enc.uleb k
        pure ((glob "__heap_base" 2 ++ glob "__data_end" 3).foldl (·.push ·)
          (putUleb .empty (n + 2) ++ wasm.extract p b))
      | _ => pure (wasm.extract a b)
    out := putUleb (out.push id) body.size ++ body
  return out

/-- `clever wasm --nat`: `src` as the wasm module `out`. The error of the program, if it has one. -/
def wasm (src : String) (o : Opts) (out : FilePath) (proven : List (String × Nat × String))
    (opts : Flow.Optimize.Options) : IO (Except String UInt32) := do
  let core ← match ← front src Core.Platform.wasm with
    | .ok c => pure c
    | .error e => return .error e
  let m ← match ← phase "flow" (IO.lazyPure fun _ => do
      let m ← wasmFlow core (flowOptimizes o) proven opts
      if o.requireNoabort then Driver.checkNoAbortBuild core m
      pure m) with
    | .ok m => pure m
    | .error e => return .error e
  let emit (spill : Bool) := phase "emit NatIR" (IO.lazyPure fun _ => do
    let fma ← if Backend.NatIR.usesFma m then some <$> softFma (flowOptimizes o) opts else pure none
    Backend.NatIR.emitWasm m fma spill)
  let first ← match ← emit false with
    | .ok r => pure r
    | .error e => return .error e
  let fail (why : String) : IO (Except String UInt32) := do
    IO.eprintln s!"clever wasm --nat: {why}"
    return .ok 2
  try
    let tool ← match nonempty (← IO.getEnv "CLEVER_NAT_WASM") with
      | some c => pure (.ok (← IO.FS.realPath c))
      | none => match ← natDir? with
        | some nat => phase "find natwasm" (tool nat "natwasm" ("src" / "wasm" / "main.clvr"))
        | none => pure (.error "this toolchain has no lib/nat (set CLEVER_NAT_WASM to a natwasm program)")
    let .ok tool := tool | return ← fail (match tool with | .error e => e | .ok _ => "")
    IO.FS.withTempDir fun d => do
      let assemble (ir : String) : IO (Except String ByteArray) := do
        phase "write NatIR" (IO.FS.writeFile (d / "program.natir") ir)
        if o.keepNatir then IO.FS.writeFile (out.toString ++ ".natir") ir
        let r ← phase "natwasm" (IO.Process.output { cmd := tool.toString, cwd := some d,
                                                     args := #["program.natir", "-o", "program.wasm"] })
        if r.exitCode != 0 then return .error (r.stderr ++ r.stdout).trimAscii.toString
        return .ok (← IO.FS.readBinFile (d / "program.wasm"))
      let build ← do
        match ← assemble first.1 with
        | .error e => pure (.error e)
        | .ok bytes =>
          if (← IO.ofExcept (mostLocals bytes)) ≤ maxLocals then pure (withHostExports bytes first.2) else
          match ← emit true with
          | .error e => pure (.error e)
          | .ok (ir, dataEnd) => match ← assemble ir with
            | .error e => pure (.error e)
            | .ok bytes =>
              if (← IO.ofExcept (mostLocals bytes)) ≤ maxLocals then pure (withHostExports bytes dataEnd)
              else pure (.error s!"a function needs more than {maxLocals} wasm locals; split it")
      match build with
      | .error e => fail e
      | .ok bytes => IO.FS.writeBinFile out bytes; return .ok 0
  catch e => fail (toString e)

end Clever.Cli.NatIR
