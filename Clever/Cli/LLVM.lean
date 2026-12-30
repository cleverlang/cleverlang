import Clever.Util.Json
import Clever.Backend.LLVM
import Clever.Backend.LLVM.CGU
import Clever.Backend.LLVM.InProcess
import Clever.Cli.Opts
import Clever.Pkg.Build
import Clever.Cross
import Clever.Hash.Fast

namespace Clever.Cli.LLVM
open System (FilePath)
open Backend.LLVM

/-- The words of `f` at the C boundary, in the order `Lower.paramVTys` gives them. Floats
cross in FP registers only for imports: an export passes their bits, as `clever c` does and
`clever header` (which publishes no float export) allows. -/
private def signature (f : Core.Func) (floats : Bool) : Signature :=
  let word : Core.Ty → Word
    | .sint _ => .signed
    | .float .. => if floats then .float else .unsigned
    | _ => .unsigned
  let params := f.params.flatMap fun q =>
    (Flow.Lower.paramVTys q).map fun _ => if q.mode == .own then word q.ty else .unsigned
  { params := (if f.ret.isAggregate then [.unsigned] else []) ++ params
    results := f.ret.components.filterMap fun t => (Flow.Lower.valTy? t).map fun _ => word t }

/-- What the printer needs to know from Core and from the whole module. The erasure of
nested allocations deeper than the C route's 64 KiB stops at 256 KiB, half of the smallest
default thread stack. -/
private def options (core : Core.Program) (m : Flow.Module) (host : Backend.C.HostOpts)
    (library : Bool) (addon := false) : Options := Id.run do
  let mut exports := {}
  let mut imports := {}
  for f in core.funcs do
    if f.isExtern then
      unless Flow.Lower.isMmioExtern f do imports := Std.HashMap.insert imports f.name (signature f true)
    else if f.isExport then
      -- an addon passes float arguments as its C compiler does (`Driver.addonFPArgs`)
      let sig := { signature f false with params := (signature f addon).params }
      exports := Std.HashMap.insert exports f.name sig
  let entries := (Backend.C.secretEntries m { host with dit := false } false).1
  let scrub := entries.fold (init := {}) fun (h : Std.HashMap String Nat) n bytes =>
    match m.findFunc? n with
    | some f => if bytes == 0 then h else
        h.insert n (min 262144 (max bytes ((Backend.C.chainEstimate m f + 4095) / 4096 * 4096)))
    | none => h
  { exports, imports, scrub, addon, zeroize := host.zeroize, x86Level := host.x86Level
    -- only the stack check of library IR reads it; an executable has its own, and computing
    -- it walks every call path
    stackReserve := if library then Backend.C.stackReserve m (Backend.C.stackGuarded m) else 0 }

/-- Why a program was not lowered. `unsupported` is this backend's own limit (a foreign
function `cleverlibc` does not have, an `@sandbox(..)` policy): the C backend may still build
the program. `source` is an error of the program, the same on every backend. -/
inductive Failure where
  | source (e : String)
  | unsupported (e : String)

def Failure.text : Failure → String
  | .source e | .unsupported e => e

/-- An executable before its modules are printed: `core`'s `main(io: Io)`, its module `m` after the
whole C pipeline (the native Flow target), and what the `cleverlibc` runtime depends on. -/
structure Plan where
  app : Flow.Module
  arm : Bool
  darwin : Bool
  addon : Bool
  single : Bool
  facts : Options
  args : List (Array UInt8)
  sandbox : Option Sandbox
  /-- What determines the runtime. -/
  envKey : String
  /-- Lowering `cleverlibc` is a second front end: only for a module that is printed. -/
  runtime : Thunk (Task (Except String Runtime))
  shards : Nat
  mirror : Bool
  /-- The runtime's module is one that other programs share (`CGU.emitLLVMShards`). -/
  fullRuntime : Bool

/-- `cgu` codegen units, else as many as the program's size asks for. `mirror`: copy small functions
across units for inlining. `apart`: compile the runtime apart from a small program too, once for
all of them; without it, it is optimized together with the program (a release, or `--keep-ll`,
which writes one module). Every error is a limit of this backend. -/
def plan (core : Core.Program) (m : Flow.Module) (host : Backend.C.HostOpts)
    (platform : Core.Platform) (cgu : Option Nat) (mirror apart : Bool) : Except String Plan := do
  let app := Backend.C.dropUnreachable m
  let arm := platform.arch == "aarch64"
  let darwin := platform.os == "darwin"
  let inputs ← Driver.linuxInputs core m platform (directLLVM := true) (reached := app)
  let facts := { options core app host (library := false) (addon := inputs.addon) with
    domains := inputs.threads }
  let args ← Driver.initialCapabilities core
  -- (`linuxModules` checks this too, but a cached runtime is not lowered)
  if host.sandbox then Backend.Sandbox.check core (Backend.Sandbox.capsOf m)
  let sandbox := if host.sandbox then
      let caps := Backend.Sandbox.capsOf m
      some { fs := caps.fs, net := caps.net, profile := Backend.Sandbox.seatbeltParts caps }
    else none
  let runtime : Thunk (Task (Except String Runtime)) := Thunk.mk fun _ => Task.spawn fun _ => do
    let (u, sm) ← Driver.linuxModules core m host platform (directLLVM := true)
    return { sandbox, single := !u.sharedHeap
             flow := Backend.C.dropUnreachable sm, globals := u.globals, args }
  -- of the program's imports the runtime depends only on these (`Driver.linuxModules`); that it
  -- has the others is checked where they are declared
  let imports := (inputs.imports.toList.filter (·.startsWith "clever_jit_")).mergeSort
  let envKey := s!"{platform.os} {platform.arch} {m.limits.heap} {inputs.sharedHeap} {inputs.guarded} {inputs.ringPoller} {inputs.addon} {inputs.threads} {imports}"
  -- domains and addons share symbols with the runtime that only one module has
  let shards := if inputs.addon || inputs.threads then 1 else match cgu with
    | some n => max 1 n
    | none => max (if apart then 2 else 1) (CGU.autoShards app)
  return { app, arm, darwin, addon := inputs.addon, single := !inputs.sharedHeap, facts, args, sandbox
           envKey, runtime, shards, mirror, fullRuntime := apart }

/-- The modules of a plan. `abi?` is what an earlier build kept of the same runtime. -/
def Plan.parts (p : Plan) (abi? : Option CGU.RuntimeAbi := none) : Except String (Array CGU.Part) := do
  let parts ← CGU.emitLLVMShards p.app p.arm p.runtime p.envKey p.single p.args p.sandbox p.darwin
    p.facts p.shards p.mirror p.fullRuntime abi?
  return parts.map ({ · with addon := p.addon })

/-- Whether the runtime is a module of its own in this build (`plan`). -/
def apart (profile : Option String) (keepLL : Bool) : Bool := profile != some "release" && !keepLL

/-- Emit one or more LLVM IR modules (CGU shards when `o.exe` and shard count > 1). The native
Flow target historically named `.c` preserves all scalar and vector widths: no source printer
or native C toolchain is involved here. -/
def compileShards (src : String) (o : Opts) (opts : Flow.Optimize.Options)
    (platform : Core.Platform) (proven : List (String × Nat × String)) :
    Except Failure (Array CGU.Part) := do
  let (core, m) ← Except.mapError .source do
    let core ← Driver.frontend src o.host.caps (platform := platform)
    if o.exe then Driver.exeMainCheck core o.host.sandbox
    let m ← Driver.toFlow core .c o.optimizes proven opts
    if o.requireNoabort then Driver.checkNoAbortBuild core m
    pure (core, m)
  Except.mapError .unsupported do
    if o.exe then
      return ← (← plan core m o.host platform o.cgu (o.profile != some "dev") (apart o.profile o.keepLL)).parts
    let app := Backend.C.dropUnreachable m
    if (Backend.Sandbox.capsOf app).threads then throw "Threads requires --exe --llvm --cleverlibc"
    let ir ← emitLLVM app (platform.arch == "aarch64") (darwin := platform.os == "darwin")
      (opts := options core app o.host (library := true))
    return #[{ text := fun _ => .ok ir }]

private def locate (tool : String) : IO (Option String) := do
  let dirs := ((← IO.getEnv "PATH").getD "").splitOn ":" ++
    ["/opt/homebrew/opt/llvm/bin", "/opt/homebrew/opt/lld/bin", "/usr/local/opt/llvm/bin"]
  for d in dirs do
    if d.isEmpty then continue
    let path := (d : FilePath) / tool
    Pkg.Direct.file path
    if ← path.pathExists then return some path.toString
  return none

private def run (cmd : String) (args : Array String) : IO Unit := do
  if (← IO.getEnv "CLEVER_TRACE_EXEC") == some "1" then
    IO.eprintln s!"exec {cmd} {" ".intercalate args.toList}"
  let result ← IO.Process.output { cmd, args }
  unless result.stderr.isEmpty do IO.eprint result.stderr
  if result.exitCode != 0 then throw <| IO.userError s!"{cmd} exited with {result.exitCode}"

/-- Locate the SDK without invoking a compiler driver. The SDK supplies
the text stub for libSystem and its version to Apple's linker. -/
private def appleSDK : IO (String × String) := do
  let dev := (← IO.getEnv "DEVELOPER_DIR").getD "/Applications/Xcode.app/Contents/Developer"
  let sdks := [(← IO.getEnv "SDKROOT").getD "",
    dev ++ "/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk",
    dev ++ "/SDKs/MacOSX.sdk", "/Library/Developer/CommandLineTools/SDKs/MacOSX.sdk"]
  for path in sdks do
    let root := FilePath.mk path
    unless path.isEmpty do
      Pkg.Direct.file (root / "usr/lib/libSystem.tbd")
      Pkg.Direct.file (root / "SDKSettings.json")
    if !path.isEmpty && (← (root / "usr/lib/libSystem.tbd").pathExists) then
      let info ← IO.FS.readFile (root / "SDKSettings.json")
      if let .ok json := Clever.Util.Json.parse info then
        if let .ok v := json.getObjValAs? String "Version" then return (path,v)
  throw (IO.userError "set SDKROOT to a macOS SDK with libSystem.tbd")

/-- Extract the LLVM/LLD major version number from `--version` output (e.g. `23` from `23.1.5`). -/
private def llvmMajor? (tool : String) : IO (Option Nat) := do
  try
    let r ← IO.Process.output { cmd := tool, args := #["--version"] }
    if r.exitCode != 0 then return none
    for tok in r.stdout.split (fun c => c.isWhitespace || c == '(' || c == ')') do
      let s := tok.toString
      let parts := s.splitOn "."
      if parts.length >= 2 then
        if let some maj := parts[0]!.toNat? then
          if parts[1]!.toNat?.isSome && maj >= 10 then
            return some maj
    return none
  catch _ => return none

/-! ## The tools -/

/-- The platforms this backend links executables for. The macOS linker and SDK are only on a Mac. -/
def platforms : List String :=
  Cross.platforms ++ (if Cross.hostPlatform == "darwin-arm64" then ["darwin-arm64"] else [])

/-- The oldest LLVM that reads the IR (tests/llvm/compat.sh). -/
def oldestLLVM : Nat := 18

/-- `llvmMajor?` of the tool at `path`, remembered while the file is the same one. -/
private def toolMajor (path : String) : IO Nat := do
  let s ← Pkg.Build.digestOnce (← Pkg.Build.cacheRoot) "llvm-major" path (fun s => s.isNat) do
    return toString ((← llvmMajor? path).getD 0)
  return s.toNat?.getD 0

/-- What keeps this backend from building an executable for `platform` here, if anything: asked
before LLVM is chosen by default. An explicit `--llvm` builds, and fails on what is missing. -/
def missing? (platform : String) : IO (Option String) := do
  unless platforms.contains platform do return some s!"no LLVM backend for {platform}"
  for tool in ["opt", "llc"] do
    let some path ← locate tool | return some s!"LLVM's `{tool}` was not found"
    let major ← toolMajor path
    if major < oldestLLVM then
      return some s!"{path} is {if major == 0 then "not a working LLVM" else s!"LLVM {major}"} (LLVM {oldestLLVM} or newer is needed)"
  if platform == "darwin-arm64" then
    Pkg.Direct.file "/usr/bin/ld"
    unless ← (FilePath.mk "/usr/bin/ld").pathExists do return some "/usr/bin/ld was not found"
    try discard appleSDK catch _ => return some "no macOS SDK was found"
  else if (← locate "ld.lld").isNone then return some "LLVM's `ld.lld` was not found"
  return none

/-- Where the libLLVM of the tools in `bin` may be: beside them (Homebrew, a release archive,
`/usr/lib/llvm-N`), or where a Linux distribution puts it. -/
private def libraries (bin : FilePath) (major : Nat) : List FilePath :=
  let beside := (bin.parent.map (· / "lib")).toList
  if System.Platform.isOSX then beside.map (· / "libLLVM.dylib")
  else
    let system : List FilePath := List.map FilePath.mk
      [s!"/usr/lib/llvm-{major}/lib", s!"/usr/lib/llvm{major}/lib", "/usr/lib/aarch64-linux-gnu",
        "/usr/lib/x86_64-linux-gnu", "/usr/lib64", "/usr/lib", "/usr/local/lib"]
    (beside ++ (bin.parent.map (· / "lib64")).toList ++ system).flatMap fun d =>
        [d / "libLLVM.so", d / s!"libLLVM-{major}.so", d / s!"libLLVM.so.{major}", d / s!"libLLVM.so.{major}.1"]

/-- The libLLVM that compiles in this process in place of the tool `opt` (`CLEVER_LIBLLVM`,
else the library installed with it), if it loads and is of the same major version.
`CLEVER_LLVM_INPROC=0` runs the tools. -/
private def inProcess? (opt : String) : IO (Option FilePath) := do
  if (← IO.getEnv "CLEVER_LLVM_INPROC") == some "0" then return none
  let major ← toolMajor opt
  let libs ← match (← IO.getEnv "CLEVER_LIBLLVM").filter (!·.isEmpty) with
    | some path => pure [FilePath.mk path]
    | none =>
      let real ← try IO.FS.realPath opt catch _ => pure (FilePath.mk opt)
      pure ((real.parent.map (libraries · major)).getD [])
  -- (the first that is there: a process loads one)
  let some lib ← libs.findM? (·.pathExists) | return none
  let loaded := (← InProcess.load lib.toString).toNat
  return if loaded != 0 && loaded == major then some lib else none

/-- How to optimize and link the modules. -/
structure Level where
  /-- `-O0` (one `llc` run, no `opt`) to `-O3`, `-Os`, `-Oz`. -/
  opt : String := "-O2"
  /-- Leave the symbol table out (Linux). -/
  strip : Bool := false
  deriving Repr

/-- The level of `--dev`, `--release` and neither. -/
def Level.ofProfile : Option String → Level
  | some "dev" => { opt := "-O0" }
  | some "release" => { opt := "-O3", strip := true }
  | _ => {}

/-- The objects a build took from the cache and the ones it compiled. -/
structure Units where
  cached : Nat := 0
  compiled : Nat := 0

/-- The files of `--keep-ll` for the executable `out`, one per codegen unit. -/
def llFile (out : String) (count i : Nat) : FilePath :=
  if count == 1 then out ++ ".ll" else out ++ s!".cgu{i}.ll"

/-- The tools of a build and what of them and the settings an object depends on. -/
structure Toolchain where
  opt : String
  llc : String
  triple : String
  cpu : Array String
  archFlags : Array String
  /-- The libLLVM that stands in for the tools. -/
  lib? : Option FilePath
  /-- The start of every object's key. -/
  stamp : String

def toolchain (platform : Core.Platform) (cfg : Level) : IO Toolchain := do
  let arm := platform.arch == "aarch64"
  let darwin := platform.os == "darwin"
  let some opt ← locate "opt" | throw (IO.userError "opt required for LLVM builds")
  let some llc ← locate "llc" | throw (IO.userError "llc required for LLVM builds")
  let triple := Backend.LLVM.triple arm darwin
  -- The oldest arm64 Mac has an M1. Without a CPU, LLVM schedules for a generic core
  -- and turns predictable searches and sorts into chains of selects.
  let cpu := if darwin then #["-mcpu=apple-m1"] else #[]
  let archFlags := cpu ++ (if arm then #["-mattr=-outline-atomics"] else #[])
  let lib? ← inProcess? opt
  let tools := (← try Pkg.Build.fileStamp opt catch _ => pure opt) ++ "\n" ++
    (← try Pkg.Build.fileStamp llc catch _ => pure llc) ++
    (← match lib? with
      | some lib => do pure ("\n" ++ (← Pkg.Build.fileStamp lib))
      | none => pure "")
  -- the compiler's identity: a module's key stands for its text only for the same printer
  let compiler ← Pkg.Build.compilerId (← Pkg.Build.cacheRoot)
  let stamp := s!"clever-llvm-obj v3\n{compiler}\n{Hash.Fast.hexStr tools}\n{cfg.opt}|{triple}|{" ".intercalate archFlags.toList}\n"
  return { opt, llc, triple, cpu, archFlags, lib?, stamp }

/-- Compile the module `ir` to the object `target`, which appears whole or not at all. The tools
read it from `llPath` (`written`: it is there already) and pass it on in `bc`. -/
def Toolchain.compile (tc : Toolchain) (cfg : Level) (ir : String) (llPath bc : FilePath)
    (written : Bool) (target : FilePath) : IO Unit := do
  let { opt, llc, triple, cpu, archFlags, lib?, .. } := tc
  let level := cfg.opt
  let dev := level == "-O0"
  -- (`llc` has no size levels)
  let llcLevel := if level == "-Os" || level == "-Oz" then "-O2" else level
  let emitObj (level input out : String) : IO Unit :=
    run llc (#[level, "-mtriple=" ++ triple, "-filetype=obj", "-function-sections",
      "-data-sections", "-relocation-model=pic"] ++ archFlags ++ #[input, "-o", out])
  unless written || lib?.isSome do IO.FS.writeFile llPath ir
  if let some d := target.parent then IO.FS.createDirAll d
  let tmpOut : FilePath := target.toString ++ (← Pkg.Build.tmpSuffix)
  try
    if lib?.isSome then
      let codegen : UInt32 := match llcLevel with
        | "-O0" => 0 | "-O1" => 1 | "-O3" => 3 | _ => 2
      let passes := if dev then "" else s!"default<{level.drop 1}>"
      let err ← InProcess.compile ir tmpOut.toString triple (cpuName cpu) (features archFlags) passes codegen
      unless err.isEmpty do throw (IO.userError s!"libLLVM: {err}")
    else if dev then
      -- At -O0, invoke llc directly on the textual IR to avoid an extra opt pass.
      emitObj "-O0" llPath.toString tmpOut.toString
    else
      run opt (#[level] ++ cpu ++ #[llPath.toString, "-o", bc.toString])
      emitObj llcLevel bc.toString tmpOut.toString
    IO.FS.rename tmpOut target
  catch e =>
    try IO.FS.removeFile tmpOut catch _ => pure ()
    throw e
where
  cpuName (cpu : Array String) : String := ((cpu[0]?.map (·.drop "-mcpu=".length)).map (·.toString)).getD ""
  features (flags : Array String) : String :=
    ((flags.find? (·.startsWith "-mattr=")).map fun f => (f.drop "-mattr=".length).toString).getD ""

/-- `CLEVER_INCR_VERIFY=1`: a key stands for one text. The text's digest is kept beside the
object (`.sum`, written only under this variable) and compared whenever the key comes again; an
object without one is compiled again from the text and compared itself. It throws: an error of
`prepare` would have the program built through C. -/
private def verifyKey (tc : Toolchain) (cfg : Level) (i : Nat) (obj : FilePath) (ir : String) :
    IO Unit := do
  let differs (what : String) : IO Unit :=
    throw (IO.userError s!"CLEVER_INCR_VERIFY: codegen unit {i} has another {what} than {obj}, cached under its key")
  let sum := obj.withExtension "sum"
  let digest := Hash.Fast.hexStr ir
  if ← sum.pathExists then
    if (← IO.FS.readFile sum) != digest then differs "text"
  else
    if ← obj.pathExists then
      IO.FS.withTempDir fun dir => do
        let made := dir / "again.o"
        tc.compile cfg ir (dir / "again.ll") (dir / "again.bc") (written := false) made
        if (← IO.FS.readBinFile made) != (← IO.FS.readBinFile obj) then differs "object"
    Pkg.Build.writeAtomic sum digest.toUTF8

/-- Where each module's object is cached, printing those that are not there (all of them with
`all`), in parallel. An error is one of printing: a limit of the backend. -/
def prepare (parts : Array CGU.Part) (tc : Toolchain) (cfg : Level) (useCache all : Bool) :
    IO (Except String (Array Pkg.Build.CodeUnit)) := do
  let verify := useCache && Driver.incrVerify ()
  let objDir := (← Pkg.Build.cacheRoot) / "llvm-obj"
  let path (key : String) : FilePath :=
    Pkg.Build.entryPath objDir (Hash.Fast.hexStr (tc.stamp ++ key)) ".o"
  let mut jobs := #[]
  for part in parts do
    let obj := if useCache then part.key.map path else none
    let needed ← match obj with
      | some p => do pure (all || verify || !(← p.pathExists))
      | none => pure true
    jobs := jobs.push (obj, if needed then some (Task.spawn fun _ =>
      -- hashed here too: a module without a key is found by its text
      (part.text ()).map fun ir =>
        (ir, if useCache && part.key.isNone then some (Hash.Fast.hexStr ir) else none))
      else none)
  let mut units := #[]
  for (obj, task?) in jobs do
    match task? with
    | none => units := units.push { ir := none, obj, addon := parts.any (·.addon) }
    | some task => match task.get with
      | .error e => return .error e
      | .ok (ir, textKey) =>
        units := units.push { ir := some ir, obj := obj <|> textKey.map path, addon := parts.any (·.addon) }
  if verify then
    let keyed := (units.zip parts).zipIdx.filterMap fun ((u, part), i) => do
      discard part.key
      return (i, ← u.obj, ← u.ir)
    for r in ← Pkg.Build.pool (← Pkg.Build.cpuCount) keyed fun (i, obj, ir) =>
        (verifyKey tc cfg i obj ir).toBaseIO do
      if let .error e := r then throw e
  return .ok units

/-- Position-independent object code for both platform ABIs, with parallel per-unit
`opt`/`llc`, content-addressed object caching and `-O0` for `--dev`. There is no link-time
optimization: it recompiles every unit after any edit, so the units copy the small functions
they inline (`CGU.emitLLVMShards`). Never fall back to a compiler driver when an LLVM tool is
missing. `keep`: write each module to `llFile` of that name. A program that loads
addons is linked dynamically, and shows them its exports. -/
def link (units : Array Pkg.Build.CodeUnit) (out : String) (platform : Core.Platform)
    (keep : Option String) (cfg : Level) (jobs : Nat := 0) : IO Units := do
    let timing := (← IO.getEnv "CLEVER_BUILD_TIMING") == some "1"
    let darwin := platform.os == "darwin"
    let tc ← toolchain platform cfg
    let arm := platform.arch == "aarch64"
    let addon := units.any (·.addon)
    let nJobs ← if jobs == 0 then Pkg.Build.cpuCount else pure jobs
    IO.FS.withTempDir fun dir => do
      let mut inputs : Array String := #[]
      let mut todo : Array (Nat × String × FilePath × FilePath) := #[]
      for i in [:units.size] do
        let unit := units[i]!
        let llPath : FilePath :=
          match keep with
          | some name => llFile name units.size i
          | none => dir / s!"cgu{i}.ll"
        let targetPath : FilePath := unit.obj.getD (dir / s!"cgu{i}.o")
        inputs := inputs.push targetPath.toString
        let some ir := unit.ir | continue
        if keep.isSome then IO.FS.writeFile llPath ir
        unless unit.obj.isSome && (← targetPath.pathExists) do
          todo := todo.push (i, ir, llPath, targetPath)
      -- the longest first: one module can take as long as all the others side by side, and
      -- started last it would run alone at the end
      todo := todo.qsort fun a b => a.2.1.utf8ByteSize > b.2.1.utf8ByteSize
      unless todo.isEmpty do
        let step := s!"  opt, llc ({todo.size} of {units.size} units)"
        let rs ← Pkg.Build.phase timing step <| Pkg.Build.pool nJobs todo fun (i, ir, llPath, targetPath) => do
          try
            tc.compile cfg ir llPath (dir / s!"cgu{i}.bc") (written := keep.isSome) targetPath
            return Except.ok ()
          catch e =>
            return Except.error (toString e)
        for r in rs do
          if let .error e := r then throw (IO.userError e)
      if darwin then
        let (sdk, version) ← appleSDK
        Pkg.Build.phase timing "  ld" <| run "/usr/bin/ld" (#["-arch", "arm64", "-platform_version", "macos", "15.0", version,
          "-syslibroot", sdk, "-pie", "-dead_strip"] ++ inputs ++ #["-lSystem", "-o", out] ++
          (if addon then #["-export_dynamic"] else #[]))
      else
        let some linker ← locate "ld.lld" | throw (IO.userError "ld.lld required for Linux LLVM builds")
        let mode ← if addon then do
            let root := (← IO.getEnv "CLEVER_LINUX_SYSROOT").getD ""
            let arch := if arm then "aarch64" else "x86_64"
            let loader := if arm then "/lib/ld-linux-aarch64.so.1" else "/lib64/ld-linux-x86-64.so.2"
            let dirs := ["/lib/" ++ arch ++ "-linux-gnu", "/lib64", "/lib"]
            let some dir ← dirs.findM? (fun d => (FilePath.mk (root ++ d ++ "/libc.so.6")).pathExists)
              | throw (IO.userError "NativeAddon requires glibc; set CLEVER_LINUX_SYSROOT to the target sysroot")
            let lib := root ++ dir
            let dl := lib ++ "/libdl.so.2"
            pure (#["--export-dynamic", "--dynamic-linker", loader, lib ++ "/libc.so.6"] ++
              (if ← (FilePath.mk dl).pathExists then #[dl] else #[]))
          else pure #["-static", "--no-dynamic-linker"]
        Pkg.Build.phase timing "  ld" <| run linker (#["--gc-sections", "-pie", "-z", "noexecstack",
          "-z", "relro", "-z", "now", "-e", "_start"] ++
          (if cfg.strip then #["-s"] else #[]) ++ inputs ++ #["-o", out] ++ mode)
      return { cached := units.size - todo.size, compiled := todo.size }

/-- `link` for `clever c F --exe`: the exit code, with any error printed. -/
def buildShards (parts : Array CGU.Part) (out : String) (platform : Core.Platform)
    (keep : Bool) (profile : Option String) (jobs : Nat := 0) (useCache : Bool := true) :
    IO UInt32 := do
  try
    let cfg := Level.ofProfile profile
    match ← prepare parts (← toolchain platform cfg) cfg useCache keep with
    | .error e => throw (IO.userError e)
    | .ok units => discard <| link units out platform (if keep then some out else none) cfg jobs
    return 0
  catch e =>
    IO.eprintln s!"clever LLVM: {e}"
    return 2

/-- The runtime's declarations for `plan`, kept beside the objects by an earlier build. -/
private def abiPath (p : Plan) : IO FilePath := do
  let root ← Pkg.Build.cacheRoot
  return Pkg.Build.entryPath (root / "llvm-abi")
    (Hash.Fast.hexStr s!"abi v1\n{← Pkg.Build.compilerId root}\n{p.envKey}") ""

/-- The cached and the printed modules of a plan, as `prepare` gives them. With the caches, a
program whose runtime was compiled before does not lower it again. -/
private def units (p : Plan) (tc : Toolchain) (cfg : Level) (useCache all : Bool) :
    IO (Except String (Array Pkg.Build.CodeUnit)) := do
  unless useCache && p.fullRuntime && p.shards > 1 do
    match ← IO.lazyPure fun _ => p.parts with
    | .error e => return .error e
    | .ok parts => return ← prepare parts tc cfg useCache all
  let path ← abiPath p
  let abi? ← if Driver.incrVerify () then pure none else
    try pure (CGU.RuntimeAbi.parse? (← IO.FS.readFile path)) catch _ => pure none
  let timing := (← IO.getEnv "CLEVER_BUILD_TIMING") == some "1"
  match ← Pkg.Build.phase timing "  unit keys" (IO.lazyPure fun _ => p.parts abi?) with
  | .error e => return .error e
  | .ok parts =>
    let r ← Pkg.Build.phase timing "  print" (prepare parts tc cfg useCache all)
    if abi?.isNone then
      if let .ok us := r then if us.any (·.ir.isSome) then
        if let .ok rt := p.runtime.get.get then
          try Pkg.Build.writeAtomic path (CGU.runtimeAbi rt.flow).render.toUTF8 catch _ => pure ()
    return r

/-! ## wasm32 through clang -/

/-- clang for the wasm route and its identity: `CLEVER_CC` if set, else the first candidate whose
`--print-targets` lists wasm32 (Homebrew's LLVM first, which ships wasm-ld). Homebrew's is the
compiler itself, so what it answered is remembered while it is the same file; another may be a
shim in front of one that changes, so it is asked each time, and no ticket is written. -/
private def wasmCC : IO (Option (String × String)) := do
  if let some cc := (← IO.getEnv "CLEVER_CC").filter (!·.isEmpty) then
    Pkg.Direct.refuse
    return some (cc, ← Pkg.Build.ccId cc)
  let ask (cc : String) : IO String := do
    try
      let o ← IO.Process.output { cmd := cc, args := #["--print-targets"] }
      if o.exitCode == 0 && (o.stdout.splitOn "wasm32").length > 1 then return ← Pkg.Build.ccId cc
    catch _ => pure ()
    return "none"
  for cc in ["/opt/homebrew/opt/llvm/bin/clang", "/usr/local/opt/llvm/bin/clang"] do
    Pkg.Direct.file cc
    unless ← (cc : FilePath).pathExists do continue
    let id ← Pkg.Build.digestOnce (← Pkg.Build.cacheRoot) "wasm-cc" cc
      (fun s => s == "none" || Pkg.Build.isHex 32 s) (ask cc)
    if id != "none" then return some (cc, id)
  Pkg.Direct.refuse
  let id ← ask "clang"
  return if id == "none" then none else some ("clang", id)

/-- Compile and link the wasm32 C `csrc` into `out` with clang and these flags, or copy what the
same clang, linker, flags and C made before (`wasm/` of the build cache). An error is a message
and an exit code. -/
def wasmFromC (csrc : String) (flags : List String) (out : FilePath) (useCache : Bool := true) :
    IO (Except String Unit) := do
  let some (cc, id) ← wasmCC
    | return .error "no clang with the wasm32 target found; set CLEVER_CC"
  let ld ← match ← locate "wasm-ld" with
    | some p => pure ((← Pkg.Build.fileIdentity p).getD "")
    | none => pure ""
  -- (the linker names the module after the output file)
  let entry := Pkg.Build.entryPath ((← Pkg.Build.cacheRoot) / "wasm")
    (Hash.Fast.hexStr s!"clever-wasm v1\n{id}\n{ld}\n{" ".intercalate flags}\n{out.fileName}\n{csrc}") ".wasm"
  if useCache && (← entry.pathExists) then
    Pkg.Build.copyFile entry out false
    return .ok ()
  let r ← IO.FS.withTempDir fun dir => do
    let c := dir / "module.c"
    IO.FS.writeFile c csrc
    IO.Process.output { cmd := cc, args := (flags ++ ["-x", "c", c.toString, "-o", out.toString]).toArray }
  unless r.stderr.isEmpty do IO.eprint r.stderr
  if r.exitCode != 0 then return .error s!"{cc} failed (exit {r.exitCode})"
  -- (a build that warned warns again)
  if !r.stderr.isEmpty then Pkg.Direct.refuse
  else if useCache then
    try Pkg.Build.copyFile out entry false catch _ => pure ()
  return .ok ()

/-- This backend for `Pkg.Build` (`clever build`): its identity in the whole-build key is what
`link` reads of the machine, the tools and the SDK. `forced`: an explicit `--llvm`. -/
def native (cfg : Level) (cgu : Option Nat) (forced keep : Bool) (platform : String) :
    IO Pkg.Build.Native := do
  let stamp (tool : String) : IO String := do
    let some path ← locate tool | return s!"no {tool}"
    try Pkg.Build.fileStamp path catch _ => return path
  let darwin := platform == "darwin-arm64"
  let system ← if darwin then do
      let (sdk, version) ← try appleSDK catch _ => pure ("", "")
      pure s!"{← try Pkg.Build.fileStamp "/usr/bin/ld" catch _ => pure ""} {sdk} {version}"
    else stamp "ld.lld"
  return {
    id := s!"llvm v3 {platform} {reprStr cfg} cgu={cgu}\n{← stamp "opt"}\n{← stamp "llc"}\n{system}"
    forced, keep
    emit := fun core m host pf useCache all => do
      -- loading libLLVM takes as long as planning the units: side by side
      let tc ← IO.asTask (toolchain pf cfg)
      let timing := (← IO.getEnv "CLEVER_BUILD_TIMING") == some "1"
      match ← Pkg.Build.phase timing "  plan" (IO.lazyPure fun _ => plan core m host pf cgu (cfg.opt != "-O0") (!cfg.strip && !keep)) with
      | .error e => return .error e
      | .ok p =>
        let tc ← Pkg.Build.phase timing "  toolchain (joined)" (IO.ofExcept tc.get)
        let r ← units p tc cfg useCache all
        -- a build ends with its process: releasing the program here, reference by reference,
        -- costs as much as planning the units (`Main.finish`, `CLEVER_CLEAN_EXIT`)
        if (← IO.getEnv "CLEVER_CLEAN_EXIT") != some "1" then Runtime.forget (core, m, p)
        return r
    link := fun units out pf ll jobs => do
      let u ← link units out.toString pf ll cfg jobs
      return (u.cached, u.compiled) }

end Clever.Cli.LLVM
