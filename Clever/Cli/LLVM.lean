import Lean.Data.Json
import Clever.Backend.LLVM
import Clever.Cli.Opts

namespace Clever.Cli.LLVM
open System (FilePath)
open Backend.LLVM

/-- The native Flow target historically named .c preserves all scalar and
vector widths. No source printer or native C toolchain is involved here. -/
def compile (src : String) (o : Opts) (opts : Flow.Optimize.Options)
    (platform : Core.Platform) (proven : List (String × Nat × String)) : Except String String := do
  let core ← Driver.frontend src o.host.caps (platform := platform)
  if o.exe then Driver.exeMainCheck core o.host.sandbox
  let m ← Driver.toFlow core .c o.optimizes proven opts
  if o.requireNoabort then Driver.checkNoAbortBuild core m
  let app := Backend.C.dropUnreachable m
  let arm := platform.arch == "aarch64"
  let darwin := platform.os == "darwin"
  if !o.exe then
    if (Backend.Sandbox.capsOf app).threads then throw "Threads requires --exe --llvm --cleverlibc"
    return ← emitLLVM app arm (darwin := darwin)
  let (u,sm) ← Driver.linuxModules core m o.host platform (directLLVM := true)
  let args ← Driver.initialCapabilities core
  let sandbox := if o.host.sandbox then
      let caps := Backend.Sandbox.capsOf m
      some (caps.fs, caps.net)
    else none

  let fpArgs := if (Backend.Sandbox.capsOf app).nativeAddon then Driver.addonFPArgs core else []
  let rt : Runtime := {
    sandbox, fpArgs, single := !u.sharedHeap
    flow := Backend.C.dropUnreachable sm, globals := u.globals, args }
  emitLLVM app arm (some rt) darwin

private def locate (tool : String) : IO (Option String) := do
  let dirs := ((← IO.getEnv "PATH").getD "").splitOn ":" ++
    ["/opt/homebrew/opt/llvm/bin", "/opt/homebrew/opt/lld/bin", "/usr/local/opt/llvm/bin"]
  for d in dirs do
    if d.isEmpty then continue
    let path := (d : FilePath) / tool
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
    if !path.isEmpty && (← (root / "usr/lib/libSystem.tbd").pathExists) then
      let info ← IO.FS.readFile (root / "SDKSettings.json")
      if let .ok json := Lean.Json.parse info then
        if let .ok v := json.getObjValAs? String "Version" then return (path,v)
  throw (IO.userError "set SDKROOT to a macOS SDK with libSystem.tbd")

/-- Position-independent object code for both platform ABIs. Never fall
back to a compiler driver when an LLVM tool is missing. -/
def build (ir out : String) (platform : Core.Platform) (keep release : Bool) : IO UInt32 := do
  try
    let arm := platform.arch == "aarch64"
    let darwin := platform.os == "darwin"
    let some opt ← locate "opt" | throw (IO.userError "opt required for LLVM builds")
    let some llc ← locate "llc" | throw (IO.userError "llc required for LLVM builds")
    let triple := Backend.LLVM.triple arm darwin
    IO.FS.withTempDir fun dir => do
      let ll := if keep then out ++ ".ll" else (dir / "module.ll").toString
      let bc := (dir / "module.bc").toString
      let obj := (dir / "module.o").toString
      IO.FS.writeFile ll ir
      let level := if release then "-O3" else "-O2"
      run opt #[level, ll, "-o", bc]
      let archFlags := if darwin then #["-mattr=+lse,-outline-atomics"]
        else if arm then #["-mattr=-outline-atomics"] else #[]
      run llc (#[level, "-mtriple=" ++ triple, "-filetype=obj", "-function-sections",
        "-data-sections", "-relocation-model=pic"] ++ archFlags ++ #[bc, "-o", obj])
      let addon := ir.contains "declare ptr @dlopen("
      if darwin then
        let (sdk,version) ← appleSDK
        run "/usr/bin/ld" (#["-arch","arm64","-platform_version","macos","15.0",version,
          "-syslibroot",sdk,"-pie","-dead_strip",obj,"-lSystem","-o",out] ++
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
            pure (#["--export-dynamic","--dynamic-linker",loader,lib ++ "/libc.so.6"] ++
              (if ← (FilePath.mk dl).pathExists then #[dl] else #[]))
          else pure #["-static","--no-dynamic-linker"]
        run linker (#["--gc-sections","-pie","-z","noexecstack","-z","relro","-z","now","-e","_start"] ++
          (if release then #["-s"] else #[]) ++ #[obj,"-o",out] ++ mode)
      return 0
  catch e =>
    IO.eprintln s!"clever LLVM: {e}"
    return 2

end Clever.Cli.LLVM
