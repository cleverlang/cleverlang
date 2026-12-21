import Clever.Cli.LLVM
import Clever.Flow.Serial

open Clever Clever.Flow Clever.Flow.Serial

-- Serial defines a Func codec only. Keep its bytes intact inside a module.
def envelope (m : Flow.Module) (platform : Core.Platform) : ByteArray := Id.run do
  let b := pushStr "CF04".toUTF8 (Backend.LLVM.triple (platform.arch == "aarch64") (platform.os == "darwin"))
  let b := pushList b (primTable m.funcs).keys.mergeSort pushStr
  let b := pushList b m.imports fun b im =>
    let b := pushStr (pushStr b im.name) im.module
    let b := pushList (pushList b im.params pushTy) im.results pushTy
    pushList (pushOpt b im.fixed pushNat) im.varSigned pushBool
  let b := pushList b m.datas fun b d =>
    pushNat (pushList (pushStr b d.name) d.bytes.toList ByteArray.push) d.align
  let b := pushList b m.sites.toList fun b s =>
    let b := pushNat (pushNat b s.pos.line) s.pos.col
    pushList ((pushStr b s.text).push (trapIdx s.reason).toUInt8) s.inlinedAt pushStr
  let b := pushOpt (pushNat (pushNat b m.limits.heap) m.limits.stack) m.limits.abstractStack pushNat
  let b := pushList b m.secretFns pushStr
  return pushList b m.funcs fun b f =>
    pushIds (encodeFuncInto id primText b f) f.secretParams

def compileFlow (src : String) (p : Core.Platform) (optimize : Bool := true) : Except String Flow.Module := do
  let core ← Driver.frontend src false (platform := p)
  let m ← Driver.toFlow core .c optimize [] (({} : Cli.Opts).flow "on")
  return Backend.C.dropUnreachable m

def executableFlow (src : String) (p : Core.Platform) (optimize : Bool := true) : Except String (ByteArray × String) := do
  let core ← Driver.frontend src false (platform := p)
  Driver.exeMainCheck core false
  let m ← Driver.toFlow core .c optimize [] (({} : Cli.Opts).flow "on")
  let app := Backend.C.dropUnreachable m
  let (u,sm) ← Driver.linuxModules core m {} p (directLLVM := true)
  let rt : Backend.LLVM.Runtime := {
    single := !u.sharedHeap, flow := Backend.C.dropUnreachable sm,
    globals := u.globals, args := ← Driver.initialCapabilities core }
  let ir ← Backend.LLVM.emitLLVM app (p.arch == "aarch64") (some rt) (p.os == "darwin")
  let blob := fun (b x : ByteArray) => (pushNat b x.size).append x
  let b := blob (blob "CX04".toUTF8 (envelope app p)) (envelope rt.flow p)
  let b := pushList (pushBool (pushBool b rt.single) false) rt.globals fun b (name,n,a) =>
    pushNat (pushNat (pushStr b name) n) a
  return (pushList b rt.args fun b a => blob b ⟨a⟩, ir)

def main (args : List String) : IO Unit := do
  let optimize := args.drop 2 != ["--no-opt"]
  if optimize && args.length != 2 then throw (IO.userError "unknown option")
  let [platform, manifest] := args.take 2 | throw (IO.userError "expected platform and tab-separated manifest")
  let some p := Core.Platform.ofCross? platform | throw (IO.userError "invalid platform")
  for row in (← IO.FS.lines manifest) do
    let parts := row.splitOn "\t"
    let [file, stem] := (parts.take 2) | throw (IO.userError "bad row")
    try
      let src ← Driver.loadSource file
      if parts[2]? == some "exe" then
        match executableFlow src p optimize with
        | .error e => throw (IO.userError e)
        | .ok (b,ir) =>
          IO.FS.writeBinFile (stem ++ ".flow") b
          IO.FS.writeFile (stem ++ ".ll") ir
          IO.println s!"{file}\tok\texe"
          continue
      let .ok m := compileFlow src p optimize | throw (IO.userError "frontend or Flow rejected")
      IO.FS.writeBinFile (stem ++ ".flow") (envelope m p)
      let .ok ir := Backend.LLVM.emitLLVM m (p.arch == "aarch64") (darwin := p.os == "darwin")
        | throw (IO.userError "LLVM rejected")
      IO.FS.writeFile (stem ++ ".ll") ir
      IO.println s!"{file}\tok\t{m.funcs.length}"
    catch e => IO.println s!"{file}\t{e}"
