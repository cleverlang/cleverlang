/-!
# Clever.Cli.Runtime — `clever runtime`

    clever runtime DIR     write this compiler's C runtime and standard library into DIR,
                           print DIR

The C a build emits links against the runtime files (`clever cuda` output against
`clever_cuda.c`, `par for` and tasks against `clever_rt.c`, ...), and a program that writes
`import std.*` needs package `std` (`DIR/std`, for `[deps]` of its `clever.toml`). Both are
embedded in the compiler, so a project outside this repository gets exactly the versions its
compiler was built with:

    RT := $(shell $(CLEVER) runtime build/clever-runtime)
    cc -O3 -I$(RT) out.c $(RT)/clever_cuda.c -lcuda -lnvrtc -lm -lpthread

Lake does not track `include_str`: after editing a runtime or `lib/std` file, edit this
comment too (rev 31) so the binary is rebuilt with it.
-/

namespace Clever.Cli.Runtime

def usage : List String := ["clever runtime DIR    (the C runtime and package std, for builds outside this repository)"]

/-- `(file name, contents)` of every runtime file. -/
def files : List (String × String) := [
  ("clever_rt.h", include_str "../../runtime/clever_rt.h"),
  ("clever_rt.c", include_str "../../runtime/clever_rt.c"),
  ("clever_heap.h", include_str "../../runtime/clever_heap.h"),
  ("clever_heap_host.h", include_str "../../runtime/clever_heap_host.h"),
  ("clever_io.c", include_str "../../runtime/clever_io.c"),
  ("clever_prof.h", include_str "../../runtime/clever_prof.h"),
  ("clever_prof.c", include_str "../../runtime/clever_prof.c"),
  ("clever_cuda.h", include_str "../../runtime/clever_cuda.h"),
  ("clever_cuda.c", include_str "../../runtime/clever_cuda.c"),
  ("clever_metal.h", include_str "../../runtime/clever_metal.h"),
  ("clever_metal.m", include_str "../../runtime/clever_metal.m"),
  ("clever_rt.mjs", include_str "../../runtime/clever_rt.mjs")]

/-- `(file name, contents)` of package `std` (`lib/std`). -/
def stdFiles : List (String × String) := [
  ("algebra.clvr", include_str "../../lib/std/algebra.clvr"),
  ("async.clvr", include_str "../../lib/std/async.clvr"),
  ("base64.clvr", include_str "../../lib/std/base64.clvr"),
  ("bignum.clvr", include_str "../../lib/std/bignum.clvr"),
  ("clever.toml", include_str "../../lib/std/clever.toml"),
  ("collections.clvr", include_str "../../lib/std/collections.clvr"),
  ("dma.clvr", include_str "../../lib/std/dma.clvr"),
  ("floattext.clvr", include_str "../../lib/std/floattext.clvr"),
  ("hash.clvr", include_str "../../lib/std/hash.clvr"),
  ("hashmap.clvr", include_str "../../lib/std/hashmap.clvr"),
  ("io.clvr", include_str "../../lib/std/io.clvr"),
  ("json.clvr", include_str "../../lib/std/json.clvr"),
  ("log.clvr", include_str "../../lib/std/log.clvr"),
  ("math.clvr", include_str "../../lib/std/math.clvr"),
  ("path.clvr", include_str "../../lib/std/path.clvr"),
  ("strings.clvr", include_str "../../lib/std/strings.clvr"),
  ("time.clvr", include_str "../../lib/std/time.clvr"),
  ("unsafe_buf.clvr", include_str "../../lib/std/unsafe_buf.clvr")]

def run (dir : String) : IO UInt32 := do
  try
    IO.FS.createDirAll (System.FilePath.mk dir / "std")
    for (name, text) in files ++ stdFiles.map fun (n, t) => ("std/" ++ n, t) do
      let path := System.FilePath.mk dir / name
      -- unchanged files keep their time stamps, so builds that depend on them stay fresh
      let old ← if ← path.pathExists then IO.FS.readFile path else pure ""
      if old != text then IO.FS.writeFile path text
    IO.println (← IO.FS.realPath dir)
    return 0
  catch e =>
    IO.eprintln s!"clever runtime: cannot write {dir}: {e}"
    return 2

def dispatch (argv : List String) : Option (IO UInt32) :=
  match argv with
  | ["runtime", dir] => some (run dir)
  | _ => none

end Clever.Cli.Runtime
