/-!
# Clever.Core.Platform — the target of a build, for `targetOs()` / `targetArch()`

The two builtins name the operating system and the CPU a build is for (SPEC-v3 §7.3,
amended 2026-12-10). Elab folds them to `String` literals, and folds a comparison of one with
a literal (`targetOs() == "linux"`, combined with `!`, `&&`, `||`) to a `Bool` literal, so an
`if` or `when` on it keeps only the branch for this target: the other branch is checked but
not compiled, and the program makes no `uname()` call at run time.

| build | `targetOs()` | `targetArch()` |
|---|---|---|
| `clever c`, `--exe`, `clever build` (this machine) | `"darwin"` / `"linux"` | `"aarch64"` / `"x86_64"` |
| `clever build --platform linux-x86_64` / `linux-arm64` | `"linux"` | `"x86_64"` / `"aarch64"` |
| `clever wasm`, `clever wasm-c` | `"wasm"` | `"wasm32"` |
| `clever js` | `"js"` | `"js"` |
| `clever run`, `clever sim`, `clever script`, `clever lean`, `clever prove` | this machine's, as `clever c` |

The interpreter answers as the native build of this machine does, so `clever run` and the
executable of `clever c --exe` take the same branches.
-/

namespace Clever.Core

structure Platform where
  os : String
  arch : String
  deriving Repr, BEq, Inhabited

namespace Platform

/-- The machine `clever` runs on (the facts `Cross.hostPlatform` reads). -/
def host : Platform :=
  let t := System.Platform.target
  { os := if System.Platform.isOSX then "darwin"
          else if System.Platform.isWindows then "windows" else "linux"
    arch := if t.startsWith "aarch64" || t.startsWith "arm64" then "aarch64" else "x86_64" }

def wasm : Platform := { os := "wasm", arch := "wasm32" }
def js : Platform := { os := "js", arch := "js" }

/-- A `--platform` of `Cross.platforms` (`linux-x86_64`, `linux-arm64`); `none` for others. -/
def ofCross? (p : String) : Option Platform :=
  match p.splitOn "-" with
  | [os, arch] => some { os, arch := if arch == "arm64" then "aarch64" else arch }
  | _ => none

end Platform

end Clever.Core
