# Syntax and package wiring

In `package cleverc`, import `self.syntax.*` and `self.pkg.*`. The fallible calls below return `Result<T,String>`. Preserve the error string until display.

| Call | Success type and use |
| --- | --- |
| `tokenize(&String)`, `tokenizeAt(&String,U64,U64)` | `Buf<Token>` including EOF. `Token(tok: Tok, pos: Pos, stop: Pos)` uses one-based scalar positions and exclusive stops. |
| `tokenizeShift(&String,U64,U64,U64)` | The tokens of `tokenizeAt` with lines moved down by the last argument. Messages keep the lines of the file. |
| `splitHeader(&Buf<Token>)` | `HeaderSplit(header,rest)` with `Header(pkg,imports)` and `Import(pos,path,names,pub,aliases)`. |
| `headerCut(&Buf<Token>)`, `stripModifiersFrom(&Buf<Token>,U64)` | The same without a copy of the tokens: `HeaderCut(header,next)`, then the modifiers from index `next`. |
| `stripModifiers(&Buf<Token>)` | `Stripped(toks,mods)` with `Buf<LocatedModifier>`. Pass the remaining tokens to `parseTokens`. |
| `parseTokens(Buf<Token>)`, `parseProgram(&String)`, `parseScript(&String)` | `Parsed(program: Program, arena: SyntaxArena, stmts: Buf<U64>)`. Only scripts have top-level statements. |
| `parseToml(&String)`, `parseManifest(&String,&String)` | `Toml(sections,values)` with indexed `TVal` children, or `Manifest` from file name and text. |
| `loadSource(&mut Fs,&String,&LoadOptions)`, `loadSourceText(&mut Fs,&String,&String,&LoadOptions)` | `String` from path or path and buffer. Use `isCombined` to choose `resolve` or `parseProgram`. |
| `loadPackage(&mut Fs,&String,&LoadOptions)` | `LoadedPackage(src,manifest,pkgs)` from a directory. `pkgs` is a `Buf<PkgInfo>`. |
| `resolve(&String,Options)` | `Resolved(prog,owner,transparent,segs,rootPkg,lawText,toks,reexported,publicKeys,arena)`. `Options(wholePackage,depLaws)` defaults to false for both flags. |
| `resolveParsed(&String,&Segments,Options,ParsedFiles)` | `resolve` for files that are parsed already. `parseFilesJobs` in [`../wire/parse_files.clvr`](../wire/parse_files.clvr) and `resolveImages` in [`../wire/resolve_files.clvr`](../wire/resolve_files.clvr) parse and resolve on several threads, with the same result. |
| `parseLock(&String)` | `LockFile(toolchain,deps)`. Use `LockFile.render()` and `diff(&LockFile,&LockFile)`. |
| `build(&mut Fs,&mut Clock,&mut Out,&Args,&mut D,&BuildContext,&BuildRequest)` | `BuildResult`. Construct the request with `buildRequest(name,src,out)` and implement `D: BuildDriver`. |

Keep the arena with its program. `Program.decls` and recursive edges use zero-based `U64` indices. Read `TypeExpr`, `Expr`, `LValue`, `Stmt` and `Decl` from `types`, `exprs`, `lvalues`, `stmts` and `decls` respectively. Use `syntaxArena()` for an empty arena. Arbitrary-precision literals use canonical decimal strings. `reprTokens` and `reprProgram` reproduce the reference representations.

Use paths relative to one filesystem view. Set `loadOptions().stdDir` to the toolchain standard library within that view. The other fields are `store`, `consensus` and `overrides`. Apply `relocate(src,error)` before `diagForDisplay(error)`.

`surface(&Resolved,&LockInput)` and `capUses(&Resolved,&LockInput)` need checked Core projections. Supply canonical hash entries without prefixes, concrete then generic functions and implementations, operations in fold order, capability/model pairs, world capabilities, laws and holder type representations. `BuildDriver` retains compiler intermediates and supplies Cross, process, permission and driver operations.

## Release checks

Run `tests/mirror/pkg_smoke.clvr` with the release tests directory as the filesystem root and `leanmodel/packages/deep/app` as the argument. The lock and build smoke drivers take no arguments. For native corpus comparisons use bytewise sorted relative paths and hash stdout with SHA-256.

| Driver and working directory | Input | Expected digest at `39ce9600` |
| --- | --- | --- |
| `syntax_smoke --repr` in `tests` | All 1,402 `.clvr` and `.clvs` paths without a leading `./` | `694ab148447a5782d097b5e6fcba0426aefa125c05788de661bd4d8164761826` |
| `package_cases` at the release root | All 80 directories containing `tests/**/clever.toml`, including `tests` | `f6cf2942cf3742431c033cac3cfa83684ada3dc81648aa4de3c5637d06fcc1c0` |
| `package_cases` at the release root | `tests/cases/std_strings.clvr tests/io/sysfs.clvr` in that order | `f6b518806cf22ba30b290e6a203ffd69add3917964607ffd2f557bf4f1ff2aa7` |
