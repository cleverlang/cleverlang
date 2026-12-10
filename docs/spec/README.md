# Specifications

The contracts the compiler was built against, kept because the source cites them by section
(`SPEC-v3 §9.3` and the like, in about a thousand files). To learn the language, read the
[book](../book/README.md); these files are for implementers.

| File | What |
|---|---|
| [SPEC-v1.md](SPEC-v1.md) | slices, tuples, carries, contracts, vectors, hardware intrinsics, `Secret<T>`, proofs: what real cryptography needs |
| [SPEC-v2.md](SPEC-v2.md) | proof-based check removal, signed integers, constant generics and compile-time evaluation, views, `while` and `break`, scheduling and lanes |
| [SPEC-v3.md](SPEC-v3.md) | everything else: sum types, heap memory and collections, polymorphism and traits, effects and capabilities, GPU, trust reports, CleverScript, packages, the kernel, concurrency, the JS target, the curve kit, the standard library |
| [GATE0.md](GATE0.md) | the metatheory check behind the kernel (`proofs/gate0/`) |

Each file extends the one before it, and the later file wins where they disagree. The base
language they extend (the first `SPEC-v0.md`) is described in the book's
[reference chapter](../book/08-v01-reference.md).

They are records as well as contracts: each section says what was built and when. Paths,
measurements and section numbers of other documents in them refer to the repository as it was
when the section was written. Files they name that are gone are in git at `c8cbad41`, at
these paths: `docs/vision/{THESIS,PITCH,DESIGN,ROADMAP}.md`, `docs/spec/SPEC-v0.md`,
`docs/perf/PERF.md`, and the root receipt files (`*_READY.md`). For example,
`git show c8cbad41:docs/vision/DESIGN.md`. The current measurements are in [BENCHMARKS.md](../../BENCHMARKS.md).
