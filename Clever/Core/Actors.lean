import Clever.Syntax.AST

/-!
# Clever.Core.Actors — `actor class` to data and functions (SPEC-v3 §10.2, owner `concurrency`)

Runs on the syntax tree before `Elab` (after `Caps.desugar`). An actor class

    actor class Counter(var n: U64) {
      fun inc(by: U64) { n = n + by }
      fun get(): U64 = n
    }

becomes the record of its state, `data Counter(val n: U64)` (still marked `isActor`), and one
ordinary function per member that takes every state field as a `&mut` parameter first:

    fun Counter$inc(n: &mut U64, by: U64) { n = n + by }
    fun Counter$get(n: &mut U64): U64 = n

so a member reads and assigns the state by name with no rewriting of its body, and the
members are logic (they are modelled and proven like any function). `Elab` types
`Counter(0u64).start()` as `ActorRef<Counter>` and `c.inc(1u64)` through such a ref as a
message (`clv$send$Counter$inc`, a suspension point); `Flow.Coro` runs the actor as a task
that handles one message per poll, in mailbox (FIFO) order.
-/

namespace Clever.Core.Actors

open Clever.Syntax

def desugar (p : Program) : Except String Program := do
  let mut out : Array Decl := #[]
  for d in p.decls do
    match d with
    | .data dd =>
      if !dd.isActor then out := out.push d; continue
      for f in dd.fields do
        unless f.mutable do
          throw (f.pos.errorAt s!"the state of `actor class {dd.name}` is `var` fields; write `var {f.name}: ..`")
      let state := dd.fields.map fun f => { f with mutable := false }
      out := out.push (.data { dd with fields := state, actorMembers := [] })
      for m in dd.actorMembers do
        if m.isExport || m.isExtern || m.isSuspend || m.isPartial || m.isInline || !m.tparams.isEmpty then
          throw (m.pos.errorAt s!"member `{m.name}` of `actor class {dd.name}` is a plain `fun` (no `export`, `extern`, `suspend`, `partial`, `inline` or type parameters)")
        for q in m.params do
          if dd.fields.any (·.name == q.name) then
            throw (q.pos.errorAt s!"parameter `{q.name}` of `{dd.name}.{m.name}` hides the actor's state field `{q.name}`")
        let fs : List Param := dd.fields.map fun f =>
          { pos := f.pos, name := f.name, mode := .refMut, ty := f.ty }
        out := out.push (.func { m with name := dd.name ++ "$" ++ m.name, params := fs ++ m.params })
    | _ => out := out.push d
  pure { p with decls := out.toList }

end Clever.Core.Actors
