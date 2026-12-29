"""Regenerate src/core/elab_own.clvr (private copies of what the elaborator reads) and
src/core/elab_delta.clvr (what the elaboration of one function adds, as words) from the declarations."""
from pathlib import Path
import re

core = Path(__file__).resolve().parents[1] / "src/core"
schema = "\n".join((core / f"{p}.clvr").read_text() for p in ("index", "types", "core", "elab_syntax", "elab_state", "names", "elab_range"))
types = {}
for kind, name, body in re.findall(r"^(enum|data) (\w+)\s*(\{[^}]*\}|\(.*?\)$)", schema, re.M | re.S):
    if kind == "enum":
        arms = [(t, f) for t, f in re.findall(r"(\w+)(\((?:[^()]|\([^)]*\))*\))?", body[1:-1])]
    else:
        arms = [("", body)]
    types[name] = [(t, re.findall(r"val (\w+): ([\w<>?]+)", f)) for t, f in arms]
SCALAR = ("U8", "U64", "U128", "I64", "Bool")


def key(t):
    if t.endswith("?"):
        return "Opt" + key(t[:-1])
    return "Buf" + key(t[4:-1]) if t.startswith("Buf<") else t


def flat(t):
    """No heap value inside, so a borrowed value can be copied as it is."""
    if t.endswith("?"):
        return flat(t[:-1])
    if t.startswith("Buf<") or t == "Bytes":
        return False
    return t in SCALAR or all(flat(ty) for _, fs in types[t] for _, ty in fs)


# What a U64 of the syntax names: a node of the arena `take` copies, or nothing it renumbers.
def syn(owner, tag, field):
    if owner == "SyntaxTypeExpr" or field in ("ty", "tyArgs", "ret", "lane", "lanes", "index", "bits", "bytes", "texts", "n", "discr"):
        return ""
    if tag == "BufCons" and field == "elem":
        return ""
    if field == "target" or (owner == "SyntaxLValue" and field == "base"):
        return "LV"
    if field == "stmts" or (field == "body" and (owner == "SyntaxStmt" or tag == "Lambda")):
        return "S"
    if owner in ("SyntaxExpr", "SyntaxStmt", "SyntaxLValue", "SyntaxArg", "SyntaxWhenArm", "SyntaxWhenSArm", "SyntaxWhenPat",
                 "SyntaxChunkSrc", "SyntaxParam", "SyntaxField", "PosExpr", "SyntaxEnsures", "SyntaxLoopInv",
                 "FunDecl", "SyntaxFunBody"):
        return "E"
    return ""


# What a U64 of Core names: type, labels, expression, place, statement, or a plain number.
def ref(owner, tag, field):
    if field in ("ty", "elemTy") or (field == "ret" and owner in ("Func", "HostSig")):
        return "T"
    if owner == "Ty":
        return "T" if field in ("elem", "elems", "args") else ""
    if owner == "InstanceOf" or owner == "Instance":
        return "T"
    if owner == "HostSig" or (owner == "ChunkBind" and field == "elem"):
        return "T"
    if field in ("labels", "retLabels") or owner == "Labels":
        return "L"
    if (owner == "Expr" and field == "places") or (owner, tag, field) == ("Expr", "OfPlace", "p"):
        return "P"
    if owner == "Place":
        return "P" if field == "base" else "E" if field in ("idx", "off", "n") else ""
    if owner == "CallArg":
        return "P" if field == "p" else "E"
    if owner == "ChunkBind":
        return "P" if field == "src" else ""
    if field == "stmts" or (owner == "Stmt" and field == "body"):
        return "S"
    if (owner, tag, field) == ("Stmt", "Assign", "place"):
        return "P"
    if owner == "Expr":
        return "E" if field in ("arg", "args", "lhs", "rhs", "recv", "arr", "idx", "fields", "elems", "elem", "cond", "thenE",
                                "elseE", "result", "scrut", "fallback", "e") else ""
    if owner == "CaseArm":
        return "E" if field == "body" else ""
    if owner == "Stmt":
        return "E"
    if field in ("clause", "claim", "decreaseBy") or (owner == "Func" and field == "body"):
        return "E"
    return ""


def when(t, arms, line):
    """One `when` over the variants of t, or the only constructor of a data class."""
    if arms[0][0] == "":
        return line("", arms[0][1], t)
    return ["  when (x) {"] + [f"    is {t}.{tag} -> " + line(tag, fs, f"{t}.{tag}") for tag, fs in arms] + ["  }"]


# ---- private copies ----
own = []
seen = set()


def copy(t, x):
    """An expression for a private copy of x."""
    if flat(t):
        return x
    if t == "Bytes":
        return f"ownBytes({x})"
    if t == "Buf<U64>":
        return f"ownWords({x})"
    n = key(t)
    if n not in seen:
        seen.add(n)
        out = [f"partial fun own{n}(x: &{t}): {t} {{"]
        if t.endswith("?"):
            out += ["  when (x) {", f"    is Some -> Some({copy(t[:-1], 'x.value')})", "    null -> null", "  }"]
        elif t.startswith("Buf<"):
            out += [f"  var r = {t}.withCapacity(x.len)", f"  for (j in 0u64 until x.len) {{ r.push({copy(t[4:-1], 'x[j]')}) }}", "  r"]
        else:
            def line(tag, fs, ctor):
                c = ctor + ("(" + ",".join(copy(ty, f"x.{f}") for f, ty in fs) + ")" if fs else "")
                return c if tag else ["  " + c]
            out += when(t, types[t], line)
        own.append("\n".join(out + ["}"]))
    return f"own{n}({x})"


def renumbers(t):
    """Does t hold nodes that `take` gives new numbers?"""
    if t.endswith("?"):
        return renumbers(t[:-1])
    if t.startswith("Buf<"):
        return renumbers(t[4:-1])
    if t not in types or not (t.startswith("Syntax") or t in ("PosExpr", "FunDecl")):
        return False
    return any((syn(t, tag, f) if "U64" in ty else renumbers(ty)) for tag, fs in types[t] for f, ty in fs)


def take(t, x, k=""):
    """The same with the syntax below it copied too. k: what a U64 names."""
    if "U64" in t and not k or "U64" not in t and not renumbers(t):
        return copy(t, x)
    if t == "U64":
        return f"this.take{k}(s,{x})"
    n = key(t) + (k if "U64" in t else "")
    if "take" + n not in seen:
        seen.add("take" + n)
        out = [f"partial fun SyntaxArena.take{n}(&mut this,s: &SyntaxArena,x: &{t}): {t} {{"]
        if t.endswith("?"):
            out += ["  when (x) {", f"    is Some -> Some({take(t[:-1], 'x.value', k)})", "    null -> null", "  }"]
        elif t.startswith("Buf<"):
            out += [f"  var r = {t}.withCapacity(x.len)", f"  for (j in 0u64 until x.len) {{ r.push({take(t[4:-1], 'x[j]', k)}) }}", "  r"]
        else:
            def line(tag, fs, ctor):
                c = ctor + ("(" + ",".join(take(ty, f"x.{f}", syn(t, tag, f)) for f, ty in fs) + ")" if fs else "")
                return c if tag else ["  " + c]
            out += when(t, types[t], line)
        own.append("\n".join(out + ["}"]))
    return f"this.take{n}(s,{x})"


def head():
    """A function's declaration for its callers: no body and no clauses. Its parameters are given."""
    fs = []
    for f, ty in types["FunDecl"][0][1]:
        fs.append("ps" if f == "params" else "ownStub(x.body)" if f == "body" else
                  f"{ty}()" if f in ("preconditions", "postconditions", "decreaseBy", "loopInvs") else copy(ty, f"x.{f}"))
    own.append("partial fun ownHead(x: &FunDecl,ps: Buf<SyntaxParam>): FunDecl {\n  FunDecl(" + ",".join(fs) + ")\n}")


copy("SyntaxTypeExpr", "")
head()
for t in ("SyntaxExpr", "SyntaxStmt", "SyntaxLValue", "FunDecl", "Buf<SyntaxParam>", "Buf<SyntaxField>", "Buf<SyntaxVariant>"):
    take(t, "")
for t in ("Buf<SyntaxTypeExpr>", "Buf<Ty>", "Buf<Labels>", "Buf<Value>", "Buf<Expr>", "Buf<Place>", "Buf<Stmt>", "Buf<Const>",
          "Buf<NamedConst>", "Buf<NamedValue>", "Buf<DataDef>", "Buf<Func>", "Buf<NamedFunc>", "Buf<NamedSig>",
          "Buf<CallEdges>", "Buf<Instance>", "Buf<TraitInfo>", "Buf<ImplInfo>", "Buf<NamedTy>", "Buf<NamePair>",
          "Buf<FnType>", "Buf<PosAlias>", "Buf<PosName>", "Buf<DeclIndex>", "Buf<U8>", "Buf<Buf<U64>>", "Buf<Bytes>?"):
    copy(t, "")
(core / "elab_own.clvr").write_text('''package cleverc

// Generated by scripts/elab_codec.py. Private copies of syntax and Core for the workers of
// elab_jobs.clvr: a task may read its parent's values but not share them (SPEC-v3 10.2).
// `own..` keeps every node number. `take..` copies the syntax below a value into `this`, with
// numbers of its own.
partial fun ownBytes(x: &Bytes): Bytes = corePart(x,0,x.len)
partial fun ownWords(x: &Buf<U64>): Buf<U64> {
  var r = Buf<U64>.withCapacity(x.len)
  r.append(x)
  r
}
partial fun ownStub(x: &SyntaxFunBody): SyntaxFunBody {
  when (x) {
    is SyntaxFunBody.Expr -> SyntaxFunBody.Expr(0)
    is SyntaxFunBody.Block -> SyntaxFunBody.Block(x.pos,Buf<U64>())
    is SyntaxFunBody.None -> SyntaxFunBody.None
  }
}
partial fun SyntaxArena.takeE(&mut this,s: &SyntaxArena,id: U64): U64 {
  val x = this.takeSyntaxExpr(s,s.exprs[id])
  this.exprs.push(x)
  this.exprs.len-1
}
partial fun SyntaxArena.takeS(&mut this,s: &SyntaxArena,id: U64): U64 {
  val x = this.takeSyntaxStmt(s,s.stmts[id])
  this.stmts.push(x)
  this.stmts.len-1
}
partial fun SyntaxArena.takeLV(&mut this,s: &SyntaxArena,id: U64): U64 {
  val x = this.takeSyntaxLValue(s,s.lvalues[id])
  this.lvalues.push(x)
  this.lvalues.len-1
}
''' + "\n".join(own) + "\n")

# ---- what a function adds ----
delta = []
done = set()


def codec(t, k=""):
    """Emit the codec of t; return the calls that write x and read a value. k: what a U64 names,
    `W` for a number that may need 64 bits."""
    if t == "U64" and k == "W":
        return (lambda x: f"o.long({x})"), "this.long()"
    if t == "U64":
        rd = f"this.id{k}()" if k else "this.next()"
        return (lambda x: f"o.w.push({x}.truncU32())"), rd
    prim = {"Bool": ("o.flag({})", "this.next() != 0"), "U128": ("o.wide({})", "this.wide()"), "Bytes": ("o.name({})", "this.name()")}
    if t in prim:
        w, r = prim[t]
        return (lambda x: w.format(x)), r
    n = key(t) + (k if "U64" in t else "")
    if n not in done:
        done.add(n)
        w = [f"partial fun put{n}(o: &mut DeltaOut,x: &{t}) {{"]
        r = [f"partial fun DeltaIn.get{n}(&mut this): {t} {{"]
        if t.endswith("?"):
            pw, pr = codec(t[:-1], k)
            w += ["  when (x) {", f"    is Some -> {{ o.w.push(1); {pw('x.value')} }}", "    null -> o.w.push(0)", "  }"]
            r += [f"  if (this.next() == 0) null else Some({pr})"]
        elif t.startswith("Buf<"):
            pw, pr = codec(t[4:-1], k)
            w += ["  o.w.push(x.len.truncU32())", f"  for (j in 0u64 until x.len) {{ {pw('x[j]')} }}"]
            r += ["  val n = this.next()", f"  var r = {t}.withCapacity(n)", f"  for (j in 0u64 until n) {{ r.push({pr}) }}", "  r"]
        else:
            arms = types[t]
            enum = arms[0][0] != ""
            if enum:
                w.append("  when (x) {")
                r.append("  when (this.next()) {")
            for i, (tag, fs) in enumerate(arms):
                cs = [codec(ty, (ref(t, tag, f) or ("" if t == "Pos" or tag == "BufLit" else "W")) if "U64" in ty else "") for f, ty in fs]
                puts = [c[0](f"x.{f}") for c, (f, _) in zip(cs, fs)]
                ctor = t + ("." + tag if tag else "") + ("(" + ",".join(c[1] for c in cs) + ")" if fs else "")
                if enum:
                    w.append(f"    is {t}.{tag} -> {{ " + "; ".join([f"o.w.push({i})"] + puts) + " }")
                    r.append(f"    {'else' if i+1 == len(arms) else i} -> {ctor}")
                else:
                    w += ["  " + p for p in puts]
                    r.append("  " + ctor)
            if enum:
                w.append("  }")
                r.append("  }")
        delta.append("\n".join(w + ["}"] + r + ["}"]))
    return (lambda x: f"put{n}(o,{x})"), f"this.get{n}()"


for t in ("Ty", "Labels", "DataDef", "Instance", "Expr", "Place", "Stmt", "Func", "Buf<NamePos>"):
    codec(t)
(core / "elab_delta.clvr").write_text('''package cleverc

// Generated by scripts/elab_codec.py. What the elaboration of one function adds to the tables, as
// words: a task hands back flat data only. Nodes keep their numbers in the worker; the reader
// moves those past the shared start to their place in the program's tables. Each distinct name
// is in the message once and shared by all nodes that hold it.
data DeltaOut(val w: Buf<U32>,val names: NameIndex)
// at: next word. For types, expressions, places, statements and labels: the first number that is
// the worker's own, and for all but types the distance to its number in the program.
data DeltaIn(val w: Buf<U32>,val at: U64,val names: Buf<Bytes>,val types: Buf<U64>,val tb: U64,
  val eb: U64,val es: U64,val pb: U64,val ps: U64,val sb: U64,val ss: U64,val lb: U64,val ls: U64)
partial fun DeltaOut.flag(&mut this,x: Bool) { this.w.push(if (x) 1 else 0) }
partial fun DeltaOut.long(&mut this,x: U64) {
  this.w.push(x.truncU32())
  this.w.push((x >> 32).truncU32())
}
partial fun DeltaOut.wide(&mut this,x: U128) {
  for (j in 0u64 until 4u64) { this.w.push((x >> (32*j).toU128()).truncU32()) }
}
partial fun DeltaOut.name(&mut this,x: &Bytes) {
  var k = this.names.find(x)
  if (k == 0) { this.names.add(ownBytes(x)); k = this.names.names.len }
  this.w.push((k-1).truncU32())
}
partial fun DeltaIn.next(&mut this): U64 {
  val x = this.w[this.at].toU64()
  this.at = this.at+1
  x
}
partial fun DeltaIn.long(&mut this): U64 {
  val x = this.next()
  x | (this.next() << 32)
}
partial fun DeltaIn.wide(&mut this): U128 {
  var x = 0u128
  for (j in 0u64 until 4u64) { x = x | (this.next().toU128() << (32*j).toU128()) }
  x
}
partial fun DeltaIn.name(&mut this): Bytes {
  val k = this.next()
  this.names[k].share()
}
partial fun DeltaIn.idT(&mut this): U64 {
  val x = this.next()
  if (x < this.tb) x else this.types[x-this.tb]
}
partial fun DeltaIn.idE(&mut this): U64 {
  val x = this.next()
  if (x < this.eb) x else x+this.es
}
partial fun DeltaIn.idP(&mut this): U64 {
  val x = this.next()
  if (x < this.pb) x else x+this.ps
}
partial fun DeltaIn.idS(&mut this): U64 {
  val x = this.next()
  if (x < this.sb) x else x+this.ss
}
partial fun DeltaIn.idL(&mut this): U64 {
  val x = this.next()
  if (x < this.lb) x else x+this.ls
}
''' + "\n".join(delta) + "\n")
