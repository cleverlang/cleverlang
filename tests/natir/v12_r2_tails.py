#!/usr/bin/env python3
"""What lib/nat does to AArch64 code behind the register allocator (emit_a64.clvr): copies of short tails, tests and
compares whose outcome is known, sums near one that a register has, branches that do not reach.

    python3 tests/natir/v12_r2_tails.py path/to/cleverc [--seed S]

  random      programs of random control flow (loops in loops, loops with several ways in, switches, short blocks that
              many others jump to, tests of constants), each result compared with the interpreter in this file:
              -O2 and -O3, both allocators, branches as short as they can be and all of them long
  conditions  the ten conditions in 32 and 64 bits on constants around the edges, compared with an immediate and with
              another constant
  reach       functions of more than 32 KiB and 1 MiB: a branch gets a longer form when it needs one, and only then
  shape       a loop of handlers has no jump to a shared test left
  broken      each of those rules broken on purpose: the programs above notice every one (AArch64 hosts)

The images of the random programs and of the conditions also pass Weave's replay of their final bytes, for the three
targets with both allocators. The driver that replays is built from a copy of lib/nat. (That replay is about where code
goes and what it may touch, not about values: it takes the images of the broken rules as well. So the results count.)
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import os
import platform
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
HERE = {("Darwin", "arm64"): "darwin-arm64", ("Linux", "x86_64"): "linux-x86_64", ("Linux", "aarch64"): "linux-arm64"}[platform.system(), platform.machine()]
TARGETS = [["--target", "darwin-arm64"], ["--target", "linux-x86_64"], ["--target", "linux-x86_64", "--cpu=v3"]]
M = (1 << 64) - 1
CC = "eq ne ult ule ugt uge slt sle sgt sge".split()
EDGE = [0, 1, 2, 3, 7, 8, 255, 4095, 4096, 4097, 0xFFFF, 0x10000, 0xFFF000, 0x1000000, 2**31 - 1, 2**31, 2**31 + 1, 2**32 - 1, 2**32, 2**63 - 1, 2**63,
        2**63 + 1, M, M - 1, -4095 & M, -4096 & M, -4097 & M, -0xFFF000 & M]
ALU = {"add": lambda x, y: x + y, "sub": lambda x, y: x - y, "mul": lambda x, y: x * y, "and": lambda x, y: x & y, "or": lambda x, y: x | y,
       "xor": lambda x, y: x ^ y, "shl": lambda x, y: x << y, "lshr": lambda x, y: x >> y}
bad = []


def check(ok, why, more=""):
    print("ok " if ok else "BAD", why, "" if ok else str(more)[:600], flush=True)
    if not ok:
        bad.append(why)


# ---- programs: blocks of (instructions, end), nv, the names of those variables that have 32 bits. The variables are v0.., the one
# after the nv-th is the fuel. The first operand is where the result goes, an operand is the name of a variable or a number

def holds(cc, w, x, y):
    x, y = x & ((1 << w) - 1), y & ((1 << w) - 1)
    if cc[0] == "s":
        x, y = x ^ 1 << w - 1, y ^ 1 << w - 1
    return {"eq": x == y, "ne": x != y, "lt": x < y, "le": x <= y, "gt": x > y, "ge": x >= y}[cc[-2:]]


def mixed(x):
    return (x * 0x9E3779B97F4A7C15 & M) ^ (x >> 7)


class Values(dict):
    def __setitem__(self, k, x):
        dict.__setitem__(self, k, x & 0xFFFFFFFF if k in self.short else x)


def interpret(blocks, nv, short, seed, fuel):
    v = Values()
    v.short = short
    for k in range(nv):
        v[f"v{k}"] = seed * (2 * k + 1) & M
    v[f"v{nv}"] = fuel
    mem = [seed ^ k for k in range(8)]
    get = lambda x: v[x] if isinstance(x, str) else x
    test = lambda c: get(c[1]) >> c[2] & 1 == 1 if c[0] == "bit" else holds(c[0], c[1], get(c[2]), get(c[3]))
    b = 0
    while True:
        ins, end = blocks[b]
        for op, d, *a in ins:
            if op == "set":
                v[d] = get(a[0])
            elif op == "load":
                v[d] = mem[get(a[0]) & 7]
            elif op == "store":
                mem[get(d) & 7] = get(a[0])
            elif op == "call":
                v[d] = mixed(get(a[0]))
            elif op == "select":
                v[d] = get(a[1] if test(a[0]) else a[2])
            elif op == "bool":
                v[d] = int(test(a[0]))
            else:
                m = (1 << 32) - 1 if op[-1] == "w" else M
                v[d] = ALU[op.rstrip("w")](get(a[0]) & m, get(a[1]) & m) & m
        if end[0] == "ret":
            h = 0
            for k in range(nv):
                h = (h * 31 & M) ^ v[f"v{k}"]
            return h
        b = end[1] if end[0] == "br" else end[2 if test(end[1]) else 3] if end[0] == "if" else end[2][get(end[1])] if get(end[1]) < len(end[2]) else end[3]


# (its eight words of memory are on the stack, or those that the third parameter points to)
def written(name, blocks, nv, short, stack):
    out, n = [f"fun @{name}(i64, i64, i64): i64 noinline {{", "  slot #0 size 64 align 8"] + [f"  var #{k} {'i32' if f'v{k}' in short else 'i64'}" for k in range(nv + 2)], 0
    more, memory = len(blocks), "slotaddr i64 #0" if stack else f"vget i64 #{nv + 1}"

    def val(s):
        nonlocal n
        n += 1
        out.append(f"  %{n} = {s}")
        return f"%{n}"

    def get(x, w=64):
        if not isinstance(x, str):
            return val(f"const i{w} #{x & (1 << w) - 1}")
        y = val(f"vget {'i32' if x in short else 'i64'} #{x[1:]}")
        return y if (w == 32) == (x in short) else val(f"trunc i32 {y}" if w == 32 else f"zext i64 {y}")

    def put(d, x):
        out.append(f"  vset #{d[1:]} {val(f'trunc i32 {x}') if d in short else x}")

    def test(c):
        if c[0] == "bit":
            x = val(f"and i64 {get(c[1])}, {get(1 << c[2])}")
            return val(f"icmp i1 ne {x}, {get(0)}")
        x = get(c[2], c[1])
        return val(f"icmp i1 {c[0]} {x}, {get(c[3], c[1])}")

    def fork(x, t, f):
        out.append(f"  br b{t}" if t == f else f"  cbr {x}, b{t}, b{f}")
    for b, (ins, end) in enumerate(blocks):
        out.append(f"b{b}:")
        if b == 0:
            p, q, g = (val(f"param i64 #{k}") for k in range(3))
            for k in range(nv):
                put(f"v{k}", val(f"mul i64 {p}, {get(2 * k + 1)}"))
            out += [f"  vset #{nv} {q}", f"  vset #{nv + 1} {g}"]
            g = val(memory)
            for k in range(8):
                x = val(f"xor i64 {p}, {get(k)}")
                out.append(f"  store #{8 * k} {x}, {g}")
        for op, d, *a in ins:
            if op in ("load", "store"):
                x = val(f"and i64 {get(a[0] if op == 'load' else d)}, {get(7)}")
                x = val(f"mul i64 {x}, {get(8)}")
                x = val(f"add i64 {val(memory)}, {x}")
                if op == "store":
                    out.append(f"  store {get(a[0])}, {x}")
                    continue
                x = val(f"load i64 {x}")
            elif op == "set" and d in short:
                x = get(a[0], 32)
                out.append(f"  vset #{d[1:]} {x}")
                continue
            elif op == "set":
                x = get(a[0])
            elif op == "call":
                x = val(f"call i64 @mixed {get(a[0])}")
            elif op == "select":
                x = test(a[0])
                y = get(a[1])
                x = val(f"select i64 {x}, {y}, {get(a[2])}")
            elif op == "bool":
                x = val(f"zext i64 {test(a[0])}")
            elif op[-1] == "w":
                x = get(a[0], 32)
                x = val(f"{op[:-1]} i32 {x}, {get(a[1], 32)}")
                x = val(f"zext i64 {x}")
            else:
                x = get(a[0])
                x = val(f"{op} i64 {x}, {get(a[1])}")
            put(d, x)
        if end[0] == "br":
            out.append(f"  br b{end[1]}")
        elif end[0] == "if":
            fork(test(end[1]), end[2], end[3])
        elif end[0] == "switch":
            for k, t in enumerate(end[2]):
                x = val(f"icmp i1 eq {get(end[1])}, {get(k)}")
                last = k + 1 == len(end[2])
                fork(x, t, end[3] if last else more)
                if not last:
                    out.append(f"b{more}:")
                    more += 1
        else:
            h = get(0)
            for k in range(nv):
                h = val(f"mul i64 {h}, {get(31)}")
                h = val(f"xor i64 {h}, {get(f'v{k}')}")
            out.append(f"  ret {h}")
    return "\n".join(out + ["}"])


# a file of such functions; main compares the result of each call and returns how many of the functions were wrong
def module(fns, calls):
    table, body, n, nr = b"", [], 2, 0
    for k, f in enumerate(fns):
        body.append("  vset #1 %0")
        for seed, fuel in calls:
            table += struct.pack("<3Q", seed, fuel, interpret(*f, seed, fuel))
            a, b, e, g, x, d, w, s = (f"%{n + i}" for i in range(8))
            body += [f"  {a} = load i64 #{24 * nr} %1", f"  {b} = load i64 #{24 * nr + 8} %1", f"  {e} = load i64 #{24 * nr + 16} %1",
                     f"  {g} = gaddr i64 #0", f"  {x} = call i64 @f{k} {a}, {b}, {g}", f"  {d} = xor i64 {x}, {e}", f"  {w} = vget i64 #1",
                     f"  {s} = or i64 {w}, {d}", f"  vset #1 {s}"]
            n, nr = n + 8, nr + 1
        w, c, z, o, s = (f"%{n + i}" for i in range(5))
        body += [f"  {w} = vget i64 #1", f"  {c} = icmp i1 ne {w}, %0", f"  {z} = zext i64 {c}", f"  {o} = vget i64 #0", f"  {s} = add i64 {o}, {z}", f"  vset #0 {s}"]
        n += 5
    return "\n".join(["global mut #0 align 8 zero 64", f'global mut #1 align 8 hex "{table.hex()}"',
                      """fun @mixed(i64): i64 noinline {
b0:
  %0 = param i64 #0
  %1 = const i64 #11400714819323198485
  %2 = mul i64 %0, %1
  %3 = const i64 #7
  %4 = lshr i64 %0, %3
  %5 = xor i64 %2, %4
  ret %5
}"""] + [written(f"f{k}", *f, k % 2 == 0) for k, f in enumerate(fns)] + ["fun @main(i64, i64): i64 {", "  var #0 i64", "  var #1 i64", "b0:", "  %0 = const i64 #0",
                                                                              "  vset #0 %0", "  %1 = gaddr i64 #1"] + body + [f"  %{n} = vget i64 #0", f"  ret %{n}", "}"]) + "\n"


# instructions and tests at random, over nv variables and a few constants. Tests like to come back to what the last one compared
class Random:
    def __init__(self, r, nv):
        self.r, self.nv, self.pool, self.near, self.last = r, nv, r.sample(EDGE, 5), r.getrandbits(23) | 1 << 23, None
        self.short = {f"v{k}" for k in range(nv) if r.random() < .3}

    def var(self):
        return f"v{self.r.randrange(self.nv)}"

    def arg(self):
        return self.var() if self.r.random() < .7 else self.r.choice(self.pool)

    def test(self):
        r = self.r
        if r.random() < .2:
            return "bit", self.var(), r.choice((0, 3, 31, 32, 63))
        if self.last is None or r.random() < .6:
            self.last = r.choice((32, 64)), self.var(), self.var() if r.random() < .3 else r.choice(self.pool)
        return r.choice(CC), *self.last

    def one(self):
        r, var, arg = self.r, self.var, self.arg
        x = r.random()
        if x < .24:
            return "set", var(), r.choice(self.pool)
        if x < .34:
            return "set", var(), var()
        if x < .46:
            return "add", var(), var(), self.near + r.randrange(-5000, 5000)
        if x < .60:
            return r.choice((("load", var(), var()), ("store", var(), arg()), ("call", var(), var()), ("select", var(), self.test(), arg(), arg()), ("bool", var(), self.test())))
        op = r.choice(list(ALU))
        w = r.choice(("", "w"))
        return op + w, var(), var(), r.randrange(1, 32) if op[-2:] in ("hl", "hr") else arg()


# A block leads to one of the next, often a short one, or back to a head. A head takes one from the fuel, and leaves when
# that is gone: every way through such a program ends. Nothing keeps a way from leading into the middle of a loop.
def wild(r, count, most, nv):
    heads = sorted(r.sample(range(1, count), max(1, count // 8)))
    short = set(r.sample(range(1, count), count // 4)) - set(heads)
    q, fuel = Random(r, nv), f"v{nv}"
    one, test, var = q.one, q.test, q.var

    def to(b):
        later = range(b + 1, min(count, b + 12) + 1)
        if b + 1 < count and r.random() < .75:
            tails = [t for t in later if t in short]
            return r.choice(tails) if tails and r.random() < .6 else r.choice(later)
        return r.choice([h for h in heads if h <= b] or later)
    blocks = []
    for b in range(count):
        if b in heads:
            blocks.append(([("sub", fuel, fuel, 1)], ("if", ("eq", 64, fuel, 0), count, b + 1)))
            continue
        ins = [one() for _ in range(r.randrange(3) if b in short else r.randrange(most + 1))]
        x = r.random()
        if x < .5:
            end = "br", to(b)
        elif x < .92 or b in short:
            end = "if", test(), to(b), to(b)
        else:
            x = var()
            ins.append(("and", x, x, 7))
            end = "switch", x, [to(b) for _ in range(r.randrange(5, 9))], to(b)
        blocks.append((ins, end))
    return blocks + [([], ("ret",))], nv, q.short


# An interpreter: a head, a switch over a variable, handlers that end in setting the variables of its state (v1, v2, v3), mostly to
# constants, and go to one of the tails. Those are short: they test one of the state, maybe change it and test it again, go on to
# another tail or the head, or leave for a cold block, which uses the state. (nv: 5 or more)
def machine(r, handlers, tails, nv):
    q, fuel, n = Random(r, nv), f"v{nv}", 3 + handlers
    cold = n + tails
    end = cold + 3
    state, some = ["v1", "v2", "v3"], lambda k: [q.one() for _ in range(r.randrange(k + 1))]
    blocks = [(some(2), ("br", 1)), ([("sub", fuel, fuel, 1)], ("if", ("eq", 64, fuel, 0), end, 2)),
              ([("load", "v0", fuel), ("add", "v0", "v0", fuel), ("and", "v0", "v0", 7)], ("switch", "v0", [3 + r.randrange(handlers) for _ in range(8)], 3))]
    for _ in range(handlers):
        blocks.append((some(3) + [("set", s, r.choice(q.pool)) for s in state if r.random() < .8], ("br", r.randrange(n, cold))))
    last, width = None, 64
    for k in range(tails):
        on = n + k + 1 if k + 1 < tails and r.random() < .8 else 1
        away = r.choice((1, cold + r.randrange(3), cold + r.randrange(3), r.randrange(n + k + 1, cold) if k + 1 < tails else 1))
        x, ins = last if last and r.random() < .4 else r.choice(state), []
        if x == last and r.random() < .7:
            ins = [(r.choice(("add", "xor", "sub")), x, x, r.choice((1, y, r.choice(q.pool), q.var())))]
        elif r.random() < .6:
            s = r.choice([s for s in state if s != x])
            ins = [r.choice((("set", s, r.choice(q.pool)), ("set", s, r.choice(q.pool)), ("add", s, s, q.var()), q.one()))]
        if x != last:
            width, y = r.choice((32, 64)), r.choice(q.pool)
        last = x
        test = ("bit", x, r.choice((0, 1, 2, 31, 63))) if r.random() < .15 else (r.choice(CC), width, x, y)
        blocks.append((ins, ("br", on) if away == on else ("if", test, *r.sample((on, away), 2))))
    for _ in range(3):
        blocks.append(([("xor", "v0", "v0", s) for s in state if r.random() < .7] + [("store", fuel, "v0"), ("add", "v4", "v4", "v0")] + some(1), ("br", r.choice((1, 1, 1, end)))))
    return blocks + [([], ("ret",))], nv, q.short


# Two shapes that are rare in those: a variable (v3) that is set in front of a handler, used by a cold block, and set again behind the
# branch to that; and a compare, a change of what it looked at, and the same compare again
def again(r, handlers):
    q, fuel, n = Random(r, 7), "v7", 3 + 2 * handlers
    constant, change = lambda: r.choice(q.pool), lambda: (r.choice(("add", "xor", "sub")), "v1", "v1", r.choice((1, "v2", "v5")))
    width, y = r.choice((32, 64)), r.choice(q.pool + ["v2"])
    test = lambda: (r.choice(CC), width, "v1", y)
    q.short.discard("v1")
    blocks = [([], ("br", 1)), ([("sub", fuel, fuel, 1)], ("if", ("eq", 64, fuel, 0), n + 4, 2)),
              ([("load", "v0", fuel), ("and", "v0", "v0", 7)], ("switch", "v0", [3 + 2 * (k % handlers) for k in range(8)], 3))]
    for k in range(handlers):
        blocks.append(([("store", "v0", "v1"), ("set", "v3", constant())], ("if", ("bit", "v2", k), *r.sample((4 + 2 * k, 4 + 2 * (k * 3 % handlers)), 2))))
        blocks.append(([("store", "v4", "v1"), change()], ("br", n)))
    return blocks + [([], ("if", test(), *r.sample((n + 1, n + 2), 2))),
                     r.choice((([("set", "v3", constant())], ("br", 1)), ([("set", "v3", constant()), change()], ("br", n + 3)))),
                     ([("xor", "v4", "v4", "v3"), ("store", fuel, "v4")], ("br", r.choice((1, n + 3)))),
                     ([("bool", "v5", test()), change(), ("bool", "v6", test()), ("add", "v4", "v4", "v5"), ("xor", "v4", "v4", "v6")], ("br", 1)), ([], ("ret",))], 7, q.short


# No loop: sums of a variable and one of a few constants near each other, with changes of both in between
def sums(r, count, nv):
    q, blocks = Random(r, nv), []
    for b in range(count):
        ins = []
        for _ in range(r.randrange(2, 9)):
            x = r.random()
            ins.append(("add", q.var(), q.var(), q.near + r.choice((0, 1, 8, -8, 4095, -4095, 4096, -4096, 9000))) if x < .7 else q.one())
        blocks.append((ins, ("br", b + 1) if r.random() < .5 or b + 2 > count else ("if", q.test(), r.randrange(b + 2, count + 1), b + 1)))
    return blocks + [([], ("ret",))], nv, q.short


# Blocks that go on to the next one or far away, each with work that none of the others makes useless
def tall(r, count, most, nv):
    q, fuel = Random(r, nv), f"v{nv}"
    blocks = []
    for b in range(count):
        if b % 50 == 1:
            blocks.append(([("sub", fuel, fuel, 1)], ("if", ("eq", 64, fuel, 0), count, b + 1)))
            continue
        ins = []
        for _ in range(r.randrange(most + 1)):
            x = q.var()
            ins.append((r.choice(("add", "sub", "xor")), x, x, q.var()))
        to = r.choice((r.randrange(b + 1, count + 1), r.randrange(0, b // 50 + 1) * 50 + 1 if b else 1))
        test = ("bit", q.var(), r.randrange(64)) if r.random() < .5 else q.test()
        blocks.append((ins, ("br", b + 1) if to in (b, b + 1) else ("if", test, to, b + 1)))
    return blocks + [([], ("ret",))], nv, q.short


# handlers that each put a pair of constants into v1 and v2 and go to the one test; y: the immediate to compare with, or None
def pairs(cc, w, y, ps, loop_test=False):
    n, blocks = len(ps), [([("set", "v0", 0), ("set", "v3", 1)], ("br", 1))]
    test, fuel = n + 2, "v4"
    if loop_test:
        # Place the test at the loop header (b1) so NatIR jump threading leaves the header intact
        # and ARM64 post-RA copyTails must evaluate holdsA64 directly on the copied loop-header branch.
        a0, b0 = ps[0]
        blocks = [([("set", "v0", 0), ("set", "v1", a0), ("set", "v2", b0), ("set", "v3", 1)], ("br", 1)),
                  ([], ("if", (cc, w, "v1", "v2" if y is None else y), 2, 3)),
                  ([("mul", "v3", "v3", 3), ("store", "v1", "v3")], ("br", 4)),
                  ([("add", "v3", "v3", "v1"), ("store", "v2", "v3")], ("br", 4)),
                  ([("sub", fuel, fuel, 1)], ("if", ("eq", 64, fuel, 0), n + 6, 5)),
                  ([("set", "v1", "v0"), ("add", "v0", "v0", 1)], ("switch", "v1", list(range(6, n + 6)), n + 6))]
        for a, b in ps:
            blocks.append(([("set", "v1", a), ("set", "v2", b), ("xor", "v3", "v3", "v0")], ("br", 1)))
        blocks.append(([], ("ret",)))
        return blocks, 4, {"v1", "v2"} if w == 32 else ()
    blocks.append(([("sub", fuel, fuel, 1)], ("if", ("eq", 64, fuel, 0), n + 6, n + 5)))
    for a, b in ps:
        blocks.append(([("set", "v1", a), ("set", "v2", b), ("xor", "v3", "v3", "v0")], ("br", test)))
    blocks += [([], ("if", (cc, w, "v1", "v2" if y is None else y), test + 1, test + 2)),
               ([("mul", "v3", "v3", 3), ("store", "v1", "v3")], ("br", 1)), ([("add", "v3", "v3", "v1"), ("store", "v2", "v3")], ("br", 1)),
               ([("set", "v1", "v0"), ("add", "v0", "v0", 1)], ("switch", "v1", list(range(2, n + 2)), n + 6)), ([], ("ret",))]
    return blocks, 4, {"v1", "v2"} if w == 32 else ()


# ---- compiling and running

def compiler(d, broken=()):
    d.mkdir()
    shutil.copytree(ROOT / "lib/nat/src", d / "src")
    dep = lambda p: os.path.relpath(ROOT / "lib" / p, d / "src")
    (d / "src/clever.toml").write_text(f'[package]\nname = "nat"\n\n[deps]\nisa = {{ path = "{dep("isa")}" }}\nweave = {{ path = "{dep("weave")}" }}\n')
    hook = "  if (blob.len > 0u64 && !ncVerifyImage("
    for f, old, new in [("main", hook, """  if (verifyIr) {
    var lib = newM()
    if (!natWeaveImage(m, o, o, img, lib, rtSrc, Bytes(), errs)) {
      io.err.println(b"final-byte replay failed")
      io.err.write(errs)
      return 3u8
    }
  }
""" + hook), *broken]:
        p = d / "src" / f"{f}.clvr"
        t = p.read_text()
        assert t.count(old) == 1, f"{f}.clvr does not have this once: {old}"
        p.write_text(t.replace(old, new))
    subprocess.run([CLEVERC, "exe", (d / "src/main.clvr").relative_to(ROOT), "-o", (d / "nat").relative_to(ROOT), "--toolchain", ".", "--jobs", "4",
                    "--rt-cache", (d / "rt").relative_to(ROOT)], cwd=ROOT, check=True, capture_output=True)
    return d / "nat"


def run(*cmd, limit=100):
    try:
        p = subprocess.run([str(c) for c in cmd], cwd=ROOT, capture_output=True, text=True, timeout=limit)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return "no end", "", ""


def build(nat, src, out, *flags):
    return run(nat, "compile-ir", src.relative_to(ROOT), "-o", out.relative_to(ROOT), "--no-rt-cache", "--jobs", 2, "--rt", "lib/nat/rt/natrt.clvr", *flags)


# the result of the program when src is built with these flags: 0 when all is well
def result(nat, src, *flags):
    out = src.with_suffix("." + "".join(f.strip("-") for f in flags) + ".exe")
    r = build(nat, src, out, "--target", HERE, *flags)
    if r[0] == 0:
        out.chmod(0o755)
        r = run(out, limit=10)
    out.unlink(missing_ok=True)
    return r


# the words of each function of a macOS image
def words(nat, src, *flags):
    out = src.with_suffix(".macho")
    r = build(nat, src, out, "--target", "darwin-arm64", "--map", "--all", *flags)
    assert r[0] == 0, r
    at = sorted((int(a, 16) - (1 << 32), n) for a, n in re.findall(r"^([0-9a-f]{16}) (.*)$", r[1], re.M))
    image = out.read_bytes()
    out.unlink()
    return {n: struct.unpack(f"<{(e - a) // 4}I", image[a:e]) for (a, n), (e, _) in zip(at, at[1:])}


def signed(x, bits):
    return x - (1 << bits) if x >> bits - 1 else x


is_b = lambda w: w & 0xFC000000 == 0x14000000
is_bcc = lambda w: w & 0xFF000010 == 0x54000000
is_cbz = lambda w: w & 0x7E000000 == 0x34000000
is_tbz = lambda w: w & 0x7E000000 == 0x36000000
is_tst = lambda w: w & 0xFFC0FC1F == 0xF240001F      # of one bit
is_cmp = lambda w: w & 0x7F20001F == 0x6B00001F or w & 0x7F80001F == 0x7100001F


# the longer forms in the code of a function: (distance of the branch, the reach of the short form), and how many short tbz there are
def longer(ws):
    out, tbz = [], 0
    for i, w in enumerate(ws):
        tbz += is_tbz(w)
        if is_tst(w) and is_bcc(ws[i + 1]):
            out.append((abs(signed(ws[i + 1] >> 5 & 0x7FFFF, 19)) * 4, 1 << 15))
        skips = (is_bcc(w) or is_cbz(w)) and w >> 5 & 0x7FFFF == 2 or is_tbz(w) and w >> 5 & 0x3FFF == 2
        if skips and is_b(ws[i + 1]):
            out.append((abs(signed(ws[i + 1] & 0x3FFFFFF, 26)) * 4, 1 << (15 if is_tbz(w) else 20)))
    return out, tbz


# ---- the rules, broken

BROKEN = {
    "a tail is copied without its last instruction": ("emit_a64", "    this.copyInst(i)\n    k.see(this, this.mOp.len - 1u64)\n",
                                                      "    if (i + 1u64 != end || isCondA64(this.mOp[i])) { this.copyInst(i); k.see(this, this.mOp.len - 1u64) }\n"),
    "a register keeps its known constant when it is written": ("emit_a64", "    if (d < 31u32) { this.has[0] = this.has[0] & ~(1u64 << d.toU64()) }\n", ""),
    "a known test goes the other way": ("emit_a64", "      if (w == 1u64) { return to | TAIL_HIT }\n      if (w == 0u64) {", "      if (w == 0u64) { return to | TAIL_HIT }\n      if (w == 1u64) {"),
    "a test that leaves the loop is turned round, its targets are not": ("emit_a64", "      this.mImm[last] = goodTo\n      goodTo = out\n", ""),
    "signed conditions look at N alone": ("emit_a64", "else if (k == 5u32) n == v else n == v && !z", "else if (k == 5u32) !n else !n && !z"),
    "the borrow is the wrong way round": ("emit_a64", "  val c = if (neg) r < x else x >= y\n", "  val c = if (neg) r < x else x < y\n"),
    "cmn is taken for cmp": ("emit_a64", "  val neg = op == A_CMPI && (aux & 4u64) != 0u64 ", "  val neg = false "),
    "the immediate is not shifted": ("emit_a64", "(if (op == A_CMPI && (aux & 2u64) != 0u64) y0 << 12u64 else y0)", "y0"),
    "a compare stays when its operand changes": ("emit_a64", "this.mAux[cmp] == this.mAux[i] && cmpA == va && cmpB == vb)", "this.mAux[cmp] == this.mAux[i])"),
    "a sum stays when what it is a sum of changes": ("emit_a64", "sumA[r] != a || sumAVer[r] != va || ", "sumA[r] != a || "),
    "a sum stays when its register is written": ("emit_a64", "sumVer[r] == 0u64 || sumVer[r] != h.ver[r] || ", "sumVer[r] == 0u64 || "),
    "what is written behind a branch is dead in front of it": ("emit_a64", "n = n | (liveIn[sTo[q].toU64()] & ~sDef[q])", "n = n | (liveIn[sTo[q].toU64()] & ~def[b])"),
    "a far tbz tests the next bit": ("emit_a64", "1u32, (64u32 - bit) & 63u32, 0u32))", "1u32, (63u32 - bit) & 63u32, 0u32))"),
}

ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument("compiler", type=Path)
ap.add_argument("--seed", type=int, default=12)
o = ap.parse_args()
CLEVERC = o.compiler.resolve()
(ROOT / "lib/nat/out").mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(prefix="v12r2_", dir=ROOT / "lib/nat/out") as tmp, ThreadPoolExecutor(min(6, os.cpu_count() or 1)) as pool:
    tmp = Path(tmp)
    nat = compiler(tmp / "nat")
    r = random.Random(o.seed)

    def program(name, fns, calls):
        p = tmp / f"{name}.natir"
        p.write_text(module(fns, calls))
        return p
    calls = [(r.getrandbits(64), f) for f in (2, 9, 60)] + [(1, 200), (0, 60)]
    make = {"machine": lambda: machine(r, r.choice((3, 6, 12)), r.choice((3, 6, 10)), r.choice((5, 6, 9, 20))), "again": lambda: again(r, r.randrange(2, 6)),
            "sums": lambda: sums(r, 6, r.choice((3, 5, 8))), "wild": lambda: wild(r, r.choice((8, 16, 30, 60)), r.choice((2, 4, 8)), r.choice((3, 6, 12, 24)))}
    progs = [program(f"{k}{i}", [make[k]() for _ in range(n)], calls) for k, n, files in (("machine", 80, 4), ("again", 80, 2), ("sums", 80, 2), ("wild", 40, 2)) for i in range(files)]
    conds = []
    for w in 32, 64:
        cut = (1 << w) - 1
        for k, half in enumerate((CC[:5], CC[5:])):
            fns = [pairs(cc, w, y & cut, [(x, y) for x in r.sample(EDGE, 7) + [y & cut, y + 1 & cut, y - 1 & cut, y]])
                   for cc in half for y in (0, 1, 4095, 4096, 0xFFF000, M, -4095 & M, -4096 & M)]
            fns += [pairs(cc, w, None, [(r.choice(EDGE), r.choice(EDGE)) for _ in range(9)] + [(y, y & cut) for y in r.sample(EDGE, 3)]) for cc in half for _ in range(6)]
            fns += [pairs(cc, w, None, [(r.choice(EDGE), r.choice(EDGE)) for _ in range(9)] + [(y, y & cut) for y in r.sample(EDGE, 3)], loop_test=True) for cc in half for _ in range(2)]
            conds.append(program(f"cond{w}{k}", fns, [(5, 13)]))

    # random, conditions: the results, and the replay of the final bytes
    WAYS = [(l, *a, *b) for l in ("-O2", "-O3") for a in ((), ("--regalloc=linear",)) for b in ((), ("--long-branches",))]
    for name, ps in ("random", progs), ("conditions", conds):
        rs = list(pool.map(lambda j: (j, result(nat, j[0], *j[1])[0]), [(p, w) for p in ps for w in WAYS]))
        wrong = [(p.stem, w, c) for (p, w), c in rs if c != 0]
        check(not wrong, f"{name}: {len(rs)} builds of {len(ps)} programs give the results of the interpreter", wrong)
        jobs = [(p, t, a) for p in ps for t in TARGETS for a in ("--regalloc=auto", "--regalloc=linear")]
        rs = list(pool.map(lambda j: (j, build(nat, j[0], j[0].with_suffix(f".{'v3' if len(j[1]) > 2 else j[1][1]}{j[2]}"), "-O3", "--verify", *j[1], j[2])), jobs))
        wrong = [(p.stem, t, a, c) for (p, t, a), c in rs if c[0] != 0]
        check(not wrong, f"{name}: the final bytes of {len(rs)} images replay", wrong)

    # reach
    def far(name, blocks, most, limit):
        p = program(name, [tall(random.Random(o.seed + 1), blocks, most, 10)], [(s, 40) for s in range(1, 9)])
        ws = words(nat, p, "-O2")["f0"]
        more, tbz = longer(ws)
        near = [d for d, short in more if d < short]
        check(any(short == limit for _, short in more) and tbz > 20 and not near,
              f"reach: {4 * len(ws) >> 10} KiB: {len(more)} branches in a longer form, all to where the short one does not reach; {tbz} short tbz", near[:5])
        rs = [result(nat, p, *w)[0] for w in (("-O2",), ("-O2", "--long-branches"))]
        check(rs == [0, 0], f"reach: {4 * len(ws) >> 10} KiB: the results", rs)
    list(pool.map(lambda a: far(*a), (("32KiB", 700, 40, 1 << 15), ("1MiB", 4000, 150, 1 << 20))))

    # shape: eight handlers that set what the shared test looks at, and the count of the loop behind it
    hs = [([("add" if k & 1 else "xor", "v1", "v1", 2 * k + 3), ("set", "v2", 0)], ("br", 10)) for k in range(8)]
    loop = [([("set", "v0", 0)], ("br", 1)), ([("and", "v3", "v1", 7)], ("switch", "v3", list(range(2, 10)), 9)), *hs,
            ([], ("if", ("eq", 64, "v2", 0), 11, 12)), ([("add", "v0", "v0", 1)], ("if", ("ult", 64, "v0", "v4"), 1, 12)), ([], ("ret",))]
    p = program("shape", [(loop, 4, ())], [(7, 100)])
    ws = words(nat, p, "-O2")["f0"]
    jumps = [i for i, w in enumerate(ws) if is_b(w) and 0 <= i + signed(w & 0x3FFFFFF, 26) < len(ws) and is_cmp(ws[i + signed(w & 0x3FFFFFF, 26)])]
    backs = [i for i, w in enumerate(ws) if is_bcc(w) and signed(w >> 5 & 0x7FFFF, 19) < 0]
    check(result(nat, p, "-O2")[0] == 0 and not jumps and len(backs) >= 7, f"shape: {len(backs)} of 8 handlers end in the test of the loop, none jumps to it", (jumps, backs))

    # broken
    if HERE.endswith("arm64"):
        def notice(k):
            d = tmp / f"broken{list(BROKEN).index(k)}"
            cc = compiler(d, [BROKEN[k]])
            wrong = replays = 0
            for p in progs + conds + [tmp / "32KiB.natir"]:
                q = d / p.name
                shutil.copyfile(p, q)
                c = result(cc, q, "-O2")[0]
                wrong += c if isinstance(c, int) and c > 0 else c != 0      # (a signal, or no end: at least one)
                replays += build(cc, q, q.with_suffix(".macho"), "-O2", "--verify", "--target", "darwin-arm64")[0] == 3
            return k, wrong, replays
        for k, wrong, replays in pool.map(notice, BROKEN):
            check(wrong > 0, f"broken: {k}: {wrong} functions give wrong results ({replays} images do not replay)")
print(f"{len(bad)} checks fail" if bad else "all checks pass")
sys.exit(bool(bad))
