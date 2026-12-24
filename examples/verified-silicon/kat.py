#!/usr/bin/env python3
"""Known-answer tests of a sha256 executable: kat.py CMD.. (the executable, or a docker run of it)."""
import gzip, hashlib, pathlib, re, subprocess, sys

VEC = pathlib.Path(__file__).resolve().parents[2] / "tests/vectors/nist-sha"
cmd = sys.argv[1:]


def run(args, data=b""):
    r = subprocess.run(cmd + args, input=data, stdout=subprocess.PIPE, timeout=120)
    if r.returncode != 0:
        sys.exit(f"FAIL {args}: exit {r.returncode}")
    return r.stdout.decode().split()


def rsp(name):
    p = VEC / name
    text = (gzip.open(p) if p.suffix == ".gz" else open(p, "rb")).read().decode()
    out = []
    for n, msg, md in re.findall(r"Len = (\d+)\s+Msg = ([0-9a-f]+)\s+MD = ([0-9a-f]{64})", text):
        out.append((msg[: int(n) // 4], md))      # `Len = 0` is printed with Msg = 00
    assert len(out) == text.count("MD = "), name
    return out


def lines(name, cases):
    got = run(["lines"], "".join(m + "\n" for m, _ in cases).encode())
    bad = sum(g != md for g, (_, md) in zip(got, cases)) + abs(len(got) - len(cases))
    if bad or not cases:
        sys.exit(f"FAIL {name}: {bad} of {len(cases)} wrong")
    return f"{name} {len(cases)}/{len(cases)}"


# FIPS 180-4 example messages, digests as published by NIST
fips = [
    (b"abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
    (b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
     "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"),
    (b"a" * 1000000, "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"),
]
res = [lines("FIPS", [(m.hex(), d) for m, d in fips])]
res.append(lines("ShortMsg", rsp("SHA256ShortMsg.rsp")))
res.append(lines("LongMsg", rsp("SHA256LongMsg.rsp.gz")))

text = (VEC / "SHA256Monte.rsp").read_text()
want = re.findall(r"MD = ([0-9a-f]{64})", text)
got = run(["monte", re.search(r"Seed = ([0-9a-f]{64})", text)[1]])
if got != want or len(want) != 100:
    sys.exit("FAIL Monte")
res.append(f"Monte {len(want)}/{len(want)}")

# every padding length against an independent implementation (Python's hashlib)
pads = [bytes((7 * i + n) & 255 for i in range(n)) for n in range(257)]
res.append(lines("hashlib-0..256", [(m.hex(), hashlib.sha256(m).hexdigest()) for m in pads]))
print(", ".join(res))
