#!/usr/bin/env python3
"""Regression check for #209 and #210:
- #209: `clever gate` on `@derive(Eq) data T(val x: U8)` proves all 87 laws (no OOM, no
  CLEVER_SIMP_BUDGET cap).
- #210: `CLEVER_PROVE_JOBS=1` and `--jobs 1` run `real` and `skel` Lean model compilations
  sequentially (at most 1 concurrent `lean` child process in the gate process tree) and
  produce receipts byte-for-byte identical to the default parallel run.
"""
import os
import subprocess
import sys
import time


def run_monitored(cmd, extra_env):
    env = os.environ.copy()
    env.pop("CLEVER_SIMP_BUDGET", None)
    env.pop("CLEVER_PROVE_JOBS", None)
    env["CLEVER_ENGINE"] = "lean"
    env.update(extra_env)
    t0 = time.monotonic()
    p = subprocess.Popen(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    max_lean = 0
    while p.poll() is None:
        try:
            out = subprocess.check_output(["ps", "-eo", "pid,ppid,comm"], text=True)
            children = {}
            comms = {}
            for line in out.splitlines()[1:]:
                parts = line.split(None, 2)
                if len(parts) < 3:
                    continue
                pid, ppid, comm = int(parts[0]), int(parts[1]), parts[2].strip()
                children.setdefault(ppid, []).append(pid)
                comms[pid] = comm
            stack = [p.pid]
            tree = set()
            while stack:
                cur = stack.pop()
                if cur in tree:
                    continue
                tree.add(cur)
                stack.extend(children.get(cur, []))
            n_lean = sum(
                1 for x in tree
                if x != p.pid and os.path.basename(comms.get(x, "")).startswith("lean")
            )
            if n_lean > max_lean:
                max_lean = n_lean
        except Exception:
            pass
        time.sleep(0.02)
    out, err = p.communicate()
    dt = time.monotonic() - t0
    return p.returncode, out.decode(errors="replace") + err.decode(errors="replace"), max_lean, dt


def main():
    clever = os.environ.get("CLEVER", ".lake/build/bin/clever")
    out_dir = sys.argv[1]
    src = "tests/kernel/derive_eq_gate.clvr"
    r_par = os.path.join(out_dir, "receipt_par.json")
    r_env = os.path.join(out_dir, "receipt_ser_env.json")
    r_flg = os.path.join(out_dir, "receipt_ser_flag.json")

    runs = [
        ("parallel", [clever, "gate", src, "-o", r_par], {}),
        ("CLEVER_PROVE_JOBS=1", [clever, "gate", src, "-o", r_env], {"CLEVER_PROVE_JOBS": "1"}),
        ("--jobs 1", [clever, "gate", src, "--jobs", "1", "-o", r_flg], {}),
    ]

    for label, cmd, extra in runs:
        rc, text, max_lean, dt = run_monitored(cmd, extra)
        if rc != 0 or "87 of 87 laws proven" not in text or "gate: pass" not in text:
            print(text)
            sys.exit(f"FAIL: {label} gate failed (rc={rc}, max_lean={max_lean}, {dt:.1f}s)")
        if label != "parallel" and max_lean > 1:
            sys.exit(f"FAIL: {label} ran {max_lean} concurrent lean processes (expected <= 1)")
        print(f"ok {label}: 87/87 proven, max_lean={max_lean}, {dt:.1f}s")

    b_par = open(r_par, "rb").read()
    b_env = open(r_env, "rb").read()
    b_flg = open(r_flg, "rb").read()
    if b_par != b_env:
        sys.exit("FAIL: receipt differs between parallel and CLEVER_PROVE_JOBS=1")
    if b_par != b_flg:
        sys.exit("FAIL: receipt differs between parallel and --jobs 1")
    print("ok receipts byte-for-byte identical")


if __name__ == "__main__":
    main()
