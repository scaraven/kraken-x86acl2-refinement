#!/usr/bin/env python3
"""Satisfiability harness orchestrator: runs Kraken and x86isa in lockstep and checks R.

Usage: run.py [--work DIR] [--start 0x401000] [prog ...]
Environment: KRAKEN_DIR (built copy of upstream Kraken), X86_DIR (built copy of
sail-x86-from-acl2/lean). See README.md.

Per program:
  1. KDriver `att`: the program in AT&T syntax with a marker label before each directive.
  2. GNU as -> object; `nm` gives each directive's encoded size; objcopy gives the bytes.
     There must be no relocations (every label is local to the program).
  3. KDriver `serve` with Layout {start, instrSize i = assembled size of directive i}.
     XDriver builds the witness sigma for Kraken's initial state s and checks R(s, sigma).
  4. Loop: Kraken takes one step (three `undefined` oracles -> wildcard mask); x86isa runs
     until RIP = the new Kraken pc; R is checked with the mask; Kraken continues from the
     state with the wildcard fields set to x86isa's values (allowed: Kraken's `undefined`
     is demonic, so x86isa's value is one Kraken has to cover).
"""
import json, os, subprocess, sys, argparse

HERE = os.path.dirname(os.path.abspath(__file__))
KDIR = os.environ.get("KRAKEN_DIR")
XDIR = os.environ.get("X86_DIR")
TIMEOUT = os.environ.get("SAT_TIMEOUT", "1800")


def sh(cmd, cwd=None, inp=None):
    r = subprocess.run(cmd, cwd=cwd, input=inp, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"{' '.join(cmd)} failed:\n{r.stdout}\n{r.stderr}")
    return r.stdout


def kraken_cmd(*args):
    return ["timeout", TIMEOUT, "lake", "env", "lean", "--run", os.path.join(HERE, "KDriver.lean"), *args]


def list_progs():
    out = sh(kraken_cmd("list"), cwd=KDIR)
    import re
    return [l for l in out.splitlines() if re.fullmatch(r"[a-z0-9_]+", l)]


def assemble(prog, work, start):
    s = os.path.join(work, f"{prog}.s")
    subprocess.run(kraken_cmd("att", prog, s), cwd=KDIR, env=dict(os.environ, SAT_DIR=HERE), check=True,
                   capture_output=True)
    o = os.path.join(work, f"{prog}.o")
    b = os.path.join(work, f"{prog}.bin")
    sh(["as", "--64", "-o", o, s])
    relocs = sh(["objdump", "-r", o])
    if "R_X86_64" in relocs:
        raise RuntimeError(f"{prog}: relocations present:\n{relocs}")
    sh(["objcopy", "-O", "binary", "--only-section=.text", o, b])
    marks = {}
    for line in sh(["nm", o]).splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[2].startswith("__k_"):
            marks[int(parts[2][4:])] = int(parts[0], 16)
    n = max(marks)
    sizes = [marks[i + 1] - marks[i] for i in range(n)]
    kinds = open(s + ".kinds").read().split()
    assert len(kinds) == n, (len(kinds), n)
    for i, (k, sz) in enumerate(zip(kinds, sizes)):
        if k == "i" and sz == 0:
            raise RuntimeError(f"{prog}: instruction {i} assembled to 0 bytes")
    lay = os.path.join(work, f"{prog}.layout")
    with open(lay, "w") as f:
        f.write(f"start {hex(start)}\n")
        for i, sz in enumerate(sizes):
            f.write(f"size {i} {sz}\n")
    listing = sh(["objdump", "-d", "--adjust-vma", hex(start), o])
    open(os.path.join(work, f"{prog}.objdump"), "w").write(listing)
    return lay, b, s + ".kinds", sizes


class Proc:
    def __init__(self, cmd, cwd, env=None):
        self.p = subprocess.Popen(cmd, cwd=cwd, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE, text=True, bufsize=1)

    def read(self):
        while True:
            line = self.p.stdout.readline()
            if not line:
                err = self.p.stderr.read()
                raise RuntimeError(f"process ended: {err[-3000:]}")
            line = line.strip()
            if line.startswith("{"):
                return json.loads(line)

    def ask(self, req):
        self.p.stdin.write(req + "\n")
        self.p.stdin.flush()
        return self.read()

    def close(self):
        try:
            self.p.stdin.close()
            self.p.wait(timeout=60)
        except Exception:
            self.p.kill()


def run_prog(prog, work, start, max_steps=20000, mutate=None):
    lay, b, kinds, sizes = assemble(prog, work, start)
    if mutate:
        # Fault injection: patch the assembled bytes. R's code clause compares sigma with these
        # same bytes, so R still holds initially, but x86isa now runs a different instruction.
        data = bytearray(open(b, "rb").read())
        for off, byte in mutate:
            data[off] = byte
        open(b, "wb").write(bytes(data))
    K = Proc(kraken_cmd("serve", prog, lay), KDIR, dict(os.environ, SAT_DIR=HERE))
    env = dict(os.environ, XDRV_BIN=b, XDRV_LAYOUT=lay, XDRV_KINDS=kinds)
    X = Proc(["timeout", TIMEOUT, "lake", "env", "lean", os.path.join(HERE, "XDriver.lean")], XDIR, env)
    trace = open(os.path.join(work, f"{prog}.trace.jsonl"), "w")
    summary = {"prog": prog, "start": hex(start), "sizes": sizes}
    try:
        k0 = K.read()
        summary["labels"] = k0["labels"]
        summary["end"] = k0["end"]
        s = k0["init"]
        init_state = s
        x0 = X.ask("INIT " + json.dumps(s))
        trace.write(json.dumps({"init": s, "x86": x0}) + "\n")
        summary["init"] = {k: x0.get(k) for k in x0}
        steps, x86steps, mism, wild, kerr = 0, 0, [], {}, None
        stop = "max_steps"
        while steps < max_steps:
            kr = K.ask("STEP " + json.dumps(s))
            if kr.get("done"):
                stop = "kraken pc has no directive of positive size (left the program)"
                break
            if not kr.get("ok"):
                kerr = {"step": steps, "pc": s["pc"], "instr": kr.get("instr"), "error": kr.get("error")}
                stop = "kraken error"
                break
            if not kr.get("domain_kept", True):
                mism.append({"step": steps, "kraken_domain_changed": True})
            ks = kr["state"]
            req = {"target": ks["pc"], "state": ks, "mask": kr["mask"], "min": 1, "max": 100000}
            xr = X.ask("ADV " + json.dumps(req))
            steps += 1
            x86steps += xr["n"]
            rec = {"step": steps, "pc": s["pc"], "instr": kr["instr"], "kpc": ks["pc"], "mask": kr["mask"],
                   "nundef": kr["nundef"], "x86_n": xr["n"], "x86_error": xr["error"],
                   "violations": xr["violations"], "wild": xr["wild"]}
            trace.write(json.dumps(rec) + "\n")
            for f in kr["mask"]:
                wild.setdefault(" ; ".join(kr["instr"]), set()).add(f)
            if xr["violations"] or xr["error"]:
                mism.append(rec)
            if xr["error"]:
                stop = "x86 error"
                break
            s = xr["resolved"]
        json.dump({"init": init_state, "final": s}, open(os.path.join(work, f"{prog}.states.json"), "w"))
        summary.update({"kraken_steps": steps, "x86_steps": x86steps, "stop": stop, "kraken_error": kerr,
                        "mismatches": mism, "wildcards": {k: sorted(v) for k, v in wild.items()},
                        "final_pc": s["pc"]})
    finally:
        K.close()
        X.close()
        trace.close()
    return summary


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", default=os.path.join(HERE, "work"))
    ap.add_argument("--start", default="0x401000")
    ap.add_argument("--mutate", action="append", default=[], help="OFFSET=BYTE patch of the code bytes (hex)")
    ap.add_argument("progs", nargs="*")
    a = ap.parse_args()
    if not KDIR or not XDIR:
        sys.exit("set KRAKEN_DIR and X86_DIR")
    os.makedirs(a.work, exist_ok=True)
    progs = a.progs or list_progs()
    results = []
    for p in progs:
        try:
            mut = [tuple(int(x, 16) for x in m.split("=")) for m in a.mutate]
            r = run_prog(p, a.work, int(a.start, 16), mutate=mut)
        except Exception as e:
            r = {"prog": p, "harness_error": str(e)}
        results.append(r)
        ok = ("harness_error" not in r and r["init"].get("R") and not r["mismatches"] and not r["kraken_error"])
        print(f"{p:24s} R0={r.get('init', {}).get('R')} ksteps={r.get('kraken_steps')} "
              f"x86steps={r.get('x86_steps')} mism={len(r.get('mismatches', []))} "
              f"stop={r.get('stop', r.get('harness_error', '')[:200])} {'OK' if ok else 'CHECK'}", flush=True)
    json.dump(results, open(os.path.join(a.work, "summary.json"), "w"), indent=1)


if __name__ == "__main__":
    main()
