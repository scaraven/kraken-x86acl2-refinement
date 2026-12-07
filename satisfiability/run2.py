#!/usr/bin/env python3
"""Round-2 orchestrator: Kraken fork 6930e39c + vendored v4.36 x86isa model, one Lean process
per program (Lockstep.lean). See README.md.

Usage: run2.py [--work DIR] [--jobs N] [--seed S] [--nrandom N] [--choices a,b,c]
               [--patch OFF:BYTE] [--kmut PREFIX] [prog ...]

Per program:
  1. Lockstep.lean `att`: Kraken's AT&T printing, a marker label before each directive.
     `sym@GOTPCREL` becomes `__got_sym`, an absolute symbol at the slot address (--defsym), so
     the rip-relative disp32 is `gotSlot sym - next`, with no GOT relaxation.
  2. GNU as + ld (-Ttext START --no-relax); `nm` on the markers gives each directive's size;
     the only relocations allowed in the object are PC32 against `__got_*`.
  3. Lockstep.lean `run`: base state under every choice source, then random start states.
"""
import argparse, json, os, re, subprocess, sys, concurrent.futures as cf

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
TIMEOUT = os.environ.get("SAT_TIMEOUT", "3000")
GOT_BASE = 0x600000


def sh(cmd, cwd=None):
    r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"{' '.join(cmd)} failed:\n{r.stdout[-3000:]}\n{r.stderr[-3000:]}")
    return r.stdout


def lean(*args):
    return sh(["timeout", TIMEOUT, "lake", "env", "lean", "--run", os.path.join(HERE, "Lockstep.lean"), *args],
              cwd=PKG)


def assemble(prog, work, start):
    s = os.path.join(work, f"{prog}.s")
    lean("att", prog, s)
    gots = open(s + ".gots").read().split()
    txt = open(s).read()
    txt = re.sub(r"([A-Za-z_.$][\w.$]*)@GOTPCREL", r"__got_\1", txt)
    sg = os.path.join(work, f"{prog}.gas.s")
    open(sg, "w").write(txt)
    o, elf, b = (os.path.join(work, f"{prog}.{x}") for x in ("o", "elf", "bin"))
    sh(["as", "--64", "-o", o, sg])
    for line in sh(["objdump", "-r", o]).splitlines():
        if "R_X86_64" in line and not re.search(r"R_X86_64_PC32\s+__got_", line):
            raise RuntimeError(f"{prog}: unexpected relocation: {line}")
    defs = [f"--defsym=__got_{g}={hex(GOT_BASE + 8 * i)}" for i, g in enumerate(gots)]
    sh(["ld", "-m", "elf_x86_64", f"-Ttext={hex(start)}", "--no-relax", "-e", "0", *defs, "-o", elf, o])
    sh(["objcopy", "-O", "binary", "--only-section=.text", elf, b])
    marks = {}
    for line in sh(["nm", elf]).splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[2].startswith("__k_"):
            marks[int(parts[2][4:])] = int(parts[0], 16)
    n = max(marks)
    sizes = [marks[i + 1] - marks[i] for i in range(n)]
    kinds = open(s + ".kinds").read().split()
    assert len(kinds) == n, (len(kinds), n)
    assert marks[0] == start
    lay = os.path.join(work, f"{prog}.layout")
    with open(lay, "w") as f:
        f.write(f"start {hex(start)}\n")
        for i, sz in enumerate(sizes):
            f.write(f"size {i} {sz}\n")
    open(lay + ".kinds", "w").write("\n".join(kinds) + "\n")
    open(os.path.join(work, f"{prog}.objdump"), "w").write(sh(["objdump", "-d", elf]))
    return lay, b


def run_task(prog, nrand, a, lay, b, only=None):
    opts = [f"choices={a.choices}"] + [f"patch={p}" for p in a.patch] + ([f"kmut={a.kmut}"] if a.kmut else [])
    if only is not None:
        opts.append(f"only={only}")
    return lean("run", prog, lay, b, a.work, str(nrand), str(a.seed), *opts)


def merge_parts(work, prog, n):
    parts = [json.load(open(os.path.join(work, f"{prog}.summary.part{k}.json"))) for k in range(n)]
    out = parts[0]
    out["runs"] = [r for p in parts for r in p["runs"]]
    json.dump(out, open(os.path.join(work, f"{prog}.summary.json"), "w"), indent=1)
    for k in range(n):
        os.remove(os.path.join(work, f"{prog}.summary.part{k}.json"))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", default=os.path.join(HERE, "work"))
    ap.add_argument("--start", default="0x401000")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--seed", type=int, default=2026)
    ap.add_argument("--nrandom", type=int, default=None, help="override every program's count")
    ap.add_argument("--choices", default="trivial,ones,random")
    ap.add_argument("--patch", action="append", default=[], help="OFF:BYTE (hex) patch of the code bytes")
    ap.add_argument("--kmut", default=None, help="flip CF after instructions starting with PREFIX (Kraken side)")
    ap.add_argument("--split", type=int, default=3,
                    help="programs with at most this many random states run one process per run")
    ap.add_argument("progs", nargs="*")
    a = ap.parse_args()
    os.makedirs(a.work, exist_ok=True)
    specs = [l.split() for l in lean("list").splitlines() if l.strip()]
    nr = {p: int(n) for p, n, _ in specs}
    progs = a.progs or [p for p, _, _ in specs]
    nrand = {p: (a.nrandom if a.nrandom is not None else nr[p]) for p in progs}
    nchoices = len(a.choices.split(","))
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        built = {}
        for p, f in [(p, ex.submit(assemble, p, a.work, int(a.start, 16))) for p in progs]:
            try:
                built[p] = f.result()
            except Exception as e:
                print(f"{p}: HARNESS ERROR (assembly) {str(e)[:2000]}", flush=True)
        tasks = {}
        for p, (lay, b) in built.items():
            if 0 < nrand[p] <= a.split:
                for k in range(nchoices + nrand[p]):
                    tasks[ex.submit(run_task, p, nrand[p], a, lay, b, k)] = (p, k)
            else:
                tasks[ex.submit(run_task, p, nrand[p], a, lay, b)] = (p, None)
        done = {}
        for f in cf.as_completed(tasks):
            p, k = tasks[f]
            try:
                print(f.result(), end="", flush=True)
                if k is not None:
                    done[p] = done.get(p, 0) + 1
                    if done[p] == nchoices + nrand[p]:
                        merge_parts(a.work, p, done[p])
            except Exception as e:
                print(f"{p}{'' if k is None else f' part {k}'}: HARNESS ERROR {str(e)[:2000]}", flush=True)


if __name__ == "__main__":
    main()
