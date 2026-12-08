#!/usr/bin/env python3
"""Parallel driver for the three-way lockstep runs (test/lockstep3/README.md).

  run.py forms  --work DIR [--jobs N] [--nstates 12] [--k 10] [--kmut flag:add] [--only FORM]
  run.py forms  --directed --work DIR [--jobs N] [--perclass 12] [--k 10] [--only FORM]
  run.py forms  --directed --cells FILE --work DIR [--jobs N] [--perclass 30]
  run.py forms  --directed --cells FILE --cnt0 --seed 2 --work DIR [--jobs N] [--perclass 12]
  run.py xmss   --work DIR --proj PROJ [--jobs N] [--only NAME,NAME] [--nrandom R] [--maxsteps M] [--kmut ...]

`forms` runs test/lockstep3/RunForms.lean from the repository root, sharded over N processes;
with --directed it runs RunDirected.lean (flag forms only, operands aimed at each flag class),
writing forms.d<i>.jsonl so that summarize.py reads both kinds from one directory; with --cells FILE
it runs only the listed (form, class) cells in ext mode (RunDirected.lean, L3_CELLS) into forms.x<i>.jsonl;
with --cnt0 as well, every `cl` count is 0 or 64 (L3_CNT0), into forms.z<i>.jsonl.
`xmss` runs RunXmss.lean inside the Lake project made by setup.sh (PROJ), one process per
(program, start state) job. Every Lean process has a timeout (L3_TIMEOUT, default 5400 s).
"""
import argparse, os, subprocess, sys, time, json
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
TIMEOUT = os.environ.get("L3_TIMEOUT", "5400")


def run(cmd, env, cwd, log):
    t0 = time.time()
    with open(log, "w") as f:
        p = subprocess.run(["timeout", TIMEOUT] + cmd, cwd=cwd, env=env, stdout=f, stderr=subprocess.STDOUT)
    return p.returncode, time.time() - t0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["forms", "xmss"])
    ap.add_argument("--work", required=True)
    ap.add_argument("--jobs", type=int, default=24)
    ap.add_argument("--nstates", type=int, default=12)
    ap.add_argument("--k", type=int, default=10)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--kmut")
    ap.add_argument("--directed", action="store_true")
    ap.add_argument("--perclass", type=int, default=12)
    ap.add_argument("--only")
    ap.add_argument("--cells")
    ap.add_argument("--cnt0", action="store_true")
    ap.add_argument("--proj")
    ap.add_argument("--nrandom", type=int, default=3)
    ap.add_argument("--maxsteps", type=int, default=20000)
    ap.add_argument("--elfjson")
    a = ap.parse_args()
    a.work = os.path.abspath(a.work)
    os.makedirs(a.work, exist_ok=True)
    jobs = []
    if a.mode == "forms":
        tag, script = ("d", "RunDirected.lean") if a.directed else ("", "RunForms.lean")
        if a.cells: tag = "z" if a.cnt0 else "x"
        for i in range(a.jobs):
            env = dict(os.environ, L3_OUT=f"{a.work}/forms.{tag}{i}.jsonl", L3_SHARD=f"{i}/{a.jobs}",
                       L3_NSTATES=str(a.nstates), L3_K=str(a.k), L3_SEED=str(a.seed),
                       L3_PERCLASS=str(a.perclass))
            if a.kmut: env["L3_KMUT"] = a.kmut
            if a.only: env["L3_ONLY"] = a.only
            if a.cells: env["L3_CELLS"] = os.path.abspath(a.cells)
            if a.cnt0: env["L3_CNT0"] = "1"
            jobs.append((["lake", "env", "lean", f"test/lockstep3/{script}"], env, REPO, f"{a.work}/forms.{tag}{i}.log"))
    else:
        proj = os.path.abspath(a.proj)
        # list the jobs: RunXmss.lean with L3_LIST=1 prints "name idx" lines
        env = dict(os.environ, L3_LIST="1", L3_ELFJSON=os.path.abspath(a.elfjson), L3_NRANDOM=str(a.nrandom))
        out = subprocess.run(["timeout", "1200", "lake", "env", "lean", "RunXmss.lean"], cwd=proj, env=env,
                             capture_output=True, text=True)
        lines = [l.split() for l in out.stdout.splitlines() if l.startswith("JOB ")]
        if not lines:
            sys.exit("no jobs listed:\n" + out.stdout + out.stderr)
        for _, name, idx in lines:
            if a.only and name not in a.only.split(","): continue
            env = dict(os.environ, L3_ELFJSON=os.path.abspath(a.elfjson), L3_NRANDOM=str(a.nrandom),
                       L3_JOB=f"{name}:{idx}", L3_MAXSTEPS=str(a.maxsteps),
                       L3_OUT=f"{a.work}/xmss.{name}.{idx}.jsonl")
            if a.kmut: env["L3_KMUT"] = a.kmut
            jobs.append((["lake", "env", "lean", "RunXmss.lean"], env, proj, f"{a.work}/xmss.{name}.{idx}.log"))
    t0 = time.time()
    with ThreadPoolExecutor(a.jobs) as ex:
        res = list(ex.map(lambda j: run(*j), jobs))
    bad = [(j[3], r) for j, r in zip(jobs, res) if r[0] != 0]
    print(json.dumps({"jobs": len(jobs), "failed_processes": bad, "wall_s": round(time.time() - t0)}))


if __name__ == "__main__":
    main()
