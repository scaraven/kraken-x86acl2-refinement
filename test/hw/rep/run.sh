#!/usr/bin/env bash
# String-instruction (stage E6) vectors (cases.tsv, written by gen.py): model, Kraken and this
# machine's CPU through the ptrace runner (RunRep.lean, runner.c, hw.py). A rep vector runs the
# model count + 1 steps and the CPU until rip leaves the instruction (its step count is printed).
# From the repository root, after `lake build Lockstep3 HwVec`:
#   test/hw/rep/run.sh WORKDIR > test/hw/rep/run.out
# It also writes WORKDIR/cmp.jsonl.gz, the stored test/hw/rep/cmp.jsonl.gz.
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
d=test/hw
gcc -O2 -Wall -Wextra -o "$W/runner" $d/runner.c
HW_CASES=$d/rep/cases.tsv HW_OUT=$W/rep.jsonl timeout 900 lake env lean $d/RunRep.lean 2>&1 | tail -1
python3 -I $d/hw.py mkinput rep "$W/rep.jsonl" 2>/dev/null | "$W/runner" > "$W/rep-res.txt" 2>/dev/null
python3 -I $d/hw.py compare "$W/rep-cmp.jsonl" rep "$W/rep.jsonl" "$W/rep-res.txt"
python3 -I - "$W/rep.jsonl" "$W/rep-cmp.jsonl" "$W/rep-res.txt" <<'PY'
import json, sys
V = {f"rep/{json.loads(l)['id']}": json.loads(l) for l in open(sys.argv[1])}
steps = {}
for l in open(sys.argv[3]):
    p = l.split()
    if p and p[0] == "R":
        steps[p[1]] = p[6]
for l in open(sys.argv[2]):
    r = json.loads(l)
    v = V[r["id"]]
    print(f"{r['case']:26} {r['text']:22} bytes {v['code'][1]:10} n {v['n']:3} cpu-steps {steps.get(r['id'], '?'):>3} "
          f"hw: {r['hw']:10} model: {r['model']:5} Kraken: {r['kraken']:5} class: {r['class']:11} "
          f"model frameB false under: {r.get('model_frame_false', [])}")
PY
gzip -nc "$W/rep-cmp.jsonl" > "$W/cmp.jsonl.gz"
