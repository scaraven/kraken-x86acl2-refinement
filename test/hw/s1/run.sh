#!/usr/bin/env bash
# Stage S1 scalar vectors (tzcnt, lzcnt, popcnt, bsr, xchg; cases.tsv, written by gen.py): model,
# Kraken and this machine's CPU through the ptrace runner
# (RunCases.lean, runner.c, hw.py), as repro/repro.sh does for the I-6 reproducers.
# From the repository root, after `lake build Lockstep3 HwVec`:
#   test/hw/s1/run.sh WORKDIR > test/hw/s1/run.out
# It also writes WORKDIR/cmp.jsonl.gz, the stored test/hw/s1/cmp.jsonl.gz.
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
d=test/hw
gcc -O2 -Wall -Wextra -o "$W/runner" $d/runner.c
# three shards of the cases in parallel (RunCases.lean takes seconds per case), then concatenated
grep -v '^#' $d/s1/cases.tsv | awk -v W="$W" '{ print > (W "/shard" (NR % 3) ".tsv") }'
for i in 0 1 2; do
  HW_CASES=$W/shard$i.tsv HW_OUT=$W/s1-$i.jsonl timeout 5400 lake env lean $d/RunCases.lean \
    > "$W/shard$i.log" 2>&1 &
done
wait
cat "$W/shard0.log" "$W/shard1.log" "$W/shard2.log"
python3 -I - "$W" <<'PY'
import json, sys
W = sys.argv[1]
with open(f"{W}/s1.jsonl", "w") as out:
    n = 0
    for i in range(3):
        for l in open(f"{W}/s1-{i}.jsonl"):
            v = json.loads(l)
            v["id"] = n   # the shards number from 0 each; renumber
            n += 1
            out.write(json.dumps(v) + "\n")
PY
python3 -I $d/hw.py mkinput s1 "$W/s1.jsonl" 2>/dev/null | "$W/runner" > "$W/s1-res.txt" 2>/dev/null
python3 -I $d/hw.py compare "$W/s1-cmp.jsonl" s1 "$W/s1.jsonl" "$W/s1-res.txt"
python3 -I - "$W/s1.jsonl" "$W/s1-cmp.jsonl" <<'PY'
import json, sys
V = {f"s1/{json.loads(l)['id']}": json.loads(l) for l in open(sys.argv[1])}
for l in open(sys.argv[2]):
    r = json.loads(l)
    v = V[r["id"]]
    print(f"{r['case']:10} {r['text']:34} bytes {v['code'][1]:26} hw: {r['hw']:36} model: {r['model']:5} "
          f"Kraken: {r['kraken']:5} class: {r['class']:11} model frameB false under: {r.get('model_frame_false', [])}")
PY
gzip -nc "$W/s1-cmp.jsonl" > "$W/cmp.jsonl.gz"
