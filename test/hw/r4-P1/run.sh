#!/usr/bin/env bash
# Round 4 stage P1 vectors (cases.tsv and cases-immlong.tsv, from gen.py): model, Kraken and this
# machine's CPU through the ptrace runner (RunCases.lean, runner.c, hw.py), as t5/run.sh does.
# cases-immlong.tsv runs under HW_HINT=immLong (push imm with `68` on values that fit a byte).
# From the repository root, after `lake build Lockstep3 HwVec`:
#   test/hw/r4-P1/run.sh WORKDIR > test/hw/r4-P1/run.out
# It also writes WORKDIR/cmp.jsonl.gz (the stored test/hw/r4-P1/cmp.jsonl.gz) and WORKDIR/mutate.out
# (the stored test/hw/r4-P1/mutate.out: the store, flag and reg mutation self-test).
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
d=test/hw
grep -m1 "model name" /proc/cpuinfo
gcc -O2 -Wall -Wextra -o "$W/runner" $d/runner.c
HW_CASES=$d/r4-P1/cases.tsv HW_OUT=$W/a.jsonl timeout 3600 lake env lean $d/RunCases.lean 2>&1 | tail -3
HW_HINT=immLong HW_CASES=$d/r4-P1/cases-immlong.tsv HW_OUT=$W/b.jsonl \
  timeout 3600 lake env lean $d/RunCases.lean 2>&1 | tail -3
# renumber so that the runner ids (p1/<id>) are unique
cat "$W/a.jsonl" "$W/b.jsonl" | python3 -I -c '
import json, sys
for i, l in enumerate(sys.stdin):
    v = json.loads(l); v["id"] = i; print(json.dumps(v))' > "$W/p1.jsonl"
echo "vectors: $(wc -l < "$W/p1.jsonl")"
python3 -I $d/hw.py mkinput p1 "$W/p1.jsonl" 2>/dev/null | "$W/runner" > "$W/p1-res.txt" 2>/dev/null
python3 -I $d/hw.py compare "$W/p1-cmp.jsonl" p1 "$W/p1.jsonl" "$W/p1-res.txt"
python3 -I $d/s6/summarize.py "$W/p1-cmp.jsonl"
gzip -nc "$W/p1-cmp.jsonl" > "$W/cmp.jsonl.gz"
{ echo "# hw.py compare --mutate {store,flag,reg} on the run of run.sh (self-test: every mutated vector is caught)"
  for m in store flag reg; do
    python3 -I $d/hw.py compare --mutate $m "$W/mut-$m.jsonl" p1 "$W/p1.jsonl" "$W/p1-res.txt"
  done; } > "$W/mutate.out"
