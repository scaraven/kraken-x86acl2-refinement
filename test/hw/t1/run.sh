#!/usr/bin/env bash
# Stage T1 vectors (`xchg`; cases.tsv, from gen.py): model, Kraken and this machine's CPU through
# the ptrace runner (RunCases.lean, runner.c, hw.py), as s1/run.sh does, in SHARDS shards.
# From the repository root, after `lake build Lockstep3 HwVec`:
#   test/hw/t1/run.sh WORKDIR [SHARDS] > test/hw/t1/run.out
# It also writes WORKDIR/cmp.jsonl.gz, the stored test/hw/t1/cmp.jsonl.gz, and WORKDIR/mutate.out,
# the stored test/hw/t1/mutate.out (store, register and flag mutation self-test).
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
N=${2:-4}
d=test/hw
gcc -O2 -Wall -Wextra -o "$W/runner" $d/runner.c
grep -v '^#' $d/t1/cases.tsv > "$W/all.tsv"
split -n r/"$N" -d -a 2 "$W/all.tsv" "$W/sh-"
for f in "$W"/sh-??; do
  HW_CASES=$f HW_OUT=$f.jsonl timeout 3600 lake env lean $d/RunCases.lean > "$f.log" 2>&1 &
done
wait
cat "$W"/sh-??.log
cat "$W"/sh-??.jsonl | python3 -I -c '
import json, sys
for i, l in enumerate(sys.stdin):
    v = json.loads(l); v["id"] = i; print(json.dumps(v))' > "$W/t1.jsonl"
echo "vectors: $(wc -l < "$W/t1.jsonl") of $(wc -l < "$W/all.tsv") cases"
python3 -I $d/hw.py mkinput t1 "$W/t1.jsonl" 2>/dev/null | "$W/runner" > "$W/t1-res.txt" 2>/dev/null
python3 -I $d/hw.py compare "$W/t1-cmp.jsonl" t1 "$W/t1.jsonl" "$W/t1-res.txt"
python3 -I $d/t1/summary.py "$d/t1/cases.tsv" "$W/t1-cmp.jsonl" "$W/t1.jsonl"
gzip -nc "$W/t1-cmp.jsonl" > "$W/cmp.jsonl.gz"
{ echo "# hw.py compare --mutate {store,reg,flag} on the run of run.sh (self-test: mutated vectors are caught)"
  for m in store reg flag; do
    python3 -I $d/hw.py compare --mutate $m "$W/mut-$m.jsonl" t1 "$W/t1.jsonl" "$W/t1-res.txt"
  done; } > "$W/mutate.out"
