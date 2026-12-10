#!/usr/bin/env bash
# Stage T4 (round 3) vectors (cases.tsv, from gen.py): model, Kraken and this machine's CPU through
# the ptrace runner (RunT4.lean, runner.c, hw.py), split into SHARDS parallel RunT4 jobs (default 12,
# round-robin), as s6/run.sh does. From the repository root, after `lake build Lockstep3 HwVec`:
#   test/hw/t4/run.sh WORKDIR [SHARDS] > test/hw/t4/run.out
# It also writes WORKDIR/cmp.jsonl.gz, the stored test/hw/t4/cmp.jsonl.gz.
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
N=${2:-12}
d=test/hw
gcc -O2 -Wall -Wextra -o "$W/runner" $d/runner.c
grep -v '^#' $d/t4/cases.tsv > "$W/all.tsv"
split -n r/"$N" -d -a 2 "$W/all.tsv" "$W/shard-"
for f in "$W"/shard-??; do
  HW_CASES=$f HW_OUT=$f.jsonl timeout 7200 lake env lean $d/t4/RunT4.lean > "$f.log" 2>&1 &
done
wait
# Each shard numbers its vectors from 0; renumber so that the runner ids (t4/<id>) are unique.
cat "$W"/shard-??.jsonl | python3 -I -c '
import json, sys
for i, l in enumerate(sys.stdin):
    v = json.loads(l); v["id"] = i; print(json.dumps(v))' > "$W/t4.jsonl"
echo "vectors: $(wc -l < "$W/t4.jsonl") of $(wc -l < "$W/all.tsv") cases"
python3 -I $d/hw.py mkinput t4 "$W/t4.jsonl" 2>/dev/null | "$W/runner" > "$W/t4-res.txt" 2>/dev/null
python3 -I $d/hw.py compare "$W/t4-cmp.jsonl" t4 "$W/t4.jsonl" "$W/t4-res.txt"
python3 -I $d/t4/summarize.py "$W/t4-cmp.jsonl"
gzip -nc "$W/t4-cmp.jsonl" > "$W/cmp.jsonl.gz"
{ echo "# hw.py compare --mutate {store,flag} on the run of run.sh (self-test: every mutated vector is caught)"
  for m in store flag; do
    python3 -I $d/hw.py compare --mutate $m "$W/mut-$m.jsonl" t4 "$W/t4.jsonl" "$W/t4-res.txt"
  done; } > "$W/mutate.out"
