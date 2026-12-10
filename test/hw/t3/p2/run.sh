#!/usr/bin/env bash
# Stage T3 pass 2 addressing-mode sweep (p2/cases.tsv, from p2/gen.py): model, Kraken and this machine's CPU through the
# ptrace runner (RunCases.lean, runner.c, hw.py), as rot816/run.sh does, with the cases split
# into SHARDS parallel RunCases jobs (default 4), round-robin
# (about 1.4 CPU-s per vector).
# From the repository root, after `lake build Lockstep3 HwVec`:
#   test/hw/t3/p2/run.sh WORKDIR [SHARDS] > test/hw/t3/p2/run.out
# It also writes WORKDIR/cmp.jsonl.gz, the stored test/hw/t3/p2/cmp.jsonl.gz.
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
N=${2:-4}
d=test/hw
gcc -O2 -Wall -Wextra -o "$W/runner" $d/runner.c
grep -v '^#' $d/t3/p2/cases.tsv > "$W/all.tsv"
split -n r/"$N" -d -a 2 "$W/all.tsv" "$W/shard-"
for f in "$W"/shard-??; do
  HW_CASES=$f HW_OUT=$f.jsonl timeout 7200 lake env lean $d/RunCases.lean > "$f.log" 2>&1 &
done
wait
# Each shard numbers its vectors from 0; renumber so that the runner ids (t3/<id>) are unique.
cat "$W"/shard-??.jsonl | python3 -I -c '
import json, sys
for i, l in enumerate(sys.stdin):
    v = json.loads(l); v["id"] = i; print(json.dumps(v))' > "$W/t3.jsonl"
echo "vectors: $(wc -l < "$W/t3.jsonl") of $(wc -l < "$W/all.tsv") cases"
python3 -I $d/hw.py mkinput t3 "$W/t3.jsonl" 2>/dev/null | "$W/runner" > "$W/t3-res.txt" 2>/dev/null
python3 -I $d/hw.py compare "$W/t3-cmp.jsonl" t3 "$W/t3.jsonl" "$W/t3-res.txt"
python3 -I $d/s6/summarize.py "$W/t3-cmp.jsonl"
gzip -nc "$W/t3-cmp.jsonl" > "$W/cmp.jsonl.gz"
