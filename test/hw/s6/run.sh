#!/usr/bin/env bash
# Stage S6 sweep (cases.tsv, from gen.py): model, Kraken and this machine's CPU through the
# ptrace runner (RunCases.lean, runner.c, hw.py), as rot816/run.sh does, with the cases split
# into SHARDS parallel RunCases jobs (default 12), round-robin so the slow `shld`/`shrd`
# vectors (about 13 CPU-s each, the others about 1.4) spread over all shards.
# From the repository root, after `lake build Lockstep3 HwVec`:
#   test/hw/s6/run.sh WORKDIR [SHARDS] > test/hw/s6/run.out
# It also writes WORKDIR/cmp.jsonl.gz, the stored test/hw/s6/cmp.jsonl.gz.
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
N=${2:-12}
d=test/hw
gcc -O2 -Wall -Wextra -o "$W/runner" $d/runner.c
grep -v '^#' $d/s6/cases.tsv > "$W/all.tsv"
split -n r/"$N" -d -a 2 "$W/all.tsv" "$W/shard-"
for f in "$W"/shard-??; do
  HW_CASES=$f HW_OUT=$f.jsonl timeout 7200 lake env lean $d/RunCases.lean > "$f.log" 2>&1 &
done
wait
# Each shard numbers its vectors from 0; renumber so that the runner ids (s6/<id>) are unique.
cat "$W"/shard-??.jsonl | python3 -I -c '
import json, sys
for i, l in enumerate(sys.stdin):
    v = json.loads(l); v["id"] = i; print(json.dumps(v))' > "$W/s6.jsonl"
echo "vectors: $(wc -l < "$W/s6.jsonl") of $(wc -l < "$W/all.tsv") cases"
python3 -I $d/hw.py mkinput s6 "$W/s6.jsonl" 2>/dev/null | "$W/runner" > "$W/s6-res.txt" 2>/dev/null
python3 -I $d/hw.py compare "$W/s6-cmp.jsonl" s6 "$W/s6.jsonl" "$W/s6-res.txt"
python3 -I $d/s6/summarize.py "$W/s6-cmp.jsonl"
gzip -nc "$W/s6-cmp.jsonl" > "$W/cmp.jsonl.gz"
