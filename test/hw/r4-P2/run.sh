#!/usr/bin/env bash
# Round 4 stage P2 vectors for `btc [m], r` (cases.tsv, from gen.py): model, Kraken and this
# machine's CPU through the ptrace runner, with stage T4's runner (test/hw/t4/RunT4.lean: extra
# mapped data regions) and summary (test/hw/t4/summarize.py), split into SHARDS parallel jobs as
# t4/run.sh does. From the repository root, after `lake build Lockstep3 HwVec`:
#   test/hw/r4-P2/run.sh WORKDIR [SHARDS] > test/hw/r4-P2/run.out
# It also writes WORKDIR/cmp.jsonl.gz (stored as test/hw/r4-P2/cmp.jsonl.gz) and
# WORKDIR/mutate.out (stored as test/hw/r4-P2/mutate.out).
# The committed outputs were made with the default SHARDS = 16. Vector ids and the row order of
# cmp.jsonl.gz follow the shard order, and `hw.py compare --mutate flag` picks the flipped flag
# by the row's position, so another SHARDS value gives the same classes and per-family table but
# a different CF/ZF/DF split in mutate.out and a different cmp.jsonl.gz.
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
N=${2:-16}
d=test/hw
grep -m1 "model name" /proc/cpuinfo
gcc -O2 -Wall -Wextra -o "$W/runner" $d/runner.c
grep -v '^#' $d/r4-P2/cases.tsv > "$W/all.tsv"
split -n r/"$N" -d -a 2 "$W/all.tsv" "$W/shard-"
for f in "$W"/shard-??; do
  HW_CASES=$f HW_OUT=$f.jsonl timeout 7200 lake env lean $d/t4/RunT4.lean > "$f.log" 2>&1 &
done
wait
cat "$W"/shard-??.jsonl | python3 -I -c '
import json, sys
for i, l in enumerate(sys.stdin):
    v = json.loads(l); v["id"] = i; print(json.dumps(v))' > "$W/p2.jsonl"
echo "vectors: $(wc -l < "$W/p2.jsonl") of $(wc -l < "$W/all.tsv") cases"
python3 -I $d/hw.py mkinput p2 "$W/p2.jsonl" 2>/dev/null | "$W/runner" > "$W/p2-res.txt" 2>/dev/null
python3 -I $d/hw.py compare "$W/p2-cmp.jsonl" p2 "$W/p2.jsonl" "$W/p2-res.txt"
python3 -I $d/t4/summarize.py "$W/p2-cmp.jsonl"
gzip -nc "$W/p2-cmp.jsonl" > "$W/cmp.jsonl.gz"
{ echo "# hw.py compare --mutate {store,flag} on the run of run.sh (self-test: every mutated vector is caught)"
  for m in store flag; do
    python3 -I $d/hw.py compare --mutate $m "$W/mut-$m.jsonl" p2 "$W/p2.jsonl" "$W/p2-res.txt"
  done; } > "$W/mutate.out"
