#!/usr/bin/env bash
# S6 hint sweep: the `adc`/`sbb` encodings the main sweep's default hint never emits (gen.py),
# through RunCases.lean with HW_HINT=swap / noAcc / immLong, the ptrace runner and `hw.py compare`, then
# ../summarize.py and a tally of the opcode bytes actually run, recomputable from the committed
# codes.tsv.gz (case<TAB>instruction bytes of every vector):
#   zcat test/hw/s6/hint/codes.tsv.gz | python3 -I test/hw/s6/hint/tally.py
# From the repository root, after `lake build Lockstep3 HwVec`:
#   test/hw/s6/hint/run.sh WORKDIR [SHARDS] > test/hw/s6/hint/run.out
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
N=${2:-8}
d=test/hw
gcc -O2 -Wall -Wextra -o "$W/runner" $d/runner.c
for m in swap noAcc immLong; do
  python3 -I $d/s6/hint/gen.py $m | grep -v '^#' > "$W/$m.tsv"
  split -n r/"$N" -d -a 2 "$W/$m.tsv" "$W/$m-"
  for f in "$W"/$m-??; do
    HW_HINT=$m HW_CASES=$f HW_OUT=$f.jsonl timeout 3600 lake env lean $d/RunCases.lean > "$f.log" 2>&1 &
  done
done
wait
# Renumber so that the runner ids (s6h/<id>) are unique across shards and modes.
cat "$W"/swap-??.jsonl "$W"/noAcc-??.jsonl "$W"/immLong-??.jsonl | python3 -I -c '
import json, sys
for i, l in enumerate(sys.stdin):
    v = json.loads(l); v["id"] = i; print(json.dumps(v))' > "$W/s6h.jsonl"
echo "vectors: $(wc -l < "$W/s6h.jsonl") of $(cat "$W/swap.tsv" "$W/noAcc.tsv" "$W/immLong.tsv" | wc -l) cases"
echo "opcode bytes run (prefixes 66/REX kept), per cell:"
python3 -I -c '
import json, sys
for l in open(sys.argv[1]):
    v = json.loads(l); print(v["case"] + "\t" + v["code"][1])' "$W/s6h.jsonl" > "$W/codes.tsv"
python3 -I $d/s6/hint/tally.py < "$W/codes.tsv"
gzip -nc "$W/codes.tsv" > "$W/codes.tsv.gz"
python3 -I $d/hw.py mkinput s6h "$W/s6h.jsonl" 2>/dev/null | "$W/runner" > "$W/s6h-res.txt" 2>/dev/null
python3 -I $d/hw.py compare "$W/s6h-cmp.jsonl" s6h "$W/s6h.jsonl" "$W/s6h-res.txt"
python3 -I $d/s6/summarize.py "$W/s6h-cmp.jsonl"
gzip -nc "$W/s6h-cmp.jsonl" > "$W/cmp.jsonl.gz"
