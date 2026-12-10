#!/usr/bin/env bash
# Stage U2 comparison (b): the manual semantics against the independent SDM reference ref.py.
# From the repository root, after `lake build Lockstep3 KrakenRefinement.Manual.Statement`:
#   test/u2/ref/run.sh PATH/TO/sdm-ref/ref.py WORKDIR > test/u2/ref/run.out
# Ten seeds of 1,000 cases each (10,000 per operation, the first 256 of each seed sweeping every
# immediate), in parallel; then cmp.py over all of them, then its self-test (one Lean result
# flipped per operation must be reported).
set -euo pipefail
REF=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
W=$(mkdir -p "$2" && cd "$2" && pwd)
for k in 1 2 3 4 5 6 7 8 9 10; do
  HW_N=1000 HW_SEED=$k timeout 3600 lake env lean test/u2/ref/RefCmp.lean > "$W/cases-$k.tsv" &
done
wait
cat "$W"/cases-*.tsv > "$W/cases.tsv"
python3 -I test/u2/ref/cmp.py "$REF" "$W/cases.tsv"
echo "# self-test: the first case of each operation with its Lean result's lowest bit flipped"
python3 -I - "$W/cases.tsv" "$W/mutated.tsv" <<'PY'
import sys
seen = set()
with open(sys.argv[1]) as f, open(sys.argv[2], "w") as g:
    for l in f:
        x = l.rstrip("\n").split("\t")
        op = x[0].rsplit("-", 1)[0]
        if len(x) == 5 and op not in seen and x[1] != "ERROR":
            seen.add(op)
            v = int(x[3], 16) ^ 1
            x[3] = "0x" + format(v, "0%dx" % (len(x[3]) - 2))
            g.write("\t".join(x) + "\n")
PY
python3 -I test/u2/ref/cmp.py "$REF" "$W/mutated.tsv" | tail -1 || true
