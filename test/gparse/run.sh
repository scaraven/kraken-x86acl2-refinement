#!/usr/bin/env bash
# Gate G-parse, one run: run.sh WORK OUT (SEED N | corpus) [SHARDS]
#   WORK: the Lake project made by setup.sh (exe `gparse` built).
#   OUT:  the output directory (cases.jsonl, res_*.json, rows.tsv, kinds.tsv, report.txt).
#   SEED N: gen.py SEED N; `corpus`: OUT/cases.jsonl already written by corpus.py.
set -euo pipefail
waitall() { local p; for p in "$@"; do wait "$p"; done; }  # fail if any background job failed
P=()
here=$(cd "$(dirname "$0")" && pwd)
W=$(cd "$1" && pwd)
mkdir -p "$2"
OUT=$(cd "$2" && pwd)
if [ "$3" = corpus ]; then SH=${4:-12}; else
  python3 -I "$here/gen.py" "$3" "$4" "$OUT"; SH=${5:-12}; fi
python3 -I "$here/drive.py" "$OUT" 12 > "$OUT/drive.log"
for s in $(seq 0 $((SH - 1))); do
  (cd "$W" && timeout 7200 lake env .lake/build/bin/gparse check "$OUT" "$s" "$SH") & P+=($!)
done
waitall "${P[@]}"; P=()
cat $(for s in $(seq 0 $((SH - 1))); do echo "$OUT/rows-$s.tsv"; done) | sort -t$'\t' -k1,1n -k2,2 > "$OUT/rows.tsv"
cat $(for s in $(seq 0 $((SH - 1))); do echo "$OUT/kinds-$s.tsv"; done) | sort -t$'\t' -k1,1n > "$OUT/kinds.tsv"
rm -f "$OUT"/rows-*.tsv "$OUT"/kinds-*.tsv
(cd "$W" && timeout 600 lake env .lake/build/bin/gparse rules) > "$OUT/rules.tsv"
# semantic runs: the rows whose bytes Enc does not produce
python3 -I "$here/classify.py" select "$OUT"
for s in $(seq 0 $((SH - 1))); do
  (cd "$W" && timeout 7200 lake env .lake/build/bin/gparse sem "$OUT" "$s" "$SH") & P+=($!)
done
waitall "${P[@]}"; P=()
cat $(for s in $(seq 0 $((SH - 1))); do echo "$OUT/sem-cases-$s.tsv"; done) | sort > "$OUT/sem-cases.tsv"
cat $(for s in $(seq 0 $((SH - 1))); do echo "$OUT/sem-skip-$s.tsv"; done) | sort > "$OUT/sem-skip.tsv"
rm -f "$OUT"/sem-cases-*.tsv "$OUT"/sem-skip-*.tsv
SK="$here/../hw/sweep-k"
gcc -O2 -Wall -Wextra -o "$OUT/sweep_hw" "$SK/sweep_hw.c"
: > "$OUT/empty.tsv"
python3 -I "$SK/mkinput.py" "$OUT/sem-cases.tsv" "$OUT/empty.tsv" > "$OUT/runner.in"
split -n l/8 -d "$OUT/runner.in" "$OUT/rin."
for f in "$OUT"/rin.0?; do "$OUT/sweep_hw" < "$f" > "$f.out" & P+=($!); done
waitall "${P[@]}"; P=()
cat "$OUT"/rin.0?.out > "$OUT/sem-results.txt"
rm -f "$OUT"/rin.0* "$OUT/sweep_hw" "$OUT/empty.tsv"
python3 -I "$SK/check.py" "$OUT/sem-cases.tsv" "$OUT/sem-results.txt" --jsonl "$OUT/sem.jsonl" > "$OUT/sem-check.txt"
for m in flag reg zmm mem rip; do
  python3 -I "$SK/check.py" "$OUT/sem-cases.tsv" "$OUT/sem-results.txt" --mutate $m
done > "$OUT/sem-mutate.txt"
python3 -I "$here/classify.py" report "$OUT" > "$OUT/report.txt"
grep -E "^(cases|UNMAPPED|DISAGREE|SEM-DIFF)" "$OUT/report.txt"
