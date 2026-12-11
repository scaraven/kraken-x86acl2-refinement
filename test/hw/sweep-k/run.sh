#!/usr/bin/env bash
# Sweep K: every instruction shape of Kraken's x64 syntax on this CPU against Kraken.
# From the repository root (the built .lake must be present; nothing is built here):
#   test/hw/sweep-k/run.sh WORKDIR [SHARDS] > test/hw/sweep-k/run.out
# 1. census: SK_PER (default 4) representatives per shape, their printer texts assembled with
#    GNU as and LLVM MC, the shapes with no bytes at all listed in WORKDIR/skip.txt;
# 2. SweepEmit.lean in SHARDS (default 24) parallel shards, every other shape, SK_PER cases
#    (default 40; 5x for the AVX/AVX-512, SSE and string shapes);
# 3. assemble.py (printer-path bytes), mkinput.py, sweep_hw.c (8 parallel runners);
# 4. check.py: verdicts per case (WORKDIR/cmp.jsonl.gz), per shape and in total;
# 5. self-tests: check.py --mutate {flag,reg,zmm,mem,rip}, and the runner with SK_NOOP=1.
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
N=${2:-24}
D=test/hw/sweep-k
grep -m1 "model name" /proc/cpuinfo
gcc -O2 -Wall -Wextra -o "$W/sweep_hw" $D/sweep_hw.c
echo "# census"
SK_CENSUS=1 SK_PER=${SK_CENSUS_PER:-4} timeout 1800 lake env lean $D/SweepEmit.lean > "$W/census.tsv"
awk -F'\t' '$7=="att"{print "x\tx\tx\tATT:"$8}' "$W/census.tsv" > "$W/census.cases"
mkdir -p "$W/casm"
python3 -I $D/assemble.py "$W/census.cases" "$W/casm" > "$W/census.asm"
python3 -I $D/census.py skip "$W/census.tsv" "$W/census.asm" > "$W/skip.txt"
echo "shapes $(cut -f1 "$W/census.tsv" | sort -u | wc -l), without bytes $(wc -l < "$W/skip.txt")"
echo "# emit ($N shards)"
for s in $(seq 0 $((N - 1))); do
  SK_SHARD=$s SK_NSHARD=$N SK_SKIPFILE="$W/skip.txt" SK_PER=${SK_PER:-40} SK_HOT=${SK_HOT:-5} \
    timeout 7200 lake env lean $D/SweepEmit.lean > "$W/cases-$s.tsv" 2> "$W/emit-$s.err" &
done
wait
cat "$W"/cases-*.tsv > "$W/cases.tsv"
rm -f "$W"/cases-*.tsv
echo "cases $(wc -l < "$W/cases.tsv")"
mkdir -p "$W/asm"
python3 -I $D/assemble.py "$W/cases.tsv" "$W/asm" > "$W/asm.tsv"
echo "printer texts: $(cut -f4 "$W/asm.tsv" | sort | uniq -c | tr '\n' ' ')"
python3 -I $D/mkinput.py "$W/cases.tsv" "$W/asm.tsv" > "$W/runner.in" 2> "$W/skipped.txt"
echo "runner cases $(wc -l < "$W/runner.in"); not run: $(cut -f1 "$W/skipped.txt" | sort | uniq -c | tr '\n' ' ')"
split -n l/8 -d "$W/runner.in" "$W/rin."
for f in "$W"/rin.0?; do "$W/sweep_hw" < "$f" > "$f.out" & done
wait
cat "$W"/rin.0?.out > "$W/results.txt"
for f in "$W"/rin.0?; do SK_NOOP=1 "$W/sweep_hw" < "$f" > "$f.noop" & done
wait
cat "$W"/rin.0?.noop > "$W/results-noop.txt"
rm -f "$W"/rin.0*
echo "# check"
python3 -I $D/check.py "$W/cases.tsv" "$W/results.txt" --jsonl "$W/cmp.jsonl" > "$W/check.out"
grep -E "^(SOUND|COMPL)" "$W/check.out" | cut -c1-400 || true
echo "# shapes with a disagreement"
grep -E "^[a-z].*(SOUND|COMPL)" "$W/check.out" || true
grep -E "^(TOTAL|CLASS|# disagreements)" "$W/check.out"
gzip -f "$W/cmp.jsonl"
echo "# self-test: wrong expectations"
for m in flag reg zmm mem rip; do
  python3 -I $D/check.py "$W/cases.tsv" "$W/results.txt" --mutate $m
done
echo "# self-test: the CPU ran a 2-byte nop instead (SK_NOOP=1); cases where Kraken completes"
python3 -I $D/check.py "$W/cases.tsv" "$W/results-noop.txt" --noop
