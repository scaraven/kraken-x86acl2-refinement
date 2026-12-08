#!/usr/bin/env bash
# Model vs this machine's CPU (doc/evidence/hw-model.md). From the repository root:
#   test/hw/run.sh WORKDIR ELFJSON [JOBS]
# ELFJSON: the llvm.json of test/encoder-vs-elf/run.sh (leanXMSS ELF addresses).
# Writes WORKDIR/{vec,res}/*, WORKDIR/cmp.jsonl.gz, WORKDIR/mut-*.json, WORKDIR/times.txt.
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
ELF=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
J=${3:-44}
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$W/vec" "$W/res" "$W/log"
timeout 1800 lake build Lockstep3 HwVec LeanXmss >/dev/null
gcc -O2 -Wall -Wextra -o "$W/runner" "$here/runner.c"
t0=$(date +%s)
{
  for i in $(seq 0 29); do echo "forms $i 30"; done
  for i in $(seq 0 21); do echo "directed $i 22"; done
  for i in $(seq 0 39); do echo "sweep $i 40"; done
  # leanXMSS: spec, start state, step bound, stride (every step of the short runs)
  for s in 0 1 2 3; do
    for x in "memcpy 3000 1" "memset 3000 1" "update 3000 1" "layer_read 3000 4" \
             "update_absorb 3000 6" "finalize 3000 6" "keccak_f 3000 6" \
             "xmss_verify 1000 2" "wots_leaf 1000 2"; do
      set -- $x; echo "xmss $1:$s $2 $3"
    done
  done
} > "$W/jobs.txt"
run_job() {
  W=$1; ELF=$2; shift 2
  case $1 in
    forms|directed|sweep)
      HW_MODE=$1 HW_SHARD=$2/$3 HW_NSTATES=12 HW_K=10 HW_PERCLASS=2 HW_OUT=$W/vec/$1-$2.jsonl \
        timeout 7200 lake env lean test/hw/RunHw.lean > "$W/log/$1-$2.log" 2>&1 ;;
    xmss)
      n=${2/:/-}
      HW_VEC_OUT=$W/vec/xmss-$n.jsonl HW_STRIDE=$4 L3_JOB=$2 L3_MAXSTEPS=$3 L3_ELFJSON=$ELF \
        L3_OUT=$W/log/xmss-$n.rows.jsonl timeout 7200 lake env lean test/lockstep3/RunXmss.lean \
        > "$W/log/xmss-$n.log" 2>&1 ;;
  esac
}
export -f run_job
xargs -P "$J" -L 1 bash -c 'run_job "$0" "$1" $2 $3 $4 $5' "$W" "$ELF" < "$W/jobs.txt"
t1=$(date +%s)
args=()
for v in "$W"/vec/*.jsonl; do
  tag=$(basename "$v" .jsonl)
  python3 -I "$here/hw.py" mkinput "$tag" "$v" | "$W/runner" > "$W/res/$tag.txt" 2>> "$W/log/runner.log"
  args+=("$tag" "$v" "$W/res/$tag.txt")
done
t2=$(date +%s)
python3 -I "$here/hw.py" compare "$W/cmp.jsonl.gz" "${args[@]}" > "$W/classes.json"
for m in flag store rip; do
  python3 -I "$here/hw.py" compare --mutate $m "$W/mut-$m.jsonl.gz" "${args[@]}" > "$W/mut-$m.json"
done
t3=$(date +%s)
echo "vectors (Lean, $J jobs): $((t1 - t0)) s; runner: $((t2 - t1)) s; compare: $((t3 - t2)) s" | tee "$W/times.txt"
cat "$W/classes.json"
