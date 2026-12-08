#!/usr/bin/env bash
# The 3a2085219b runs of doc/evidence/hw-model.md ("The 3a2085219b generation"): lockstep3 on
# xmss_verify's first 9,000 Kraken steps under three choice sources, and hardware vectors at every
# step of the same prefix and of memcpy and memset (to their return), all on verifyHost from the
# `small` start states of test/hw/RunXmss3a20.lean. On the zero inputs xmss_verify enters memcpy
# for 1 KiB at step 498 and for 512 bytes at step 5,635 (counting from 0), both byte-wise (about
# 5 steps a byte); its first MovMI32 instruction (0x204e71) runs at step 8,209 (summary.txt).
# From the repository root, after `lake build Lockstep3 HwVec`:
#   test/hw/results3a20/jobs.sh WORKDIR
# It writes, in WORKDIR, the six stored files: jobs.out, done.txt (one exit code per lean job),
# lockstep-xmss_verify.jsonl, hw-rows.jsonl, cmp.jsonl.gz and summary.txt (summarize.py's stdout).
# set -u only: it runs to the end even if a job fails; check done.txt (also copied into jobs.out)
# for six 'exit 0' lines.
set -u
W=$(mkdir -p "$1" && cd "$1" && pwd)
exec > "$W/jobs.out" 2>&1
d=test/hw
run() { local tag=$1; shift; env "$@" timeout 7200 lake env lean $d/RunXmss3a20.lean > "$W/$tag.log" 2>&1; echo "$tag exit $?" >> "$W/done.txt"; }
for c in trivial ones random; do
  run ls-xv-$c X3_FN=xmss_verify X3_MAXSTEPS=9000 X3_CHOICES=$c X3_OUT=$W/ls-xv-$c.jsonl &
done
for f in xmss_verify memcpy memset; do
  run hw-$f X3_FN=$f X3_MAXSTEPS=9000 HW_VEC_OUT=$W/vec-$f.jsonl HW_STRIDE=1 X3_OUT=$W/hw-$f.rows.jsonl &
done
wait
gcc -O2 -Wall -Wextra -o "$W/runner" $d/runner.c
args=()
for f in xmss_verify memcpy memset; do
  python3 -I $d/hw.py mkinput x3-$f "$W/vec-$f.jsonl" | "$W/runner" > "$W/res-$f.txt"
  args+=("x3-$f" "$W/vec-$f.jsonl" "$W/res-$f.txt")
done
python3 -I $d/hw.py compare "$W/cmp.jsonl.gz" "${args[@]}"
cat "$W"/ls-xv-{trivial,ones,random}.jsonl > "$W/lockstep-xmss_verify.jsonl"
cat "$W"/hw-{xmss_verify,memcpy,memset}.rows.jsonl > "$W/hw-rows.jsonl"
python3 -I $d/results3a20/summarize.py "$W" > "$W/summary.txt"
cat "$W/done.txt"
echo finished
