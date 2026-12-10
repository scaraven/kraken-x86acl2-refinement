#!/bin/bash
# usage: full.sh N : translate, type-check, generate Lean into $LOGDIR/leanN/out
# (the 2026 original also copied the result into ../lean and ran lake build there; the
# kraken-refinement scripts/regen-model.sh imports $LOGDIR/leanN/out instead)
H=$(cd "$(dirname "$0")" && pwd); ROOT=${ROOT:-$(dirname "$H")}
S=${LOGDIR:-/tmp/x86-regen}; mkdir -p $S
ROOT=$ROOT $H/run.sh $((100+$1)) | head -1
diff -q $ROOT/translator/handwrittenSupport/prelude.sail $ROOT/output/prelude.sail || echo "PRELUDE NOT COPIED"
TC=$(ROOT=$ROOT $H/tc.sh $((100+$1))); echo "$TC" | head -20
echo "$TC" | grep -q "tc-exit=0" || { echo STOP-typecheck; exit 1; }
ROOT=$ROOT $H/leangen.sh $1 | head -20
[ -f $S/lean$1/out/Out.lean ] || { echo STOP-leangen; exit 1; }
echo "lean output: $S/lean$1/out"
