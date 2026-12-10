#!/bin/bash
# usage: tc.sh N -> sail type-check of ../output, log typecheckN.log
H=$(cd "$(dirname "$0")" && pwd); ROOT=${ROOT:-$(dirname "$H")}
S=${LOGDIR:-/tmp/x86-regen}; mkdir -p $S
cd $ROOT/output
eval $(opam env --switch=sail --set-switch 2>/dev/null)
timeout 900 sail prelude.sail register_types.sail registers.sail register_accessors.sail opcode_ext.sail memory_accessors.sail init.sail config.sail logging.sail step.sail main.sail > $S/typecheck$1.log 2>&1
echo "tc-exit=$?"
grep -v "Deprecated\|Old set syntax" $S/typecheck$1.log | grep -n "rror" -A12 | head -30
