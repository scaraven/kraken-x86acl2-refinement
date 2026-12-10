#!/bin/bash
# usage: leangen.sh N -> sail --lean of ../output into $S/leanN, log leangenN.log
H=$(cd "$(dirname "$0")" && pwd); ROOT=${ROOT:-$(dirname "$H")}
S=${LOGDIR:-/tmp/x86-regen}; mkdir -p $S
cd $ROOT/output
eval $(opam env --switch=sail --set-switch 2>/dev/null)
mkdir -p $S/lean$1
timeout 1200 sail --lean --lean-output-dir $S/lean$1 --lean-force-output prelude.sail register_types.sail registers.sail register_accessors.sail opcode_ext.sail memory_accessors.sail init.sail config.sail logging.sail step.sail main.sail > $S/leangen$1.log 2>&1
echo "leangen-exit=$?"
grep -v "Deprecated\|Old set syntax" $S/leangen$1.log | sed 's/\x1b\[[0-9;]*m//g' | grep -n "rror\|Internal" -A8 | head -30
