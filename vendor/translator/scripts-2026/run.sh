#!/bin/bash
# usage: run.sh N  -> runs translator, logs to transformN.log, prints summary
# ROOT: the sail-x86-from-acl2 tree (default: this script's parent); LOGDIR: log directory.
H=$(cd "$(dirname "$0")" && pwd); ROOT=${ROOT:-$(dirname "$H")}
S=${LOGDIR:-/tmp/x86-regen}; mkdir -p $S
mkdir -p $ROOT/output; cd $ROOT/translator
timeout ${TRANSFORM_TIMEOUT:-3000} python3 -u transform.py > $S/transform$1.log 2>&1; echo "exit=$?"
grep -c "^Including\|Translating file\|include-book" $S/transform$1.log
grep -E "^(Error|KeyError|.*Error:)|^Error:" $S/transform$1.log | tail -3
tail -4 $S/transform$1.log
