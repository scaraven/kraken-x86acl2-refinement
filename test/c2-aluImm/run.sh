#!/usr/bin/env bash
# Batch B2 (`AluImm`) census count: build the test/census project (leanVM's eight elaborated
# x86-64 programs and the light classifiers) with `aluImmB` added, then check AluImmCount.lean.
# Usage: run.sh LEANVM_FORMAL_DIR WORKDIR
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
"$repo/test/census/setup.sh" "$1" "$2"
W=$(cd "$2" && pwd)
mkdir -p "$W/KrakenRefinement/Sim/Forms/AluImm"
ln -sfn "$repo/KrakenRefinement/Sim/Forms/AluImm/Classify.lean" \
  "$W/KrakenRefinement/Sim/Forms/AluImm/Classify.lean"
ln -sfn "$here/AluImmCount.lean" "$W/AluImmCount.lean"
sed -i 's|"KrakenRefinement.Sim.Lib.Classify"\]|"KrakenRefinement.Sim.Lib.Classify", "KrakenRefinement.Sim.Forms.AluImm.Classify"]|' \
  "$W/lakefile.toml"
cd "$W"
timeout 2400 lake build Code EncCore >/dev/null
/usr/bin/time -f "%U %S %M" timeout 1200 lake env lean AluImmCount.lean
