#!/usr/bin/env bash
# The census Lake project (test/census/setup.sh) plus the B5 `Control` classifier and the count
# test of this directory.
# Usage: setup.sh LEANVM_FORMAL_DIR WORKDIR
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
"$repo/test/census/setup.sh" "$1" "$2"
W=$(cd "$2" && pwd)
mkdir -p "$W/KrakenRefinement/Sim/Forms/Control"
ln -sfn "$repo/KrakenRefinement/Sim/Forms/Control/Classify.lean" \
  "$W/KrakenRefinement/Sim/Forms/Control/Classify.lean"
ln -sfn "$here/ControlCount.lean" "$W/ControlCount.lean"
sed -i 's|"KrakenRefinement.Sim.Lib.Classify"\]|"KrakenRefinement.Sim.Lib.Classify", "KrakenRefinement.Sim.Forms.Control.Classify"]|' \
  "$W/lakefile.toml"
grep -q 'Control.Classify' "$W/lakefile.toml"
