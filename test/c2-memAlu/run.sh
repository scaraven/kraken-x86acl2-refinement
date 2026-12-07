#!/usr/bin/env bash
# Kernel-checked count of the B3 classifier memAluB on leanVM's eight leanXMSS programs.
# Usage: run.sh LEANVM_FORMAL_DIR WORKDIR
# Builds the census project of test/census/setup.sh in WORKDIR/proj, adds the light module
# KrakenRefinement/Sim/Forms/MemAlu/Classify.lean as a library, and checks MemAluCount.lean.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
"$repo/test/census/setup.sh" "$1" "$2/proj"
cd "$2/proj"
mkdir -p KrakenRefinement/Sim/Forms/MemAlu
ln -sfn "$repo/KrakenRefinement/Sim/Forms/MemAlu/Classify.lean" \
  KrakenRefinement/Sim/Forms/MemAlu/Classify.lean
ln -sfn "$here/MemAluCount.lean" MemAluCount.lean
cat >> lakefile.toml <<TOML
[[lean_lib]]
name = "MemAluClassify"
globs = ["KrakenRefinement.Sim.Forms.MemAlu.Classify"]
TOML
timeout 2400 lake build Code EncCore MemAluClassify
/usr/bin/time -f "%U s user, %S s sys, %M KB peak" timeout 1200 lake env lean MemAluCount.lean
