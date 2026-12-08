#!/usr/bin/env bash
# Kernel-checked count of the B4 classifier narrowMemB on leanVM's eight leanXMSS programs.
# Usage: run.sh LEANVM_FORMAL_DIR WORKDIR
# Builds the census project of test/census/setup.sh in WORKDIR/proj, adds the light module
# KrakenRefinement/Sim/Forms/NarrowMem/Classify.lean as a library, and checks NarrowMemCount.lean.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
"$repo/test/census/setup.sh" "$1" "$2/proj"
cd "$2/proj"
mkdir -p KrakenRefinement/Sim/Forms/NarrowMem
ln -sfn "$repo/KrakenRefinement/Sim/Forms/NarrowMem/Classify.lean" \
  KrakenRefinement/Sim/Forms/NarrowMem/Classify.lean
ln -sfn "$here/NarrowMemCount.lean" NarrowMemCount.lean
cat >> lakefile.toml <<TOML
[[lean_lib]]
name = "NarrowMemClassify"
globs = ["KrakenRefinement.Sim.Forms.NarrowMem.Classify"]
TOML
timeout 2400 lake build Code EncCore NarrowMemClassify
/usr/bin/time -f "%U s user, %S s sys, %M KB peak" timeout 1200 lake env lean NarrowMemCount.lean
