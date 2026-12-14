#!/usr/bin/env bash
# Create the Lake project for gate G-parse in WORKDIR: a copy of this repository's pinned Kraken
# package (so that building the executable writes nothing under .lake/packages), the encoder
# modules linked from KrakenRefinement/Encoder, and the executable `gparse` (GParse.lean).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
W=$(mkdir -p "$1" && cd "$1" && pwd)
mkdir -p "$W/KrakenRefinement"
cp "$repo/lean-toolchain" "$W/"
if [ ! -d "$W/kraken" ]; then
  cp -a "$repo/.lake/packages/Kraken" "$W/kraken"
fi
ln -sfn "$repo/KrakenRefinement/Encoder" "$W/KrakenRefinement/Encoder"
ln -sfn "$here/GParse.lean" "$W/GParse.lean"
cat > "$W/lakefile.toml" <<TOML
name = "gparse"
[leanOptions]
autoImplicit = false
weak.linter.concreteInstances = false
[[require]]
name = "Kraken"
path = "kraken"
[[lean_lib]]
name = "EncCore"
globs = ["KrakenRefinement.Encoder.Core", "KrakenRefinement.Encoder.Nops", "KrakenRefinement.Encoder.Hints", "KrakenRefinement.Encoder.Vex"]
[[lean_exe]]
name = "gparse"
root = "GParse"
supportInterpreter = true
TOML
