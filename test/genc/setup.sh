#!/usr/bin/env bash
# Create the Lake project for the G-enc generator/checker in WORKDIR (Kraken from this repo).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
W=$(mkdir -p "$1" && cd "$1" && pwd)
mkdir -p "$W/KrakenRefinement"
cp "$repo/lean-toolchain" "$W/"
ln -sfn "$repo/KrakenRefinement/Encoder" "$W/KrakenRefinement/Encoder"
ln -sfn "$here/Gen.lean" "$W/Gen.lean"
cat > "$W/lakefile.toml" <<TOML
name = "genc"
[leanOptions]
autoImplicit = false
weak.linter.concreteInstances = false
[[require]]
name = "Kraken"
path = "$repo/.lake/packages/Kraken"
[[lean_lib]]
name = "EncCore"
globs = ["KrakenRefinement.Encoder.Core", "KrakenRefinement.Encoder.Nops", "KrakenRefinement.Encoder.Hints", "KrakenRefinement.Encoder.Vex"]
[[lean_exe]]
name = "genc"
root = "Gen"
supportInterpreter = true
TOML
