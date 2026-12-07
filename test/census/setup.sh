#!/usr/bin/env bash
# Create the Lake project that elaborates leanVM's eight x86-64 Kraken programs (as
# test/encoder-vs-elf/setup.sh does) next to the encoder and the light classifiers.
# Usage: setup.sh LEANVM_FORMAL_DIR WORKDIR
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
F=$(cd "$1" && pwd)
W=$(mkdir -p "$2" && cd "$2" && pwd)
mkdir -p "$W/rustc/asm" "$W/NativeRustcArm/Code" "$W/NativeRustcX64" "$W/KrakenRefinement/Sim"
cp "$repo/lean-toolchain" "$W/"
rsync -a "$F/elf/RustcIngest" "$W/"
cp "$F/lean_sig_asm/rustc/asm/signatures-x86_64.s" "$W/rustc/asm/"
cp "$F/lean_sig_asm/NativeRustcArm/Code/Infix.lean" "$W/NativeRustcArm/Code/"
rsync -a "$F/lean_sig_asm/NativeRustcX64/Code" "$W/NativeRustcX64/"
ln -sfn "$repo/KrakenRefinement/Encoder" "$W/KrakenRefinement/Encoder"
ln -sfn "$repo/KrakenRefinement/Sim/Lib" "$W/KrakenRefinement/Sim/Lib"
ln -sfn "$here/Census.lean" "$W/Census.lean"
ln -sfn "$here/DecideCost.lean" "$W/DecideCost.lean"
cat > "$W/lakefile.toml" <<TOML
name = "census"
[leanOptions]
autoImplicit = false
weak.linter.concreteInstances = false
[[require]]
name = "Kraken"
path = "$repo/.lake/packages/Kraken"
[[lean_lib]]
name = "RustcIngest"
globs = ["RustcIngest.+"]
[[lean_lib]]
name = "Code"
globs = ["NativeRustcArm.Code.Infix", "NativeRustcX64.Code.Xmss", "NativeRustcX64.Code.Common.+", "NativeRustcX64.Code.Xmss.+"]
[[lean_lib]]
name = "EncCore"
globs = ["KrakenRefinement.Encoder.Core", "KrakenRefinement.Encoder.Nops", "KrakenRefinement.Encoder.Hints", "KrakenRefinement.Sim.Lib.Classify"]
[[lean_exe]]
name = "census"
root = "Census"
TOML
sha256sum "$W/rustc/asm/signatures-x86_64.s"
