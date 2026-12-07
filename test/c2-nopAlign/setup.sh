#!/usr/bin/env bash
# Lake project for the B6 census count (Count.lean): leanVM's eight x86-64 Kraken programs, as in
# test/census/setup.sh, next to the light classifiers (Sim/Lib/Classify.lean and
# Sim/Forms/NopAlign/Classify.lean, which import only Kraken).
# Usage: setup.sh LEANVM_FORMAL_DIR WORKDIR
# Then: cd WORKDIR && timeout 1800 lake build Code EncCore && timeout 1200 lake env lean Count.lean
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
F=$(cd "$1" && pwd)
W=$(mkdir -p "$2" && cd "$2" && pwd)
mkdir -p "$W/rustc/asm" "$W/NativeRustcArm/Code" "$W/NativeRustcX64" \
  "$W/KrakenRefinement/Sim/Forms"
cp "$repo/lean-toolchain" "$W/"
rsync -a "$F/elf/RustcIngest" "$W/"
cp "$F/lean_sig_asm/rustc/asm/signatures-x86_64.s" "$W/rustc/asm/"
cp "$F/lean_sig_asm/NativeRustcArm/Code/Infix.lean" "$W/NativeRustcArm/Code/"
rsync -a "$F/lean_sig_asm/NativeRustcX64/Code" "$W/NativeRustcX64/"
ln -sfn "$repo/KrakenRefinement/Sim/Lib" "$W/KrakenRefinement/Sim/Lib"
ln -sfn "$repo/KrakenRefinement/Sim/Forms/NopAlign" "$W/KrakenRefinement/Sim/Forms/NopAlign"
ln -sfn "$here/Count.lean" "$W/Count.lean"
cat > "$W/lakefile.toml" <<TOML
name = "nopaligncount"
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
globs = ["KrakenRefinement.Sim.Lib.Classify", "KrakenRefinement.Sim.Forms.NopAlign.Classify"]
TOML
sha256sum "$W/rustc/asm/signatures-x86_64.s"
