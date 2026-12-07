#!/usr/bin/env bash
# Create the Lake project that elaborates leanVM's eight x86-64 Kraken programs (leanVM's own
# RustcIngest, as in issues/2-elf-witness-align-drift/repro.sh) next to the encoder.
# Usage: setup.sh LEANVM_FORMAL_DIR WORKDIR
#   LEANVM_FORMAL_DIR: a leanVM checkout's formal/ directory (PR #990 head ae850bda).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
F=$(cd "$1" && pwd)
W=$(mkdir -p "$2" && cd "$2" && pwd)
mkdir -p "$W/rustc/asm" "$W/NativeRustcArm/Code" "$W/NativeRustcX64" "$W/KrakenRefinement"
cp "$repo/lean-toolchain" "$W/"
rsync -a "$F/elf/RustcIngest" "$W/"
cp "$F/lean_sig_asm/rustc/asm/signatures-x86_64.s" "$W/rustc/asm/"
cp "$F/lean_sig_asm/NativeRustcArm/Code/Infix.lean" "$W/NativeRustcArm/Code/"
rsync -a "$F/lean_sig_asm/NativeRustcX64/Code" "$W/NativeRustcX64/"
ln -sfn "$repo/KrakenRefinement/Encoder" "$W/KrakenRefinement/Encoder"
ln -sfn "$here/Check.lean" "$W/Check.lean"
cat > "$W/lakefile.toml" <<TOML
name = "encvself"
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
globs = ["KrakenRefinement.Encoder.Core", "KrakenRefinement.Encoder.Nops", "KrakenRefinement.Encoder.Hints"]
[[lean_exe]]
name = "check"
root = "Check"
TOML
sha256sum "$W/rustc/asm/signatures-x86_64.s"
