#!/usr/bin/env bash
# Create the Lake project that elaborates leanVM's eight x86-64 Kraken programs (leanVM's own
# RustcIngest, as test/encoder-vs-elf/setup.sh does) and runs the lockstep harness on them. It
# requires this repository as a package (built in place: KrakenRefinement, Lockstep3, the model).
# Usage: setup.sh LEANVM_FORMAL_DIR WORKDIR
#   LEANVM_FORMAL_DIR: a leanVM checkout's formal/ directory (PR #990 head ae850bda).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
F=$(cd "$1" && pwd)
W=$(mkdir -p "$2" && cd "$2" && pwd)
mkdir -p "$W/rustc/asm" "$W/NativeRustcArm/Code" "$W/NativeRustcX64"
cp "$repo/lean-toolchain" "$W/"
rsync -a "$F/elf/RustcIngest" "$W/"
cp "$F/lean_sig_asm/rustc/asm/signatures-x86_64.s" "$W/rustc/asm/"
cp "$F/lean_sig_asm/NativeRustcArm/Code/Infix.lean" "$W/NativeRustcArm/Code/"
rsync -a "$F/lean_sig_asm/NativeRustcX64/Code" "$W/NativeRustcX64/"
ln -sfn "$here/RunXmss.lean" "$W/RunXmss.lean"
cat > "$W/lakefile.toml" <<TOML
name = "lockstep3xmss"
[leanOptions]
autoImplicit = false
weak.linter.concreteInstances = false
[[require]]
name = "Kraken"
path = "$repo/.lake/packages/Kraken"
[[require]]
name = "kraken-refinement"
path = "$repo"
[[lean_lib]]
name = "RustcIngest"
globs = ["RustcIngest.+"]
[[lean_lib]]
name = "Code"
globs = ["NativeRustcArm.Code.Infix", "NativeRustcX64.Code.Xmss", "NativeRustcX64.Code.Common.+", "NativeRustcX64.Code.Xmss.+"]
TOML
sha256sum "$W/rustc/asm/signatures-x86_64.s"
cd "$W"
timeout 3000 lake build Code Lockstep3 KrakenRefinement.Check
