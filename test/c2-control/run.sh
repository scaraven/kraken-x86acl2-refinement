#!/usr/bin/env bash
# Build the census project with the `Control` classifier and check ControlCount.lean
# (`decide +kernel`, no `native_decide`).
# Usage: run.sh LEANVM_FORMAL_DIR WORKDIR
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
"$here/setup.sh" "$1" "$2"
cd "$2"
timeout 2400 lake build Code EncCore
/usr/bin/time -f "%U user %S sys %M KB" timeout 1200 lake env lean ControlCount.lean
