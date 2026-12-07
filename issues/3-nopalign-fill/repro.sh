#!/usr/bin/env bash
# Issue I-4 (Kraken #303) reproduction. Run from anywhere; needs a built kraken-refinement
# (`lake build KrakenRefinement`) and binutils (as, objcopy, objdump, od).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
pkg=$(cd "$here/../.." && pwd)
echo "== GNU as: padding bytes (gas-padding.sh)"
"$here/gas-padding.sh"
tail -4 "$here/gas-padding.out"
echo "== alignPad agrees with GNU as on all measured cases (AlignGas.lean; silent = all #guard pass)"
(cd "$pkg" && timeout 1200 lake env lean "$here/AlignGas.lean")
echo "== Kraken side proved, R proved, model executed (AlignIssue.lean)"
(cd "$pkg" && timeout 1200 lake env lean "$here/AlignIssue.lean")
