#!/bin/bash
# usage: scripts/import-model.sh [SRC]
# Copy the Sail-generated x86isa Lean model (SRC/Out, SRC/Out.lean; default: the pipeline's
# sail-x86-from-acl2/lean) into vendor/x86isa and apply scripts/postprocess_model.py.
# Records the sha256 of the pristine input in vendor/x86isa/PROVENANCE.
set -euo pipefail
SRC=${1:-/home/devops/riscv-fuzz/sail-x86-from-acl2/lean}
R=$(cd "$(dirname "$0")/.." && pwd)
D=$R/vendor/x86isa
[ -f "$SRC/Out.lean" ] && [ -d "$SRC/Out" ] || { echo "no Out/ in $SRC"; exit 1; }
SUM=$(cd "$SRC" && find Out Out.lean -name '*.lean' -type f | LC_ALL=C sort | xargs sha256sum | sha256sum | cut -d' ' -f1)
rm -rf "$D/Out" "$D/Out.lean"
cp -r "$SRC/Out" "$SRC/Out.lean" "$D/"
python3 -I "$R/scripts/postprocess_model.py" "$D"
cat > "$D/PROVENANCE" <<EOT
source: $SRC (Sail 0.20.3 --lean output of the sail-x86-from-acl2 pipeline, scripts-2026/leangen.sh)
input sha256 (sorted sha256sum of Out/*.lean Out.lean, then sha256): $SUM
post-processing: scripts/postprocess_model.py (T1 assert-paren, T2 choice-generic, T3 unwrapValue, T4 legacy-do in Out.Logging)
imported: $(date -u +%Y-%m-%dT%H:%M:%SZ)
EOT
echo "imported $SUM"
