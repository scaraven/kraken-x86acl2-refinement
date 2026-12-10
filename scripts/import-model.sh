#!/bin/bash
# usage: scripts/import-model.sh [SRC [EXTRA]]
# Copy the Sail-generated x86isa Lean model (SRC/Out, SRC/Out.lean; default: the pipeline's
# sail-x86-from-acl2/lean) into vendor/x86isa and apply scripts/postprocess_model.py.
# Records the sha256 of the pristine input in vendor/x86isa/PROVENANCE, followed by the lines of
# the file EXTRA if given (scripts/regen-model.sh passes the ACL2 commit, translator patch hash
# and Sail version there).
set -euo pipefail
SRC=${1:-/home/devops/riscv-fuzz/sail-x86-from-acl2/lean}
EXTRA=${2:-}
R=$(cd "$(dirname "$0")/.." && pwd)
D=${MODEL_DEST:-$R/vendor/x86isa}
[ -f "$SRC/Out.lean" ] && [ -d "$SRC/Out" ] || { echo "no Out/ in $SRC"; exit 1; }
SUM=$(cd "$SRC" && find Out Out.lean -name '*.lean' -type f | LC_ALL=C sort | xargs sha256sum | sha256sum | cut -d' ' -f1)
rm -rf "$D/Out" "$D/Out.lean"
cp -r "$SRC/Out" "$SRC/Out.lean" "$D/"
python3 -I "$R/scripts/postprocess_model.py" "$D"
OUTSUM=$(cd "$D" && find Out Out.lean -name '*.lean' -type f | LC_ALL=C sort | xargs sha256sum | sha256sum | cut -d' ' -f1)
{
echo "source: $SRC (Sail --lean output of the sail-x86-from-acl2 pipeline, scripts-2026/leangen.sh)"
echo "input sha256 (sorted sha256sum of Out/*.lean Out.lean, then sha256): $SUM"
echo "post-processing: scripts/postprocess_model.py (T1 assert-paren, T2 choice-generic, T3 unwrapValue, T4 legacy-do in Out.Logging)"
echo "vendored sha256 (same, after post-processing): $OUTSUM"
[ -n "$EXTRA" ] && cat "$EXTRA"
echo "imported: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
} > "$D/PROVENANCE"
echo "imported $SUM (vendored $OUTSUM)"
