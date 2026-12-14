#!/usr/bin/env bash
# Times each theorem of test/disp8n/KernelCost.lean on its own (3 runs each), and the header alone.
# From the repository root, after `lake build`: test/disp8n/kernel_cost.sh WORKDIR
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
F=test/disp8n/KernelCost.lean
grep -v '^theorem\|^-- (\|^end CostProbe' "$F" > "$W/head.lean"
(cat "$W/head.lean"; echo "end CostProbe") > "$W/t0.lean"
for k in $(grep -o '^theorem t[0-9]*' "$F" | cut -c10-); do
  (cat "$W/head.lean"; grep -B1 "^theorem t$k " "$F"; echo "end CostProbe") > "$W/t$k.lean"
done
for f in "$W"/t*.lean; do
  n=$(basename "$f" .lean)
  ts=$(for r in 1 2 3; do /usr/bin/time -f %e timeout 600 lake env lean "$f" 2>&1 >/dev/null | tail -1; done | tr '\n' ' ')
  echo "$n ${ts}$(grep -h '^-- (' "$f" || echo '-- header only')"
done
