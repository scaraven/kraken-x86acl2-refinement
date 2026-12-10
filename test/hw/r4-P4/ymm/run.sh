#!/usr/bin/env bash
# Stage P4 (round 4): the three hardware suites with ymm-store cells (issue I-7) rerun on the
# current model: vex/mem (E15: vmovups/vmovdqu loads and stores), t2/vec (T2: vmovaps/vmovdqa at
# seven address-size-64 operands) and t2/a32 (T2: the address-size-32 `Enc.encX` memory forms).
# Their checkers class a ymm store `I-7` when CPU = Kraken and the model writes the low 16 bytes
# and 16 zero bytes, and `agree` when the model writes the 32 bytes too. From the repository root,
# after `lake build Lockstep3 KrakenRefinement.Ext.LayoutX`:
#   test/hw/r4-P4/ymm/run.sh WORKDIR > test/hw/r4-P4/ymm/run.out
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
for s in vex/mem/run_vexmem t2/vec/run t2/a32/run; do
  n=$(echo "$s" | cut -d/ -f1-2 | tr / -)
  echo "## test/hw/$s.sh"
  test/hw/$s.sh "$W/$n" > "$W/$n.out"
  tail -3 "$W/$n.out"
  # ymm-store rows (vmovups/vmovdqu `-st-y`, vmovaps/vmovdqa `-sty-`) per class
  grep -E -- '-st-y|-sty-' "$W/$n.out" | awk '{print $NF}' | sort | uniq -c | sed 's/^/#   ymm stores: /'
done
