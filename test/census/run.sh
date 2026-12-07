#!/usr/bin/env bash
# Census of the Kraken instruction forms of leanVM's eight leanXMSS programs.
# Usage: run.sh LEANVM_FORMAL_DIR ELFJSON_DIR WORKDIR
#   ELFJSON_DIR: the directory where test/encoder-vs-elf/run.sh wrote llvm.json and gnu.json
#   (its WORKDIR). Writes results/{raw,forms,summary}-{llvm,gnu}.*
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
J=$(cd "$2" && pwd)
"$here/setup.sh" "$1" "$3/proj"
cd "$3/proj"
timeout 2400 lake build census >/dev/null
mkdir -p "$here/results"
sha256sum "$J/llvm.json" "$J/gnu.json"
for t in llvm gnu; do
  ./.lake/build/bin/census "$J/$t.json" "$t" > "$here/results/raw-$t.tsv"
  d=$(mktemp -d)
  python3 -I "$here/census.py" "$here/results/raw-$t.tsv" "$d"
  mv "$d/forms.tsv" "$here/results/forms-$t.tsv"
  mv "$d/summary.txt" "$here/results/summary-$t.txt"
  rmdir "$d"
done
cat "$here/results/summary-llvm.txt"
