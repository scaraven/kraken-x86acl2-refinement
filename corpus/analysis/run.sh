#!/usr/bin/env bash
# Runs the static scope analysis over the corpus. Needs two Kraken checkouts with the `parselines` executable
# (analysis/ParseLines.lean added as a `lean_exe` with supportInterpreter = true; see README.md):
#   KRAKEN_UP   = AeneasVerif/kraken 566929d1 (default: $RUN/corpus-work/kraken-up)
#   KRAKEN_FORK = kevaundray/kraken 6930e39   (default: $RUN/corpus-work/kraken-fork)
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
corpus=$(cd "$here/.." && pwd)
run=/tmp/claude-1001/-home-devops-riscv-fuzz/98e4862d-e7ce-41fb-865c-27d91dea821d/scratchpad/lifecycle-design/corpus-work
up=${KRAKEN_UP:-$run/kraken-up}
fork=${KRAKEN_FORK:-$run/kraken-fork}
out=$here/results
mkdir -p "$out" "$corpus/build"
files=("$corpus"/asm/*.s "$corpus"/kraken-examples/*.s "$corpus"/kraken-examples/asm_tests/*.S)
python3 -I "$here/analyze.py" lines "$corpus/build/lines.txt" "${files[@]}"
(cd "$up" && timeout 1800 lake env .lake/build/bin/parselines "$corpus/build/lines.txt" "$corpus/build/kraken-parse-upstream.tsv")
(cd "$fork" && timeout 1800 lake env .lake/build/bin/parselines "$corpus/build/lines.txt" "$corpus/build/kraken-parse-fork.tsv")
python3 -I "$here/analyze.py" report "$corpus/build/kraken-parse-upstream.tsv" "$corpus/build/kraken-parse-fork.tsv" "$out" "${files[@]}"
