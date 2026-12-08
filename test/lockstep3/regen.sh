#!/usr/bin/env bash
# Regenerate every table in test/lockstep3/results/*.md from the stored rows (*.jsonl.gz) and
# results/clcounts.tsv (the output of ClCount.lean, columns form, seed, count).
# Usage: test/lockstep3/regen.sh [WORKDIR]   (writes the .md files in place)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
R=$here/results; S="python3 $here/summarize.py"
G=${1:-$(mktemp -d)}
mkdir -p "$G"/{r,d,x,z,all,xm,m}
zcat "$R/forms.jsonl.gz" > "$G/r/forms.r.jsonl"
zcat "$R/directed.jsonl.gz" > "$G/d/forms.d.jsonl"
zcat "$R/cells.jsonl.gz" > "$G/x/forms.x.jsonl"
zcat "$R/cells-cnt0.jsonl.gz" > "$G/z/forms.z.jsonl"
cp "$G"/r/*.jsonl "$G"/d/*.jsonl "$G"/x/*.jsonl "$G"/z/*.jsonl "$G/all/"
zcat "$R/xmss.jsonl.gz" > "$G/xm/xmss.all.jsonl"
zcat "$R/mutations.jsonl.gz" > "$G/m/mutations.jsonl"
$S forms "$G/r" > "$R/forms.md"
$S forms "$G/d" > "$R/directed.md"
$S xmss "$G/xm" > "$R/xmss.md"
{ echo "## Mutation self-test (rows: mutations.jsonl.gz)"; echo; $S mutations "$G/m"; } > "$R/mutations.md"
{ $S forms "$G/x"
  echo; echo "### Pass 3: the eight short cells (cells-pass3.tsv, ext mode, perclass 30, K = 10)"; echo
  echo "Steps of the form landing in the cell, start states (seeds) and choice sources. \"before\" ="
  echo "random rows (forms.jsonl.gz) + directed rows (directed.jsonl.gz); \"new rows\" = ext rows (cells.jsonl.gz)."
  echo "Second table: the ext rows of the \`cl\` forms split by the program's count (results/clcounts.tsv)."; echo
  cp "$G"/r/*.jsonl "$G"/d/*.jsonl "$G/x/"
  $S cells "$G/x" --tsv "$here/cells-pass3.tsv" --tag ext --counts "$R/clcounts.tsv"
  rm "$G/x/forms.r.jsonl" "$G/x/forms.d.jsonl"; } > "$R/cells.md"
{ $S forms "$G/z"
  echo; echo "### Round 1: the 15 zero-count-only cells (cells-pass4.tsv, cnt0 mode, perclass 12, K = 10)"; echo
  $S cells "$G/all" --tsv "$here/cells-pass4.tsv" --tag cnt0; } > "$R/cells-cnt0.md"
{ $S forms "$G/all"
  echo; echo "### Condition codes of the flag readers (cccount.py)"; echo
  python3 "$here/cccount.py" "$G/all"; } > "$R/forms-combined.md"
echo "regenerated in $R (work dir $G)"
