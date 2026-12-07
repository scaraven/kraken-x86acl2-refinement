#!/usr/bin/env bash
# F5 reproduction. Usage: repro.sh [UPSTREAM_KRAKEN_CHECKOUT]
#  1. Repro.lean against the fork (this repo's Kraken dependency).
#  2. If a checkout is given: Repro.lean and Kraken's att2intel tool against a copy of it, and against a copy with fix.diff
#     applied, in scratch Lake projects under $TMPDIR (the checkout is not touched).
#  3. The .s files through GNU as and LLVM MC (test/genc/rustc_as.sh).
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); repo=$(cd "$here/../.." && pwd)
echo "### fork: $(cd "$repo/.lake/packages/Kraken" && git rev-parse --short HEAD)"
(cd "$repo" && timeout 600 lake env lean "$here/Repro.lean")
if [ $# -ge 1 ]; then
  up=$(cd "$1" && pwd); w=$(mktemp -d)
  for v in upstream fixed; do
    mkdir -p "$w/$v"; rsync -a --exclude .git --exclude .lake "$up/" "$w/$v/kraken/"
    [ $v = fixed ] && (cd "$w/$v/kraken" && patch -s -p1 < "$here/fix.diff")
    cp "$up/lean-toolchain" "$w/$v/"
    printf 'name = "f5"\n[[require]]\nname = "Kraken"\npath = "kraken"\n' > "$w/$v/lakefile.toml"
    echo "### $v: $(cd "$up" && git rev-parse --short HEAD)$([ $v = fixed ] && echo ' + fix.diff')"
    (cd "$w/$v" && timeout 1800 lake build -q Kraken.X64.PrintATT Kraken.X64.Parser >/dev/null &&
       timeout 600 lake env lean "$here/Repro.lean" &&
       echo "# att2intel att2intel-in.S" && timeout 1800 lake exe -q att2intel "$here/att2intel-in.S")
  done
  rm -rf "$w"
fi
o=$(mktemp -d)
for f in bug fixed diff diff-fixed att; do
  echo "### GNU as: $f.s"; as --64 -o "$o/g.o" "$here/$f.s" 2>&1 && objdump -dr -M intel "$o/g.o" | sed -n '/>:$/,$p' | grep -v '^$'
  [ $f = att ] && continue
  echo "### LLVM MC: $f.s"; timeout 300 "$repo/test/genc/rustc_as.sh" "$here/$f.s" "$o/l.o" intel 2>&1 | grep '^error' &&
    rm -f "$o/l.o"; [ -f "$o/l.o" ] && objdump -dr -M intel "$o/l.o" | sed -n '/>:$/,$p' | grep -v '^$'; rm -f "$o/l.o"
done
rm -rf "$o"
