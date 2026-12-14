#!/usr/bin/env bash
# Issue 301: Kraken reads `010` as ten; GNU as and LLVM MC read it as eight.
#   repro.sh [X64_PROJECT [AARCH64_PROJECT]]
#     X64_PROJECT: a Lake project with Kraken's x86-64 parser built (default: this repository);
#     AARCH64_PROJECT: one with Kraken's AArch64 parser built (default: X64_PROJECT), such as the
#     AArch64 refinement repository (this repository builds only the x86-64 modules)
#   CLANG: the clang that provides LLVM MC (default: clang)
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
px=$(cd "${1:-$here/../..}" && pwd)
pa=$(cd "${2:-$px}" && pwd)
CLANG=${CLANG:-clang}
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
echo "## Kraken $(cd "$px/.lake/packages/Kraken" 2>/dev/null && git rev-parse --short HEAD)"
for f in X64:$px AArch64:$pa; do
  (cd "${f#*:}" && timeout 600 lake env lean "$here/${f%%:*}.lean") 2>&1 | tr -s ' \n' ' ' |
    sed 's/ *\(x86-64\|aarch64\) /\n\1 /g; s/^ *//'; echo
done
asm() {  # asm ARCH LINE
  local a=$1 l=$2 g l2
  printf '%s\n' "$l" > "$t/a.s"
  if [ "$a" = x86-64 ]; then
    g=$(as --64 "$t/a.s" -o "$t/g.o" 2>&1 && objdump -d "$t/g.o" | awk -F'\t' '/^ +0:/{print $2}')
    l2=$("$CLANG" -c --target=x86_64-unknown-linux-gnu -x assembler "$t/a.s" -o "$t/l.o" 2>&1 && objdump -d "$t/l.o" | awk -F'\t' '/^ +0:/{print $2}')
  else
    g=$(aarch64-linux-gnu-as "$t/a.s" -o "$t/g.o" 2>&1 && aarch64-linux-gnu-objdump -d "$t/g.o" | awk -F'\t' '/^ +0:/{print $2}')
    l2=$("$CLANG" -c --target=aarch64-unknown-linux-gnu -x assembler "$t/a.s" -o "$t/l.o" 2>&1 && aarch64-linux-gnu-objdump -d "$t/l.o" | awk -F'\t' '/^ +0:/{print $2}')
  fi
  rm -f "$t/g.o" "$t/l.o"
  sh() { if echo "$1" | grep -qi error; then echo "rejected"; else echo "$1" | head -1 | sed 's/ *$//'; fi; }
  printf '%-8s %-22s GNU as: %-24s LLVM MC: %s\n' "$a" "$l" "$(sh "$g")" "$(sh "$l2")"
}
echo "## Assemblers ($(as --version | head -1); $("$CLANG" --version | head -1))"
for l in 'movq $010, %rax' 'movq $8, %rax' 'movq $1_000, %rax' 'movq $0o17, %rax'; do asm x86-64 "$l"; done
for l in 'add x0, x1, #010' 'mov x0, #010' 'add x0, x1, #1_000' 'add x0, x1, #0o17' 'cmp x0, #-4'; do asm aarch64 "$l"; done
