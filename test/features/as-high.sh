#!/bin/sh
# Assemble each vector operation with a register among 16-31 using GNU as (Intel syntax) and
# print its bytes or as's error (doc/design/EXTEND-4.md "Stage F as landed", Features/Defs.lean
# "Registers 16-31"). Run from anywhere: sh test/features/as-high.sh
set -u
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
echo "# $(as --version | head -1) with a vector register among 16-31"
while IFS= read -r ins; do
  printf '.intel_syntax noprefix\n%s\n' "$ins" > "$tmp/a.s"
  if as --64 -o "$tmp/a.o" "$tmp/a.s" 2> "$tmp/err"; then
    bytes=$(objcopy -O binary -j .text "$tmp/a.o" "$tmp/a.bin" && od -An -tx1 -v "$tmp/a.bin" | tr -s ' \n' ' ' | sed 's/^ //;s/ $//')
    echo "OK  $ins: $bytes"
  else
    echo "ERR $ins: $(sed -n 's/.*Error: //p' "$tmp/err" | head -1)"
  fi
done <<'LIST'
vpaddd xmm16, xmm1, xmm2
vpaddd ymm1, ymm2, ymm30
vpaddd xmm16, xmm1, [rax]
vmovups ymm17, ymm3
vmovaps xmm16, xmm2
vmovdqa xmm16, xmm1
vmovdqu ymm16, ymm1
vpsrld ymm16, ymm1, 3
vpsrld xmm1, xmm16, 3
vmovq xmm16, xmm1
vmovq xmm16, rax
vmovd eax, xmm17
vmovd xmm16, eax
sha256rnds2 xmm16, xmm1
sha256msg1 xmm16, xmm1
sha256msg2 xmm1, xmm17
movups xmm16, xmm1
movaps xmm16, xmm1
addps xmm16, xmm1
subps xmm1, xmm16
movdqu xmm16, xmm1
movdqa xmm16, xmm1
paddd xmm16, xmm1
pshufd xmm16, xmm1, 3
pshufb xmm16, xmm1
palignr xmm16, xmm1, 3
pblendw xmm1, xmm16, 3
LIST
