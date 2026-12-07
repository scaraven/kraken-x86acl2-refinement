#!/usr/bin/env bash
# Issue 2 reproduction: leanVM's elf_witness.py layout drifts after a zero-byte `.p2align`.
# Usage: repro.sh WORKDIR     (needs: rustup toolchains 1.99.1 [+musl target] and a nightly with
# llvm-tools (llvm-objdump, llvm-objcopy); GNU binutils; python3; elan with v4.36.0 for step 5)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
W=$(mkdir -p "$1" && cd "$1" && pwd)
LV=${LEANVM:-/home/devops/leanEthereum/leanVM}
NB=${NIGHTLY_BIN:-$HOME/.rustup/toolchains/nightly-2026-10-03-x86_64-unknown-linux-gnu/lib/rustlib/x86_64-unknown-linux-gnu/bin}
LLD=$HOME/.rustup/toolchains/1.99.1-x86_64-unknown-linux-gnu/lib/rustlib/x86_64-unknown-linux-gnu/bin/rust-lld
cd "$W"
# 0. Read-only copy of leanVM's formal/{lean_sig_asm,elf} (elf_witness.py reads files relative to itself).
mkdir -p leanVM/formal
rsync -a --exclude .lake "$LV/formal/lean_sig_asm" "$LV/formal/elf" leanVM/formal/
S=leanVM/formal/lean_sig_asm/rustc/asm/signatures-x86_64.s
sha256sum "$S"
WIT=leanVM/formal/lean_sig_asm/run/elf_witness.py
as --64 "$here/main.s" -o main.o
# 1. LLVM path (as leanVM: LLVM 23.1.1 MC, -mrelax-relocations=no, llvm-objcopy, rust-lld --no-relax, llvm-objdump)
"$here/llvm-mc-via-rustc.sh" --target=x86_64-unknown-linux-musl -Wa,-mrelax-relocations=no -c "$S" -o sig_llvm.o 2>/dev/null
"$NB/llvm-objcopy" --keep-global-symbol=xmss_verify --set-symbol-visibility=xmss_verify=hidden sig_llvm.o
"$LLD" -flavor gnu --no-relax -o xmss_llvm main.o sig_llvm.o
python3 -I "$WIT" --scheme xmss --arch x86_64 --elf xmss_llvm --clang "$here/llvm-mc-via-rustc.sh" \
  --objdump "$NB/llvm-objdump" --emit-layout-json layout_llvm.json --out w_llvm.lean 2>&1 | grep -E '^(OK|Wrote)'
# 2. GNU path (GNU as 2.42, ld --no-relax, GNU objdump with the format adaptations in gnu-objdump.sh)
"$here/gnu-as-clang.sh" -c "$S" -o sig_gnu.o
"$NB/llvm-objcopy" --keep-global-symbol=xmss_verify --set-symbol-visibility=xmss_verify=hidden sig_gnu.o
ld --no-relax -static -o xmss_gnu main.o sig_gnu.o
python3 -I "$WIT" --scheme xmss --arch x86_64 --elf xmss_gnu --clang "$here/gnu-as-clang.sh" \
  --objdump "$here/gnu-objdump.sh" --emit-layout-json layout_gnu.json --out w_gnu.lean 2>&1 | grep -E '^(OK|Wrote)'
# 3. Per-function comparison (all 8 functions) and the two drifting functions in detail
for tag in llvm gnu; do
  elf=xmss_$tag; od=$NB/llvm-objdump; [ $tag = gnu ] && od=$here/gnu-objdump.sh
  echo "=== $tag: all functions"
  python3 -c "import json;[print(i,k) for i,k in enumerate(json.load(open('layout_$tag.json'))['funcs'])]" |
  while read i sym; do
    printf "%-40.40s " "$sym"
    python3 -I "$here/compare_layout.py" "$S" w_$tag.lean $elf "$od" "$sym" $i |
      grep -E "witness sizes|wrong address|no divergence" | sed 's/^.*\.instr/.instr/' | tr '\n' ' '; echo
  done
  echo "=== $tag: detail"
  python3 -I "$here/compare_layout.py" "$S" w_$tag.lean $elf "$od" xmss_verify 2
  python3 -I "$here/compare_layout.py" "$S" w_$tag.lean $elf "$od" _RNvNtCs7Pyp4CbMBld_9lean_xmss4wots9wots_leaf 7
done
# 4. The raw disassembly at the first site (LLVM-assembled object): 0xe0 is 16-aligned, no NOPs.
"$NB/llvm-objdump" -d -j .text.xmss_verify sig_llvm.o | sed -n '/^ *d3:/,/^ *eb:/p'
# 5. Directive counts from leanVM's own ingestion (RustcIngest, elaborated in Lean v4.36.0)
if [ "${SKIP_LEAN:-0}" != 1 ]; then
  P=$W/ingest; mkdir -p $P/rustc/asm $P/NativeRustcArm/Code $P/NativeRustcX64/Code/Xmss
  cp "$here"/ingest/{lakefile.toml,lean-toolchain,Count.lean} $P/
  cp -r leanVM/formal/elf/RustcIngest $P/; cp "$S" $P/rustc/asm/
  cp leanVM/formal/lean_sig_asm/NativeRustcArm/Code/Infix.lean $P/NativeRustcArm/Code/
  cp -r leanVM/formal/lean_sig_asm/NativeRustcX64/Code/Xmss/{XmssVerify.lean,XmssVerify,WotsLeaf.lean,WotsLeaf} $P/NativeRustcX64/Code/Xmss/
  (cd $P && timeout 1800 lake build Code >/dev/null && timeout 600 lake env lean Count.lean)
fi
