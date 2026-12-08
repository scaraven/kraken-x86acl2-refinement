#!/usr/bin/env bash
# Reproduce the per-directive address check on leanVM's elf_witness.py (draft, not posted).
#
# Usage: repro-addr-check.sh LEANVM_REPO WORKDIR
#   LEANVM_REPO: a leanVM clone with commits 3a2085219b and ae850bda (only read, via git archive).
#   WORKDIR:     scratch directory (created).
# Needs: scripts/leanvm-elf.sh of this repo (clang, llvm-objcopy, rust-lld), llvm-objdump, python3
# (no extra modules; elf_witness.py loads leanVM's check-linked-elf.py from the archived tree).
# Runs elf_witness.py unpatched and patched, at both heads, on:
#   * the 3a2085219b ELF of leanVM's recipe (good: expected OK both ways),
#   * an I-2 case made from 3a2085219b by duplicating the `.p2align 4` at asm line 2457 (the
#     second copy emits 0 bytes): unpatched fails on the count check, patched on directive 23,
#   * the ae850bda ELF of leanVM's recipe (real I-2): unpatched OK (silent drift), patched fails.
set -euo pipefail
[ $# -eq 2 ] || { echo "usage: $0 LEANVM_REPO WORKDIR" >&2; exit 2; }
repo=$(realpath "$1"); mkdir -p "$2"; w=$(realpath "$2")
here=$(cd "$(dirname "$0")" && pwd); top=$(cd "$here/../../.." && pwd)
clang=${CLANG:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/clang}
objdump=${OBJDUMP:-$(rustc --print sysroot)/lib/rustlib/$(rustc -vV | awk '/^host:/{print $2}')/bin/llvm-objdump}
asm=formal/lean_sig_asm/rustc/asm/signatures-x86_64.s
for rev in 3a2085219b ae850bda; do
  rm -rf "$w/src-$rev" "$w/patched-$rev"; mkdir -p "$w/src-$rev" "$w/patched-$rev"
  git -C "$repo" archive "$rev" formal | tar -x -C "$w/src-$rev"
  git -C "$repo" archive "$rev" formal | tar -x -C "$w/patched-$rev"
  patch -d "$w/patched-$rev" -p1 < "$here/elf-witness-addr-check-$rev.patch"
  "$top/scripts/leanvm-elf.sh" "$w/src-$rev/$asm" "$w/elf-$rev" > /dev/null
done
mkdir -p "$w/i2case"
awk 'NR == 2457 { print; print; next } { print }' "$w/src-3a2085219b/$asm" > "$w/i2case/signatures-x86_64.s"
sed -n 2457p "$w/i2case/signatures-x86_64.s" | grep -q '\.p2align' || { echo "line 2457 is not a .p2align" >&2; exit 1; }
"$top/scripts/leanvm-elf.sh" "$w/i2case/signatures-x86_64.s" "$w/i2case" > /dev/null
run() { # tree elf asm
  echo "== $(basename "$1") on $2"
  set +e
  python3 -I "$1/formal/lean_sig_asm/run/elf_witness.py" --scheme xmss --arch x86_64 --elf "$2" \
    --asm "$3" --clang "$clang" --objdump "$objdump" --emit-layout-json /dev/null 2>&1 | tail -1
  echo "exit ${PIPESTATUS[0]}"
  set -e
}
for t in src patched; do
  run "$w/$t-3a2085219b" "$w/elf-3a2085219b/xmss_x86_64" "$w/src-3a2085219b/$asm"
  run "$w/$t-3a2085219b" "$w/i2case/xmss_x86_64" "$w/i2case/signatures-x86_64.s"
  run "$w/$t-ae850bda" "$w/elf-ae850bda/xmss_x86_64" "$w/src-ae850bda/$asm"
done
