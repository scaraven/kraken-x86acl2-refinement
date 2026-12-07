#!/usr/bin/env bash
# Stand-in for `clang --target=x86_64-unknown-linux-musl [-Wa,...] -c IN.s -o OUT.o`:
# assembles IN.s with LLVM's integrated assembler (MC) inside rustc 1.99.1 (LLVM 23.1.1, the
# same LLVM as leanVM's rustc pin) via `global_asm!(include_str!(IN), options(att_syntax, raw))`.
set -euo pipefail
in= out= relax=yes
while [ $# -gt 0 ]; do
  case $1 in
    -c) in=$2; shift 2 ;;
    -o) out=$2; shift 2 ;;
    -Wa,-mrelax-relocations=no) relax=no; shift ;;
    --target=*) shift ;;
    *) echo "llvm-mc-via-rustc: unsupported arg $1" >&2; exit 2 ;;
  esac
done
in=$(realpath "$in")
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cat > "$d/a.rs" <<RS
#![no_std]
core::arch::global_asm!(include_str!("$in"), options(att_syntax, raw));
RS
extra=()
[ $relax = no ] && extra=(-C llvm-args=-x86-relax-relocations=false)
RUSTUP_TOOLCHAIN=1.99.1 rustc --edition 2024 --target x86_64-unknown-linux-musl --crate-type lib \
  --emit obj -C opt-level=0 -C debuginfo=0 -C panic=abort "${extra[@]}" -o "$out" "$d/a.rs"
