#!/usr/bin/env bash
# LLVM MC (rustc 1.99.1, LLVM 23.1.1) as an assembler: rustc_as.sh IN.s OUT.o att|intel.
# Like issues/2-elf-witness-align-drift/llvm-mc-via-rustc.sh, with Intel syntax as an option
# and GOTPCRELX relaxation off.
set -euo pipefail
in=$(realpath "$1"); out=$2; syn=$3
d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
opt="raw"; [ "$syn" = att ] && opt="att_syntax, raw"
printf '#![no_std]\ncore::arch::global_asm!(include_str!("%s"), options(%s));\n' "$in" "$opt" > "$d/a.rs"
RUSTUP_TOOLCHAIN=1.99.1 rustc --edition 2024 --target x86_64-unknown-linux-musl --crate-type lib \
  --emit obj -C opt-level=0 -C debuginfo=0 -C panic=abort \
  -C llvm-args=-x86-relax-relocations=false -o "$out" "$d/a.rs"
