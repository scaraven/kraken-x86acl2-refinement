#!/usr/bin/env bash
# Build the x86-64 leanXMSS ELF with leanVM's own recipe: `link_xmss_elf x86_64
# -Wa,-mrelax-relocations=no` of formal/lean_sig_asm/run/xmss-check.sh at leanVM PR #990's head
# 3a2085219b, which reads
#
#   clang --target="$arch-unknown-linux-musl" "$@" -c "$native/rustc/asm/signatures-$arch.s" -o "$tmp/sig_xmss_$arch.o"
#   "$llvm_objcopy" --keep-global-symbol=xmss_verify --set-symbol-visibility=xmss_verify=hidden "$tmp/sig_xmss_$arch.o"
#   printf 'int xmss_verify(void*,void*,void*); int _start(void){return xmss_verify(0,0,0);}\n' |
#     clang --target="$arch-unknown-linux-musl" -x c -c - -o "$tmp/main_xmss_$arch.o"
#   "$rust_lld" -flavor gnu --no-relax -o "$tmp/xmss_$arch" "$tmp/main_xmss_$arch.o" "$tmp/sig_xmss_$arch.o"
#
# with `rust_llvm_bin="$(rustc --print sysroot)/lib/rustlib/$(rustc -vV | awk '/^host:/{print $2}')/bin"`,
# `llvm_objcopy` = `llvm-objcopy` on PATH else `$rust_llvm_bin/llvm-objcopy`, and
# `rust_lld="$rust_llvm_bin/rust-lld"`. The commands below are those lines, verbatim apart from
# the tool paths. `clang` is the clang 23.1.1 that ships with this project's Lean toolchain
# (`$CLANG`, default `~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/clang`): this machine
# has no other clang. `rustc` is whatever rustup selects in the caller's directory. In leanVM's
# script only the `lake` commands cd to formal/lean_sig_asm; `rustc --print sysroot` runs in the
# directory the script is invoked from. This reproduction assumes leanVM's script is invoked from
# leanVM's repository root (as its usage line, `formal/lean_sig_asm/run/xmss-check.sh`, suggests),
# where rustup selects the default toolchain. Invoked from formal/lean_sig_asm/rustc, rustup would
# select that directory's rust-toolchain.toml (1.99.1), whose sysroot has rust-lld but no
# llvm-objcopy. Measured here: with RUSTUP_TOOLCHAIN=1.99.1 (and the nightly llvm-objcopy) the
# ELF is byte-identical to the default-toolchain ELF built in the same directory (both rust-lld
# are LLD 23.1.1 of llvm-project 1b9c0d5ff9bb).
#
# Usage: leanvm-elf.sh SIGNATURES_X86_64_S OUTDIR
#   -> OUTDIR/xmss_x86_64 (the ELF), OUTDIR/sig_xmss_x86_64.o, OUTDIR/main_xmss_x86_64.o,
#      OUTDIR/tools.txt (tool paths, versions, sha256)
#
# The ELF's sha256 depends on the directory the script runs from: clang records it as
# DW_AT_comp_dir in the debug sections. Its loadable image (`llvm-objcopy -O binary`, every
# allocated section: code, .rodata, GOT) does not; tools.txt records that image's sha256 too, and it
# is the one to compare across machines.
set -euo pipefail
[ $# -eq 2 ] || { echo "usage: $0 SIGNATURES_X86_64_S OUTDIR" >&2; exit 2; }
asm=$(realpath "$1")
mkdir -p "$2"
tmp=$(cd "$2" && pwd)
arch=x86_64
clang=${CLANG:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/clang}
rust_llvm_bin="$(rustc --print sysroot)/lib/rustlib/$(rustc -vV | awk '/^host:/{print $2}')/bin"
llvm_objcopy="${LLVM_OBJCOPY:-$(command -v llvm-objcopy || echo "$rust_llvm_bin/llvm-objcopy")}"
rust_lld="$rust_llvm_bin/rust-lld"

link_xmss_elf() {
  local arch=$1
  shift
  "$clang" --target="$arch-unknown-linux-musl" "$@" -c "$asm" -o "$tmp/sig_xmss_$arch.o"
  "$llvm_objcopy" --keep-global-symbol=xmss_verify --set-symbol-visibility=xmss_verify=hidden "$tmp/sig_xmss_$arch.o"
  printf 'int xmss_verify(void*,void*,void*); int _start(void){return xmss_verify(0,0,0);}\n' |
    "$clang" --target="$arch-unknown-linux-musl" -x c -c - -o "$tmp/main_xmss_$arch.o"
  "$rust_lld" -flavor gnu --no-relax -o "$tmp/xmss_$arch" "$tmp/main_xmss_$arch.o" "$tmp/sig_xmss_$arch.o"
}
link_xmss_elf "$arch" -Wa,-mrelax-relocations=no

{
  echo "clang: $clang"
  "$clang" --version | head -1
  echo "rustc (selected toolchain): $(rustc -V)"
  echo "llvm-objcopy: $llvm_objcopy"
  "$llvm_objcopy" --version | head -3 | tr '\n' ' '; echo
  echo "rust-lld: $rust_lld"
  "$rust_lld" -flavor gnu --version
  echo
  sha256sum "$clang" "$llvm_objcopy" "$rust_lld" "$asm"
  (cd "$tmp" && sha256sum "sig_xmss_$arch.o" "main_xmss_$arch.o" "xmss_$arch")
  "$llvm_objcopy" -O binary "$tmp/xmss_$arch" "$tmp/xmss_$arch.image"
  echo "loadable image (llvm-objcopy -O binary): $(sha256sum < "$tmp/xmss_$arch.image" | cut -d' ' -f1)"
  rm -f "$tmp/xmss_$arch.image"
} > "$tmp/tools.txt"
cat "$tmp/tools.txt"
