#!/usr/bin/env bash
# Encoder vs the real leanXMSS ELF (leanVM PR #990), for an LLVM-built and a GNU-built ELF.
# Usage: run.sh LEANVM_FORMAL_DIR WORKDIR     -> results/{llvm,gnu,llvm-long,corrupt}.txt
# Needs: rustup 1.99.1 (+ x86_64-unknown-linux-musl), a nightly with llvm-tools, GNU binutils,
# python3, elan with Lean v4.36.0, and this repo's built .lake/packages/Kraken.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
I2=$here/../../issues/2-elf-witness-align-drift
W=$(mkdir -p "$2" && cd "$2" && pwd)
NB=${NIGHTLY_BIN:-$HOME/.rustup/toolchains/nightly-2026-10-03-x86_64-unknown-linux-gnu/lib/rustlib/x86_64-unknown-linux-gnu/bin}
LLD=$HOME/.rustup/toolchains/1.99.1-x86_64-unknown-linux-gnu/lib/rustlib/x86_64-unknown-linux-gnu/bin/rust-lld
"$here/setup.sh" "$1" "$W/proj"
S=$W/proj/rustc/asm/signatures-x86_64.s
cd "$W"
# The two ELFs, built as in issues/2-elf-witness-align-drift/repro.sh.
as --64 "$I2/main.s" -o main.o
"$I2/llvm-mc-via-rustc.sh" -Wa,-mrelax-relocations=no -c "$S" -o sig_llvm.o 2>/dev/null
"$NB/llvm-objcopy" --keep-global-symbol=xmss_verify --set-symbol-visibility=xmss_verify=hidden sig_llvm.o
"$LLD" -flavor gnu --no-relax -o xmss_llvm main.o sig_llvm.o
"$I2/gnu-as-clang.sh" -c "$S" -o sig_gnu.o
"$NB/llvm-objcopy" --keep-global-symbol=xmss_verify --set-symbol-visibility=xmss_verify=hidden sig_gnu.o
ld --no-relax -static -o xmss_gnu main.o sig_gnu.o
sha256sum xmss_llvm xmss_gnu
for t in llvm gnu; do python3 -I "$here/elf_insns.py" xmss_$t "$NB/llvm-objdump" > $t.json; done
# Negative control: one corrupted byte (the last byte of xmss_verify's 10th instruction).
python3 -I - llvm.json corrupt.json <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))
f = [f for f in d["funcs"] if f["name"] == "xmss_verify"][0]
a, h = f["insns"][9]
f["insns"][9] = [a, h[:-2] + "%02x" % (int(h[-2:], 16) ^ 0x01)]
json.dump(d, open(sys.argv[2], "w"))
PY
(cd proj && timeout 2400 lake build check >/dev/null)
mkdir -p "$here/results"
X=$W/proj/.lake/build/bin/check
$X llvm.json llvm > "$here/results/llvm.txt"
$X gnu.json gnu > "$here/results/gnu.txt"
$X llvm.json llvm long > "$here/results/llvm-long.txt"
$X corrupt.json llvm > "$here/results/corrupt.txt"
grep -h TOTAL "$here"/results/*.txt
