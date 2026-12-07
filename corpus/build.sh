#!/usr/bin/env bash
# Builds the x86-64 assembly corpus with leanVM's method (formal/lean_sig_asm/rustc/build.sh, PR #989/#990/#992):
# plain rustc 1.99.1 (no cargo), every crate's metadata its name, `-C opt-level=3 -C codegen-units=1 -C panic=abort
# -C debuginfo=0 -C debug-assertions=no -C overflow-checks=no`, a `no_std` + `no_builtins` staticlib entry crate with
# `-C lto=fat`, `-C target-cpu=x86-64`, `-C llvm-args=-align-all-functions=4`, and `--emit asm`. See README.md for
# every program, every variant and every liberty.
#
# Usage: corpus/build.sh [LEANVM_CHECKOUT]   (default /home/devops/leanEthereum/leanVM; never modified)
# Writes corpus/asm/*.s and corpus/asm/SHA256SUMS; scratch trees go to corpus/build/ (gitignored).
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
leanvm=${1:-/home/devops/leanEthereum/leanVM}
# The historical no_std leanVM verifier (`native_vm`), deleted from the branch by 5c25c15329; built from its parent.
oldvm_rev=4954b00c0387ef2f3f2396111243e32cb71619e7

export RUSTUP_TOOLCHAIN=1.99.1
unset RUSTC_BOOTSTRAP RUSTC_WRAPPER RUSTFLAGS CARGO_ENCODED_RUSTFLAGS

build=$here/build
tree=$build/tree
asm=$here/asm
rm -rf "$build" && mkdir -p "$tree" "$asm"
sysroot=$(rustc --print sysroot)

# The sources, copied: leanVM's crates and entry files, this corpus's entry files, the historical VM.
mkdir -p "$tree/crates" "$tree/sig" "$tree/corpus"
for c in keccak256 lean_xmss lean_sphincs verifier; do cp -R "$leanvm/crates/$c/src" "$tree/crates/$c"; done
cp "$leanvm"/formal/lean_sig_asm/rustc/{signatures,xmss,sphincs,mem,runtime}.rs "$tree/sig/"
cp "$here"/src/*.rs "$tree/corpus/"
cp "$leanvm/formal/lean_sig_asm/rustc/mem.rs" "$tree/corpus/mem.rs"
"$here/patches/verifier-no_std.sh" "$tree/crates/verifier"
mkdir -p "$tree/oldvm" && git -C "$leanvm" archive "$oldvm_rev" formal/native/rustc/vm/src | tar -x -C "$tree/oldvm"
git -C "$leanvm" show "$oldvm_rev:formal/native/rustc/SHA256SUMS" >"$build/oldvm-SHA256SUMS"

common=(--edition 2024 -C opt-level=3 -C codegen-units=1 -C panic=abort -C debuginfo=0 -C debug-assertions=no
  -C overflow-checks=no -C llvm-args=-align-all-functions=4
  --remap-path-prefix="$tree/=" --remap-path-prefix="$sysroot=/sysroot" --remap-path-prefix="$build/=")

# rlib NAME SRC DEPS FLAGS...: builds crate NAME into $deps.
rlib() {
  local name=$1 src=$2 externs=() d
  shift 2
  for d in $1; do externs+=(--extern "$d=$deps/lib$d.rlib"); done
  shift
  (cd "$tree" && rustc "${common[@]}" "$@" -L dependency="$deps" --out-dir "$deps" \
    --crate-type rlib --crate-name "$name" -C metadata="$name" "${externs[@]}" "$src")
}

# entry OUT CRATE SRC DEPS FLAGS...: builds the staticlib entry crate with fat LTO and writes asm/OUT.s.
entry() {
  local out=$1 crate=$2 src=$3 externs=() d
  shift 3
  for d in $1; do externs+=(--extern "$d=$deps/lib$d.rlib"); done
  shift
  (cd "$tree" && rustc "${common[@]}" "$@" -L dependency="$deps" --out-dir "$deps" \
    --crate-type staticlib --crate-name "$crate" -C metadata="$crate" -C lto=fat "${externs[@]}" \
    --remap-path-prefix="$asm/=" --emit "link=$deps/lib$crate.a,asm=$asm/$out.s" "$src")
}

# variant NAME FLAGS...: one flag set; deps are rebuilt with it (target features must agree across crates).
musl=(--target x86_64-unknown-linux-musl -C target-cpu=x86-64)
none=(--target x86_64-unknown-none -C target-cpu=x86-64)
nosse=(-C target-feature=-sse,-sse2)
static=(-C relocation-model=static -C relro-level=off)

signatures() { # VARIANT FLAGS...
  local v=$1; shift
  deps=$build/deps/signatures-$v; mkdir -p "$deps"
  rlib keccak256 crates/keccak256/lib.rs "" "$@"
  rlib lean_xmss crates/lean_xmss/lib.rs keccak256 "$@"
  rlib lean_sphincs crates/lean_sphincs/lib.rs keccak256 "$@"
  entry "signatures-$v" signatures sig/signatures.rs "lean_xmss lean_sphincs" "$@"
}
da() {
  local v=$1; shift
  deps=$build/deps/da-$v; mkdir -p "$deps"
  rlib keccak256 crates/keccak256/lib.rs "" "$@"
  entry "da-$v" da corpus/da_entry.rs keccak256 "$@"
}
verifier() {
  local v=$1; shift
  deps=$build/deps/verifier-$v; mkdir -p "$deps"
  rlib verifier crates/verifier/lib.rs "" "$@"
  entry "verifier-$v" leanvm corpus/verifier_entry.rs verifier "$@"
}
oldvm() {
  local v=$1; shift
  deps=$build/deps/oldvm-$v; mkdir -p "$deps"
  # The historical build ran from the repository root; its source paths are relative to it.
  (cd "$tree/oldvm" && rustc "${common[@]}" --remap-path-prefix="$tree/oldvm/=" "$@" --out-dir "$deps" \
    --crate-type staticlib --crate-name native_vm -C metadata=native_vm -C lto=fat \
    --remap-path-prefix="$asm/=" --emit "link=$deps/libnative_vm.a,asm=$asm/oldvm-$v.s" formal/native/rustc/vm/src/lib.rs)
}

# leanVM's exact flags (reproduces formal/lean_sig_asm/rustc/asm/signatures-x86_64.s byte for byte).
signatures faithful "${musl[@]}" "${nosse[@]}"
# Evidence, not a recommended liberty: the static relocation model (with relro-level=off, which alone removes
# RtLibUseGOT without LTO) still calls memcpy/memset through the GOT under fat LTO, and turns RIP-relative rodata
# addressing into 32-bit absolute addressing (`sym(,%reg,8)`).
signatures static "${musl[@]}" "${nosse[@]}" "${static[@]}"
# Counterfactuals, for the scope analysis only: SSE left on (the baseline x86-64 CPU), x86-64-v3 (AVX2, BMI1/2),
# x86-64-v4 (AVX-512). leanVM's `.cargo/config.toml` builds with target-cpu=native.
signatures sse "${musl[@]}"
signatures v3 --target x86_64-unknown-linux-musl -C target-cpu=x86-64-v3
signatures v4 --target x86_64-unknown-linux-musl -C target-cpu=x86-64-v4
# leanDA's sampling check, signature flags.
da faithful "${musl[@]}" "${nosse[@]}"
# The deployed leanVM verifier ported to no_std: leanVM's VM target (x86_64-unknown-none: soft-float, no SSE,
# no red zone, kernel code model), then musl with the signature flags.
verifier none "${none[@]}"
verifier musl "${musl[@]}" "${nosse[@]}"
# The historical no_std VM verifier with its own flags (x86_64-unknown-none).
oldvm none "${none[@]}"

# Liberty: the linker's GOTPCRELX relaxation applied to the text (relax.py): no GOT loads, direct calls.
for f in signatures-faithful da-faithful verifier-none verifier-musl oldvm-none; do
  python3 -I "$here/relax.py" "$asm/$f.s" "$asm/$f.relaxed.s"
done

(cd "$asm" && sha256sum ./*.s) | sed 's| \./| |' >"$asm/SHA256SUMS"
echo "== pinned (leanVM) vs built"
grep x86_64 "$leanvm/formal/lean_sig_asm/rustc/SHA256SUMS"
grep ' signatures-faithful.s' "$asm/SHA256SUMS"
grep vm-x86_64 "$build/oldvm-SHA256SUMS"
grep ' oldvm-none.s' "$asm/SHA256SUMS"
