#!/usr/bin/env bash
# Vendor leanVM's eight leanXMSS x86-64 Kraken programs into vendor/leanxmss/.
#
# leanVM elaborates them with `ingest_x64` (formal/elf/RustcIngest): during elaboration it parses
# formal/lean_sig_asm/rustc/asm/signatures-x86_64.s, generates Lean source text for each function
# module (`Ingest.filesForModule`) and elaborates that text. This script runs the same generator
# (`Ingest.filesForModule` with the arguments `Ingest.elaborateModule` passes) outside
# elaboration and writes the generated text to files, so the vendored modules are the text leanVM
# elaborates, byte for byte. It also copies `NativeRustcArm/Code/Infix.lean` (imported by the
# generated modules) verbatim.
#
# Usage: import-leanxmss.sh [--repo LEANVM_GIT_CHECKOUT] [--commit REV] [--formal FORMAL_DIR]
#                           [--out DIR] [--work DIR] [--check]
#   --repo/--commit (default: the environment variable LEANVM, else
#     /home/devops/leanEthereum/leanVM; commit ae850bda): read the sources with `git archive`
#     (the checkout is not modified). --formal: use a plain copy of formal/ instead (the commit
#     is then unverified; the PROVENANCE file says so).
#   --out (default vendor/leanxmss of this repo). --check: generate into a temporary directory and
#     diff against --out instead of writing it.
# Needs: this repo's built .lake/packages/Kraken, elan with Lean v4.36.0.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/.." && pwd)
LEANVM=${LEANVM:-/home/devops/leanEthereum/leanVM}
REV=ae850bda
FORMAL=
OUT=$repo/vendor/leanxmss
WORK=
CHECK=0
while [ $# -gt 0 ]; do
  case $1 in
    --repo) LEANVM=$2; shift 2 ;;
    --commit) REV=$2; shift 2 ;;
    --formal) FORMAL=$2; shift 2 ;;
    --out) OUT=$2; shift 2 ;;
    --work) WORK=$2; shift 2 ;;
    --check) CHECK=1; shift ;;
    *) echo "usage: $0 [--repo DIR] [--commit REV] [--formal DIR] [--out DIR] [--work DIR] [--check]" >&2; exit 2 ;;
  esac
done
if [ -z "$WORK" ]; then WORK=$(mktemp -d); trap 'rm -rf "$WORK"' EXIT; fi
mkdir -p "$WORK"
W=$(cd "$WORK" && pwd)
SRC=$W/src
rm -rf "$SRC"; mkdir -p "$SRC"
FILES="formal/elf/RustcIngest formal/lean_sig_asm/rustc/asm/signatures-x86_64.s formal/lean_sig_asm/NativeRustcArm/Code/Infix.lean formal/lean_sig_asm/NativeRustcX64/Code"
if [ -n "$FORMAL" ]; then
  F=$(cd "$FORMAL" && pwd)
  mkdir -p "$SRC/formal/elf" "$SRC/formal/lean_sig_asm/rustc/asm" "$SRC/formal/lean_sig_asm/NativeRustcArm/Code"
  cp -R "$F/elf/RustcIngest" "$SRC/formal/elf/"
  cp "$F/lean_sig_asm/rustc/asm/signatures-x86_64.s" "$SRC/formal/lean_sig_asm/rustc/asm/"
  cp "$F/lean_sig_asm/NativeRustcArm/Code/Infix.lean" "$SRC/formal/lean_sig_asm/NativeRustcArm/Code/"
  mkdir -p "$SRC/formal/lean_sig_asm/NativeRustcX64"
  cp -R "$F/lean_sig_asm/NativeRustcX64/Code" "$SRC/formal/lean_sig_asm/NativeRustcX64/"
  COMMIT="unverified (plain copy of formal/ from $F)"
else
  COMMIT=$(git -C "$LEANVM" rev-parse "$REV^{commit}")
  # shellcheck disable=SC2086
  git -C "$LEANVM" archive "$COMMIT" $FILES | tar -x -C "$SRC"
fi

# The generator project: leanVM's RustcIngest against this repo's Kraken fork.
P=$W/gen
rm -rf "$P/RustcIngest" "$P/rustc"
mkdir -p "$P/rustc/asm"
cp "$repo/lean-toolchain" "$P/"
cp -R "$SRC/formal/elf/RustcIngest" "$P/"
cp "$SRC/formal/lean_sig_asm/rustc/asm/signatures-x86_64.s" "$P/rustc/asm/"
cat > "$P/lakefile.toml" <<TOML
name = "leanxmssgen"
[leanOptions]
autoImplicit = false
weak.linter.concreteInstances = false
[[require]]
name = "Kraken"
path = "$repo/.lake/packages/Kraken"
[[lean_lib]]
name = "RustcIngest"
globs = ["RustcIngest.+"]
TOML
cat > "$P/Dump.lean" <<'LEAN'
import RustcIngest.X64

/-! Write the source text `ingest_x64` generates and elaborates for the eight leanXMSS function
modules, with the arguments of `Ingest.elaborateModule` (arch `x64` with `ns` and `labels := true`,
inputs `xmss` and `sphincs` both the x86-64 assembly, no name table). -/

open Lean Ingest

def modulePaths : List String :=
  ["NativeRustcX64/Code/Common/Memcpy.lean", "NativeRustcX64/Code/Common/Memset.lean",
   "NativeRustcX64/Code/Xmss/XmssVerify.lean", "NativeRustcX64/Code/Common/KeccakF.lean",
   "NativeRustcX64/Code/Common/Update.lean", "NativeRustcX64/Code/Common/Finalize.lean",
   "NativeRustcX64/Code/Xmss/LayerRead.lean", "NativeRustcX64/Code/Xmss/WotsLeaf.lean"]

def main (args : List String) : IO UInt32 := do
  let [out] := args | throw <| IO.userError "usage: Dump OUTDIR"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Kraken.X64.Syntax }] {}
  let arch := { x64 with ns := "NativeRustcX64", labels := true }
  let assembly ← IO.FS.readFile "rustc/asm/signatures-x86_64.s"
  let inputs := #[("xmss", assembly), ("sphincs", assembly)]
  for path in modulePaths do
    let files ← filesForModule arch env {} inputs path
    for (p, src) in files do
      let file : System.FilePath := out / p
      IO.FS.createDirAll file.parent.get!
      IO.FS.writeFile file src
      IO.println p
  return 0
LEAN
(cd "$P" && timeout 1800 lake build -q RustcIngest >/dev/null)
G=$W/generated
rm -rf "$G"; mkdir -p "$G/NativeRustcArm/Code"
(cd "$P" && timeout 1800 lake env lean --run Dump.lean "$G" | sort > "$W/modules.txt")
cp "$SRC/formal/lean_sig_asm/NativeRustcArm/Code/Infix.lean" "$G/NativeRustcArm/Code/"

# Cross-check: leanVM's own wrappers (`ingest_x64 ...`, elaborated as leanVM does) and the
# generated text give the same eight programs (`repr` of each `code`, compared as text).
cat > "$W/Repr.lean" <<'LEAN'
import NativeRustcX64.Code.Common.Memcpy
import NativeRustcX64.Code.Common.Memset
import NativeRustcX64.Code.Xmss.XmssVerify
import NativeRustcX64.Code.Common.KeccakF
import NativeRustcX64.Code.Common.Update
import NativeRustcX64.Code.Common.Finalize
import NativeRustcX64.Code.Xmss.LayerRead
import NativeRustcX64.Code.Xmss.WotsLeaf
open NativeRustcX64
def main : IO Unit := do
  for (n, p) in [("memcpy", Common.Memcpy.code), ("memset", Common.Memset.code),
      ("xmss_verify", Xmss.XmssVerify.code), ("keccak_f", Common.KeccakF.code),
      ("update", Common.Update.code), ("finalize", Common.Finalize.code),
      ("layer_read", Xmss.LayerRead.code), ("wots_leaf", Xmss.WotsLeaf.code)] do
    IO.println s!"{n} {p.length}"
    IO.println (repr p).pretty
LEAN
mkproj() {  # $1 project dir; $2 source dir of the NativeRustc* modules; $3 extra lib
  mkdir -p "$1"
  cp "$repo/lean-toolchain" "$1/"
  cat > "$1/lakefile.toml" <<TOML
name = "leanxmsscheck"
[leanOptions]
autoImplicit = false
weak.linter.concreteInstances = false
[[require]]
name = "Kraken"
path = "$repo/.lake/packages/Kraken"
[[lean_lib]]
name = "Code"
srcDir = "$2"
roots = ["NativeRustcArm.Code.Infix", "NativeRustcX64.Code.Common.Memcpy","NativeRustcX64.Code.Common.Memset",
  "NativeRustcX64.Code.Xmss.XmssVerify", "NativeRustcX64.Code.Common.KeccakF",
  "NativeRustcX64.Code.Common.Update", "NativeRustcX64.Code.Common.Finalize",
  "NativeRustcX64.Code.Xmss.LayerRead", "NativeRustcX64.Code.Xmss.WotsLeaf"]
$3
TOML
}
A=$W/viaLeanVM
rm -rf "$A"; mkdir -p "$A/src/rustc/asm" "$A/src/NativeRustcX64" "$A/src/NativeRustcArm/Code"
cp -R "$SRC/formal/elf/RustcIngest" "$A/src/"
cp "$SRC/formal/lean_sig_asm/rustc/asm/signatures-x86_64.s" "$A/src/rustc/asm/"
cp "$SRC/formal/lean_sig_asm/NativeRustcArm/Code/Infix.lean" "$A/src/NativeRustcArm/Code/"
cp -R "$SRC/formal/lean_sig_asm/NativeRustcX64/Code" "$A/src/NativeRustcX64/"
mkproj "$A" "src" '[[lean_lib]]
name = "RustcIngest"
srcDir = "src"
globs = ["RustcIngest.+"]'
B=$W/viaVendor
rm -rf "$B"; mkproj "$B" "$G" ""
# ingest_x64 reads rustc/asm/... relative to the working directory of the Lean process.
ln -sfn "$A/src/rustc" "$A/rustc"
for X in "$A" "$B"; do
  (cd "$X" && timeout 1800 lake build -q Code >/dev/null &&
    timeout 600 lake env lean --run "$W/Repr.lean" > "$X/repr.txt")
done
cmp "$A/repr.txt" "$B/repr.txt"
echo "cross-check: leanVM-elaborated and vendored programs agree ($(sha256sum < "$B/repr.txt" | cut -c1-16), $(grep -c '^[a-z_]* [0-9]*$' "$B/repr.txt") programs)"

# PROVENANCE: the commit, the hashes of every input and output, the command.
{
  echo "leanVM commit: $COMMIT"
  echo "command: scripts/import-leanxmss.sh${FORMAL:+ --formal <dir>} (repo $([ -n "$FORMAL" ] || echo "$LEANVM") rev $REV)"
  echo "generator: Ingest.filesForModule (formal/elf/RustcIngest/Command.lean) with the arguments of"
  echo "  Ingest.elaborateModule x64 \"x86_64\" \"NativeRustcX64\" <module path>, run by Dump.lean in"
  echo "  scripts/import-leanxmss.sh against Kraken $(git -C "$repo/.lake/packages/Kraken" rev-parse HEAD)"
  echo "Lean: $(cat "$repo/lean-toolchain")"
  echo
  echo "inputs (sha256, path in leanVM):"
  (cd "$SRC" && find formal -type f | LC_ALL=C sort | xargs sha256sum)
  echo
  echo "outputs (sha256, path under vendor/leanxmss):"
  (cd "$G" && find . -name '*.lean' -type f | sed 's|^\./||' | LC_ALL=C sort | xargs sha256sum)
} > "$G/PROVENANCE"

if [ "$CHECK" = 1 ]; then
  # The PROVENANCE header names the command line, which may differ; compare the rest.
  diff -r -x PROVENANCE -x LeanXmssElf "$G" "$OUT" && \
    diff <(sed -n '/^inputs/,$p' "$G/PROVENANCE") <(sed -n '/^inputs/,$p' "$OUT/PROVENANCE") && \
    echo "vendor/leanxmss programs up to date"
else
  mkdir -p "$OUT"
  rm -rf "$OUT/NativeRustcX64" "$OUT/NativeRustcArm"
  cp -R "$G/NativeRustcX64" "$G/NativeRustcArm" "$G/PROVENANCE" "$OUT/"
  echo "wrote $(wc -l < "$W/modules.txt") generated modules and Infix.lean to $OUT"
fi
