#!/usr/bin/env bash
# Vendor leanVM's leanXMSS x86-64 Kraken programs into vendor/leanxmss/ (eight functions at PR #990's
# ae850bda, under the prefix NativeRustcX64AtAe85) or, with --commit/--ns/--out, another generation
# under another prefix (vendor/leanxmss3a20: six functions at 3a2085219b, NativeRustcX64At3a20).
#
# leanVM elaborates them with `ingest_x64` (formal/elf/RustcIngest): during elaboration it parses
# formal/lean_sig_asm/rustc/asm/signatures-x86_64.s, generates Lean source text for each function
# module (`Ingest.filesForModule`) and elaborates that text. This script runs the same generator
# (`Ingest.filesForModule` with the arguments `Ingest.elaborateModule` passes, except the module
# prefix `Arch.ns` and infix module `Arch.infixModule`, see --ns and --infix) outside elaboration
# and writes the generated text to files. With `--ns NativeRustcX64` the vendored modules are the
# text leanVM elaborates, byte for byte; with any other prefix they differ from it in the prefix and
# the infix import only. It also copies the infix module the generated modules import
# verbatim: `NativeRustcArm/Code/Infix.lean` (ae850bda) or `formal/elf/Elf/Infix.lean`
# (3a2085219b), whichever the commit has, to the --infix module's path. The function modules are
# the commit's `NativeRustcX64/Code/<dir>/<F>.lean` other than `Names`, `Offsets`, `Labels` and
# `Common/Program` (the modules `Ingest.filesForModule` generates one function for).
#
# The defaults reproduce vendor/leanxmss. The 3a2085219b generation is
#   import-leanxmss.sh --commit 3a2085219b --ns NativeRustcX64At3a20 --out vendor/leanxmss3a20
#
# Usage: import-leanxmss.sh [--repo LEANVM_GIT_CHECKOUT] [--commit REV] [--formal FORMAL_DIR]
#                           [--ns NS] [--infix MOD] [--out DIR] [--work DIR] [--check]
#   --repo/--commit (default: the environment variable LEANVM, else
#     /home/devops/leanEthereum/leanVM; commit ae850bda): read the sources with `git archive`
#     (the checkout is not modified). --formal: use a plain copy of formal/ instead (the commit
#     is then unverified; the PROVENANCE file says so).
#   --ns (default NativeRustcX64AtAe85): the generator's `Arch.ns`, the namespace and module prefix
#     of the generated code. leanVM uses NativeRustcX64; the vendored generations use other
#     prefixes so that they can be built in one workspace with each other and with leanVM's
#     lean_sig_asm package (compose/). The cross-check below compares the programs, which do not
#     mention the prefix.
#   --infix MOD (default NS.Infix; with --ns NativeRustcX64, leanVM's own infix module at that
#     commit): the generator's `Arch.infixModule`, the module the generated code imports for its
#     `List.IsInfixAt` lemmas; the infix file is copied verbatim to MOD's path under --out.
#     leanVM's lean_sig_asm package claims the names `NativeRustcArm.Code.Infix` (its
#     `NativeRustcArm.Code.*` glob) and `Elf.Infix` (package elf).
#   --out (default vendor/leanxmss of this repo). --check: generate into a temporary directory and
#     diff against --out instead of writing it. Without --check the script refuses to write into an
#     --out that has a top-level directory other than the ones it generates and LeanXmss*Elf.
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
NS=NativeRustcX64AtAe85
INFIXMOD=
while [ $# -gt 0 ]; do
  case $1 in
    --repo) LEANVM=$2; shift 2 ;;
    --commit) REV=$2; shift 2 ;;
    --formal) FORMAL=$2; shift 2 ;;
    --ns) NS=$2; shift 2 ;;
    --infix) INFIXMOD=$2; shift 2 ;;
    --out) OUT=$2; shift 2 ;;
    --work) WORK=$2; shift 2 ;;
    --check) CHECK=1; shift ;;
    *) echo "usage: $0 [--repo DIR] [--commit REV] [--formal DIR] [--ns NS] [--infix MOD] [--out DIR] [--work DIR] [--check]" >&2; exit 2 ;;
  esac
done
if [ -z "$INFIXMOD" ] && [ "$NS" != NativeRustcX64 ]; then INFIXMOD=$NS.Infix; fi
if [ -z "$WORK" ]; then WORK=$(mktemp -d); trap 'rm -rf "$WORK"' EXIT; fi
mkdir -p "$WORK"
W=$(cd "$WORK" && pwd)
SRC=$W/src
rm -rf "$SRC"; mkdir -p "$SRC"
# The infix module: leanVM's path, and its path and module name under the output.
OLD_INFIX=formal/lean_sig_asm/NativeRustcArm/Code/Infix.lean
NEW_INFIX=formal/elf/Elf/Infix.lean
if [ -n "$FORMAL" ]; then
  F=$(cd "$FORMAL" && pwd)
  if [ -f "$F/${OLD_INFIX#formal/}" ]; then INFIX=$OLD_INFIX; else INFIX=$NEW_INFIX; fi
  mkdir -p "$SRC/formal/elf" "$SRC/formal/lean_sig_asm/rustc/asm" "$SRC/$(dirname "$INFIX")"
  cp -R "$F/elf/RustcIngest" "$SRC/formal/elf/"
  cp "$F/lean_sig_asm/rustc/asm/signatures-x86_64.s" "$SRC/formal/lean_sig_asm/rustc/asm/"
  cp "$F/${INFIX#formal/}" "$SRC/$INFIX"
  mkdir -p "$SRC/formal/lean_sig_asm/NativeRustcX64"
  cp -R "$F/lean_sig_asm/NativeRustcX64/Code" "$SRC/formal/lean_sig_asm/NativeRustcX64/"
  COMMIT="unverified (plain copy of formal/ from $F)"
else
  COMMIT=$(git -C "$LEANVM" rev-parse "$REV^{commit}")
  if git -C "$LEANVM" cat-file -e "$COMMIT:$OLD_INFIX" 2>/dev/null; then INFIX=$OLD_INFIX; else INFIX=$NEW_INFIX; fi
  FILES="formal/elf/RustcIngest formal/lean_sig_asm/rustc/asm/signatures-x86_64.s $INFIX formal/lean_sig_asm/NativeRustcX64/Code"
  # shellcheck disable=SC2086
  git -C "$LEANVM" archive "$COMMIT" $FILES | tar -x -C "$SRC"
fi
# leanVM's infix module (path under formal/lean_sig_asm or formal/elf, and name), and the vendored one.
if [ "$INFIX" = "$OLD_INFIX" ]; then LV_INFIX_OUT=NativeRustcArm/Code/Infix.lean; else LV_INFIX_OUT=Elf/Infix.lean; fi
LV_INFIX_MOD=$(echo "${LV_INFIX_OUT%.lean}" | tr / .)
if [ -n "$INFIXMOD" ]; then INFIX_OUT=$(echo "$INFIXMOD" | tr . /).lean; else INFIX_OUT=$LV_INFIX_OUT; fi
INFIX_MOD=$(echo "${INFIX_OUT%.lean}" | tr / .)
# The function modules (paths relative to formal/lean_sig_asm), and their module names.
MODULES=$(cd "$SRC/formal/lean_sig_asm" && find NativeRustcX64/Code -mindepth 2 -maxdepth 2 -name '*.lean' |
  grep -Ev '/(Names|Offsets|Labels)\.lean$|/Common/Program\.lean$' | LC_ALL=C sort)
[ -n "$MODULES" ] || { echo "no function modules under NativeRustcX64/Code" >&2; exit 1; }
modname() { echo "${1%.lean}" | tr / .; }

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
{
cat <<'LEAN'
import RustcIngest.X64

/-! Write the source text `ingest_x64` generates and elaborates for the leanXMSS function
modules, with the arguments of `Ingest.elaborateModule` (arch `x64` with `ns` and `labels := true`,
inputs `xmss` and `sphincs` both the x86-64 assembly, no name table). -/

open Lean Ingest
LEAN
echo
echo "def modulePaths : List String :="
echo "  [$(echo "$MODULES" | sed 's/.*/"&"/' | paste -sd, - | sed 's/,/, /g')]"
echo "def ns : String := \"$NS\""
if [ -n "$INFIXMOD" ]; then
  echo "def infixField : Option String := some \"$INFIXMOD\""
else
  echo "def infixField : Option String := none"
fi
cat <<'LEAN'

def main (args : List String) : IO UInt32 := do
  let [out] := args | throw <| IO.userError "usage: Dump OUTDIR"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Kraken.X64.Syntax }] {}
  let arch := { x64 with ns := ns, labels := true }
  let arch := { arch with infixModule := infixField.getD arch.infixModule }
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
} > "$P/Dump.lean"
(cd "$P" && timeout 1800 lake build -q RustcIngest >/dev/null)
G=$W/generated
rm -rf "$G"; mkdir -p "$G/$(dirname "$INFIX_OUT")"
(cd "$P" && timeout 1800 lake env lean --run Dump.lean "$G" | sort > "$W/modules.txt")
cp "$SRC/$INFIX" "$G/$INFIX_OUT"

# Cross-check: leanVM's own wrappers (`ingest_x64 ...`, elaborated as leanVM does) and the
# generated text give the same programs (`repr` of each `code`, compared as text).
# $1: the namespace and module prefix (leanVM's NativeRustcX64, or $NS).
mkrepr() {
  echo "$MODULES" | while read -r m; do echo "import $1${m#NativeRustcX64}" | sed 's|/|.|g; s|\.lean$||'; done
  echo "def main : IO Unit := do"
  echo "$MODULES" | while read -r m; do
    d=$(echo "$m" | cut -d/ -f3); f=$(basename "$m" .lean)
    echo "  IO.println s!\"$d.$f {$1.$d.$f.code.length}\""
    echo "  IO.println (repr $1.$d.$f.code).pretty"
  done
}
mkproj() {  # $1 project dir; $2 source dir of the NativeRustc* modules; $3 extra lib; $4 prefix; $5 infix module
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
roots = ["$5", $(echo "$MODULES" | while read -r m; do echo "\"$(modname "$4${m#NativeRustcX64}")\""; done | paste -sd, -)]
$3
TOML
  mkrepr "$4" > "$1/Repr.lean"
}
A=$W/viaLeanVM
rm -rf "$A"; mkdir -p "$A/src/rustc/asm" "$A/src/NativeRustcX64" "$A/src/$(dirname "$LV_INFIX_OUT")"
cp -R "$SRC/formal/elf/RustcIngest" "$A/src/"
cp "$SRC/formal/lean_sig_asm/rustc/asm/signatures-x86_64.s" "$A/src/rustc/asm/"
cp "$SRC/$INFIX" "$A/src/$LV_INFIX_OUT"
cp -R "$SRC/formal/lean_sig_asm/NativeRustcX64/Code" "$A/src/NativeRustcX64/"
mkproj "$A" "src" '[[lean_lib]]
name = "RustcIngest"
srcDir = "src"
globs = ["RustcIngest.+"]' NativeRustcX64 "$LV_INFIX_MOD"
B=$W/viaVendor
rm -rf "$B"; mkproj "$B" "$G" "" "$NS" "$INFIX_MOD"
# ingest_x64 reads rustc/asm/... relative to the working directory of the Lean process.
ln -sfn "$A/src/rustc" "$A/rustc"
for X in "$A" "$B"; do
  (cd "$X" && timeout 1800 lake build -q Code >/dev/null &&
    timeout 600 lake env lean --run Repr.lean > "$X/repr.txt")
done
cmp "$A/repr.txt" "$B/repr.txt"
echo "cross-check: leanVM-elaborated and vendored programs agree ($(sha256sum < "$B/repr.txt" | cut -c1-16), $(grep -c '^[A-Za-z]*\.[A-Za-z]* [0-9]*$' "$B/repr.txt") programs)"

# The output directory as written in PROVENANCE and messages: relative to this repo if inside it.
OUTABS=$(realpath -m "$OUT")
case $OUTABS in
  "$repo"/*) OUTREL=${OUTABS#"$repo"/} ;;
  *) OUTREL=$OUTABS ;;
esac
# The options (--ns and --infix always, the others when not the default), so that the recorded
# command reproduces this output.
OPTS=
[ "$REV" = ae850bda ] || [ -n "$FORMAL" ] || OPTS="$OPTS --commit $REV"
OPTS="$OPTS --ns $NS"
[ -z "$INFIXMOD" ] || OPTS="$OPTS --infix $INFIXMOD"
[ "$OUTREL" = vendor/leanxmss ] || OPTS="$OPTS --out $OUTREL"
# PROVENANCE: the commit, the hashes of every input and output, the command.
{
  echo "leanVM commit: $COMMIT"
  echo "command: scripts/import-leanxmss.sh${FORMAL:+ --formal <dir>}$OPTS (repo $([ -n "$FORMAL" ] || echo "$LEANVM") rev $REV)"
  echo "generator: Ingest.filesForModule (formal/elf/RustcIngest/Command.lean) with the arguments of"
  echo "  Ingest.elaborateModule x64 \"x86_64\" \"NativeRustcX64\" <module path>${NS:+$([ "$NS" = NativeRustcX64 ] || echo " (with Arch.ns := \"$NS\")")}${INFIXMOD:+ (with Arch.infixModule := \"$INFIXMOD\")}, run by Dump.lean in"
  echo "  scripts/import-leanxmss.sh against Kraken $(git -C "$repo/.lake/packages/Kraken" rev-parse HEAD)"
  echo "Lean: $(cat "$repo/lean-toolchain")"
  echo
  echo "inputs (sha256, path in leanVM):"
  (cd "$SRC" && find formal -type f | LC_ALL=C sort | xargs sha256sum)
  echo
  echo "outputs (sha256, path under $OUTREL):"
  (cd "$G" && find . -name '*.lean' -type f | sed 's|^\./||' | LC_ALL=C sort | xargs sha256sum)
} > "$G/PROVENANCE"

if [ "$CHECK" = 1 ]; then
  # The PROVENANCE header names the command line, which may differ; compare the rest. The ELF
  # facts directories (LeanXmssElf, LeanXmss3a20Elf) come from import-leanxmss.py, not from here.
  diff -r -x PROVENANCE -x 'LeanXmss*Elf' "$G" "$OUT" && \
    diff <(sed -n '/^inputs/,$p' "$G/PROVENANCE") <(sed -n '/^inputs/,$p' "$OUT/PROVENANCE") && \
    echo "$OUTREL programs up to date"
else
  TOPS=$(printf '%s\n' "$NS" "${INFIX_OUT%%/*}" | LC_ALL=C sort -u)
  if [ -d "$OUT" ]; then
    for d in "$OUT"/*/; do
      [ -d "$d" ] || continue
      b=$(basename "$d")
      case $b in LeanXmss*Elf) continue ;; esac
      if ! printf '%s\n' $TOPS | grep -qx "$b"; then
        echo "refusing to write: $OUT/$b is not generated by these options (--ns $NS); pass the" >&2
        echo "options the existing tree was made with (see $OUT/PROVENANCE) or another --out" >&2
        exit 1
      fi
    done
  fi
  mkdir -p "$OUT"
  for t in $TOPS; do rm -rf "${OUT:?}/$t"; cp -R "$G/$t" "$OUT/"; done
  cp "$G/PROVENANCE" "$OUT/"
  echo "wrote $(wc -l < "$W/modules.txt") generated modules and Infix.lean to $OUT"
fi
