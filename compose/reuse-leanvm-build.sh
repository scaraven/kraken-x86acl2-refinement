#!/usr/bin/env bash
# Populate compose/.lake/packages from a leanVM checkout at 3a2085219b whose formal/lean_sig_asm is
# already built (`lake build` there), so that `lake build` in compose/ rebuilds neither mathlib nor
# leanVM. Without it, Lake would clone the pinned revisions itself (lake-manifest.json) and build
# them; that route is untested (doc/evidence/compose.md section 4) and would need mathlib's cache
# (`lake exe cache get` in the mathlib package) to avoid compiling mathlib.
#
# Usage: compose/reuse-leanvm-build.sh LEANVM_CHECKOUT
#   Copies (does not link: Lean writes .olean files in place, and the source stays read-only)
#   the built dependency packages of LEANVM_CHECKOUT/formal/lean_sig_asm/.lake/packages, makes
#   .lake/packages/lean-sig-asm a git clone of LEANVM_CHECKOUT at 3a2085219b with origin set to the
#   manifest's URL, and copies the build directories of formal/{lean_sig_asm,elf,Statement}. Every
#   copied git package is checked against the revision lake-manifest.json pins. Existing entries
#   are kept. The parent project (..) is built in its own .lake.
#   Finally it deletes the parent's stale build outputs under the module prefixes NativeRustcX64,
#   NativeRustcArm and Elf (made before the vendored programs were renamed; the parent declares no
#   module there any more). `lake env lean` puts the parent's lib/lean on LEAN_PATH, where they
#   would shadow leanVM's modules of the same names.
set -euo pipefail
LV=${1:?usage: $0 LEANVM_CHECKOUT}
here=$(cd "$(dirname "$0")" && pwd)
P=$here/.lake/packages
REV=3a2085219b3839771e76b206f88aafe3df2a9a18
[ "$(git -C "$LV" rev-parse HEAD)" = "$REV" ] || { echo "$LV is not at $REV" >&2; exit 1; }
mkdir -p "$P"
for p in Cli LeanSearchClient Qq aesop batteries importGraph mathlib plausible proofwidgets Kraken; do
  [ -e "$P/$p" ] || cp -a "$LV/formal/lean_sig_asm/.lake/packages/$p" "$P/"
done
if [ ! -e "$P/lean-sig-asm" ]; then
  git clone -q --no-checkout "$LV" "$P/lean-sig-asm"
  git -C "$P/lean-sig-asm" remote set-url origin https://github.com/leanEthereum/leanVM
  git -C "$P/lean-sig-asm" checkout -q --detach "$REV"
  for d in lean_sig_asm elf Statement; do
    mkdir -p "$P/lean-sig-asm/formal/$d/.lake"
    cp -a "$LV/formal/$d/.lake/build" "$P/lean-sig-asm/formal/$d/.lake/"
  done
fi
python3 -I - "$here/lake-manifest.json" "$P" <<'PY'
import json, subprocess, sys
man, pk = sys.argv[1], sys.argv[2]
bad = 0
for p in json.load(open(man))["packages"]:
    if p["type"] != "git":
        continue
    name = p["name"].strip("«»")
    head = subprocess.run(["git", "-C", f"{pk}/{name}", "rev-parse", "HEAD"],
                          capture_output=True, text=True).stdout.strip()
    ok = head == p["rev"]
    bad += not ok
    print(f"{name}: {head} {'ok' if ok else 'expected ' + p['rev']}")
sys.exit(1 if bad else 0)
PY
for d in lib/lean ir; do
  for m in NativeRustcX64 NativeRustcArm Elf; do
    for f in "$here/../.lake/build/$d/$m" "$here/../.lake/build/$d/$m".*; do
      if [ -e "$f" ]; then echo "removing stale $f"; rm -rf "$f"; fi
    done
  done
done
