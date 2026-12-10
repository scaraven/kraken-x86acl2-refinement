#!/bin/bash
# usage: scripts/regen-model.sh ACL2_DIR WORKDIR [--import]
# Regenerate the vendored x86isa Lean model (vendor/x86isa) from scratch: a fresh clone of
# sail-x86-from-acl2 at the pinned commit plus vendor/translator/local.patch, an ACL2 server on
# ACL2_DIR, the translator, Sail's type check and `sail --lean` (scripts-2026/full.sh). Without
# --import it imports into WORKDIR/vendored and compares the Sail, input and vendored sha256s
# with vendor/translator/PROVENANCE and vendor/x86isa/PROVENANCE; with --import it replaces
# vendor/x86isa (scripts/import-model.sh).
#
# ACL2_DIR: an ACL2 checkout at the commit of vendor/translator/PROVENANCE with saved_acl2 built
# and books/projects/x86isa/tools/execution/top.lisp certified; BUILD_ACL2=1 builds both.
# Environment: TRANSLATOR_UPSTREAM (default the GitHub repository; a local clone works),
# TRANSLATOR_PATCH (default vendor/translator/local.patch), ACL2_PORT (default 11610),
# ACL2_LISP / SBCL_HOME (for BUILD_ACL2), and Sail 0.20.3 in the opam switch `sail`.
# Another ACL2 commit, local changes in books/projects/x86isa or another Sail version stop it;
# ALLOW_UNPINNED=1 makes them warnings (provenance records the commit used and any x86isa change).
set -euo pipefail
R=$(cd "$(dirname "$0")/.." && pwd)
T=$R/vendor/translator
[ $# -ge 2 ] || { sed -n '2,16p' "$0"; exit 2; }
ACL2=$(cd "$1" && pwd)
W=$(mkdir -p "$2" && cd "$2" && pwd)
MODE=${3:-check}
UPSTREAM=${TRANSLATOR_UPSTREAM:-https://github.com/rems-project/sail-x86-from-acl2.git}
PATCH=${TRANSLATOR_PATCH:-$T/local.patch}
PORT=${ACL2_PORT:-11610}
pin() { sed -n "s/^$1: //p" "$T/PROVENANCE" | head -1; }
TCOMMIT=$(pin translator-commit)
ACOMMIT=$(pin acl2-commit)
SAILVER=$(pin sail-version)
unpinned() {
  if [ "${ALLOW_UNPINNED:-0}" = 1 ]; then echo "warning: $1 (ALLOW_UNPINNED=1)"
  else echo "error: $1 (set ALLOW_UNPINNED=1 to continue anyway)"; exit 1; fi
}
ssum() { (cd "$1" && find Out Out.lean -name '*.lean' -type f | LC_ALL=C sort | xargs sha256sum |
  sha256sum | cut -d' ' -f1); }

# 1. ACL2
rev=$(git -C "$ACL2" rev-parse HEAD)
[ "$rev" = "$ACOMMIT" ] || unpinned "ACL2 at $rev, pinned $ACOMMIT"
XSTATE=unmodified
if [ -n "$(git -C "$ACL2" status --porcelain -- books/projects/x86isa)" ]; then
  XSTATE="MODIFIED (git status lists local changes)"
  unpinned "$ACL2/books/projects/x86isa has local changes"
fi
eval "$(opam env --switch=sail --set-switch 2>/dev/null)" || true
gotsail=$(sail --version 2>/dev/null | cut -d' ' -f1-2 || true)
[ "$gotsail" = "$SAILVER" ] || unpinned "sail --version is '$gotsail', pinned '$SAILVER'"
if [ "${BUILD_ACL2:-0}" = 1 ]; then
  (cd "$ACL2" && timeout 3600 make LISP="${ACL2_LISP:-sbcl}" > "$W/acl2-make.log" 2>&1)
  (cd "$ACL2/books" && timeout 10800 ./build/cert.pl --acl2 "$ACL2/saved_acl2" -j 16 \
    projects/x86isa/tools/execution/top.lisp > "$W/cert.log" 2>&1)
fi
[ -x "$ACL2/saved_acl2" ] || { echo "no $ACL2/saved_acl2 (BUILD_ACL2=1 builds it)"; exit 1; }
[ -f "$ACL2/books/projects/x86isa/tools/execution/top.cert" ] ||
  { echo "x86isa books not certified (BUILD_ACL2=1 certifies them)"; exit 1; }

# 2. the translator: pinned commit + local patch; the vendored scripts-2026 must match the patch
S=$W/sail-x86-from-acl2
rm -rf "$S"
git clone -q "$UPSTREAM" "$S"
git -C "$S" -c advice.detachedHead=false checkout -q "$TCOMMIT"
git -C "$S" apply "$PATCH"
diff -r "$T/scripts-2026" "$S/scripts-2026"
sed "s#@ACL2@#$ACL2#g; s#@PORT@#$PORT#" "$T/config.toml.in" > "$S/translator/config.toml"

# 3. the ACL2 expansion server (stopped on exit)
(cd "$S/translator" && exec setsid timeout 14400 python3 -u callACL2.py > "$W/server.log" 2>&1) &
SRV=$!
trap 'kill -- -$SRV 2>/dev/null || kill $SRV 2>/dev/null || true' EXIT
for _ in $(seq 1 400); do grep -q Ready "$W/server.log" && break; sleep 3; done
grep -q Ready "$W/server.log" || { echo "ACL2 server not ready (see $W/server.log)"; exit 1; }

# 4. translate, type-check, generate Lean into $W/regen/lean1/out
mkdir -p "$W/regen"
ROOT=$S LOGDIR=$W/regen timeout 7200 "$S/scripts-2026/full.sh" 1
OUT=$W/regen/lean1/out
[ -f "$OUT/Out.lean" ] || { echo "no Lean output"; exit 1; }
got_sail=$(cd "$S/output" && ls *.sail | LC_ALL=C sort | xargs sha256sum | sha256sum | cut -d' ' -f1)
echo "sail sha256     $got_sail (vendor/translator/PROVENANCE: $(pin sail-output-sha256))"

# 5. provenance lines for import-model.sh, and the comparison with the vendored model
{
echo "acl2: https://github.com/acl2/acl2 commit ${rev:0:10}, books/projects/x86isa $XSTATE; saved_acl2 and the execution books as in vendor/translator/PROVENANCE"
echo "translator: sail-x86-from-acl2 commit $TCOMMIT + vendor/translator/local.patch (sha256 $(sha256sum < "$PATCH" | cut -d' ' -f1)), three-byte dispatch translated"
echo "sail: $(sail --version)"
echo "reproduce: scripts/regen-model.sh (vendor/translator/PROVENANCE)"
} > "$W/prov.txt"
if [ "$MODE" = --import ]; then
  "$R/scripts/import-model.sh" "$OUT" "$W/prov.txt"
else
  mkdir -p "$W/vendored"
  MODEL_DEST=$W/vendored "$R/scripts/import-model.sh" "$OUT" "$W/prov.txt" > /dev/null
  want_in=$(sed -n 's/^input sha256 ([^)]*): //p' "$R/vendor/x86isa/PROVENANCE")
  want_out=$(sed -n 's/^vendored sha256 ([^)]*): //p' "$R/vendor/x86isa/PROVENANCE")
  got_in=$(ssum "$OUT"); got_out=$(ssum "$W/vendored")
  echo "input sha256    $got_in (vendor/x86isa/PROVENANCE: $want_in)"
  echo "vendored sha256 $got_out (vendor/x86isa/PROVENANCE: $want_out)"
  diff -r "$R/vendor/x86isa/Out" "$W/vendored/Out" > /dev/null &&
    cmp -s "$R/vendor/x86isa/Out.lean" "$W/vendored/Out.lean" &&
    [ "$got_in" = "$want_in" ] && [ "$got_out" = "$want_out" ] &&
    [ "$got_sail" = "$(pin sail-output-sha256)" ] &&
    echo "REPRODUCED: vendor/x86isa/Out and Out.lean byte-for-byte" ||
    { echo "MISMATCH"; exit 1; }
fi
