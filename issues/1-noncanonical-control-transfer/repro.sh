#!/usr/bin/env bash
# Issue 1 reproduction. Usage: repro.sh [UPSTREAM_KRAKEN_COPY] [X86_V429_COPY]
#   UPSTREAM_KRAKEN_COPY: built copy of /home/devops/riscv-fuzz/kraken at 566929d1 (nightly-2026-09-21)
#   X86_V429_COPY (optional): built copy of sail-x86-from-acl2/lean (v4.29)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
pkg=$(cd "$here/../.." && pwd)    # kraken-refinement (fork 6930e39c + vendored model, v4.36.0)
echo "== Kraken fork 6930e39c (v4.36.0)";   (cd "$pkg" && timeout 900 lake env lean "$here/ForkRet.lean")
if [ -n "${1:-}" ]; then
  echo "== Kraken upstream 566929d1";        (cd "$1" && timeout 900 lake env lean "$here/UpstreamRet.lean")
fi
echo "== x86isa model, vendored v4.36 (needs: lake build Out)"
(cd "$pkg" && timeout 900 lake env lean "$here/XRet.lean")
if [ -n "${2:-}" ]; then
  echo "== x86isa model, sail-x86-from-acl2/lean v4.29"; (cd "$2" && timeout 900 lake env lean "$here/XRet_v429.lean")
fi
