#!/usr/bin/env bash
# Stand-in for `clang --target=x86_64-unknown-linux-musl -c IN.s -o OUT.o` using GNU as 2.42.
# Adaptations: (1) GNU as 2.42 rejects LLVM's DWARF-5 `.file N "dir" "file"` form, so numbered
# `.file` and the 8 `.loc` lines (debug-line bookkeeping only, no code bytes) are dropped from a temporary copy;
# (2) GOTPCRELX relaxation is off (`-mrelax-relocations=no`), as leanVM's x86-64 link uses.
set -euo pipefail
in= out=
while [ $# -gt 0 ]; do
  case $1 in -c) in=$2; shift 2 ;; -o) out=$2; shift 2 ;; *) shift ;; esac
done
t=$(mktemp -p "$(dirname "$0")" --suffix=.s); trap 'rm -f "$t"' EXIT
grep -Ev '^\s*\.(file\s+[0-9]|loc\b)' "$in" > "$t"
as --64 -mrelax-relocations=no "$t" -o "$out"
