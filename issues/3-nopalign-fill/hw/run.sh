#!/usr/bin/env bash
# Native run of `.align 16, 0` (x86-64 Linux, GNU as + gcc).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
as --64 "$here/f.s" -o "$tmp/f.o"
objdump -d "$tmp/f.o" | grep -E '^ +[0-9a-f]+:'
gcc -O0 -no-pie "$here/main.c" "$tmp/f.o" -o "$tmp/a.out"
grep -m1 'model name' /proc/cpuinfo
"$tmp/a.out"
