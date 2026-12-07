#!/usr/bin/env bash
# Port a COPY of crates/verifier/src to `no_std` + `alloc`, mechanically (corpus liberty; the deployed crate is `std`):
#   * lib.rs gets `#![no_std]` and `extern crate alloc;`;
#   * `std::collections` becomes `alloc::collections`, every other `std::` path `core::`;
#   * every file imports alloc's prelude items (Box, String, ToString, ToOwned, Vec, vec!, format!).
# No function body changes. Usage: verifier-no_std.sh DIR (DIR = the copied src directory).
set -euo pipefail
dir=$1
prelude='#[allow(unused_imports)]
use alloc::{borrow::ToOwned, boxed::Box, format, string::{String, ToString}, vec, vec::Vec};'
for f in "$dir"/*.rs; do
  sed -i -e 's/\bstd::collections/alloc::collections/g' -e 's/\bstd::/core::/g' "$f"
  # Insert the prelude after the leading run of `//!` and `#![...]` lines.
  awk -v prelude="$prelude" -v lib="$( [ "$(basename "$f")" = lib.rs ] && echo 1 || echo 0 )" '
    BEGIN { done = 0 }
    !done && ($0 ~ /^\/\/!/ || $0 ~ /^#!\[/ || $0 ~ /^$/) { print; next }
    !done { if (lib == 1) { print "#![no_std]"; print "extern crate alloc;" } print prelude; done = 1 }
    { print }' "$f" > "$f.tmp"
  mv "$f.tmp" "$f"
done
