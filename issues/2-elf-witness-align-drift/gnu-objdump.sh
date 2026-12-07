#!/usr/bin/env bash
# GNU objdump 2.42 in place of llvm-objdump for elf_witness.py. Two format adaptations:
# (1) --insn-width=16: GNU objdump otherwise wraps instructions longer than 7 bytes onto
#     byte-only continuation lines, which elf_witness.py's regex counts as separate instructions;
# (2) GNU prints the multi-byte NOPs that GNU as uses for padding as `cs nopw`, `data16 cs nopw`
#     and `xchg %ax,%ax` (66 90); elf_witness.py only recognises text starting with `nop` or
#     `data16 nop` as padding, so these are renamed to `nopw`/`nop` (bytes untouched).
set -o pipefail
objdump --insn-width=16 "$@" | sed -E 's/\t(data16 )*cs nopw /\tnopw /; s/\txchg +%ax,%ax$/\tnop/'
