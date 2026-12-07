# Issue 4 (finding F5): the Intel printer prints a symbolic shift count without `OFFSET`

Status: CONFIRMED on the fork (kevaundray `6930e39c`) and on upstream main `120924f9`. Printer
bug only; Kraken's semantics are not involved. Found by the G-enc printer differential
(`doc/evidence/genc.md`, F5; `test/genc/repro-f5.lean`, `test/genc/repro-f5-intel.s`).
Upstream issue: draft in `drafts/kraken-issue.md`, not posted.

`instance : ToString ShiftCountExpr` (`Kraken/X64/PrintIntel.lean` L124-126 upstream) prints
`.imm8 v` with `toString v`. In Intel syntax a bare symbol is a memory operand, so
`shl rbx, L` is not the instruction Kraken means (`shlq $L, %rbx`). `Operand.toStr` in the same
file adds `OFFSET` for this reason. Kraken's AT&T parser accepts `shlq $L, %rbx`, so the
shipped `att2intel` tool produces the bad text from valid input.

## Files

| file | what |
|---|---|
| `Repro.lean` | prints the AST in AT&T and Intel syntax, checks the AT&T round trip, prints other counts |
| `att2intel-in.S` | AT&T input for Kraken's `att2intel` |
| `bug.s`, `fixed.s` | `shl rbx, L` (current output) and `shl rbx, OFFSET L` (after the fix) |
| `diff.s`, `diff-fixed.s` | the same for a label difference `(b - a)` |
| `att.s` | the AT&T printer's output, for comparison |
| `fix.diff` | the suggested one-line fix, against upstream `120924f9` |
| `repro.sh`, `repro.out` | `./repro.sh /path/to/upstream/kraken` and its output |

`repro.sh` runs `Repro.lean` in this repo (fork), then copies the given upstream checkout into two
scratch Lake projects (as is, and with `fix.diff`) and runs `Repro.lean` and `att2intel` there.
Last, it assembles the `.s` files with GNU as 2.42 and LLVM MC 23.1.1 (`test/genc/rustc_as.sh`,
rustc 1.99.1). The checkout itself is not modified.

## Results (`repro.out`)

* Fork and upstream: `shl rbx, L`; AT&T `shlq $L, %rbx` (parses back to the same AST).
* GNU as: `bug.s` is rejected, "operand size mismatch for `shl'".
* LLVM MC: `bug.s` is accepted as `62 f4 e4 18 d1 24 25 <abs32 L>`, the APX NDD form
  `shl rbx, QWORD PTR [L], 1` (a different instruction, no diagnostic).
* With `fix.diff`: `shl rbx, OFFSET L`; integer counts and `cl` print unchanged. Both assemblers
  give `48 c1 e3 <L>` with an `R_X86_64_8` relocation, the same as the AT&T text.
* Label difference: `(b - a)` assembles as an immediate in GNU and is rejected by LLVM ("cannot use
  more than one symbol in memory operand"). After the fix, `OFFSET (b - a)`: GNU unchanged, LLVM
  "unexpected token!" (LLVM's Intel parser rejects `OFFSET` of a label difference everywhere, cause
  `llvmIntel` in `doc/evidence/genc.md`).
