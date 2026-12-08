# The concrete encoder `Enc.enc` and its check against ELFs linked from leanVM's leanXMSS assembly

The ELFs below are not binaries that leanVM builds or ships (leanVM at `ae850bda` contains no
ELF). This project assembled and linked them from leanVM's assembly text
`formal/lean_sig_asm/rustc/asm/signatures-x86_64.s` with `test/encoder-vs-elf/run.sh`:
`xmss_llvm` through rustc's `global_asm!` (LLVM 23.1.1 MC) and `rust-lld --no-relax`, `xmss_gnu`
through GNU as 2.42, each with this project's own `_start` stub
(`issues/2-elf-witness-align-drift/main.s`: `_start: xorl ..; call xmss_verify; hlt`). Their
addresses are the layout of that stand-in link.

Code: `KrakenRefinement/Encoder/{Nops,Core}.lean`, `KrakenRefinement/Encoder.lean`.
Tool and raw results: `test/encoder-vs-elf/` (README there).

## The encoder

`Enc.enc : Encoder` (DESIGN §2.1, §4.3), `Hint := Enc.Hint`,
`encode L c i := Enc.encode L c.addr c.size c.hint i`. Computable; `#print axioms` shows only
`propext, Classical.choice, Quot.sound`.

* An instruction gives a list of candidate forms (prefixes, REX, opcode, ModRM/SIB,
  displacement, immediate, branch offset). Numeric fields are Kraken `ConstExpr`s, evaluated with
  Kraken's own `ConstExpr.interp` over `[addr, addr + len)`, `len` being the candidate's
  length, so `after_current_instruction` (rip-relative displacements `label - after`, branch
  offsets) means what it means in Kraken's semantics. Each field carries its admissible range
  (disp8/disp32 signed; imm8 sign-extended, including LLVM/GNU's `andl $0xfffffff0` → `83 /4 f0`
  case; imm32 sign-extended for 64-bit operations; `movabs` for 64-bit immediates).
* The first candidate whose fields fit is the encoding; then its length is compared with
  `EncCtx.size`. Proved: `enc_length` (output length = `size`) and `enc_size_independent`
  (two sizes never give different bytes): the layout size cannot choose a form.
* `Hint`: `disp`/`imm`/`rel` ∈ {auto, short, long}; `swap` (`03 /r` instead of `01 /r` for
  register-register operands); `noAcc` (no accumulator short forms); `repFirst` (for string
  operations with a `66` prefix, `f3 66` instead of `66 f3`: LLVM MC's order, found by G-enc);
  `nops` ∈ {llvm, gnu}.
  The default `{}` picks the shortest form that fits.
* Special cases implemented: `rsp`/`r12` base needs a SIB; `rbp`/`r13` base has no `mod = 00`
  form; no base means SIB with base 101 and disp32 (`mod = 00`, `rm = 101` is rip-relative);
  `rsp` cannot be an index; `spl/bpl/sil/dil` need REX and `ah/ch/dh/bh` forbid it;
  address size 32 adds `67`, and there a displacement counts modulo `2^32` (Kraken's
  `AddrExpr.interp` and the hardware both compute the address modulo `2^32`), so
  `4294967295(%r15d,%r14d,2)` encodes as disp8 `ff`, as both assemblers do; shifts by 1 use
  `d0/d1`.
* `nop n` = `n` bytes of the style's NOP padding (the `.nops n` bytes).
  `.nopalign a pad` = `(-addr) mod a` bytes: NOP padding when `pad = none`, or `pad = 0x90`
  under the GNU style; otherwise `replicate n pad` (`pad` is the `.align` fill byte). Under the
  LLVM style `pad = 0x90` is `replicate n 0x90`: measured, LLVM MC treats an explicit `0x90`
  fill as data, GNU as treats it as code padding (`test/genc/`).
  LLVM's NOP padding uses 10-byte NOPs (`66 2e 0f 1f 84 …`) then one remainder NOP; GNU's uses
  11-byte NOPs (`66 66 2e 0f 1f 84 …`). Both measured for n = 1..63. Bound for GNU: from
  n = 88 on, GNU as 2.42 starts the padding with a jump over it (`eb rel8`, later `e9 rel32`),
  so `nops .gnu n` reproduces GNU only for n ≤ 87 (measured: n = 87 is NOPs, n = 88 starts with
  `eb 56`, n = 200 with `e9 c3 00 00 00`); no hint models the jump form. LLVM MC keeps plain NOPs
  (measured to 191 bytes). The leanXMSS corpus pads at most 15 bytes.
* Not covered (returns `none`): AVX/SSE instructions, `mulx` (VEX), address sizes 8/16,
  `rip` with an index or at address size 32, memory-to-memory forms, and widths the ISA lacks
  (`push` of 32 bits, `movzx` from 32 bits, 8-bit `lea`/`cmov`/`imul`/`bt`, …).

## Check against the ELF (non-vacuity of `Encodable`)

Command: `test/encoder-vs-elf/run.sh <leanVM PR #990 formal/> <workdir>`. Inputs: leanVM's
generated Kraken programs (elaborated by leanVM's RustcIngest), `signatures-x86_64.s` sha256
`4cd020e3e8a62db52b36b19e707f1f2eb709b3413bbc1edc90537debb7a7b1d0`; ELFs `xmss_llvm`
(sha256 `7c2029d7…`, LLVM 23.1.1 MC) and `xmss_gnu` (sha256 `2d3f3375…`, GNU as 2.42).

Layout from the ELF, labels from the layout, external labels from the ELF symbol table, the
round-constant table found by content, GOT slots from `.got`. Per function (LLVM ELF; the GNU
ELF gives the same counts with `nops := .gnu`):

| function | directives | instructions | match, default hint | other hint | no match |
|---|---|---|---|---|---|
| memcpy | 32 | 27 | 27 | 0 | 0 |
| memset | 31 | 26 | 26 | 0 | 0 |
| xmss_verify | 219 | 214 | 213 | 0 | 1 (I-2) |
| keccak_f | 617 | 615 | 615 | 0 | 0 |
| Hasher::update | 108 | 103 | 103 | 0 | 0 |
| Hasher::finalize | 85 | 82 | 82 | 0 | 0 |
| LayerSignature::read | 185 | 182 | 182 | 0 | 0 |
| wots_leaf | 588 | 570 | 569 | 0 | 1 (I-2) |
| **total** | 1865 | 1819 | **1817** | 0 | **2** |

The only two non-matching directives are the two zero-byte `.p2align 4` sites of issue I-2
(`xmss_verify` 0x204b40, `wots_leaf` 0x2067f0 in the LLVM ELF). The encoder's bytes agree (both
empty), but their size is 0, and `Layout.instrSize_pos` requires every instruction to have a
positive size, so `Encodable` is unsatisfiable for these two programs with this layout. This is
expected: it is the I-2 finding, seen from the encoder side (DESIGN D-B). The 14 non-empty
`.nopalign` paddings match in both styles.

Every instruction matched with the default hint `{}`. So, on this corpus, LLVM MC and GNU as
both pick the shortest encoding, the `01 /r` direction, the accumulator forms and `d1` shifts
by 1, and every branch to a local label fits where the assembler relaxed it.

Negative controls (same run): forcing the all-32-bit hint leaves 549 of 1819 instructions
unmatched (`results/llvm-long.txt`; an 8-bit ALU immediate has only the imm8 form, so it
matches under every hint), and flipping one ELF byte (xmss_verify's 10th instruction) makes
exactly that instruction fail (`results/corrupt.txt`, 3 = 2 + 1).

Caveats: the LLVM ELF is assembled by rustc's integrated LLVM MC (the same LLVM 23.1.1 as
leanVM's pin), not by leanVM's `clang` driver; LLVM's NOP length is the default-CPU one. The
check covers the forms that occur in these eight functions; G-enc (`doc/evidence/genc.md`)
covers the rest of what the encoder accepts.
