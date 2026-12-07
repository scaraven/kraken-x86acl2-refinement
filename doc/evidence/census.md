# Stage C1: census of the Kraken instruction forms of the eight leanXMSS programs

Tool and raw results: `test/census/` (`run.sh`, `Census.lean`, `census.py`, `results/`).

## Inputs and method

* The Kraken programs are leanVM's own, elaborated by leanVM's `RustcIngest` from
  `signatures-x86_64.s` (sha256 `4cd020e3…`, PR #990 head ae850bda), exactly as
  `test/encoder-vs-elf/` does (`setup.sh` is the same recipe plus the census executable): the
  eight `code` definitions memcpy, memset, xmss_verify, keccak_f, Hasher::update,
  Hasher::finalize, LayerSignature::read, wots_leaf.
* The layout, labels and GOT slots come from the ELF facts JSON that
  `test/encoder-vs-elf/run.sh` writes (`llvm.json` sha256 `94b017bd…`, `gnu.json` sha256
  `2a6ba1c6…`; the run used for this census is the Stage B1 one). The directive walk is the one
  of `test/encoder-vs-elf/Check.lean`.
* For each instruction, `Census.lean` records the AST shape (`formKey`), the first hint of
  `hintsToTry` under which `Enc.encode` reproduces the ELF bytes, the index and the piece shape
  of the candidate form `firstFit` chose under that hint, every candidate shape under every hint
  of `hintsToTry` (the `allshapes` column), `Classify.pilotB` (the Boolean mirror of
  `S_pilot`, `KrakenRefinement/Sim/Lib/Classify.lean`, proved sound in `ClassifySound.lean`) and
  `Classify.lib7B` (the mirror of the Stage C1 library set `S_lib7`, proved sound in
  `Sim/Lib/Lib7.lean`; column `lib` of the raw TSV, `in_S_lib7` of the forms TSV).
* `census.py` turns the piece shapes into encoding descriptions (prefixes, REX bits present,
  opcode, `/r` or `/digit`, ModRM mod, SIB, displacement/immediate/branch-offset size) and
  aggregates per form.

Command (≈1 min after the Lake build of the census project, ≈30 s):

```sh
test/census/run.sh <leanVM PR #990 formal/> <encoder-vs-elf WORKDIR with llvm.json, gnu.json> <workdir>
```

Form key: `op aAW wW operands`, with operand kinds `rN` (register of N bits; `r8h` for ah..dh),
`m[base+idx*s+disp]` (base `reg`/`rip`/`none`; disp kind `0`, `int`, `label-after` =
`label - after_current_instruction`, `got-after` = `gotSlot - after_current_instruction`),
`imm:0`/`imm:int`/`imm:label…`, shift counts `cl`/`imm8:1`/`imm8:int`, branch targets
`rel:…`/`r64`/`m[…]`. The key separates disp `0` from `int` and `imm8:1` from other counts
because the encoder treats them differently (mod 00, `d1`); a form predicate leaves them free.

## Totals (`results/summary-llvm.txt`; the GNU run gives the same forms and counts)

| | count |
|---|---|
| directives | 1,865 |
| labels | 46 |
| data directives (`byteArray`, `word`) | 0 |
| `.instr` directives | 1,819 = 1,803 instructions + 16 `.nopalign 16` (all with fill `none`) |
| `.nopalign` with non-empty padding | 14 (sizes 1,1,1,2,4,5,7,7,7,8,9,9,13,15) |
| `.nopalign` with empty padding (issue I-2, `Encodable` unsatisfiable there) | 2 |
| `.nop n` | 0 |
| distinct forms (fine key) | 89 instruction forms + 1 `nopalign` form |
| distinct forms with disp/imm/count kinds merged | 74 (= the 73 (mnemonic, shape) forms of CONTEXT + `nopalign`) |
| operation constructors | 26 (`add and call cmovcc cmp imul inc jcc jmp lea mov movzx nopalign not or pop push ret rol setcc shl shr shrd sub test xor`; the form keys split `movzx` into `movzx8`/`movzx16` by source width) |
| in `S_pilot` | 677 of 1,819 (matches pilot-bridge.md's 677 of 1,803) |
| in `S_lib7` (Stage C1 library) | 440 more (disjoint from `S_pilot`), so 1,117 of 1,819 together |
| address size | 64 everywhere (no `67` prefix, no 32-bit addressing) |
| AVX/SSE, string ops, `bt`, `mul`, `adc`, `sbb`, `neg`, `dec`, `sar`, `ror`, `rcl`, `rcr`, `shld`, `bswap`, `movsx`, `cld`/`std` | none |

Hints: every one of the 1,819 instructions (incl. `nopalign`) is reproduced with the default hint
`{}` in both ELFs (`hints matched: {'default': 1819}`). So in the real layout the encoder emits:
the `01 /r`/`89 /r` (not swapped) direction for every register-register ALU/mov (472
instructions: 288 ALU, 184 mov; 723 encodings in all have ModRM mod 11, the rest being
shifts, unary ops, group-1 immediates, `cmovcc`, `call reg`, `imul`, `shrd`, `movzx`, `setcc`); the accumulator short form exactly once (`testb $imm, %al` → `a8 ib`); imm8 where
the value fits (126 imm8, 88 imm32, 1 imm16, 8 `movabs` imm64); disp0 for 51 memory operands,
disp8 for 419, disp32 for 372; SIB for 643 (617 without index: base rsp/r12); 21 rip-relative
operands; `7x rel8` 16× / `eb rel8` 7×, `0f 8x rel32` 41× / `e9 rel32` 5×, `e8 rel32` 34×.

The `all_hint_encodings` column of `forms-*.tsv` lists every candidate under every hint of
`hintsToTry`, but only for the registers that occur. A proof of a form predicate must cover
every register, so it also meets (where the AST allows): REX.R/REX.B/REX.X variants, base
rsp/r12 (SIB) and rbp/r13 (no mod 00), the rax accumulator forms of `add/or/and/sub/xor/cmp/test`
with an immediate, `c7 /0 imm32` next to `movabs` for 64-bit `mov r, imm`, and `c1 ib` next to
`d1` for shift counts of 1. The batch plan (`stageC-plan.md`) lists them per predicate.

## Families (instructions; `results/summary-llvm.txt`)

| family | instr. | forms | model lemma pattern |
|---|---|---|---|
| mov reg,mem (loads) | 349 | 7 | `8b /r` E-G load; 64-bit (pilot), 32-bit zero-extending, rip-relative GOT load |
| alu reg,reg | 288 | 11 | `x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g op` mod 11 (and the G-E twin under `swap`), 64- and 32-bit |
| mov mem,reg (stores) | 248 | 10 | `89 /r`/`88 /r`; 64-bit (pilot), 32/16/8-bit stores |
| mov reg,reg | 184 | 2 | `89 /r` mod 11 (`8b /r` under swap), 64 and 32 (zero-extending) |
| alu mem,reg | 104 | 2 | `xor m64, r64` read-modify-write (`31 /r` with memory) |
| lea | 78 | 6 | `8d /r`: base+disp, base+index, rip-relative; 64- and 32-bit (truncating) |
| alu reg,imm | 77 | 8 | group 1 `83 /d ib` / `81 /d id` / accumulator `05+8d`; `f6 /0`, `80 /4` for 8-bit |
| shift reg,imm8 | 68 | 6 | group 2 `c1 /d ib` (`d1` for 1): rol/shr/shl, 64/32/8-bit |
| jcc | 57 | 1 | pilot |
| unary reg | 57 | 3 | group 3/5: `not r64`, `inc r64`, `inc r8` |
| mov reg,imm | 54 | 2 | `b8+r id` (32-bit, zero-extending), `REX.W b8+r io` / `c7 /0 id` (64-bit) |
| push reg / pop reg | 38 / 34 | 1 / 1 | `50+r` / `58+r` |
| call rel | 34 | 1 | pilot |
| alu reg,mem | 25 | 3 | `xor r64, m64` (`33 /r`) |
| mov mem,imm | 18 | 6 | `c7 /0 id` (64: sign-extended imm32; 16: `66`, imm16), `c6 /0 ib` |
| nopalign | 16 | 1 | multi-instruction NOP padding (n model steps), both NOP styles |
| shift reg,1 | 14 | 2 | `d1 /d` (`c1 /d 01` under `imm := long`) |
| call reg / call [rip+GOT] / jmp rel | 12 / 11 / 12 | 1 each | `ff /2` mod 11; `ff /2` rip-relative; `eb`/`e9` |
| cmovcc | 9 | 1 | `0f 4x /r` mod 11 |
| ret | 8 | 1 | pilot |
| alu mem,imm | 6 | 3 | `80 /7`, `80 /6` with a memory operand (8-bit) |
| shift reg,cl | 6 | 2 | `d3 /d` |
| imul | 5 | 1 | `0f af /r` mod 11 |
| movzx | 4 | 4 | `0f b6`/`0f b7` (8/16 → 32, register and memory) |
| shrd reg,reg,cl | 2 | 1 | `0f ad /r` |
| setcc | 1 | 1 | `0f 9x /0` mod 11 |

The per-form table with counts, emitted encodings, all-hint encodings, functions and an example
is `test/census/results/forms-llvm.tsv` (machine-readable TSV); `raw-llvm.tsv` has every
directive. The `in_S_pilot`/`in_S_lib7` columns give the proof status per form; the batch each
remaining form belongs to is in `doc/evidence/stageC-plan.md` (section 2, form table).

## Non-instruction directives

Only labels (46). No `.byteArray`/`.word`: the round-constant table of keccak_f and the GOT are
outside the eight programs (they are labels resolved by the layout: `Labels.label` of the
`.Lanon…` table and `Labels.gotSlot` of memcpy/memset).

## Checks of the census itself

* The instruction count 1,803 and the per-function directive counts (32, 31, 219, 617, 108, 85,
  185, 588) equal those of `doc/evidence/encoder.md` (encoder vs ELF).
* `S_pilot` coverage 677 equals pilot-bridge.md's independent count (`count2.py` over the
  assembly text).
* The merged-form count 74 equals CONTEXT's 73 (mnemonic, operand-shape) forms plus `nopalign`.
* LLVM and GNU ELFs give identical form tables (only the NOP padding bytes differ).
