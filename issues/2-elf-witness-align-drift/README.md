# Issue 2: leanVM's ELF witness places directives at the wrong addresses after a zero-byte `.p2align`

Status: CONFIRMED by execution, with both LLVM and GNU tools. One step is inferred: that
`flatSecsOk` still passes. That step is recomputed from the definitions, not kernel-checked (see below).

## What happens

1. In `xmss_verify` (asm line 2482) and `wots_leaf` (asm line 4328), the in-body `.p2align 4` emits
   0 bytes, because the location is already 16-aligned. This holds with LLVM 23.1.1 MC (leanVM's
   rustc LLVM) and with GNU as 2.42.
2. leanVM's ingestion turns every `.p2align` into a Kraken `.instr` (`nopalign`). The Lean check
   (`ingest/Count.lean`) gives `xmss_verify`: 219 directives, 214 `.instr`, `nopalign` at index 52;
   `wots_leaf`: 588 directives, 570 `.instr`, `nopalign` at 447.
3. `elf_witness.py` takes sizes from the disassembly only. A zero-byte align yields no line, so it
   emits 213 sizes (`xmss_verify`) and 569 sizes (`wots_leaf`). `instrSizeList` / `instrByteLen` zip
   these sizes positionally, with no count check and a fallback of 1. From the `nopalign` on, every
   directive gets its successor's size. Directive j lands at the real address of directive j+1. The
   function is 1 byte longer than in the ELF: 912 vs 911 for `xmss_verify`, 3228 vs 3227 for
   `wots_leaf`.
4. `byteLen` is computed from the same shifted list, so `flatSecsOk` compares the layout with itself.

## First divergence (LLVM path; the GNU path is identical up to the link base)

| function | directive | witness addr/size | real addr/size |
|---|---|---|---|
| xmss_verify | [52] `.p2align 4` (line 2482) | 0x204b40 / 8 | 0x204b40 / 0 |
| xmss_verify | [53] `.LBB4_2:` (Lean `.LXmssVerify_2`) and [54] `leaq 520(%rsp),%r14` | 0x204b48 | 0x204b40 |
| wots_leaf | [447] `.p2align 4` (line 4328) | 0x2067f0 / 5 | 0x2067f0 / 0 |
| wots_leaf | [448] `.LBB13_21:` (Lean `.LWotsLeaf_21`) and [449] `movl $200,%edx` | 0x2067f5 | 0x2067f0 |

166 of 219 (`xmss_verify`) and 140 of 588 (`wots_leaf`) directives are at a wrong address. The
other 6 functions (memcpy, memset, keccak_f, update, finalize, LayerSignature::read) match exactly.
They are the control.

## How the ELF was built (no clang or llvm-mc on this host)

- **LLVM path**, as leanVM's `empirical-check.sh` step 4c does it:
  - assemble with `llvm-mc-via-rustc.sh`, a stand-in for `clang -c`. It runs rustc 1.99.1's
    integrated assembler (LLVM 23.1.1, the same LLVM as leanVM's pin) via
    `global_asm!(include_str!(…), options(att_syntax, raw))`, with `-x86-relax-relocations=false`
    in place of `-Wa,-mrelax-relocations=no`;
  - nightly `llvm-objcopy --keep-global-symbol=xmss_verify --set-symbol-visibility=xmss_verify=hidden`;
  - `rust-lld -flavor gnu --no-relax`, with a `_start` written in assembly (`main.s`) instead of
    the C one;
  - nightly `llvm-objdump` (LLVM 23.1.1).
- **GNU path**: `gnu-as-clang.sh` and `gnu-objdump.sh` adapt the tools as follows.
  - GNU as 2.42 rejects LLVM's DWARF-5 `.file N "dir" "file"`. The numbered `.file` lines and the
    8 `.loc` lines are dropped (they carry no code bytes).
  - `-mrelax-relocations=no`.
  - `ld --no-relax -static`.
  - GNU objdump runs with `--insn-width=16`, because it otherwise wraps instructions longer than
    7 bytes onto byte-only lines, which the script's regex counts as instructions.
  - The GNU NOP spellings `cs nopw`, `data16 cs nopw` and `xchg %ax,%ax` are renamed to
    `nopw`/`nop`. The script recognises only `nop…`/`data16 nop…` as padding. Without this rename,
    the GNU run shows a *different*, spurious drift that starts in wots_leaf at line 3996.
- `elf_witness.py` and `check-linked-elf.py` ran **unmodified**, from a read-only copy of
  `leanVM/formal/{lean_sig_asm,elf}`. Both ELFs passed:
  `OK …: 8 functions byte-identical, 1 rodata sections verified, 2 GOT slots`.

## Rerun

`$SCRATCH` stands for the development session's scratch directory (outside the repository, not
kept); `repro.sh` takes any work directory and creates it if absent.

```sh
./repro.sh $SCRATCH/lifecycle-design/issues-work/rerun   # -> repro.out (~2 min)
```

## Inferred, not executed

- **`flatSecsOk realLayout realSecs 0 = true` still holds** (the `decide +kernel` in the generated
  `w_*.lean`). This is recomputed from the definitions:
  - byteLen = progByteSize by construction;
  - `xmss_verify` ends at 0x204df0, before keccak_f at 0x204e30;
  - `wots_leaf` is the last section.

  The generated witness was not elaborated, because that needs leanVM's full `lean_sig_asm`
  build (mathlib, VCVio, …), which this run did not do.
- The ELF from leanVM's actual `clang` driver was not built. The stand-in uses the same LLVM MC
  version. GNU as and LLVM agree on which aligns are empty.
