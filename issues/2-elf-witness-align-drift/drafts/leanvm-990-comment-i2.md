<!--
DRAFT, not posted. A comment on leanEthereum/leanVM PR #990, for I-2.
Written to leanVM CONTRIBUTING.md: AI authorship disclosed, checks done and not done listed, Writing
rules (no em or en dashes, one paragraph per line, full forms, active voice, lists introduced by a
sentence, code by identifier, files by path from the repository root, links pinned to commit ae850bda).
Before posting: edit the Authorship line to say what you reviewed, and delete this comment.
-->

The x86-64 ELF witness for `xmss_verify` and `wots_leaf` places most of their directives at the wrong addresses. The cause is a zero-byte `.p2align` inside each function. `elf_witness.py` reports `OK ... 8 functions byte-identical` all the same, so the drift is silent. The bug is in this PR's witness generation, and #992 inherits it unchanged. The other six functions are placed correctly.

## What happens

1. The pinned assembly has an in-body `.p2align 4` in `xmss_verify` ([`signatures-x86_64.s`, before `.LBB4_2`](https://github.com/leanEthereum/leanVM/blob/ae850bda6fcb8fbab2f950dad2c27e4abbebdd6a/formal/lean_sig_asm/rustc/asm/signatures-x86_64.s#L2482)) and one in `wots_leaf` (before `.LBB13_21`). At both places the location is already 16-byte aligned, so the assembler emits 0 bytes. LLVM 23.1.1 (the LLVM of the pinned rustc 1.99.1) and GNU as 2.42 agree on this.
2. `RustcIngest` (`formal/elf/RustcIngest/X64.lean`) turns every `.p2align` into a Kraken `.instr` directive (`nopalign`). `xmss_verify` has 214 `.instr` directives, and `wots_leaf` has 570.
3. `elf_witness.py` takes one size per instruction from the disassembly. A zero-byte alignment produces no disassembly line, so the script emits 213 sizes for `xmss_verify` and 569 for `wots_leaf`.
4. [`instrSizeList`](https://github.com/leanEthereum/leanVM/blob/ae850bda6fcb8fbab2f950dad2c27e4abbebdd6a/formal/elf/Elf/ElfWitness.lean#L72-L76) pairs sizes with `.instr` directives by position. It has no count check and uses `max 1 s` with a fallback of 1. From the alignment on, every directive receives the size of the directive after it.

The first divergence in `xmss_verify` (LLVM-assembled and linked with `rust-lld`, real addresses from `llvm-objdump`):

| Directive | Witness address / size | Real address / size |
|---|---|---|
| `leaq 112(%rsp), %rbx` | `0x204b3b` / 5 | `0x204b3b` / 5 |
| `.p2align 4` | `0x204b40` / 8 | `0x204b40` / 0 |
| `.LBB4_2:` | `0x204b48` | `0x204b40` |
| `leaq 520(%rsp), %r14` | `0x204b48` / 3 | `0x204b40` / 8 |
| `movq (%r14), %rax` | `0x204b4b` / 4 | `0x204b48` / 3 |

In total, 166 of 219 directives of `xmss_verify` and 140 of 588 directives of `wots_leaf` are at a wrong address. Each function is 1 byte longer in the witness than in the ELF (912 against 911, and 3228 against 3227).

## Why no check catches it

The script's ELF check and the Lean layout check do not look at this:

- The script compares the bytes of each function as a whole with the ELF, and those bytes are correct. It does not compare where each instruction starts.
- `byteLen` comes from the same shifted size list, so the section check compares the witness layout with itself.

## What this changes

The witness is meant to describe the real linked ELF. For these two functions it describes a slightly different layout. Kraken resolves labels to the witness addresses, so the proofs stay consistent with themselves, but they are about addresses that the binary does not have. For example, the loop head `.LBB4_2` is at `0x204b48` in the witness and at `0x204b40` in the ELF. The return addresses that `call` instructions push in the shifted regions also differ from the real ones. Data addresses do not depend on code placement, so the computed verification result is not affected.

Kraken requires every directive to have a size of at least 1 (`instrSize_pos`). So no correct witness exists for these two functions as long as the empty alignment stays a directive.

## Possible fixes

Three possible fixes:

1. Drop an alignment directive during ingestion when it emits 0 bytes, and make `elf_witness.py` fail when the number of sizes differs from the number of `.instr` directives. The count check turns any future drift into an error. This is the fix we recommend.
2. Allow a size-0 `nopalign` in the Kraken fork. This changes Kraken, and lemmas about `nopalign` steps would need a review.
3. Build with `-C llvm-args=-align-loops=1`. In a one-function test with rustc 1.99.1 this removed all in-body alignments. It was not tried on the full assembly, and it changes the pinned assembly, so the proofs would be re-checked.

## Two smaller points found on the way

- The NOP merge in `elf_witness.py` recognises only `nop...` and `data16 nop...`. GNU objdump prints padding as `cs nopw` or `xchg %ax,%ax`, which causes a different false drift with the GNU tools. The LLVM tools that the PR uses are not affected.
- On this PR the script's default assembly path is `formal/native/rustc/asm/signatures-x86_64.s`, which does not exist on the branch. The script runs only with `--asm formal/lean_sig_asm/rustc/asm/signatures-x86_64.s`.

## Checks done

- The script ran unmodified from this PR's head (`ae850bda`) on an ELF built with LLVM 23.1.1 (rustc's integrated assembler as a stand-in for `clang -c`, `rust-lld --no-relax`, `llvm-objdump`). The result is the table above.
- On #992, the same run with GNU as 2.42, `ld` and GNU objdump gives the same alignments and the same drift (with the GNU NOP spellings renamed, see above). The GNU run was not repeated on this PR.
- The same run on #992 (`554e31c2`) gives identical results.
- The directive counts come from `RustcIngest`, elaborated in Lean v4.36.0 on #992. `formal/elf/RustcIngest/X64.lean` is identical on this PR.
- On #989 (`2bfe219f`), the pinned assembly has one zero-byte alignment, in `wots_leaf`. The script there witnesses only `sphincs_verify`, which has none, so #989 produces no wrong layout.

## Checks not done

- The ELF was not built with leanVM's own `clang` driver. The stand-in uses the same LLVM version.
- The generated witness was not elaborated in leanVM's full build. That the Lean section check still passes is worked out from the definitions, not checked by Lean.
- The `-align-loops=1` fix was not tried on the full assembly.

## Authorship

Claude Code (Claude Opus 5.5) found this issue, wrote the reproduction scripts and wrote this comment. Human review: [say what you checked].
