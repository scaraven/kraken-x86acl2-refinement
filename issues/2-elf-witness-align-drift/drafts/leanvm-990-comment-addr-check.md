<!-- DRAFT, not posted. For leanVM PR #990 at 3a2085219b. Patch: elf-witness-addr-check-3a2085219b.patch;
reproduction: repro-addr-check.sh. Stands alone: nothing about the ae850bda drift has been posted.
If leanvm-990-comment-i2.md is posted first, the first paragraph can shrink to a link to it. -->

At `ae850bda` this PR's ELF witness drifted silently. Two in-body `.p2align 4` directives (in `xmss_verify` and `wots_leaf`) emit 0 bytes in the linked ELF, but the witness gives every directive at least one byte. From there on the witness places the directives at the wrong addresses (166 of 219 in `xmss_verify`, 140 of 588 in `wots_leaf`), and `elf_witness.py` still prints OK.

**At `3a2085219b` the drift is gone.** No in-body `.p2align` of the six witnessed functions emits 0 bytes in the ELF that `run/xmss-check.sh`'s `link_xmss_elf x86_64 -Wa,-mrelax-relocations=no` builds. I compared every directive (labels, instructions, alignments; 1664 in all) of `memcpy`, `memset`, `xmss_verify`, `keccak_f`, `Hasher::update` and `Hasher::finalize`, at the address and size the witness gives it, with the ELF's instruction boundaries from `llvm-objdump`. None differs.

The new count check in `elf_witness.py` (sizes against `.instr` directives) would also have caught the `ae850bda` case. With one `.p2align 4` at asm line 2457 duplicated (the copy emits 0 bytes), the unpatched script stops with:

```
xmss_verify: 771 instruction sizes in the ELF, 772 instruction directives in .../signatures-x86_64.s
```

**A suggestion: check addresses, not only counts.** The count check compares totals. Two errors that cancel pass it. An example is an empty alignment (one size too few) together with a padding run whose NOP spelling the merge does not recognise (one size too many; GNU objdump prints `cs nopw` and `xchg %ax,%ax`). I have not seen such a case with the LLVM tools this PR uses. The attached patch (45 added lines) walks each function's directives over the ELF's instructions. It checks that every `.instr` directive starts where the witness places it and has the witness's size. An alignment counts as the ELF bytes up to the next boundary, or none. On failure it names the directive:

| run | unpatched | patched |
|---|---|---|
| `3a2085219b` ELF | OK | OK |
| `3a2085219b` with the duplicated `.p2align` | count mismatch (above) | `xmss_verify: directive 23 '.p2align\t4' is at 0x2049f0/0 in the ELF, the witness has 0x2049f0/3` |
| `ae850bda` ELF (the drift above), same patch rebased | OK (silent) | `xmss_verify: directive 51 '.p2align\t4' is at 0x204b30/0 in the ELF, the witness has 0x204b30/8` |

Directive numbers count `.instr` directives only (labels excluded).

Tools: clang 23.1.1, LLD 23.1.1, llvm-objcopy and llvm-objdump from the nightly-2026-10-03 rustc sysroot. The clang is the one that ships with Lean v4.36.0, not a separate LLVM install. The ELF's loadable image (`llvm-objcopy -O binary`) has sha256 `05b8ff09ade816ec8db45127b2f620e069d185a959ec0563aff0e54799d6a322`. The file hash itself depends on the build directory through `DW_AT_comp_dir`.

Not checked: the patch was not run inside leanVM's full `xmss-check.sh` pipeline, only by calling `elf_witness.py --scheme xmss --arch x86_64` directly. The duplicated-`.p2align` case is synthetic.
