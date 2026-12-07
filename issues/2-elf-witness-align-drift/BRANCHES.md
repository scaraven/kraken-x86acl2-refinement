# Which leanVM branch has I-2

Checked 2026-12-07. `elf_witness.py` and the pinned `signatures-x86_64.s` are not on `main` (b813e679).
They come from the PR stack #989 → #990 → #992 (all open, by codygunton). The positional
`instrSizeList` (no count check, `max 1`, fallback 1) is in `formal/elf/Elf/ElfWitness.lean` on all three.

| PR | head | script witnesses | empty in-body `.p2align` in pinned asm | wrong XMSS layout produced? |
|---|---|---|---|---|
| #989 `feat/sig-asm-prereqs` | 2bfe219f | `sphincs_verify` only (no `--scheme`) | 1: `wots_leaf` line 4365; none in `sphincs_verify` | no (latent: the code is there, the trigger is in a function it does not witness) |
| #990 `feat/xmss-asm-on-prereqs` | ae850bda | XMSS (ElfHost witness) | 2: `xmss_verify` 2482, `wots_leaf` 4328 | **yes**: 166/219 and 140/588 misplaced, same first divergence as #992 |
| #992 `feat/xmss-asm-host-migration` | 554e31c2 | XMSS (Host witness) | same asm as #990 | **yes**: identical to #990 (`repro.out`) |

Method: `git archive` of each head's `formal/{lean_sig_asm,elf}`, then `repro.sh` with `LEANVM=` that copy
and `SKIP_LEAN=1` (LLVM path). `compare_layout.py` accepts both witness formats (#990 `mkX64Layout`,
#992 `dirSizes`). `empty_aligns.py ASM OBJ OBJDUMP` lists 0-byte in-body aligns per function; on #990's
asm it finds exactly the two known sites.

Side finding on #990: the script's default assembly path is `formal/native/rustc/asm/…`, which does not
exist on that branch; it runs only with `--asm formal/lean_sig_asm/rustc/asm/signatures-x86_64.s`.
