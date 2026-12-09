**Title:** x86isa: misaligned `movaps`/`movapd`/`movdqa` (and legacy-SSE `paddd`, `pshufd`) memory operands complete instead of raising #GP(0)

<<YOUR TEXT: what the bug is, why it matters, what you checked yourself>>

**Disclosure:** I found this with Claude Code (Claude Opus 5.5), which read the source, wrote the reproducer and drafted this text. I checked <<WHAT YOU CHECKED YOURSELF>>.

<details>
<summary>generated report</summary>

**Where:** `books/projects/x86isa/machine/instructions/move-sse.lisp` (read at acl2 `78cd95e`): `x86-movaps/movapd-Op/En-RM`, `x86-movaps/movapd-Op/En-MR`, `x86-movdqa-to-xmm`, `x86-movdqa-from-xmm`; the same pattern in `padd.lisp` (`x86-paddb/paddw/paddd/paddq-sse`) and `pshuf.lisp` (`x86-pshufd`).

These handlers mark the access `inst-ac? t` (commented "Exceptions Type 1") and pass it to `x86-operand-from-modr/m-and-sib-bytes` / `x86-operand-to-xmm/mem` (`decoding-and-spec-utils.lisp`). There the check is

    (check-alignment? (and inst-ac? (alignment-checking-enabled-p x86)))

`alignment-checking-enabled-p` is the #AC condition (CR0.AM, RFLAGS.AC, CPL 3). With alignment checking off, as in every ordinary Linux process, nothing checks the 16-byte alignment, so the load or store completes at any address. When #AC checking is on, the failure is reported as `:unaligned-linear-address` rather than as #GP.

**What the SDM says:** `movaps`/`movapd`/`movdqa` are exception type 1, and legacy-SSE (non-VEX) `paddd`/`pshufd` with a 128-bit memory operand are type 4 (Intel SDM Vol. 2, §2.5, the exception-condition tables; `padd.lisp` itself cites Table 2-21). For both, a legacy-SSE memory operand that is not 16-byte aligned raises #GP(0), whatever CR0.AM and RFLAGS.AC are. The `alignment-checking-enabled-p` doc string quotes the same rule from Vol. 3 (#AC section): "A general-protection exception (#GP) is generated 128-bit data types that are not aligned on a 16-byte boundary."

**Suggested fix:** for these handlers, raise `(!!fault-fresh :gp 0 …)` when the memory operand's effective address is not 16-byte aligned, regardless of `alignment-checking-enabled-p`. For example, pass a separate "requires 16-byte alignment" flag next to `inst-ac?` in the operand helpers, or check `addr` in the handler after the operand fetch. The fault must come before any memory write in the store forms.

**Minimal reproducer (silicon):** `movaps_align.c` (attached below). Each instruction runs on `buf + off`, where `buf` is 64-byte aligned:

    movaps (%r), %xmm0 [0F 28]   offset  0: completed
    movaps %xmm0, (%r) [0F 29]   offset  0: completed
    movdqa (%r), %xmm0 [66 0F 6F] offset  0: completed
    movaps (%r), %xmm0 [0F 28]   offset  1: signal 11 si_code 128 (SI_KERNEL: #GP)
    movaps %xmm0, (%r) [0F 29]   offset  1: signal 11 si_code 128 (SI_KERNEL: #GP)
    movdqa (%r), %xmm0 [66 0F 6F] offset  1: signal 11 si_code 128 (SI_KERNEL: #GP)
    (offsets 4 and 8: the same #GP)

(AMD EPYC 9254, Linux 7.0. `si_code` 128 = `SI_KERNEL`, which is how Linux reports a #GP.)

**The model** (acl2 `78cd95e`, `projects/x86isa/tools/execution/top`; `init-x86-state-64`, app-view, CR0 = 0, CR4 = 0x600 for OSFXSR/OSXMMEXCPT, RFLAGS = 2, then `(x86-run 1 x86)`). The 16 bytes at 0x10000 are `11 22 … FF 10`, then `21`:

    movaps xmm0,[rax]  (0F 28 00), rax = 0x10001:
      ms = NIL  fault = NIL  rip = 401003
      xmm0 = 2110FFEEDDCCBBAA9988776655443322
    movaps [rax],xmm0  (0F 29 00), rax = 0x10001:
      ms = NIL  fault = NIL  rip = 401003
      mem[rax..rax+15] = (EF BE AD DE EF BE AD DE EF BE AD DE EF BE AD DE)
    movdqa xmm0,[rax]  (66 0F 6F 00), rax = 0x10001:
      ms = NIL  fault = NIL  rip = 401004
      xmm0 = 2110FFEEDDCCBBAA9988776655443322

The aligned controls (rax = 0x10000) behave the same, as they should. The ACL2 script is attached below.

**Wider evidence:** a differential harness that runs the same states on the CPU and on a Lean translation of x86isa. It covered every `movups`/`movaps`/`movdqu`/`movdqa` load and store, xmm3 and xmm9, eight addressing forms, and offsets 0, 4 and 8. All 128 misaligned `movaps`/`movdqa` cases raise #GP on the CPU and complete in the model; the 256 other cases agree. The same holds for 96 misaligned legacy-SSE `paddd`/`pshufd` memory cases, while the 48 aligned ones agree.

Found while proving a refinement between an x86-64 semantics in Lean ([Kraken](https://github.com/AeneasVerif/kraken)) and x86isa. Kraken models this #GP, so the two disagreed there.

</details>

<details>
<summary>ACL2 script</summary>

```lisp
<<PASTE issues/acl2-runs/caseA.lsp>>
```

</details>

<details>
<summary>movaps_align.c</summary>

```c
<<PASTE issues/9-model-sse-align/drafts/movaps_align.c>>
```

</details>
