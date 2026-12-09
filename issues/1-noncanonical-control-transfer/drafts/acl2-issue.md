**Title:** x86isa: `ret`/`pop` that leave RSP non-canonical stop the model (`ret`: model error, `pop`: #SS), but hardware completes them and faults only on the next stack access

<<YOUR TEXT: what the bug is, why it matters, what you checked yourself>>

**Disclosure:** I found this with Claude Code (Claude Opus 5.5), which read the source, wrote the reproducer and drafted this text. I checked <<WHAT YOU CHECKED YOURSELF>>.

<details>
<summary>generated report</summary>

**Where:** `books/projects/x86isa/machine/decoding-and-spec-utils.lisp`, `add-to-*sp` (read at acl2 `78cd95e`). Its doc string leaves the question open:

> It is not clear whether these checks should be performed when the stack pointer is updated, or when the stack is eventually accessed through the updated pointer; the Intel and AMD manuals seem unclear in this respect. But since the failure of these checks stops execution with an error, and it is in a way always ``safe'' to stop execution with an error […], for now we choose to perform these checks here.

This report answers the question with a hardware measurement: in 64-bit mode the processor does not check the new RSP when it is computed. The first stack access through it raises #SS(0).

**Effect in the model:** an instruction whose stack accesses are all canonical but which leaves RSP non-canonical does not complete in the model, though it does on hardware. Two instructions show it in two ways:

- `ret` stops with a model error. That is incomplete but not wrong, since a model error makes no claim.
- `pop` raises #SS(0). That is a wrong architectural fault: by the SDM, the pop's only access, at a canonical address, succeeds.

The same applies to `ret imm16` and presumably to the other users of `add-to-*sp`.

**What the SDM says:** RET's operation section updates `RSP := RSP + SRC` (for `ret imm16`) with no canonicality check. PUSH and POP list "#SS(0) If the stack address is in a non-canonical form" in 64-bit mode, which is a condition on the memory access.

**Minimal reproducer (silicon):** `rsp_noncanonical.c` (attached below). It maps the page just below the canonical boundary (2^56 on a 5-level-paging host, 2^47 on a 4-level one). It sets RSP 4112 bytes below the boundary and runs `ret $0x2000`, which pops a canonical return address and then adds 0x2000. Then it pushes through the resulting RSP:

    boundary 2^56, RSP before = 0xffffffffffeff0
    ret $0x2000:            no fault, RSP after = 0x100000000000ff8
    then push through RSP: signal 7 trap 12 (#SS), RSP = 0x100000000000ff8

(AMD EPYC 9254, 5-level paging, Linux 7.0. Trap 12 is #SS; Linux delivers it as SIGBUS.) A plain `ret` or `pop` at RSP = boundary − 8 is the more natural example, but Linux never maps the last page below the boundary, so `ret imm16` is the nearest case that can run.

**The model** (acl2 `78cd95e`, `projects/x86isa/tools/execution/top`; `init-x86-state-64`, app-view, RIP = 0x401000, then `(x86-run 1 x86)`). RSP = 0x7FFFFFFFFFF8 (the last 8 bytes below the 48-bit boundary), holding the return address 0x402000:

    ret (C3):
      ms = ((X86-RET :RIP 401000
                     :IMM-RML16-ERROR (:NON-CANONICAL-STACK-ADDRESS 800000000000)))
      fault = NIL  rip = 401000  rsp = 7FFFFFFFFFF8
    pop rax (58):
      ms = NIL
      fault = ((X86-POP-GENERAL-REGISTER :RIP 401000
                                         :SS 0
                                         :POP (:NON-CANONICAL-STACK-ADDRESS 800000000000)))
      rip = 401000  rsp = 7FFFFFFFFFF8  rax = 1111

The controls at RSP = 0x7FFFFFFFFFF0 complete: `ret` reaches rip 402000, and `pop` loads rax = 402000. On hardware, both instructions at RSP = 0x7FFFFFFFFFF8 should complete with RSP = 0x800000000000. This follows from the SDM and from the `ret imm16` measurement above, not from a direct run: Linux never maps that page, so the exact state can't be built in user space.

A side note: `ret` (C3) reports this as `:imm-rml16-error` (`subroutine.lisp`), though C3 has no imm16. The label seems to be shared with `ret imm16`.

**Suggested change:** in 64-bit mode, let `add-to-*sp` compute the new RSP modulo 2^64 without the canonicality check, and let the stack access through it raise #SS(0) when the address is not canonical. I have not checked how the model's memory functions currently report a non-canonical stack address. This needs review for the 32-bit segment-limit branch, which this report does not cover, and for the proofs that use the `add-to-*sp` error flag.

Found while proving a refinement between an x86-64 semantics in Lean ([Kraken](https://github.com/AeneasVerif/kraken)) and x86isa. Kraken leaves RSP unchecked, as the hardware does, and the two disagreed on this step.

</details>

<details>
<summary>ACL2 script</summary>

```lisp
<<PASTE issues/acl2-runs/caseB.lsp>>
```

</details>

<details>
<summary>rsp_noncanonical.c</summary>

```c
<<PASTE issues/1-noncanonical-control-transfer/drafts/rsp_noncanonical.c>>
```

</details>
