**Title:** x86isa: VEX (and EVEX) vector instructions do not raise #UD when CR4.OSXSAVE = 0 or XCR0 does not enable the register state

The SDM requires #UD for every VEX-encoded vector instruction when CR4.OSXSAVE = 0 or XCR0[2:1] ≠ 11b. EVEX instructions also need the AVX-512 state bits in XCR0. x86isa's exception check reads neither CR4.OSXSAVE nor XCR0, so these instructions run in states where the processor raises #UD.

**Evidence:** found while comparing x86isa with the [Kraken x86 semantics](https://github.com/AeneasVerif/kraken). Confirmed by reading the source and by running the ACL2 model at acl2 `7b6e9d0703`. It cannot be shown on hardware from user space, because a user process cannot clear CR4.OSXSAVE or XCR0 bits.

**Disclosure:** <<your own sentence on what you checked yourself>> I found this with Claude Code (Claude Opus 5.5), which read the source, ran the model and drafted the rest of the text. I reviewed it and reran the ACL2 script. Corrections are welcome.

See the AI-generated report below.

<details>
<summary>generated report</summary>

**Where:** `books/projects/x86isa/machine/dispatch-macros.lisp` (read at acl2 `7b6e9d0703`), `chk-exc-fn`. For non-GPR exception types it checks CR0.TS (#NM), CR4.OSFXSR, CR0.EM, LOCK and the CPUID feature flags. It reads neither `(cr4Bits->osxsave (cr4))` nor the XCR0 control register (`*xcr0*`, layout `xcr0Bits` in `utils/structures.lisp`).

There is also a `:vex` decode context, used by the macro `chk-exc-vex`. It adds the #UD checks for 66/F2/F3/REX prefixes and for the processor mode, but neither macro has a caller: every VEX and EVEX entry in `inst-listing.lisp` uses `chk-exc`, which is the `:legacy` context. (The prefix checks are done in `vex-decode-and-execute`, so that part has no visible effect. A legacy prefix before `C5` gives `:ud` there.) The only reads of CR4.OSXSAVE in the model are in the XSAVE-family entries of `inst-listing.lisp`.

**What the SDM says:** Vol. 2A §2.5 lists, in every VEX exception class table (Types 1–8, 11 and 12), "Invalid Opcode, #UD — VEX prefix: If XCR0[2:1] ≠ '11b'. If CR4.OSXSAVE[bit 18]=0." Table 2-21 (Type 4) is an example. The EVEX classes (§2.7, E1–E12NP) list "#UD If CR4.OSXSAVE[bit 18]=0" plus the state requirement of Table 2-39, which for EVEX is XCR0[7:0] = 111xx111b. Vol. 1 §14.11 says operating systems rely on this: "If an operating system wishes to emulate AVX instructions, set XCR0[2:1] to zero. This will cause AVX instructions to #UD." The VEX-encoded GPR instructions (BMI1/BMI2, Type 13) have no such condition. For those, x86isa is right.

**Suggested fix:** in `chk-exc-fn`, when the instruction is VEX- or EVEX-encoded and its type is not `:type-vex-gpr`/`:type-13`, return `:ud` if CR4.OSXSAVE = 0 or XCR0 lacks the required bits: [2:1] for VEX, and [7:5] and [2:1] for EVEX. The simplest route may be to make the VEX/EVEX entries use `chk-exc-vex`/`chk-exc-evex` and put the check in those contexts.

**The model** (acl2 `7b6e9d0703`, `projects/x86isa/tools/execution/top`; `init-x86-state-64`, app-view, CR4 = 0x600, so OSFXSR and OSXMMEXCPT are set and OSXSAVE = 0; XCR0 = 0; then `(x86-run 1 x86)`; script attached):

    E1 vmovdqu xmm0, xmm1        (C5 FA 6F C1):  ms = NIL  fault = NIL  rip = 401004
    E2 vpaddd xmm0, xmm1, xmm2   (C5 F1 FE C2):  ms = NIL  fault = NIL  rip = 401004
    E3 control: movdqu xmm0, xmm1 (F3 0F 6F C1, legacy SSE):  ms = NIL  fault = NIL  rip = 401004

The processor raises #UD for E1 and E2 in this state, and completes E3.

**Wider evidence:** in a Lean translation of x86isa, eight VEX vector forms (moves, `vpaddd`, `vzeroupper`) complete with CR4.OSXSAVE = 0, and with XCR0 = 0, 0x3 or 0x7. Each run reaches the same state as with OSXSAVE = 1 and XCR0 = 0x2E7. Five BMI1/BMI2 forms also complete, which is correct for them.

Found while proving a refinement between an x86-64 semantics in Lean ([Kraken](https://github.com/AeneasVerif/kraken)) and x86isa. We pin the Linux values (CR4.OSXSAVE = 1, XCR0 = 0x2E7), where the check would pass, so no result depends on it. A model used for kernel code or for other XCR0 configurations would.

</details>

<details>
<summary>ACL2 script</summary>

See `issues/acl2-runs/caseC.lsp`, cases E1–E3; output in `caseC.out`. <<paste the script here before posting>>

</details>
