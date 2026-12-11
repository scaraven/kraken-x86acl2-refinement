Intel's SDM requires the CPU to fault on vector intructions with #UD whenever the OS/kernel does not set CR4.OSXSAVE and XCR0 correctly. However, x86isa never reads CR4.OSXSAVE or XCR0 when running vector instructions and so incorrectly completes them even when these flags are not set, for example early in boot before the OS has enabled them, or under an OS that deliberately leaves AVX disabled in order to emulate it. Ordinary user programs under Linux always run with the flags set.

Note that this quite an edge case, it's quite rare to run any vector instructions without these flags set, and I did not reproduce the fault locally, but the SDM is quite clear on this.  

See the AI-generated report below.

<details>
<summary>generated report</summary>

**Where:** `books/projects/x86isa/machine/dispatch-macros.lisp` (read at acl2 `7b6e9d0703`), `chk-exc-fn`. For non-GPR exception types it checks CR0.TS (#NM), CR4.OSFXSR, CR0.EM, LOCK and the CPUID feature flags. It reads neither `(cr4Bits->osxsave (cr4))` nor the XCR0 control register (`*xcr0*`, layout `xcr0Bits` in `utils/structures.lisp`).

There is also a `:vex` decode context, used by the macro `chk-exc-vex`. It adds the #UD checks for 66/F2/F3/REX prefixes and for the processor mode, but neither macro has a caller: every VEX and EVEX entry in `inst-listing.lisp` uses `chk-exc`, which is the `:legacy` context. (The prefix checks are done in `vex-decode-and-execute`, so that part has no visible effect. A legacy prefix before `C5` gives `:ud` there.) The only reads of CR4.OSXSAVE in the model are in the XSAVE-family entries of `inst-listing.lisp`.

**What the SDM says:** Vol. 2A §2.5 lists, in every VEX exception class table (Types 1–8, 11 and 12), "Invalid Opcode, #UD — VEX prefix: If XCR0[2:1] ≠ '11b'. If CR4.OSXSAVE[bit 18]=0." Table 2-21 (Type 4) is an example. The EVEX classes (§2.7, E1–E12NP) list "#UD If CR4.OSXSAVE[bit 18]=0" plus the state requirement of Table 2-39, which for EVEX is XCR0[7:0] = 111xx111b. Vol. 1 §14.11 says operating systems rely on this: "If an operating system wishes to emulate AVX instructions, set XCR0[2:1] to zero. This will cause AVX instructions to #UD." The VEX-encoded GPR instructions (BMI1/BMI2, Type 13) have no such condition. For those, x86isa is right.

**Suggested fix:** in `chk-exc-fn`, when the instruction is VEX- or EVEX-encoded and its type is not `:type-vex-gpr`/`:type-13`, return `:ud` if CR4.OSXSAVE = 0 or XCR0 lacks the required bits: [2:1] for VEX, and [7:5] and [2:1] for EVEX. The simplest route may be to make the VEX/EVEX entries use `chk-exc-vex`/`chk-exc-evex` and put the check in those contexts.

**The model** (acl2 `7b6e9d0703`, `projects/x86isa/tools/execution/top`; `init-x86-state-64`, app-view, CR4 = 0x600, so OSFXSR and OSXMMEXCPT are set and OSXSAVE = 0; XCR0 = 0; then `(x86-run 1 x86)`; script at the end):

    E1 vmovdqu xmm0, xmm1        (C5 FA 6F C1):  ms = NIL  fault = NIL  rip = 401004
    E2 vpaddd xmm0, xmm1, xmm2   (C5 F1 FE C2):  ms = NIL  fault = NIL  rip = 401004
    E3 control: movdqu xmm0, xmm1 (F3 0F 6F C1, legacy SSE):  ms = NIL  fault = NIL  rip = 401004

The processor raises #UD for E1 and E2 in this state, and completes E3.

**Wider evidence:** in a Lean translation of x86isa, eight VEX vector forms (moves, `vpaddd`, `vzeroupper`) complete with CR4.OSXSAVE = 0, and with XCR0 = 0, 0x3 or 0x7. Each run reaches the same state as with OSXSAVE = 1 and XCR0 = 0x2E7. Five BMI1/BMI2 forms also complete, which is correct for them.

Found while proving a refinement between an x86-64 semantics in Lean ([Kraken](https://github.com/AeneasVerif/kraken)) and x86isa. We pin the Linux values (CR4.OSXSAVE = 1, XCR0 = 0x2E7), where the check would pass, so no result depends on it. A model used for kernel code or for other XCR0 configurations would.

</details>

<details>
<summary>ACL2 script</summary>

Run with `(ld "caseE.lsp")` in a `saved_acl2` built from acl2 `7b6e9d0703` with `projects/x86isa/tools/execution/top` certified.

```lisp
; VEX instructions with CR4.OSXSAVE = 0 and XCR0 = 0 do not raise #UD (cases E1-E3).
(include-book "projects/x86isa/tools/execution/top" :dir :system :ttags :all)
(in-package "X86ISA")
(set-inhibit-output-lst '(proof-tree prove event summary))

(defun read-bytes (addr n x86)
  (declare (xargs :mode :program :stobjs x86))
  (if (zp n) nil
    (cons (memi (logand addr #xFFFFFFFFFFFF) x86) (read-bytes (1+ addr) (1- n) x86))))

(defun code-alist (addr code)
  (declare (xargs :mode :program))
  (if (endp code) nil (cons (cons addr (car code)) (code-alist (1+ addr) (cdr code)))))

(defun show (label addrs x86)
  (declare (xargs :mode :program :stobjs x86))
  (if (endp addrs) nil
    (prog2$ (cw "  ~s0 mem[~x1] = ~x2~%" label (car addrs) (memi (logand (car addrs) #xFFFFFFFFFFFF) x86))
            (show label (cdr addrs) x86))))

(defun run-case (name code gprs cr4 mem watch x86)
  (declare (xargs :mode :program :stobjs x86))
  (b* ((start #x401000)
       ((mv flg x86)
        (init-x86-state-64 nil start gprs (acons #.*cr4* cr4 nil)
                           nil nil nil nil nil 2
                           (append (code-alist start code) mem) x86))
       (- (cw "~%==== ~s0 ====~%" name))
       (- (cw "init flg = ~x0  app-view = ~x1  64-bit-modep = ~x2  cr4 = ~x3~%"
              flg (app-view x86) (64-bit-modep x86) (ctri #.*cr4* x86)))
       (- (show "before" watch x86))
       (x86 (x86-run 1 x86))
       (- (cw "after : ms = ~x0~%" (ms x86)))
       (- (cw "after : fault = ~x0~%" (fault x86)))
       (- (cw "after : rip = ~x0  CF = ~x1~%" (rip x86) (flgi :cf x86)))
       (- (show "after " watch x86)))
    x86))

(set-print-base 16 state)

; E1: vmovdqu xmm0, xmm1 (C5 FA 6F C1) with CR4 = 0x600 (OSFXSR, OSXMMEXCPT; OSXSAVE = 0) and XCR0 = 0.
(run-case "E1 vmovdqu xmm0, xmm1 with CR4.OSXSAVE = 0, XCR0 = 0"
          '(#xC5 #xFA #x6F #xC1) (acons #.*rsp* #x7FFFFFFF0000 nil) #x600 nil nil x86)
; E2: vpaddd xmm0, xmm1, xmm2 (C5 F1 FE C2), same state.
(run-case "E2 vpaddd xmm0, xmm1, xmm2 with CR4.OSXSAVE = 0, XCR0 = 0"
          '(#xC5 #xF1 #xFE #xC2) (acons #.*rsp* #x7FFFFFFF0000 nil) #x600 nil nil x86)
; E3: control, a legacy SSE movdqu xmm0, xmm1 (F3 0F 6F C1) in the same state completes on the CPU too.
(run-case "E3 control: legacy movdqu xmm0, xmm1 (no VEX), same state"
          '(#xF3 #x0F #x6F #xC1) (acons #.*rsp* #x7FFFFFFF0000 nil) #x600 nil nil x86)
```

</details>

