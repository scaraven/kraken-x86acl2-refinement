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
