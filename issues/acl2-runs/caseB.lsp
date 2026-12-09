; Case B: ret / pop whose post-increment RSP becomes non-canonical
(include-book "projects/x86isa/tools/execution/top" :dir :system :ttags :all)
(in-package "X86ISA")
(set-inhibit-output-lst '(proof-tree prove event summary))

(defun qword-bytes (addr val n)
  (declare (xargs :mode :program))
  (if (zp n) nil
    (cons (cons addr (logand val #xFF))
          (qword-bytes (1+ addr) (ash val -8) (1- n)))))

(defun run-case (name code rsp-val x86)
  (declare (xargs :mode :program :stobjs x86))
  (b* ((start #x401000)
       (code-mem (pairlis$ (list start (+ 1 start) (+ 2 start) (+ 3 start))
                           (append code (make-list (- 4 (len code)) :initial-element #x90))))
       ;; the 8 bytes at RSP hold the canonical return address #x402000
       (stack-mem (qword-bytes rsp-val #x402000 8))
       ((mv flg x86)
        (init-x86-state-64 nil start
                           (acons #.*rsp* rsp-val (acons #.*rax* #x1111 nil))
                           nil nil nil nil nil nil
                           2
                           (append code-mem stack-mem)
                           x86))
       (- (cw "~%==== ~s0 ====~%" name))
       (- (cw "init flg = ~x0  app-view = ~x1  64-bit-modep = ~x2~%" flg (app-view x86) (64-bit-modep x86)))
       (- (cw "before: rip = ~x0  rsp = ~x1  rax = ~x2~%" (rip x86) (rgfi #.*rsp* x86) (rgfi #.*rax* x86)))
       (x86 (x86-run 1 x86))
       (- (cw "after : ms = ~x0~%" (ms x86)))
       (- (cw "after : fault = ~x0~%" (fault x86)))
       (- (cw "after : rip = ~x0  rsp = ~x1  rax = ~x2~%" (rip x86) (rgfi #.*rsp* x86) (rgfi #.*rax* x86))))
    x86))

(set-print-base 16 state)
(run-case "B1 ret (C3), rsp=0x7FFFFFFFFFF8 -> new rsp 0x800000000000 (non-canonical)" '(#xC3) #x7FFFFFFFFFF8 x86)
(run-case "B2 pop rax (58), rsp=0x7FFFFFFFFFF8 -> new rsp 0x800000000000 (non-canonical)" '(#x58) #x7FFFFFFFFFF8 x86)
(run-case "B3 ret (C3), rsp=0x7FFFFFFFFFF0 control -> new rsp 0x7FFFFFFFFFF8" '(#xC3) #x7FFFFFFFFFF0 x86)
(run-case "B4 pop rax (58), rsp=0x7FFFFFFFFFF0 control" '(#x58) #x7FFFFFFFFFF0 x86)
