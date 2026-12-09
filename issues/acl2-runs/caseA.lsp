; Case A: movaps/movdqa alignment (#GP on misaligned 16-byte operand)
(include-book "projects/x86isa/tools/execution/top" :dir :system :ttags :all)
(in-package "X86ISA")
(set-inhibit-output-lst '(proof-tree prove event summary))

(defun mem-pattern (base n i)
  ;; bytes at base..base+n-1 = #x11, #x22, ... (i+1)*#x11 mod 256
  (declare (xargs :mode :program))
  (if (zp n) nil
    (cons (cons base (mod (* (1+ i) #x11) 256))
          (mem-pattern (1+ base) (1- n) (1+ i)))))

(defun read-bytes (addr n x86)
  (declare (xargs :mode :program :stobjs x86))
  (if (zp n) nil
    (cons (memi addr x86) (read-bytes (1+ addr) (1- n) x86))))

(defun run-case (name code rax-val x86)
  (declare (xargs :mode :program :stobjs x86))
  (b* ((start #x401000)
       (code-mem (pairlis$ (list start (+ 1 start) (+ 2 start) (+ 3 start) (+ 4 start))
                           (append code (make-list (- 5 (len code)) :initial-element #x90))))
       ;; data region #x10000..#x1002F: pattern at #x10000.., i.e. covers both aligned and misaligned
       (data-mem (mem-pattern #x10000 48 0))
       ((mv flg x86)
        (init-x86-state-64 nil start
                           (acons #.*rax* rax-val (acons #.*rsp* #x7FFFFFFF0000 nil))
                           ;; CR4.OSFXSR (bit 9) and CR4.OSXMMEXCPT (bit 10) = 1, as Linux sets them;
                           ;; without OSFXSR the model (correctly) raises #UD for SSE.
                           (acons #.*cr4* #x600 nil)
                           nil nil nil nil nil
                           2
                           (append code-mem data-mem)
                           x86))
       (x86 (!xmmi-size 16 0 #xDEADBEEFDEADBEEFDEADBEEFDEADBEEF x86))
       (- (cw "~%==== ~s0 ====~%" name))
       (- (cw "init flg = ~x0  app-view = ~x1  64-bit-modep = ~x2~%" flg (app-view x86) (64-bit-modep x86)))
       (- (cw "cr0 = ~x0  cr4 = ~x1  rflags = ~x2  (CR0.AM bit18 = ~x3, RFLAGS.AC bit18 = ~x4)~%"
              (ctri #.*cr0* x86) (ctri #.*cr4* x86) (rflags x86)
              (logbit 18 (ctri #.*cr0* x86)) (logbit 18 (rflags x86))))
       (- (cw "before: rip = ~x0  rax = ~x1  xmm0 = ~x2~%" (rip x86) (rgfi #.*rax* x86) (xmmi-size 16 0 x86)))
       (- (cw "before: mem[rax..rax+15] = ~x0~%" (read-bytes rax-val 16 x86)))
       (x86 (x86-run 1 x86))
       (- (cw "after : ms = ~x0~%" (ms x86)))
       (- (cw "after : fault = ~x0~%" (fault x86)))
       (- (cw "after : rip = ~x0  rax = ~x1~%" (rip x86) (rgfi #.*rax* x86)))
       (- (cw "after : xmm0 = ~x0~%" (xmmi-size 16 0 x86)))
       (- (cw "after : mem[rax..rax+15] = ~x0~%" (read-bytes rax-val 16 x86))))
    x86))

(set-print-base 16 state)
(run-case "A1 movaps xmm0,[rax] (0F 28 00), rax=0x10001 MISALIGNED" '(#x0F #x28 #x00) #x10001 x86)
(run-case "A2 movaps xmm0,[rax] (0F 28 00), rax=0x10000 ALIGNED control" '(#x0F #x28 #x00) #x10000 x86)
(run-case "A3 movaps [rax],xmm0 (0F 29 00), rax=0x10001 MISALIGNED store" '(#x0F #x29 #x00) #x10001 x86)
(run-case "A4 movaps [rax],xmm0 (0F 29 00), rax=0x10000 ALIGNED store control" '(#x0F #x29 #x00) #x10000 x86)
(run-case "A5 movdqa xmm0,[rax] (66 0F 6F 00), rax=0x10001 MISALIGNED" '(#x66 #x0F #x6F #x00) #x10001 x86)
(run-case "A6 movdqa xmm0,[rax] (66 0F 6F 00), rax=0x10000 ALIGNED control" '(#x66 #x0F #x6F #x00) #x10000 x86)
