; bt*/btc [m], r access one byte (cases C1-C3).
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

; C1: btc [rdi], rcx (48 0F BB 0F), rdi = 2^47 - 1, rcx = 0. The bit is bit 0 of byte 0x7FFFFFFFFFFF.
; The 8-byte operand word starts at 0x7FFFFFFFFFFF and runs into the non-canonical 0x800000000000.
(run-case "C1 btc qword [rdi], rcx; rdi = 0x7FFFFFFFFFFF (word crosses the canonical boundary)"
          '(#x48 #x0F #xBB #x0F)
          (acons #.*rdi* #x7FFFFFFFFFFF (acons #.*rcx* 0 (acons #.*rsp* #x7FFFFFFF0000 nil)))
          #x600 nil '(#x7FFFFFFFFFFF) x86)
; C3: bt qword [rdi], rcx (48 0F A3 0F), the same address: a read-only access, also one byte.
(run-case "C3 bt qword [rdi], rcx; rdi = 0x7FFFFFFFFFFF"
          '(#x48 #x0F #xA3 #x0F)
          (acons #.*rdi* #x7FFFFFFFFFFF (acons #.*rcx* 0 (acons #.*rsp* #x7FFFFFFF0000 nil)))
          #x600 '((#x7FFFFFFFFFFF . 1)) '(#x7FFFFFFFFFFF) x86)
; C2: control, btc qword [rdi], rcx with the word inside canonical memory.
(run-case "C2 control: btc qword [rdi], rcx; rdi = 0x10000"
          '(#x48 #x0F #xBB #x0F)
          (acons #.*rdi* #x10000 (acons #.*rcx* 0 (acons #.*rsp* #x7FFFFFFF0000 nil)))
          #x600 nil '(#x10000) x86)
