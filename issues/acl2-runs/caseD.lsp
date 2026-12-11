; addr32 bt*/btc [m], r: the bit-string address is not wrapped at 2^32 (cases D1-D4).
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

; D1: addr32 btc dword [eax], ecx (67 0F BB 08), eax = 0x10, ecx = -0x100 (bit offset -256 = byte -32).
; The CPU computes the address in 32 bits: 0x10 - 0x20 = 0xFFFFFFF0.
(run-case "D1 addr32 btc dword [eax], ecx; eax = 0x10, ecx = -0x100 (wraps down)"
          '(#x67 #x0F #xBB #x08)
          (acons #.*rax* #x10 (acons #.*rcx* #xFFFFFF00 (acons #.*rsp* #x7FFFFFFF0000 nil)))
          #x600 nil '(#xFFFFFFF0 #xFFFFFFFFFFFFFFF0) x86)
; D2: addr32 btc dword [eax], ecx, eax = 0xFFFFFFF0, ecx = 0x80100 (byte +0x10020).
; The CPU's address is (0xFFFFFFF0 + 0x10020) mod 2^32 = 0x10010.
(run-case "D2 addr32 btc dword [eax], ecx; eax = 0xFFFFFFF0, ecx = 0x80100 (wraps up)"
          '(#x67 #x0F #xBB #x08)
          (acons #.*rax* #xFFFFFFF0 (acons #.*rcx* #x80100 (acons #.*rsp* #x7FFFFFFF0000 nil)))
          #x600 nil '(#x10010 #x100010010) x86)
; D3: control without a wrap: eax = 0x10000, ecx = 8 -> bit 0 of byte 0x10001.
(run-case "D3 control: addr32 btc dword [eax], ecx; eax = 0x10000, ecx = 8"
          '(#x67 #x0F #xBB #x08)
          (acons #.*rax* #x10000 (acons #.*rcx* 8 (acons #.*rsp* #x7FFFFFFF0000 nil)))
          #x600 nil '(#x10001) x86)

; D4 (memory is kept from D1, so "before" is already 1 here): the same as D1 for bts (67 0F AB 08): the set lands on the unwrapped byte too.
(run-case "D4 addr32 bts dword [eax], ecx; eax = 0x10, ecx = -0x100 (wraps down)"
          '(#x67 #x0F #xAB #x08)
          (acons #.*rax* #x10 (acons #.*rcx* #xFFFFFF00 (acons #.*rsp* #x7FFFFFFF0000 nil)))
          #x600 nil '(#xFFFFFFF0 #xFFFFFFFFFFFFFFF0) x86)
