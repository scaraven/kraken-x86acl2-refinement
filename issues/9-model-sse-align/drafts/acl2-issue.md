**Title:** x86isa: misaligned `movaps`/`movapd`/`movdqa` (and legacy-SSE `paddd`, `pshufd`) memory operands complete instead of raising #GP(0)

The x86isa project only checks alignment of `movaps`/`movapd`/`movdqa` (and legacy-SSE `paddd`, `pshufd`) memory operands when #AC checking is enabled, and proceeds with no fault when #AC is off. However, the Intel SDM requires these instructions to raise #GP(0) on a misaligned memory operand, regardless of the alignment-checking flags.

**Evidence:** This bug was found when comparing the semantics of the x86isa project against the [Kraken x86 specifications](https://github.com/AeneasVerif/kraken) and was confirmed with a concrete example on an AMD EPYC 9254 processor running the Linux 7.0 kernel, and by running the ACL2 model.

**Disclosure:** I found this with Claude Code (Claude Opus 5.5), which read the source, wrote the reproducer and drafted the remaining text. I reviewed it and reran the reproducers, but corrections are welcome. I couldn't find a CONTRIBUTING.md on the repository, so I'm happy to take feedback on changes. 

See the AI-generated report below.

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
```

</details>

<details>
<summary>movaps_align.c</summary>

```c
/* movaps/movdqa with a misaligned memory operand, Linux x86-64 user mode.
   Build: cc -O0 -o movaps_align movaps_align.c */
#include <signal.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdint.h>

static sigjmp_buf env;
static volatile int sig, code;
static void h(int s, siginfo_t *si, void *u) { (void)u; sig = s; code = si->si_code; siglongjmp(env, 1); }

static _Alignas(64) unsigned char buf[64];

#define CASE(name, insn, off) do {                                         \
    unsigned char *p = buf + (off); sig = 0;                               \
    if (!sigsetjmp(env, 1)) {                                              \
      __asm__ volatile(insn : : "r"(p) : "xmm0", "memory");               \
      printf("%-28s offset %2d: completed\n", name, off);                  \
    } else                                                                 \
      printf("%-28s offset %2d: signal %d si_code %d%s\n", name, off, sig, \
             code, code == 128 ? " (SI_KERNEL: #GP)" : "");                \
  } while (0)

int main(void) {
  struct sigaction sa = {0};
  sa.sa_sigaction = h; sa.sa_flags = SA_SIGINFO;
  sigaction(SIGSEGV, &sa, 0); sigaction(SIGBUS, &sa, 0);
  for (int i = 0; i < 64; i++) buf[i] = i;
  int offs[] = {0, 1, 4, 8};
  for (int k = 0; k < 4; k++) {
    CASE("movaps (%r), %xmm0 [0F 28]", "movaps (%0), %%xmm0", offs[k]);
    CASE("movaps %xmm0, (%r) [0F 29]", "movaps %%xmm0, (%0)", offs[k]);
    CASE("movdqa (%r), %xmm0 [66 0F 6F]", "movdqa (%0), %%xmm0", offs[k]);
  }
  return 0;
}
```

</details>
