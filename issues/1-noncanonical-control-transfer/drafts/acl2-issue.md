**Title:** x86isa: `ret`/`pop` that leave RSP non-canonical stop the model (`ret`: model error, `pop`: #SS), but hardware completes them and faults only on the next stack access

Currently, x86isa checks that RSP is canonical when the new RSP is computed (in `add-to-*sp`), rather than when the stack is next accessed. On hardware, RSP can become non-canonical without a fault; the first stack access through it then raises #SS(0). This is consistent with the SDM's RET and POP pseudocode.

There are two nuanced bugs/inconsistencies in x86isa:
- `ret` stops with a model error when the resulting RSP is non-canonical, this is overly strict and so makes the x86isa specification incomplete.
- `pop` raises an #SS(0) which is incorrect as pop does not read memory at a non-canonical address.

**Disclosure:** I found this with Claude Code (Claude Opus 5.5), which read the source, wrote the reproducer and drafted the remaining text. I reviewed it and reran the reproducers, but corrections are welcome. I couldn't find a CONTRIBUTING.md on the repository, so I'm happy to take feedback on changes.

Please see the AI generated report below.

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
```

</details>

<details>
<summary>rsp_noncanonical.c</summary>

```c
/* `ret $0x2000` that leaves RSP non-canonical, then a push through it.
   Linux x86-64 user mode. Build: cc -O0 -no-pie -o rsp_noncanonical rsp_noncanonical.c
   The page just below the canonical boundary is mapped: 2^56 on a 5-level (LA57)
   host, 2^47 on a 4-level host. RSP starts 4112 bytes below the boundary, so the
   ret pops a mapped, canonical return address and leaves RSP = boundary + 0xff8. */
#define _GNU_SOURCE
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/mman.h>
#include <ucontext.h>

extern uint64_t do_retimm(uint64_t rsp), do_retimm_push(uint64_t rsp);
uint64_t saved_rsp, observed_rsp;
__asm__(".text\n"
        "do_retimm:\n"
        "  mov %rsp, saved_rsp(%rip)\n  lea 1f(%rip), %rax\n"
        "  mov %rdi, %rsp\n  mov %rax, (%rsp)\n  ret $0x2000\n"
        "1: mov %rsp, observed_rsp(%rip)\n  mov saved_rsp(%rip), %rsp\n"
        "  mov observed_rsp(%rip), %rax\n  ret\n"
        "do_retimm_push:\n"
        "  mov %rsp, saved_rsp(%rip)\n  lea 1f(%rip), %rax\n"
        "  mov %rdi, %rsp\n  mov %rax, (%rsp)\n  ret $0x2000\n"
        "1: mov %rsp, observed_rsp(%rip)\n  push %rax\n"
        "  mov saved_rsp(%rip), %rsp\n  ret\n");

static sigjmp_buf env;
static volatile long trap, sig;
static void h(int s, siginfo_t *si, void *u) {
  (void)si; sig = s; trap = ((ucontext_t *)u)->uc_mcontext.gregs[REG_TRAPNO];
  siglongjmp(env, 1);
}

int main(void) {
  static char altstack[65536];
  stack_t ss = {.ss_sp = altstack, .ss_size = sizeof altstack};
  sigaltstack(&ss, 0);
  struct sigaction sa = {0};
  sa.sa_sigaction = h; sa.sa_flags = SA_SIGINFO | SA_ONSTACK;
  sigaction(SIGSEGV, &sa, 0); sigaction(SIGBUS, &sa, 0);

  uint64_t tops[] = {1ULL << 56, 1ULL << 47}, top = 0;
  for (int i = 0; i < 2 && !top; i++) {
    void *p = mmap((void *)(tops[i] - 8192), 4096, PROT_READ | PROT_WRITE,
                   MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
    if (p == (void *)(tops[i] - 8192)) top = tops[i];
  }
  if (!top) { puts("could not map the page below the boundary"); return 1; }
  uint64_t rsp0 = top - 4112;
  printf("boundary 2^%d, RSP before = %#lx\n", top == 1ULL << 56 ? 56 : 47, rsp0);

  if (!sigsetjmp(env, 1))
    printf("ret $0x2000:            no fault, RSP after = %#lx\n", do_retimm(rsp0));
  else
    printf("ret $0x2000:            signal %ld trap %ld\n", sig, trap);
  if (!sigsetjmp(env, 1)) {
    do_retimm_push(rsp0);
    puts("then push through RSP: no fault");
  } else
    printf("then push through RSP: signal %ld trap %ld%s, RSP = %#lx\n", sig, trap,
           trap == 12 ? " (#SS)" : "", observed_rsp);
  return 0;
}
```

</details>
