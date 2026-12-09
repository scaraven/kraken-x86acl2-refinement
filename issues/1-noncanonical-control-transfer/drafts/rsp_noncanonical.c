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
