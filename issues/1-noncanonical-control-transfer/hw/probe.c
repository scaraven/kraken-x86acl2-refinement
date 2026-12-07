/* Native hardware probe for issue I-1: what does the CPU do on a near
 * control transfer to a non-canonical target, and when RSP becomes
 * non-canonical without a stack access?
 *
 * Build: gcc -O0 -no-pie probe.c -o probe     Run: ./probe
 *
 * Each case runs a tiny asm stub. A fault arrives as a signal on an alternate
 * stack; the handler records si_signo, si_code, REG_TRAPNO, REG_ERR, REG_RIP and
 * REG_RSP and siglongjmps back. Trap numbers: 13 = #GP, 12 = #SS, 14 = #PF.
 * The canonical width depends on paging: on a 5-level (LA57) host 2^47 is
 * canonical and 2^56 is not; on a 4-level host both are non-canonical.
 */
#define _GNU_SOURCE
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <ucontext.h>

extern void do_jmp(uint64_t), do_call(uint64_t), do_ret(uint64_t);
extern uint64_t do_retimm(uint64_t newrsp), do_retimm_push(uint64_t newrsp);
extern char jmp_insn[], call_insn[], ret_insn[], retimm_insn[], retimm_after[],
    push_insn[];
uint64_t saved_rsp, observed_rsp, call_entry_rsp;

__asm__(
    ".text\n"
    ".globl do_jmp\n do_jmp:\n"
    ".globl jmp_insn\n jmp_insn: jmp *%rdi\n"
    ".globl do_call\n do_call:\n"
    "  mov %rsp, call_entry_rsp(%rip)\n"
    ".globl call_insn\n call_insn: call *%rdi\n"
    "  ret\n"
    ".globl do_ret\n do_ret:\n"
    "  push %rdi\n"
    ".globl ret_insn\n ret_insn: ret\n"
    /* ret $0x2000 with RSP = rdi: pops a canonical, mapped return address,
       then sets RSP := RSP + 8 + 0x2000 with no further stack access. */
    ".globl do_retimm\n do_retimm:\n"
    "  mov %rsp, saved_rsp(%rip)\n"
    "  lea retimm_after(%rip), %rax\n"
    "  mov %rdi, %rsp\n"
    "  mov %rax, (%rsp)\n"
    ".globl retimm_insn\n retimm_insn: ret $0x2000\n"
    ".globl retimm_after\n retimm_after:\n"
    "  mov %rsp, observed_rsp(%rip)\n"
    "  mov saved_rsp(%rip), %rsp\n"
    "  mov observed_rsp(%rip), %rax\n"
    "  ret\n"
    /* Same, then a push through the (possibly non-canonical) RSP. */
    ".globl do_retimm_push\n do_retimm_push:\n"
    "  mov %rsp, saved_rsp(%rip)\n"
    "  lea 1f(%rip), %rax\n"
    "  mov %rdi, %rsp\n"
    "  mov %rax, (%rsp)\n"
    "  ret $0x2000\n"
    "1: mov %rsp, observed_rsp(%rip)\n"
    ".globl push_insn\n push_insn: push %rax\n"
    "  mov saved_rsp(%rip), %rsp\n"
    "  mov observed_rsp(%rip), %rax\n"
    "  ret\n");

static sigjmp_buf jb;
static volatile struct {
  int fired, signo, code;
  long trapno, err;
  uint64_t rip, rsp, addr;
} rec;

static void handler(int sig, siginfo_t *si, void *uc_) {
  ucontext_t *uc = uc_;
  rec.fired = 1;
  rec.signo = sig;
  rec.code = si->si_code;
  rec.addr = (uint64_t)si->si_addr;
  rec.trapno = uc->uc_mcontext.gregs[REG_TRAPNO];
  rec.err = uc->uc_mcontext.gregs[REG_ERR];
  rec.rip = uc->uc_mcontext.gregs[REG_RIP];
  rec.rsp = uc->uc_mcontext.gregs[REG_RSP];
  siglongjmp(jb, 1);
}

static const char *where(uint64_t rip, uint64_t target) {
  if (rip == (uint64_t)jmp_insn) return "at the jmp";
  if (rip == (uint64_t)call_insn) return "at the call";
  if (rip == (uint64_t)ret_insn) return "at the ret";
  if (rip == (uint64_t)retimm_insn) return "at the ret imm16";
  if (rip == (uint64_t)push_insn) return "at the push";
  if (rip == target) return "at the target";
  return "elsewhere";
}

static const char *trapname(long t) {
  switch (t) {
  case 12: return "#SS";
  case 13: return "#GP";
  case 14: return "#PF";
  default: return "?";
  }
}

typedef void (*stub)(uint64_t);

static void run(const char *name, stub f, uint64_t arg, uint64_t target) {
  memset((void *)&rec, 0, sizeof rec);
  if (sigsetjmp(jb, 1) == 0) {
    f(arg);
    printf("%-44s no fault\n", name);
    return;
  }
  printf("%-44s %s(sig %d) trap %ld %s err %ld rip %#lx (%s) rsp %#lx",
         name, rec.signo == SIGSEGV ? "SIGSEGV" : rec.signo == SIGBUS ? "SIGBUS" : "SIG",
         rec.signo, rec.trapno, trapname(rec.trapno), rec.err, rec.rip,
         where(rec.rip, target), rec.rsp);
  if (f == do_call)
    printf(" [call pushed: %s]", rec.rsp == call_entry_rsp - 8 ? "yes" : rec.rsp == call_entry_rsp ? "no" : "?");
  printf("\n");
}

int main(void) {
  stack_t ss = {.ss_sp = malloc(1 << 16), .ss_size = 1 << 16};
  sigaltstack(&ss, 0);
  struct sigaction sa = {.sa_sigaction = handler, .sa_flags = SA_SIGINFO | SA_ONSTACK};
  sigaction(SIGSEGV, &sa, 0);
  sigaction(SIGBUS, &sa, 0);

  void *hi = mmap((void *)0x100000000000000ULL, 4096, PROT_READ,
                  MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  int la57 = (uint64_t)hi > 0x800000000000ULL;
  printf("paging: %s\n", la57 ? "5-level (57-bit canonical)" : "4-level (48-bit canonical)");

  const uint64_t NC57 = 0x0100000000000000ULL; /* non-canonical at 48 and 57 bits */
  const uint64_t NC48 = 0x0000800000000000ULL; /* non-canonical at 48 bits only */
  const uint64_t UNM = 0x1000ULL;              /* canonical, unmapped */

  run("jmp *%rdi  -> 2^56 (non-canonical)", do_jmp, NC57, NC57);
  run("call *%rdi -> 2^56 (non-canonical)", do_call, NC57, NC57);
  run("ret        -> 2^56 (non-canonical)", do_ret, NC57, NC57);
  run("jmp *%rdi  -> 2^47 (non-canon. at 48 only)", do_jmp, NC48, NC48);
  run("ret        -> 2^47 (non-canon. at 48 only)", do_ret, NC48, NC48);
  run("jmp *%rdi  -> 0x1000 (canonical, unmapped)", do_jmp, UNM, UNM);
  run("call *%rdi -> 0x1000 (canonical, unmapped)", do_call, UNM, UNM);
  run("ret        -> 0x1000 (canonical, unmapped)", do_ret, UNM, UNM);

  /* RSP case: map the highest user page so RSP + 8 + 0x2000 crosses the
     canonical boundary (2^56 on LA57, 2^47 on 4-level). */
  uint64_t top = la57 ? (1ULL << 56) : (1ULL << 47);
  uint64_t page = top - 2 * 4096;
  void *p = mmap((void *)page, 4096, PROT_READ | PROT_WRITE,
                 MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
  if (p != (void *)page) {
    printf("could not map %#lx for the RSP case: %p\n", page, p);
    return 0;
  }
  uint64_t rsp0 = top - 4096 - 16; /* inside the mapped page */
  memset((void *)&rec, 0, sizeof rec);
  if (sigsetjmp(jb, 1) == 0) {
    uint64_t r = do_retimm(rsp0);
    printf("%-44s no fault; RSP after = %#lx (%s)\n", "ret $0x2000 leaving RSP past the boundary", r,
           r >= top ? "NON-CANONICAL" : "canonical");
  } else
    printf("%-44s trap %ld %s rip %#lx (%s)\n", "ret $0x2000 leaving RSP past the boundary", rec.trapno,
           trapname(rec.trapno), rec.rip, where(rec.rip, 0));
  memset((void *)&rec, 0, sizeof rec);
  if (sigsetjmp(jb, 1) == 0) {
    do_retimm_push(rsp0);
    printf("%-44s no fault\n", "  ... then push through that RSP");
  } else
    printf("%-44s %s trap %ld %s err %ld rip %#lx (%s) rsp %#lx\n", "  ... then push through that RSP",
           rec.signo == SIGBUS ? "SIGBUS" : "SIGSEGV", rec.trapno, trapname(rec.trapno), rec.err,
           rec.rip, where(rec.rip, 0), rec.rsp);
  return 0;
}
