/* Native check (no ptrace, no runner): accesses at address size 32 (67 prefix) whose bytes run
   past 2^32. Maps the pages 0xfffff000 and 0x100000000 and, for k = 1..64, runs one access at
   effective address 2^32 - k (in %eax) and prints `ok` or the fault address (SIGSEGV si_addr).
   Kraken (Semantics.lean, MachineData.load/store/loadAvx/storeAvx) accesses the bytes
   [EA, EA + size) of the zero-extended 32-bit EA linearly, so it completes on every row.
   Build: gcc -O1 -mavx512f -o a32wrap a32wrap.c && ./a32wrap */
#define _GNU_SOURCE
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>

static sigjmp_buf env;
static volatile uint64_t faddr;
static void h(int s, siginfo_t *si, void *u) { (void)s; (void)u; faddr = (uint64_t)si->si_addr; siglongjmp(env, 1); }

#define OP(name, insn) static void name(uint32_t ea) { __asm__ volatile(insn :: "a"(ea) : "memory", "rcx"); }
OP(st64, "addr32 vmovdqu32 %%zmm0, (%%eax)")
OP(ld64, "addr32 vmovdqu32 (%%eax), %%zmm1")
OP(st64u, "addr32 vmovups %%zmm0, (%%eax)")
OP(st32, "addr32 vmovdqu32 %%ymm0, (%%eax)")
OP(ld32, "addr32 vmovdqu32 (%%eax), %%ymm1")
OP(st16, "addr32 vmovdqu32 %%xmm0, (%%eax)")
OP(st8g, "addr32 movq %%rcx, (%%eax)")
OP(ld8g, "addr32 movq (%%eax), %%rcx")
OP(st32v, "addr32 vmovdqu %%ymm0, (%%eax)")

struct op { const char *name; void (*f)(uint32_t); int size; };

int main(void) {
  if (mmap((void *)0xfffff000UL, 0x2000, PROT_READ | PROT_WRITE,
           MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0) != (void *)0xfffff000UL) {
    perror("mmap"); return 1;
  }
  struct sigaction sa; memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = h; sa.sa_flags = SA_SIGINFO | SA_NODEFER;
  sigaction(SIGSEGV, &sa, 0); sigaction(SIGBUS, &sa, 0);
  struct op ops[] = {{"vmovdqu32 zmm store", st64, 64}, {"vmovdqu32 zmm load", ld64, 64},
                     {"vmovups zmm store", st64u, 64}, {"vmovdqu32 ymm store", st32, 32},
                     {"vmovdqu32 ymm load", ld32, 32}, {"vmovdqu ymm store (VEX)", st32v, 32},
                     {"vmovdqu32 xmm store", st16, 16},
                     {"movq store", st8g, 8}, {"movq load", ld8g, 8}};
  for (unsigned i = 0; i < sizeof ops / sizeof *ops; i++) {
    printf("%-26s", ops[i].name);
    int faults = 0;
    for (int k = 1; k <= 64; k++) {
      if (k >= ops[i].size + 1) break;
      uint32_t ea = (uint32_t)(0x100000000ULL - k);
      if (sigsetjmp(env, 1)) { printf(" k=%d:fault@%#lx", k, (unsigned long)faddr); faults++; continue; }
      ops[i].f(ea);
    }
    printf("%s\n", faults ? "" : " all ok (no wrap)");
  }
  return 0;
}
