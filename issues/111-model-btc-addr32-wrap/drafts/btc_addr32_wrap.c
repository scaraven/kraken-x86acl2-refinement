// addr32 bt/bts/btr/btc dword [eax], ecx in 64-bit mode: the CPU wraps the
// bit-string address (base + offset DIV 8) at 2^32. Build: gcc -O1 -o btc_addr32_wrap btc_addr32_wrap.c
#define _GNU_SOURCE
#include <stdio.h>
#include <stdint.h>
#include <signal.h>
#include <setjmp.h>
#include <sys/mman.h>
static sigjmp_buf jb; static volatile void *fault_addr;
static void on_segv(int s, siginfo_t *si, void *u) { (void)s; (void)u; fault_addr = si->si_addr; siglongjmp(jb, 1); }
static void *map_at(uintptr_t a) {
  void *p = mmap((void *)a, 0x1000, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
  if (p != (void *)a) { perror("mmap"); return 0; }
  return p;
}
#define RUN(name, insn, eax, ecx, cpu_byte, acl2_byte) do { \
  volatile uint8_t *b_ = (volatile uint8_t *)(uintptr_t)(cpu_byte); *b_ = 0x01; uint8_t before_ = *b_; \
  unsigned char cf_ = 9; \
  if (sigsetjmp(jb, 1) == 0) { \
    __asm__ volatile(insn "\n\tsetc %0" : "=r"(cf_) : "a"((uint64_t)(eax)), "c"((uint64_t)(ecx)) : "memory", "cc"); \
    printf("%-46s completed, CF=%u, byte at 0x%lx: %02x -> %02x (x86isa uses byte 0x%lx)\n", \
           name, cf_, (unsigned long)(cpu_byte), before_, *b_, (unsigned long)(acl2_byte)); \
  } else printf("%-46s SIGSEGV at %p\n", name, fault_addr); } while (0)
int main(void) {
  struct sigaction sa = {0}; sa.sa_sigaction = on_segv; sa.sa_flags = SA_SIGINFO; sigaction(SIGSEGV, &sa, 0);
  if (!map_at(0xfffff000) || !map_at(0x10000)) return 1;
  // The selected byte is preset to 0x01 (bit 0 set), so CF = 1 shows which byte the CPU read.
  // eax = 0x10, ecx = -0x100: bit offset -256 -> byte offset -32; 0x10 - 0x20 = 0xFFFFFFF0 (mod 2^32).
  RUN("btc wrap down eax=0x10 ecx=-0x100 [67 0F BB 08]", ".byte 0x67,0x0f,0xbb,0x08", 0x10, 0xffffff00u, 0xfffffff0, 0xfffffffffffffff0ul);
  RUN("bt  wrap down                     [67 0F A3 08]", ".byte 0x67,0x0f,0xa3,0x08", 0x10, 0xffffff00u, 0xfffffff0, 0xfffffffffffffff0ul);
  RUN("bts wrap down                     [67 0F AB 08]", ".byte 0x67,0x0f,0xab,0x08", 0x10, 0xffffff00u, 0xfffffff0, 0xfffffffffffffff0ul);
  RUN("btr wrap down                     [67 0F B3 08]", ".byte 0x67,0x0f,0xb3,0x08", 0x10, 0xffffff00u, 0xfffffff0, 0xfffffffffffffff0ul);
  // eax = 0xFFFFFFF0, ecx = 0x80100: byte offset 0x10020; (0xFFFFFFF0 + 0x10020) mod 2^32 = 0x10010.
  RUN("btc wrap up eax=0xfffffff0 ecx=0x80100",          ".byte 0x67,0x0f,0xbb,0x08", 0xfffffff0u, 0x80100, 0x10010, 0x100010010ul);
  // control: no wrap.
  RUN("btc control eax=0x10000 ecx=8",                   ".byte 0x67,0x0f,0xbb,0x08", 0x10000, 8, 0x10001, 0x10001);
  return 0;
}
