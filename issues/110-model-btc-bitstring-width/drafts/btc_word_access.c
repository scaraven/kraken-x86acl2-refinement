// btc [rdi], rcx (0F BB /r) with the bit in the last byte of a mapped page:
// the CPU accesses the whole operand word and faults on the unmapped next page.
// Build: gcc -O1 -o btc_word_access btc_word_access.c
#define _GNU_SOURCE
#include <stdio.h>
#include <stdint.h>
#include <signal.h>
#include <setjmp.h>
#include <sys/mman.h>
static sigjmp_buf jb; static volatile void *fault_addr;
static void on_segv(int s, siginfo_t *si, void *u) { (void)s; (void)u; fault_addr = si->si_addr; siglongjmp(jb, 1); }
#define CASE(name, insn, ptr, off) do { \
  volatile uint8_t *b_ = (volatile uint8_t *)(ptr); uint8_t before_ = *b_; \
  if (sigsetjmp(jb, 1) == 0) { \
    __asm__ volatile(insn :: "D"(ptr), "c"((uint64_t)(off)) : "memory", "cc"); \
    printf("%-36s rdi=%p: completed, byte %02x -> %02x\n", name, (void *)(ptr), before_, *b_); \
  } else printf("%-36s rdi=%p: SIGSEGV at %p\n", name, (void *)(ptr), fault_addr); } while (0)
int main(void) {
  struct sigaction sa = {0}; sa.sa_sigaction = on_segv; sa.sa_flags = SA_SIGINFO; sigaction(SIGSEGV, &sa, 0);
  uint8_t *p = mmap(0, 0x2000, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (p == MAP_FAILED) { perror("mmap"); return 1; }
  munmap(p + 0x1000, 0x1000);              // the page after p is unmapped
  uint8_t *last = p + 0xfff;                // bit 0 of this byte is the selected bit (offset 0)
  CASE("btcw %cx,(%rdi)  [66 0F BB 0F]",  ".byte 0x66,0x0f,0xbb,0x0f", last, 0);
  CASE("btcl %ecx,(%rdi) [0F BB 0F]",     ".byte 0x0f,0xbb,0x0f", last, 0);
  CASE("btcq %rcx,(%rdi) [48 0F BB 0F]",  ".byte 0x48,0x0f,0xbb,0x0f", last, 0);
  CASE("btq  %rcx,(%rdi) [48 0F A3 0F]",  ".byte 0x48,0x0f,0xa3,0x0f", last, 0);
  CASE("btsq %rcx,(%rdi) [48 0F AB 0F]",  ".byte 0x48,0x0f,0xab,0x0f", last, 0);
  CASE("btrq %rcx,(%rdi) [48 0F B3 0F]",  ".byte 0x48,0x0f,0xb3,0x0f", last, 0);
  CASE("control: btcq, word inside page", ".byte 0x48,0x0f,0xbb,0x0f", p + 0xff8, 0);
  return 0;
}
