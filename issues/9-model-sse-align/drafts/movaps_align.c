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
