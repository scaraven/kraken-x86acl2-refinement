/* Stage E13b: run legacy SSE memory-move encodings on this CPU (AVX-512F needed).
   Input lines (EmitMem.lean): name \t hexbytes \t off \t ... (later columns ignored).
   For each case: zmm0..zmm15 byte j of register k = k*53 + j*7 + 1; a 64-byte aligned buffer
   `buf` with byte j = j*13 + 5; rsi = buf + off, rdi = buf + off + 8, r12 = buf + off - 0x20,
   rcx = 2, r9 = r13 = buf + off, r8 = buf + off - 0x10, rdx = buf + off - 0x1000. The bytes run
   from an executable page inside a prologue/epilogue that sets rbp = r9 and rsp = r8 around them:
   push rbp; mov rbp, r9; xchg rsp, r8; <bytes>; xchg rsp, r8; pop rbp; ret. The SIGSEGV handler
   runs on an alternate stack, since rsp points into `buf` while the bytes run. Output: name, then
   `ok` with zmm0..zmm15 (64 bytes each) and the 64 buffer bytes, or `fault SIGSEGV code=<si_code>`
   when the instruction raised SIGSEGV (a #GP is delivered with si_code SI_KERNEL = 128). */
#define _GNU_SOURCE
#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

static unsigned char in[16][64] __attribute__((aligned(64)));
static unsigned char out[16][64] __attribute__((aligned(64)));
static unsigned char buf[64] __attribute__((aligned(64)));
static unsigned long gpr[8];
static sigjmp_buf env;
static volatile int code;

static void on_segv(int sig, siginfo_t *si, void *uc) {
  (void)sig; (void)uc;
  code = si->si_code;
  siglongjmp(env, 1);
}

static void run512(void *page) {
  __asm__ volatile(
    "vmovdqu64 0(%0), %%zmm0\n vmovdqu64 64(%0), %%zmm1\n vmovdqu64 128(%0), %%zmm2\n"
    "vmovdqu64 192(%0), %%zmm3\n vmovdqu64 256(%0), %%zmm4\n vmovdqu64 320(%0), %%zmm5\n"
    "vmovdqu64 384(%0), %%zmm6\n vmovdqu64 448(%0), %%zmm7\n vmovdqu64 512(%0), %%zmm8\n"
    "vmovdqu64 576(%0), %%zmm9\n vmovdqu64 640(%0), %%zmm10\n vmovdqu64 704(%0), %%zmm11\n"
    "vmovdqu64 768(%0), %%zmm12\n vmovdqu64 832(%0), %%zmm13\n vmovdqu64 896(%0), %%zmm14\n"
    "vmovdqu64 960(%0), %%zmm15\n"
    "mov 0(%3), %%rsi\n mov 8(%3), %%rdi\n mov 16(%3), %%r12\n mov 24(%3), %%rcx\n"
    "mov 32(%3), %%r13\n mov 40(%3), %%rdx\n mov 48(%3), %%r8\n mov 56(%3), %%r9\n"
    "call *%2\n"
    "vmovdqu64 %%zmm0, 0(%1)\n vmovdqu64 %%zmm1, 64(%1)\n vmovdqu64 %%zmm2, 128(%1)\n"
    "vmovdqu64 %%zmm3, 192(%1)\n vmovdqu64 %%zmm4, 256(%1)\n vmovdqu64 %%zmm5, 320(%1)\n"
    "vmovdqu64 %%zmm6, 384(%1)\n vmovdqu64 %%zmm7, 448(%1)\n vmovdqu64 %%zmm8, 512(%1)\n"
    "vmovdqu64 %%zmm9, 576(%1)\n vmovdqu64 %%zmm10, 640(%1)\n vmovdqu64 %%zmm11, 704(%1)\n"
    "vmovdqu64 %%zmm12, 768(%1)\n vmovdqu64 %%zmm13, 832(%1)\n vmovdqu64 %%zmm14, 896(%1)\n"
    "vmovdqu64 %%zmm15, 960(%1)\n vzeroupper\n"
    : : "r"(in), "r"(out), "r"(page), "r"(gpr)
    : "memory", "rsi", "rdi", "r12", "rcx", "r13", "rdx", "r8", "r9", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5",
      "xmm6", "xmm7", "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15");
}

int main(void) {
  if (!__builtin_cpu_supports("avx512f")) { fprintf(stderr, "needs AVX-512F\n"); return 1; }
  unsigned char *page = mmap(NULL, 4096, PROT_READ | PROT_WRITE | PROT_EXEC,
                             MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (page == MAP_FAILED) { perror("mmap"); return 1; }
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = on_segv;
  sa.sa_flags = SA_SIGINFO | SA_NODEFER | SA_ONSTACK;
  static char altstack[65536];
  stack_t ss = {.ss_sp = altstack, .ss_size = sizeof altstack, .ss_flags = 0};
  if (sigaltstack(&ss, NULL)) { perror("sigaltstack"); return 1; }
  sigaction(SIGSEGV, &sa, NULL);
  static char line[16384];
  while (fgets(line, sizeof line, stdin)) {
    char name[128], hex[64];
    int off;
    if (sscanf(line, "%127s %63s %d", name, hex, &off) != 3) continue;
    size_t n = strlen(hex) / 2;
    static const unsigned char pro[] = {0x55, 0x4c, 0x89, 0xcd, 0x4c, 0x87, 0xc4};
    static const unsigned char epi[] = {0x4c, 0x87, 0xc4, 0x5d, 0xc3};
    memcpy(page, pro, sizeof pro);
    for (size_t i = 0; i < n; i++) {
      unsigned v; sscanf(hex + 2 * i, "%2x", &v); page[sizeof pro + i] = v;
    }
    memcpy(page + sizeof pro + n, epi, sizeof epi);
    for (int k = 0; k < 16; k++)
      for (int j = 0; j < 64; j++) in[k][j] = (unsigned char)(k * 53 + j * 7 + 1);
    for (int j = 0; j < 64; j++) buf[j] = (unsigned char)(j * 13 + 5);
    unsigned long b = (unsigned long)buf + off;
    gpr[0] = b; gpr[1] = b + 8; gpr[2] = b - 0x20; gpr[3] = 2;
    gpr[4] = b; gpr[5] = b - 0x1000; gpr[6] = b - 0x10; gpr[7] = b;
    printf("%s", name);
    if (sigsetjmp(env, 1)) { printf(" fault SIGSEGV code=%d\n", code); continue; }
    run512(page);
    printf(" ok");
    for (int k = 0; k < 16; k++) {
      printf(" ");
      for (int j = 0; j < 64; j++) printf("%02x", out[k][j]);
    }
    printf(" ");
    for (int j = 0; j < 64; j++) printf("%02x", buf[j]);
    printf("\n");
  }
  return 0;
}
