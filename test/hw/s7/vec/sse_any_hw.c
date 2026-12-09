/* Stage S7 (pass 2): run the vector/VEX memory cases of EmitVec.lean on this CPU (AVX-512F and
   BMI2 needed), with the code at 0x401000 and the 64-byte buffer at 0x10000, both mapped there
   (MAP_FIXED_NOREPLACE), so rip-relative and absolute displacements mean what they mean for
   Kraken and the model. Input lines: name \t hexbytes \t off \t ... (later columns ignored).
   Start state (as EmitVec.lean's `start`): zmm k byte j = k*53 + j*7 + 1; buffer byte j =
   j*13 + 5; b = 0x10000 + off; rsi = b, rdi = b + 8, r12 = b - 0x20, rcx = 2, r13 = b,
   rdx = b - 0x1000, r8 = b - 0x10, r9 = b. The bytes are followed by `ret` and called.
   Output: name, then `ok`, zmm0..zmm15 (64 bytes each), the 64 buffer bytes, rsi rdi r12 rcx
   r13 rdx r8 r9 (16 hex digits), or `fault SIGSEGV code=<si_code>` (#GP: si_code 128). */
#define _GNU_SOURCE
#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

#ifndef MAP_FIXED_NOREPLACE
#define MAP_FIXED_NOREPLACE 0x100000
#endif

static unsigned char in[16][64] __attribute__((aligned(64)));
static unsigned char out[16][64] __attribute__((aligned(64)));
static unsigned long gpr[8], gout[8];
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
    "mov %%rsi, 0(%4)\n mov %%rdi, 8(%4)\n mov %%r12, 16(%4)\n mov %%rcx, 24(%4)\n"
    "mov %%r13, 32(%4)\n mov %%rdx, 40(%4)\n mov %%r8, 48(%4)\n mov %%r9, 56(%4)\n"
    "vmovdqu64 %%zmm0, 0(%1)\n vmovdqu64 %%zmm1, 64(%1)\n vmovdqu64 %%zmm2, 128(%1)\n"
    "vmovdqu64 %%zmm3, 192(%1)\n vmovdqu64 %%zmm4, 256(%1)\n vmovdqu64 %%zmm5, 320(%1)\n"
    "vmovdqu64 %%zmm6, 384(%1)\n vmovdqu64 %%zmm7, 448(%1)\n vmovdqu64 %%zmm8, 512(%1)\n"
    "vmovdqu64 %%zmm9, 576(%1)\n vmovdqu64 %%zmm10, 640(%1)\n vmovdqu64 %%zmm11, 704(%1)\n"
    "vmovdqu64 %%zmm12, 768(%1)\n vmovdqu64 %%zmm13, 832(%1)\n vmovdqu64 %%zmm14, 896(%1)\n"
    "vmovdqu64 %%zmm15, 960(%1)\n vzeroupper\n"
    : : "r"(in), "r"(out), "r"(page), "r"(gpr), "r"(gout)
    : "memory", "rsi", "rdi", "r12", "rcx", "r13", "rdx", "r8", "r9", "xmm0", "xmm1", "xmm2",
      "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13",
      "xmm14", "xmm15");
}

int main(void) {
  if (!__builtin_cpu_supports("avx512f") || !__builtin_cpu_supports("bmi2")) {
    fprintf(stderr, "needs AVX-512F and BMI2\n"); return 1;
  }
  unsigned char *page = mmap((void *)0x401000, 4096, PROT_READ | PROT_WRITE | PROT_EXEC,
                             MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
  unsigned char *buf = mmap((void *)0x10000, 4096, PROT_READ | PROT_WRITE,
                            MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
  if (page != (void *)0x401000 || buf != (void *)0x10000) { perror("mmap fixed"); return 1; }
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = on_segv;
  sa.sa_flags = SA_SIGINFO | SA_NODEFER;
  sigaction(SIGSEGV, &sa, NULL);
  static char line[16384];
  while (fgets(line, sizeof line, stdin)) {
    char name[128], hex[64];
    int off;
    if (sscanf(line, "%127s %63s %d", name, hex, &off) != 3) continue;
    size_t n = strlen(hex) / 2;
    for (size_t i = 0; i < n; i++) {
      unsigned v; sscanf(hex + 2 * i, "%2x", &v); page[i] = v;
    }
    page[n] = 0xc3;
    for (int k = 0; k < 16; k++)
      for (int j = 0; j < 64; j++) in[k][j] = (unsigned char)(k * 53 + j * 7 + 1);
    for (int j = 0; j < 64; j++) buf[j] = (unsigned char)(j * 13 + 5);
    unsigned long b = 0x10000UL + off;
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
    for (int k = 0; k < 8; k++) printf(" %016lx", gout[k]);
    printf("\n");
  }
  return 0;
}
