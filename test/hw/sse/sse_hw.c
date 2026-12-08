/* Stage E10: run SSE register-move encodings on this CPU.
   Input lines (Emit.lean): name \t hexbytes \t dst \t src.
   For each case: zmm0..zmm15 (ymm0..ymm15 on a CPU without AVX-512F) get distinct byte patterns,
   the bytes run (followed by ret) from an executable page, and the 16 registers are read back.
   Output: name, then 16 hex strings of 64 bytes (32 without AVX-512F; zmm k, byte 0 first).
   Needs AVX (to set and read the bits above 128). Extra input columns are ignored. */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

static unsigned char in[16][64] __attribute__((aligned(64)));
static unsigned char out[16][64] __attribute__((aligned(64)));
static unsigned char in32[16][32] __attribute__((aligned(32)));
static unsigned char out32[16][32] __attribute__((aligned(32)));

static void run512(void *code) {
  __asm__ volatile(
    "vmovdqu64 0(%0), %%zmm0\n vmovdqu64 64(%0), %%zmm1\n vmovdqu64 128(%0), %%zmm2\n"
    "vmovdqu64 192(%0), %%zmm3\n vmovdqu64 256(%0), %%zmm4\n vmovdqu64 320(%0), %%zmm5\n"
    "vmovdqu64 384(%0), %%zmm6\n vmovdqu64 448(%0), %%zmm7\n vmovdqu64 512(%0), %%zmm8\n"
    "vmovdqu64 576(%0), %%zmm9\n vmovdqu64 640(%0), %%zmm10\n vmovdqu64 704(%0), %%zmm11\n"
    "vmovdqu64 768(%0), %%zmm12\n vmovdqu64 832(%0), %%zmm13\n vmovdqu64 896(%0), %%zmm14\n"
    "vmovdqu64 960(%0), %%zmm15\n"
    "call *%2\n"
    "vmovdqu64 %%zmm0, 0(%1)\n vmovdqu64 %%zmm1, 64(%1)\n vmovdqu64 %%zmm2, 128(%1)\n"
    "vmovdqu64 %%zmm3, 192(%1)\n vmovdqu64 %%zmm4, 256(%1)\n vmovdqu64 %%zmm5, 320(%1)\n"
    "vmovdqu64 %%zmm6, 384(%1)\n vmovdqu64 %%zmm7, 448(%1)\n vmovdqu64 %%zmm8, 512(%1)\n"
    "vmovdqu64 %%zmm9, 576(%1)\n vmovdqu64 %%zmm10, 640(%1)\n vmovdqu64 %%zmm11, 704(%1)\n"
    "vmovdqu64 %%zmm12, 768(%1)\n vmovdqu64 %%zmm13, 832(%1)\n vmovdqu64 %%zmm14, 896(%1)\n"
    "vmovdqu64 %%zmm15, 960(%1)\n vzeroupper\n"
    : : "r"(in), "r"(out), "r"(code)
    : "memory", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8",
      "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15");
}

static void run256(void *code) {
  __asm__ volatile(
    "vmovdqu 0(%0), %%ymm0\n vmovdqu 32(%0), %%ymm1\n vmovdqu 64(%0), %%ymm2\n"
    "vmovdqu 96(%0), %%ymm3\n vmovdqu 128(%0), %%ymm4\n vmovdqu 160(%0), %%ymm5\n"
    "vmovdqu 192(%0), %%ymm6\n vmovdqu 224(%0), %%ymm7\n vmovdqu 256(%0), %%ymm8\n"
    "vmovdqu 288(%0), %%ymm9\n vmovdqu 320(%0), %%ymm10\n vmovdqu 352(%0), %%ymm11\n"
    "vmovdqu 384(%0), %%ymm12\n vmovdqu 416(%0), %%ymm13\n vmovdqu 448(%0), %%ymm14\n"
    "vmovdqu 480(%0), %%ymm15\n"
    "call *%2\n"
    "vmovdqu %%ymm0, 0(%1)\n vmovdqu %%ymm1, 32(%1)\n vmovdqu %%ymm2, 64(%1)\n"
    "vmovdqu %%ymm3, 96(%1)\n vmovdqu %%ymm4, 128(%1)\n vmovdqu %%ymm5, 160(%1)\n"
    "vmovdqu %%ymm6, 192(%1)\n vmovdqu %%ymm7, 224(%1)\n vmovdqu %%ymm8, 256(%1)\n"
    "vmovdqu %%ymm9, 288(%1)\n vmovdqu %%ymm10, 320(%1)\n vmovdqu %%ymm11, 352(%1)\n"
    "vmovdqu %%ymm12, 384(%1)\n vmovdqu %%ymm13, 416(%1)\n vmovdqu %%ymm14, 448(%1)\n"
    "vmovdqu %%ymm15, 480(%1)\n vzeroupper\n"
    : : "r"(in32), "r"(out32), "r"(code)
    : "memory", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8",
      "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15");
}

int main(void) {
  unsigned char *page = mmap(NULL, 4096, PROT_READ | PROT_WRITE | PROT_EXEC,
                             MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (page == MAP_FAILED) { perror("mmap"); return 1; }
  int w = __builtin_cpu_supports("avx512f") ? 64 : 32;
  static char line[8192];
  while (fgets(line, sizeof line, stdin)) {
    char name[128], hex[64];
    int d, s;
    if (sscanf(line, "%127s %63s %d %d", name, hex, &d, &s) != 4) continue;
    size_t n = strlen(hex) / 2;
    for (size_t i = 0; i < n; i++) { unsigned v; sscanf(hex + 2 * i, "%2x", &v); page[i] = v; }
    page[n] = 0xc3;
    for (int k = 0; k < 16; k++)
      for (int j = 0; j < 64; j++) {
        in[k][j] = (unsigned char)(k * 53 + j * 7 + 1);
        if (j < 32) in32[k][j] = in[k][j];
      }
    if (w == 64) run512(page); else run256(page);
    printf("%s", name);
    for (int k = 0; k < 16; k++) {
      printf(" ");
      for (int j = 0; j < w; j++) printf("%02x", w == 64 ? out[k][j] : out32[k][j]);
    }
    printf("\n");
  }
  return 0;
}
