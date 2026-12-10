/* Stage U2: the eight VEX instructions of dProg (KrakenRefinement/Manual/Witness.lean) on this CPU.
   The instruction bytes are dBytes, verbatim; start values are dZmms0 / dRegs0 (every other
   register zero). Prints each destination's 512 bits (r11, r10: 64 bits), the literals of dPost. */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
typedef struct { uint64_t q[8]; } v512;
static void pr(const char *n, v512 v) {
  printf("%s 0x", n);
  for (int i = 7; i >= 0; i--) printf("%016llx", (unsigned long long)v.q[i]);
  printf("\n");
}
int main(void) {
  v512 in[16] __attribute__((aligned(64))), out[16] __attribute__((aligned(64)));
  memset(in, 0, sizeof in); memset(out, 0, sizeof out);
  int ones[] = {1, 12, 2, 3, 10, 5, 6};
  for (int k = 0; k < 7; k++) for (int i = 0; i < 8; i++) in[ones[k]].q[i] = ~0ull;
  in[9].q[0] = 0x1234567887654321ull; in[9].q[1] = 0x80000001FFFFFFFFull;
  in[9].q[2] = 0xDEADBEEFDEADBEEFull; in[9].q[3] = 0xDEADBEEFDEADBEEFull;
  in[4].q[0] = 0x0123456789ABCDEFull; in[4].q[1] = 0xFFFFFFFFFFFFFFFFull;
  uint64_t r9 = 0xFFFFFFFF87654321ull, r10 = ~0ull, res[2] = {0, 0};
  __asm__ volatile(
    "vmovdqu64 0(%1),%%zmm0\n vmovdqu64 64(%1),%%zmm1\n vmovdqu64 128(%1),%%zmm2\n"
    "vmovdqu64 192(%1),%%zmm3\n vmovdqu64 256(%1),%%zmm4\n vmovdqu64 320(%1),%%zmm5\n"
    "vmovdqu64 384(%1),%%zmm6\n vmovdqu64 576(%1),%%zmm9\n vmovdqu64 640(%1),%%zmm10\n"
    "vmovdqu64 768(%1),%%zmm12\n"
    "mov %3, %%r9\n mov %4, %%r10\n"
    ".byte 0xC4,0xC1,0x71,0x72,0xD1,0x03\n"   /* vpsrld xmm1, xmm9, 3 */
    ".byte 0xC5,0x9D,0x72,0xD2,0x28\n"        /* vpsrld ymm12, ymm2, 40 */
    ".byte 0xC5,0x79,0xD6,0xCB\n"             /* vmovq xmm3, xmm9 (66 D6) */
    ".byte 0xC5,0x7A,0x7E,0xD4\n"             /* vmovq xmm10, xmm4 (F3 7E) */
    ".byte 0xC4,0xC1,0x79,0x6E,0xE9\n"        /* vmovd xmm5, r9d */
    ".byte 0xC4,0xC1,0xF9,0x7E,0xCB\n"        /* vmovq r11, xmm1 */
    ".byte 0xC4,0xC1,0xF9,0x6E,0xF1\n"        /* vmovq xmm6, r9 */
    ".byte 0xC4,0xC1,0x79,0x7E,0xCA\n"        /* vmovd r10d, xmm1 */
    "mov %%r11, 0(%0)\n mov %%r10, 8(%0)\n"
    "vmovdqu64 %%zmm1,64(%2)\n vmovdqu64 %%zmm12,768(%2)\n vmovdqu64 %%zmm3,192(%2)\n"
    "vmovdqu64 %%zmm10,640(%2)\n vmovdqu64 %%zmm5,320(%2)\n vmovdqu64 %%zmm6,384(%2)\n"
    : : "r"(res), "r"(in), "r"(out), "r"(r9), "r"(r10)
    : "memory", "r9", "r10", "r11", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6",
      "xmm9", "xmm10", "xmm12");
  pr("zmm1", out[1]); pr("zmm12", out[12]); pr("zmm3", out[3]); pr("zmm10", out[10]);
  pr("zmm5", out[5]); printf("r11 0x%016llx\n", (unsigned long long)res[0]);
  pr("zmm6", out[6]); printf("r10 0x%016llx\n", (unsigned long long)res[1]);
  return 0;
}
