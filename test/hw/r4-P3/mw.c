/* Hardware values for the stage-P3 memory witness (KrakenRefinement/Manual/WitnessMem.lean):
   xmm1 = 0x00112233445566778899AABBCCDDEEFF, xmm11 = 0xB5C0FBCFE9B5DBA5428A2F9871374491,
   16 aligned data bytes 01 02 .. 10; then
     pshufb xmm1, [rsi]; sha256msg1 xmm11, [rsi]; vmovq [rsi], xmm1
   Prints xmm1, xmm11 (high:low hex) and the 16 data bytes afterwards.
   Build: cc -O0 -o mw mw.c && ./mw */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
int main(void) {
  static uint8_t data[16] __attribute__((aligned(16)));
  for (int i = 0; i < 16; i++) data[i] = (uint8_t)(i + 1);
  uint64_t x1[2] = {0x8899AABBCCDDEEFFull, 0x0011223344556677ull};
  uint64_t x11[2] = {0x428A2F9871374491ull, 0xB5C0FBCFE9B5DBA5ull};
  uint64_t o1[2], o11[2];
  __asm__ volatile(
      "movdqu (%[a]), %%xmm1\n\t"
      "movdqu (%[b]), %%xmm11\n\t"
      "pshufb (%[d]), %%xmm1\n\t"
      "sha256msg1 (%[d]), %%xmm11\n\t"
      "vmovq %%xmm1, (%[d])\n\t"
      "movdqu %%xmm1, (%[c])\n\t"
      "movdqu %%xmm11, (%[e])\n\t"
      :
      : [a] "r"(x1), [b] "r"(x11), [c] "r"(o1), [d] "r"(data), [e] "r"(o11)
      : "xmm1", "xmm11", "memory");
  printf("xmm1  = %016llx%016llx\n", (unsigned long long)o1[1], (unsigned long long)o1[0]);
  printf("xmm11 = %016llx%016llx\n", (unsigned long long)o11[1], (unsigned long long)o11[0]);
  printf("data  =");
  for (int i = 0; i < 16; i++) printf(" %02x", data[i]);
  printf("\n");
  return 0;
}
