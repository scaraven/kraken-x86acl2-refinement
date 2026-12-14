/* Hardware values for the stage-P3 pass-2 EVEX memory witness
   (KrakenRefinement/Manual/WitnessEvexMem.lean):
   zmm17 = all ones, xmm1 = 0x00112233445566778899AABBCCDDEEFF,
   16 aligned data bytes 01 02 .. 10; then
     vmovdqu32 xmm17, [rsi]; vmovdqa32 [rsi], xmm1, as the bytes `emBytes` of the witness
     (the encoder's default bytes and GNU as's, ModRM.mod = 00), with data in rsi
   Prints zmm17 (512 bits, high to low hex) and the 16 data bytes afterwards.
   Build: cc -O0 -mavx512f -o ew ew.c && ./ew */
#include <stdio.h>
#include <stdint.h>
int main(void) {
  static uint8_t data[16] __attribute__((aligned(16)));
  for (int i = 0; i < 16; i++) data[i] = (uint8_t)(i + 1);
  uint64_t x1[2] = {0x8899AABBCCDDEEFFull, 0x0011223344556677ull};
  uint64_t o17[8];
  __asm__ volatile(
      "vpternlogd $0xff, %%zmm17, %%zmm17, %%zmm17\n\t"
      "movdqu (%[a]), %%xmm1\n\t"
      ".byte 0x62, 0xe1, 0x7e, 0x08, 0x6f, 0x0e\n\t" /* vmovdqu32 (%%rsi), %%xmm17 */
      ".byte 0x62, 0xf1, 0x7d, 0x08, 0x7f, 0x0e\n\t" /* vmovdqa32 %%xmm1, (%%rsi) */
      "vmovdqu64 %%zmm17, (%[o])\n\t"
      :
      : [a] "r"(x1), [d] "S"(data), [o] "r"(o17)
      : "xmm1", "xmm17", "memory");
  printf("zmm17 =");
  for (int i = 7; i >= 0; i--) printf(" %016llx", (unsigned long long)o17[i]);
  printf("\ndata  =");
  for (int i = 0; i < 16; i++) printf(" %02x", data[i]);
  printf("\n");
  return 0;
}
