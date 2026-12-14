/* Hardware values for the stage-P3 pass-3 EVEX memory witness
   (KrakenRefinement/Manual/WitnessEvexMemI.lean):
   zmm1 = ones(511:128) : 0x00112233445566778899AABBCCDDEEFF,
   zmm2 = ones(511:128) : 0xDEADBEEFCAFEBABE0BADF00D12345678,
   zmm3 = ones(511:128) : 0x11111111111111111111111111111111, zmm17 = all ones,
   16 aligned data bytes 01 02 .. 10 at rsi; then, as the bytes `imBytes` of the witness
   (the encoder's default bytes and GNU as's, ModRM.mod = 00)
     vpternlogd xmm1, xmm2, [rsi], 0x96; vprord xmm17, [rsi], 8; vpsrld xmm3, [rsi], 4
   Prints zmm1, zmm17, zmm3 (512 bits each, high to low hex).
   Build: cc -O0 -mavx512f -o iw iw.c && ./iw */
#include <stdio.h>
#include <stdint.h>
static void show(const char *n, const uint64_t *o) {
  printf("%s =", n);
  for (int i = 7; i >= 0; i--) printf(" %016llx", (unsigned long long)o[i]);
  printf("\n");
}
int main(void) {
  static uint8_t data[16] __attribute__((aligned(16)));
  for (int i = 0; i < 16; i++) data[i] = (uint8_t)(i + 1);
  uint64_t x1[2] = {0x8899AABBCCDDEEFFull, 0x0011223344556677ull};
  uint64_t x2[2] = {0x0BADF00D12345678ull, 0xDEADBEEFCAFEBABEull};
  uint64_t x3[2] = {0x1111111111111111ull, 0x1111111111111111ull};
  uint64_t o1[8], o17[8], o3[8];
  __asm__ volatile(
      "vpternlogd $0xff, %%zmm1, %%zmm1, %%zmm1\n\t"
      "vpternlogd $0xff, %%zmm2, %%zmm2, %%zmm2\n\t"
      "vpternlogd $0xff, %%zmm3, %%zmm3, %%zmm3\n\t"
      "vpternlogd $0xff, %%zmm17, %%zmm17, %%zmm17\n\t"
      "movdqu (%[a]), %%xmm1\n\t"
      "movdqu (%[b]), %%xmm2\n\t"
      "movdqu (%[c]), %%xmm3\n\t"
      ".byte 0x62, 0xf3, 0x6d, 0x08, 0x25, 0x0e, 0x96\n\t" /* vpternlogd $0x96, (%%rsi), %%xmm2, %%xmm1 */
      ".byte 0x62, 0xf1, 0x75, 0x00, 0x72, 0x06, 0x08\n\t" /* vprord $8, (%%rsi), %%xmm17 */
      ".byte 0x62, 0xf1, 0x65, 0x08, 0x72, 0x16, 0x04\n\t" /* vpsrld $4, (%%rsi), %%xmm3 */
      "vmovdqu64 %%zmm1, (%[o1])\n\t"
      "vmovdqu64 %%zmm17, (%[o17])\n\t"
      "vmovdqu64 %%zmm3, (%[o3])\n\t"
      :
      : [a] "r"(x1), [b] "r"(x2), [c] "r"(x3), [d] "S"(data), [o1] "r"(o1), [o17] "r"(o17),
        [o3] "r"(o3)
      : "xmm1", "xmm2", "xmm3", "xmm17", "memory");
  show("zmm1 ", o1);
  show("zmm17", o17);
  show("zmm3 ", o3);
  return 0;
}
