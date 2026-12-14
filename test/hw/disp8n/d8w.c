/* Hardware values for the disp8*N witness (KrakenRefinement/Manual/WitnessDisp8N.lean):
   zmm3 = ones(511:128) : 0x11111111111111111111111111111111, zmm17 = all ones,
   16 aligned data bytes 01 02 .. 10 at D, rsi = D + 16, rdi = D - 16; then the encoder's bytes
   (`.byte`, ModRM.mod = 01, the displacement byte scaled by N = 16):
     62 e1 7e 08 6f 4e ff      vmovdqu32 xmm17, [rsi - 16]   (disp8 = -1)
     62 f1 65 08 72 47 01 08   vprord xmm3, [rdi + 16], 8    (disp8 = +1)
     62 f1 7d 08 7f 5f 01      vmovdqa32 [rdi + 16], xmm3    (disp8 = +1)
   Prints zmm17, zmm3 (512 bits each, high to low hex) and the 16 data bytes after the store.
   Build: cc -O0 -mavx512f -o d8w d8w.c && ./d8w */
#include <stdio.h>
#include <stdint.h>
static void show(const char *n, const uint64_t *o) {
  printf("%s =", n);
  for (int i = 7; i >= 0; i--) printf(" %016llx", (unsigned long long)o[i]);
  printf("\n");
}
int main(void) {
  static uint8_t buf[48] __attribute__((aligned(16)));
  uint8_t *data = buf + 16;
  for (int i = 0; i < 16; i++) data[i] = (uint8_t)(i + 1);
  uint64_t x3[2] = {0x1111111111111111ull, 0x1111111111111111ull};
  uint64_t o3[8], o17[8];
  __asm__ volatile(
      "vpternlogd $0xff, %%zmm3, %%zmm3, %%zmm3\n\t"
      "vpternlogd $0xff, %%zmm17, %%zmm17, %%zmm17\n\t"
      "movdqu (%[c]), %%xmm3\n\t"
      ".byte 0x62, 0xe1, 0x7e, 0x08, 0x6f, 0x4e, 0xff\n\t"
      ".byte 0x62, 0xf1, 0x65, 0x08, 0x72, 0x47, 0x01, 0x08\n\t"
      ".byte 0x62, 0xf1, 0x7d, 0x08, 0x7f, 0x5f, 0x01\n\t"
      "vmovdqu64 %%zmm17, (%[o17])\n\t"
      "vmovdqu64 %%zmm3, (%[o3])\n\t"
      :
      : [c] "r"(x3), "S"(data + 16), "D"(data - 16), [o17] "r"(o17), [o3] "r"(o3)
      : "xmm3", "xmm17", "memory");
  show("zmm17", o17);
  show("zmm3 ", o3);
  printf("data  =");
  for (int i = 0; i < 16; i++) printf(" %02x", data[i]);
  printf("\n");
  return 0;
}
