/* Stage U2: CPU values for the EVEX witness (KrakenRefinement/Manual/WitnessEvex.lean). */
#include <stdio.h>
#include <stdint.h>
static uint8_t in[32][64] __attribute__((aligned(64)));
static uint8_t out[32][64] __attribute__((aligned(64)));
static void pr(int r){ printf("zmm%d 0x", r); for(int j=63;j>=0;j--) printf("%02x", out[r][j]); printf("\n"); }
int main(){
  for(int r=0;r<32;r++) for(int j=0;j<64;j++) in[r][j]=(uint8_t)(r*37 + j*11 + 0x5A + (j*j*r)%251);
#define L(n) "vmovdqu64 " #n "*64(%0), %%zmm" #n "\n"
#define S(n) "vmovdqu64 %%zmm" #n ", " #n "*64(%1)\n"
  __asm__ volatile(
    L(2) L(3) L(4) L(5) L(6) L(7) L(8) L(9) L(10) L(11) L(12) L(13) L(17) L(20) L(22) L(25) L(26) L(27) L(30)
    ".intel_syntax noprefix\n"
    "vmovdqu32 xmm17, xmm2\n vmovdqu32 ymm3, ymm20\n vmovdqu32 zmm25, zmm4\n"
    "vmovdqa32 xmm5, xmm30\n vmovdqa32 ymm22, ymm6\n vmovdqa32 zmm7, zmm8\n"
    "vprord xmm9, xmm2, 5\n vprord ymm10, ymm20, 37\n vprord zmm26, zmm4, 0\n"
    "vpternlogd xmm11, xmm2, xmm4, 0x96\n vpternlogd ymm27, ymm20, ymm30, 0xE8\n"
    "vpternlogd zmm12, zmm8, zmm6, 0xCA\n vpsrld zmm13, zmm4, 7\n"
    ".att_syntax prefix\n"
    S(17) S(3) S(25) S(5) S(22) S(7) S(9) S(10) S(26) S(11) S(27) S(12) S(13)
    :: "r"(in), "r"(out) : "memory","xmm2","xmm3","xmm4","xmm5","xmm6","xmm7","xmm8","xmm9","xmm10",
       "xmm11","xmm12","xmm13","xmm17","xmm20","xmm22","xmm25","xmm26","xmm27","xmm30");
  int d[] = {17,3,25,5,22,7,9,10,26,11,27,12,13};
  for(unsigned i=0;i<sizeof d/sizeof d[0];i++) pr(d[i]);
  int s[] = {2,3,4,5,6,7,8,9,10,11,12,13,17,20,22,25,26,27,30};
  for(unsigned i=0;i<sizeof s/sizeof s[0];i++){ printf("in zmm%d 0x", s[i]); for(int j=63;j>=0;j--) printf("%02x", in[s[i]][j]); printf("\n"); }
}
