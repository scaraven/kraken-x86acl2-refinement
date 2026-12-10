#include <stdio.h>
#include <stdint.h>
#include <string.h>
typedef struct { uint64_t lo, hi; } v128;
static void pr(const char*n, v128 v){ printf("%s 0x%016llx%016llx\n", n,(unsigned long long)v.hi,(unsigned long long)v.lo); }
int main(){
  v128 in[16]; memset(in,0,sizeof in);
  in[0]=(v128){0x8899AABBCCDDEEFFull,0x0011223344556677ull}; // xmm0 (wk)
  in[1]=(v128){0x8899AABBCCDDEEFFull,0x0011223344556677ull};
  in[9]=(v128){0x8706850403020100ull,0x0F0E0D0C0B0A0908ull};
  in[10]=(v128){0xFEDCBA9876543210ull,0x0123456789ABCDEFull};
  in[2]=(v128){0x0BADF00D12345678ull,0xDEADBEEFCAFEBABEull};
  in[3]=(v128){0x1111111111111111ull,0x1111111111111111ull};
  in[4]=(v128){0x2222222222222222ull,0x2222222222222222ull};
  in[5]=(v128){0x6A09E667BB67AE85ull,0x3C6EF372A54FF53Aull};
  in[6]=(v128){0x510E527F9B05688Cull,0x1F83D9AB5BE0CD19ull};
  in[11]=(v128){0x428A2F9871374491ull,0xB5C0FBCFE9B5DBA5ull};
  in[12]=(v128){0x3956C25B59F111F1ull,0x923F82A4AB1C5ED5ull};
  in[7]=(v128){0xD807AA9812835B01ull,0x243185BE550C7DC3ull};
  in[8]=(v128){0x72BE5D7480DEB1FEull,0x9BDC06A7C19BF174ull};
  v128 out[16];
  __asm__ volatile(
    "movdqu 0(%0),%%xmm0\n movdqu 16(%0),%%xmm1\n movdqu 32(%0),%%xmm2\n movdqu 48(%0),%%xmm3\n"
    "movdqu 64(%0),%%xmm4\n movdqu 80(%0),%%xmm5\n movdqu 96(%0),%%xmm6\n movdqu 112(%0),%%xmm7\n"
    "movdqu 128(%0),%%xmm8\n movdqu 144(%0),%%xmm9\n movdqu 160(%0),%%xmm10\n movdqu 176(%0),%%xmm11\n"
    "movdqu 192(%0),%%xmm12\n"
    ".intel_syntax noprefix\n"
    "pshufb xmm1, xmm9\n palignr xmm10, xmm2, 20\n pblendw xmm3, xmm4, 0xA5\n"
    "sha256rnds2 xmm5, xmm6\n sha256msg1 xmm11, xmm12\n sha256msg2 xmm7, xmm8\n"
    ".att_syntax prefix\n"
    "movdqu %%xmm1,16(%1)\n movdqu %%xmm10,160(%1)\n movdqu %%xmm3,48(%1)\n movdqu %%xmm5,80(%1)\n"
    "movdqu %%xmm11,176(%1)\n movdqu %%xmm7,112(%1)\n"
    :: "r"(in), "r"(out) : "memory","xmm0","xmm1","xmm2","xmm3","xmm4","xmm5","xmm6","xmm7","xmm8","xmm9","xmm10","xmm11","xmm12");
  pr("xmm1",out[1]); pr("xmm10",out[10]); pr("xmm3",out[3]); pr("xmm5",out[5]); pr("xmm11",out[11]); pr("xmm7",out[7]);
}
