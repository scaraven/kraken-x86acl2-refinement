#include <stdio.h>
#include <stdint.h>
#include <cpuid.h>
int main(void){
  unsigned a,b,c,d;
  __cpuid_count(1,0,a,b,c,d);
  printf("cpuid.1:ecx.OSXSAVE[27]=%u XSAVE[26]=%u AVX[28]=%u\n",(c>>27)&1,(c>>26)&1,(c>>28)&1);
  uint32_t lo,hi;
  __asm__ volatile("xgetbv":"=a"(lo),"=d"(hi):"c"(0));
  printf("XCR0=0x%llx\n",((unsigned long long)hi<<32)|lo);
  __cpuid_count(0xd,0,a,b,c,d);
  printf("cpuid.0xd.0: eax(supported XCR0 lo)=0x%x edx=0x%x\n",a,d);
  __cpuid_count(7,0,a,b,c,d);
  printf("cpuid.7.0: ecx.OSPKE[4]=%u ecx.UMIP[2]=%u ebx.FSGSBASE[0]=%u ebx.SMEP[7]=%u ebx.SMAP[20]=%u\n",(c>>4)&1,(c>>2)&1,b&1,(b>>7)&1,(b>>20)&1);
  return 0;
}
