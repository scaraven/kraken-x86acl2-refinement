#include <stdio.h>
#include <sys/mman.h>
int main(void){
  void *hint=(void*)0x100000000000000ULL; /* 2^56 */
  void *p=mmap(hint,4096,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
  printf("mmap with 2^56 hint -> %p (%s)\n",p,(unsigned long)p>0x800000000000UL?"above 2^47: 5-level paging active":"below 2^47: 4-level (or 5-level not exposed)");
  return 0;}
