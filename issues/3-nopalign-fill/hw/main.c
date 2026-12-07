#include <stdio.h>
#include <stdint.h>
void f(unsigned char *buf);
static unsigned char buf[64] __attribute__((aligned(64)));
int main(void) {
  unsigned char *p = buf + 0x10;  /* al = low byte of the address, nonzero */
  printf("address %p, al = 0x%02x, byte before = 0x%02x\n", (void *)p, (unsigned)((uintptr_t)p & 0xff), p[0]);
  f(p);
  printf("byte after = 0x%02x (Kraken's successor keeps 0x00)\n", p[0]);
  return 0;
}
