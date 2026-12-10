/* Stage U2: memory-operand alignment on this CPU, for the forms of AlignKraken.lean. For each
   form and offset from a 64-byte boundary prints `form offset fault` (SIGSEGV: #GP) or
   `form offset ok`. gcc -O1 -mavx512f -mavx512vl -msha -msse4.1 -o align_hw align_hw.c */
#define _GNU_SOURCE
#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>

static sigjmp_buf jb;
static void on_segv(int sig) { (void)sig; siglongjmp(jb, 1); }
static unsigned char buf[256] __attribute__((aligned(64)));

#define FORM(name, text) \
  static void f_##name(void *p) { __asm__ volatile(text : : "D"(p) : "memory", "xmm1"); }
FORM(pshufb, "pshufb (%%rdi), %%xmm1")
FORM(palignr, "palignr $3, (%%rdi), %%xmm1")
FORM(pblendw, "pblendw $5, (%%rdi), %%xmm1")
FORM(sha256rnds2, "sha256rnds2 %%xmm0, (%%rdi), %%xmm1")
FORM(sha256msg1, "sha256msg1 (%%rdi), %%xmm1")
FORM(sha256msg2, "sha256msg2 (%%rdi), %%xmm1")
FORM(vmovdqa32_load_x, "vmovdqa32 (%%rdi), %%xmm1")
FORM(vmovdqa32_load_y, "vmovdqa32 (%%rdi), %%ymm1")
FORM(vmovdqa32_load_z, "vmovdqa32 (%%rdi), %%zmm1")
FORM(vmovdqa32_store_x, "vmovdqa32 %%xmm1, (%%rdi)")
FORM(vmovdqa32_store_y, "vmovdqa32 %%ymm1, (%%rdi)")
FORM(vmovdqa32_store_z, "vmovdqa32 %%zmm1, (%%rdi)")
FORM(vmovdqu32_load_z, "vmovdqu32 (%%rdi), %%zmm1")
FORM(vmovdqu32_store_z, "vmovdqu32 %%zmm1, (%%rdi)")

int main(void) {
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_handler = on_segv;
  sa.sa_flags = SA_NODEFER;
  sigaction(SIGSEGV, &sa, NULL);
  struct { const char *n; void (*f)(void *); } t[] = {
    {"pshufb", f_pshufb}, {"palignr", f_palignr}, {"pblendw", f_pblendw},
    {"sha256rnds2", f_sha256rnds2}, {"sha256msg1", f_sha256msg1}, {"sha256msg2", f_sha256msg2},
    {"vmovdqa32-load-x", f_vmovdqa32_load_x}, {"vmovdqa32-load-y", f_vmovdqa32_load_y},
    {"vmovdqa32-load-z", f_vmovdqa32_load_z}, {"vmovdqa32-store-x", f_vmovdqa32_store_x},
    {"vmovdqa32-store-y", f_vmovdqa32_store_y}, {"vmovdqa32-store-z", f_vmovdqa32_store_z},
    {"vmovdqu32-load-z", f_vmovdqu32_load_z}, {"vmovdqu32-store-z", f_vmovdqu32_store_z}};
  int offs[] = {0, 1, 4, 8, 12, 15, 16, 24, 32, 48, 63};
  for (unsigned k = 0; k < sizeof t / sizeof t[0]; k++)
    for (unsigned j = 0; j < sizeof offs / sizeof offs[0]; j++) {
      volatile int fault = 0;
      if (sigsetjmp(jb, 1) == 0) t[k].f(buf + offs[j]);
      else fault = 1;
      printf("%s %d %s\n", t[k].n, offs[j], fault ? "fault" : "ok");
    }
  return 0;
}
