/* Intel probe kit (round 4, stage F): two questions the AMD host cannot settle.
 *   (a) bsr/bsf with a zero source: is the destination unchanged (AMD), or are the upper 32 bits
 *       of a 32-bit destination cleared (reported for Intel)?  DESIGN.md §3.8, named idealisation.
 *   (b) issue I-130: do sha256msg1/sha256msg2/sha256rnds2 with a memory operand that is not
 *       16-byte aligned complete (AMD Zen 4) or raise #GP (Intel SDM text, Kraken)?
 * Self-contained: gcc -O1 -o probe probe.c && ./probe   (no -m flags: the assembler accepts the
 * SHA mnemonics without them, and the SHA part runs only if CPUID reports SHA).
 * Output: one `key value...` line per fact; README.md says what each value means. */
#define _GNU_SOURCE
#include <cpuid.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#define PRESET 0x1122334455667788ull

/* ---- CPUID ---- */
static void cpu_info(int *has_sha) {
  unsigned a, b, c, d;
  char vendor[13] = {0};
  __cpuid(0, a, b, c, d);
  unsigned maxleaf = a;
  memcpy(vendor, &b, 4); memcpy(vendor + 4, &d, 4); memcpy(vendor + 8, &c, 4);
  printf("cpu-vendor %s\n", vendor);
  __cpuid(1, a, b, c, d);
  unsigned fam = (a >> 8) & 0xf, model = (a >> 4) & 0xf, step = a & 0xf;
  if (fam == 0xf) fam += (a >> 20) & 0xff;
  if (fam == 0x6 || fam >= 0xf) model |= ((a >> 16) & 0xf) << 4;
  printf("cpu-family-model-stepping 0x%x 0x%x 0x%x\n", fam, model, step);
  unsigned ext[12] = {0};
  __cpuid(0x80000000, a, b, c, d);
  if (a >= 0x80000004) {
    __cpuid(0x80000002, ext[0], ext[1], ext[2], ext[3]);
    __cpuid(0x80000003, ext[4], ext[5], ext[6], ext[7]);
    __cpuid(0x80000004, ext[8], ext[9], ext[10], ext[11]);
    char brand[49] = {0};
    memcpy(brand, ext, 48);
    printf("cpu-brand %s\n", brand);
  }
  unsigned b7 = 0;
  if (maxleaf >= 7) { __cpuid_count(7, 0, a, b, c, d); b7 = b; }
  /* CPUID.(EAX=07H,ECX=0):EBX.SHA[bit 29] */
  *has_sha = (b7 >> 29) & 1;
  printf("cpuid-sha %d\n", *has_sha);
}

/* ---- (a) bsr / bsf with a zero source ---- */
#define BSX(name, insn, sfx, dreg, sreg, styp)                                               \
  static void name(void) {                                                                   \
    uint64_t r = PRESET; styp s = 0; uint8_t zf;                                             \
    __asm__ volatile(insn sfx " %" sreg "[s], %" dreg "[r]\n\tsetz %[zf]"                    \
                     : [r] "+r"(r), [zf] "=qm"(zf) : [s] "r"(s) : "cc");                     \
    uint64_t m = PRESET; styp sm = 0; uint8_t zfm;                                           \
    __asm__ volatile(insn sfx " %[s], %" dreg "[r]\n\tsetz %[zf]"                            \
                     : [r] "+r"(m), [zf] "=qm"(zfm) : [s] "m"(sm) : "cc");                   \
    printf("%s%s-reg-zero dest 0x%016llx zf %u\n", insn, #name + 1, (unsigned long long)r,   \
           zf);                                                                              \
    printf("%s%s-mem-zero dest 0x%016llx zf %u\n", insn, #name + 1, (unsigned long long)m,   \
           zfm);                                                                             \
  }
/* the name after its first character is the width: "_16", "_32", "_64" */
BSX(r_16, "bsr", "w", "w", "w", uint16_t)
BSX(r_32, "bsr", "l", "k", "k", uint32_t)
BSX(r_64, "bsr", "q", "q", "q", uint64_t)
BSX(f_16, "bsf", "w", "w", "w", uint16_t)
BSX(f_32, "bsf", "l", "k", "k", uint32_t)
BSX(f_64, "bsf", "q", "q", "q", uint64_t)

/* a nonzero source as a control: bsr r32 of 0x00010000 is 16, upper half cleared */
static void bsr32_control(void) {
  uint64_t r = PRESET; uint32_t s = 0x10000;
  __asm__ volatile("bsrl %k[s], %k[r]" : [r] "+r"(r) : [s] "r"(s) : "cc");
  printf("bsr_32-reg-nonzero dest 0x%016llx\n", (unsigned long long)r);
}

/* ---- (b) SHA with a misaligned memory operand ---- */
static sigjmp_buf jb;
static volatile int last_sig;
static void on_sig(int sig) { last_sig = sig; siglongjmp(jb, 1); }
static unsigned char buf[256] __attribute__((aligned(64)));
static unsigned char abuf[16] __attribute__((aligned(16)));

/* xmm0 (rnds2's implicit operand) and xmm1 are seeded from `seed`; the result is xmm1 */
#define SHA_FORM(name, text)                                                                 \
  static void name(const void *p, const unsigned char *seed, unsigned char *out) {           \
    __asm__ volatile("movdqu (%1), %%xmm0\n\tmovdqu 16(%1), %%xmm1\n\t" text                 \
                     "\n\tmovdqu %%xmm1, (%2)"                                               \
                     : : "r"(p), "r"(seed), "r"(out) : "xmm0", "xmm1", "memory");            \
  }
SHA_FORM(sha_msg1, "sha256msg1 (%0), %%xmm1")
SHA_FORM(sha_msg2, "sha256msg2 (%0), %%xmm1")
SHA_FORM(sha_rnds2, "sha256rnds2 %%xmm0, (%0), %%xmm1")
/* control: a legacy SSE (SSSE3) operation that faults on a misaligned operand on both vendors,
   so a row `ok` above is a real completion and the fault handler is known to work */
SHA_FORM(pshufb_ctl, "pshufb (%0), %%xmm1")

static void sha_probe(void) {
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_handler = on_sig;
  sa.sa_flags = SA_NODEFER;
  sigaction(SIGSEGV, &sa, NULL);
  sigaction(SIGBUS, &sa, NULL);
  sigaction(SIGILL, &sa, NULL);
  unsigned char seed[32];
  for (int j = 0; j < 32; j++) seed[j] = (unsigned char)(0xA5 ^ (j * 37));
  for (int j = 0; j < 256; j++) buf[j] = (unsigned char)(j * 29 + 7);
  struct { const char *n; void (*f)(const void *, const unsigned char *, unsigned char *); } t[] =
      {{"sha256msg1", sha_msg1}, {"sha256msg2", sha_msg2}, {"sha256rnds2", sha_rnds2},
       {"pshufb-control", pshufb_ctl}};
  int offs[] = {0, 1, 4, 8, 12, 15};
  for (unsigned k = 0; k < sizeof t / sizeof t[0]; k++)
    for (unsigned j = 0; j < sizeof offs / sizeof offs[0]; j++) {
      unsigned char out[16], ref[16];
      memcpy(abuf, buf + offs[j], 16);
      t[k].f(abuf, seed, ref); /* the same 16 bytes, aligned */
      last_sig = 0;
      if (sigsetjmp(jb, 1) == 0) {
        t[k].f(buf + offs[j], seed, out);
        printf("%s offset %d ok %s\n", t[k].n, offs[j],
               memcmp(out, ref, 16) == 0 ? "same-as-aligned" : "DIFFERS-from-aligned");
      } else {
        printf("%s offset %d fault signal %d\n", t[k].n, offs[j], last_sig);
      }
    }
}

int main(void) {
  int has_sha;
  setvbuf(stdout, NULL, _IOLBF, 0);
  cpu_info(&has_sha);
  r_16(); r_32(); r_64(); f_16(); f_32(); f_64();
  bsr32_control();
  if (has_sha) sha_probe();
  else printf("sha skipped: CPUID.(EAX=07H,ECX=0):EBX.SHA[bit 29] = 0\n");
  return 0;
}
