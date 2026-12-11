/* Sweep K: run one-instruction cases natively on this CPU, without ptrace.

   Every case runs its bytes so that they END on a page boundary: the next page is PROT_NONE, so
   an instruction that completes and falls through faults on the next fetch, and one that
   transfers control faults on the fetch at its (non-executable or unmapped) target. The SIGSEGV
   handler then reads rip, rflags and the general registers from the signal frame and, if rip is
   not the instruction's own address, points rip at `sk_dump` and returns: sigreturn restores
   every register exactly (zmm0-31 included) and `sk_dump` stores zmm0-31 with rip-relative
   moves (it needs no stack). If rip is the instruction's own address, the instruction itself
   faulted (#GP, #PF, #AC, #UD ...): the case is a `fault`.

   Memory (all MAP_FIXED_NOREPLACE):
     CODE_LO 0x10004000 (rwx, filled with int3), guard 0x10005000 (PROT_NONE)
     CODE_HI 0x110004000 (rwx), guard 0x110005000 (PROT_NONE)
     DATA    0x10000000 .. 0x10002000 (rw), guards 0x0ffff000 and 0x10002000 (PROT_NONE)
     W4G     0xfffff000 .. 0x100001000 (rw), guards 0xffffe000 and 0x100001000 (PROT_NONE)
   The data bytes come from the case's memory seed (`regionBytes` in SweepEmit.lean).

   Input, one case per line, tab separated:
     name  hexbytes  codesel(0 lo/1 hi)  rflags_in(hex)  zseed(hex)  mseed(hex)  gprs  pokes
   gprs: 16 comma-separated hex values in encoding order (rax rcx rdx rbx rsp rbp rsi rdi r8..r15);
   pokes: `-` or comma-separated `addr=value` (8 bytes little endian written over the seed's
   data, e.g. the target slot of `jmp *(m)` or `ret`).
   Output, one line per case:
     name \t ok \t rip \t rflags&0xcd5 (CF PF AF ZF SF OF DF) \t 16 gprs \t zmm changes \t mem changes \t mxcsr
     name \t fault \t signo \t si_code \t si_addr \t rip
   zmm changes: `k=hex` (bytes 63..0, most significant first) for each zmm register that differs
   from its start value, `-` if none; mem changes: `addr=byte` for each changed data byte, `-` if
   none (both comma separated); mxcsr after the instruction (from the signal frame). SK_NOOP=1 runs no bytes (the self-test). */
#define _GNU_SOURCE
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <ucontext.h>
#include <unistd.h>

struct state {
  uint64_t gpr[16];
  uint8_t zmm[32][64];
} __attribute__((aligned(64)));

static struct state st __attribute__((aligned(64)));
uint8_t sk_zout[32][64] __attribute__((aligned(64)));
void sk_call(struct state *s, void *code);
void sk_dump(void);
extern uint64_t sk_flags_in;

__asm__(
  ".intel_syntax noprefix\n"
  ".data\n.balign 8\n"
  "sk_saved_rsp: .quad 0\nsk_code: .quad 0\n"
  ".globl sk_flags_in\nsk_flags_in: .quad 0\nsk_mxcsr: .long 0x1f80\n"
  ".text\n.globl sk_call\n.globl sk_dump\n"
  "sk_call:\n"
  "  push rbx\n push rbp\n push r12\n push r13\n push r14\n push r15\n"
  "  mov [rip+sk_saved_rsp], rsp\n mov [rip+sk_code], rsi\n"
  "  ldmxcsr [rip+sk_mxcsr]\n"
  "  push qword ptr [rip+sk_flags_in]\n popfq\n"
#define LD(k) "  vmovdqu64 zmm" #k ", [rdi+128+64*" #k "]\n"
  LD(0) LD(1) LD(2) LD(3) LD(4) LD(5) LD(6) LD(7) LD(8) LD(9) LD(10) LD(11) LD(12) LD(13)
  LD(14) LD(15) LD(16) LD(17) LD(18) LD(19) LD(20) LD(21) LD(22) LD(23) LD(24) LD(25) LD(26)
  LD(27) LD(28) LD(29) LD(30) LD(31)
  "  mov rax, [rdi]\n mov rcx, [rdi+8]\n mov rdx, [rdi+16]\n mov rbx, [rdi+24]\n"
  "  mov rsp, [rdi+32]\n mov rbp, [rdi+40]\n mov rsi, [rdi+48]\n"
  "  mov r8, [rdi+64]\n mov r9, [rdi+72]\n mov r10, [rdi+80]\n mov r11, [rdi+88]\n"
  "  mov r12, [rdi+96]\n mov r13, [rdi+104]\n mov r14, [rdi+112]\n mov r15, [rdi+120]\n"
  "  mov rdi, [rdi+56]\n"
  "  jmp qword ptr [rip+sk_code]\n"
  "sk_dump:\n"
#define ST(k) "  vmovdqu64 [rip+sk_zout+64*" #k "], zmm" #k "\n"
  ST(0) ST(1) ST(2) ST(3) ST(4) ST(5) ST(6) ST(7) ST(8) ST(9) ST(10) ST(11) ST(12) ST(13)
  ST(14) ST(15) ST(16) ST(17) ST(18) ST(19) ST(20) ST(21) ST(22) ST(23) ST(24) ST(25) ST(26)
  ST(27) ST(28) ST(29) ST(30) ST(31)
  "  cld\n mov rsp, [rip+sk_saved_rsp]\n"
  "  pop r15\n pop r14\n pop r13\n pop r12\n pop rbp\n pop rbx\n"
  "  vzeroupper\n ldmxcsr [rip+sk_mxcsr]\n ret\n"
  ".att_syntax prefix\n");

/* the generator shared with SweepEmit.lean */
static uint64_t mix(uint64_t z) {
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}
static uint64_t nxt(uint64_t *s) { *s += 0x9e3779b97f4a7c15ULL; return mix(*s); }

/* binary32 values that matter for addps/subps: zeros, ones, infinities, quiet and signalling
   NaNs with payloads, denormals, the extreme normals, values whose sum rounds */
static const uint32_t fspecial[24] = {
  0x00000000, 0x80000000, 0x3f800000, 0xbf800000, 0x7f800000, 0xff800000, 0x7fc00000, 0xffc00000,
  0x7fc12345, 0xffd00001, 0x7f800001, 0xff812345, 0x7fbfffff, 0x00000001, 0x80000001, 0x007fffff,
  0x807fffff, 0x00800000, 0x7f7fffff, 0xff7fffff, 0x33800000, 0x3f800001, 0x4b000001, 0xcb7fffff};

static uint32_t lane32(uint64_t *s, uint64_t sel) {
  uint64_t r = nxt(s);
  if (sel >= 8 && (r & 3) != 0) return fspecial[(r >> 8) % 24];
  return (uint32_t)(r >> 16);
}

static void zmm_state(uint64_t seed, uint8_t z[32][64]) {
  uint64_t s = seed;
  for (int k = 0; k < 32; k++) {
    uint64_t sel = nxt(&s) % 12;
    for (int j = 0; j < 16; j++) {
      uint32_t w = lane32(&s, sel);
      w = sel == 0 ? 0 : sel == 1 ? ~0u : sel == 2 ? (w | 0x80808080u)
        : sel == 3 ? (w & 0x0f0f0f0fu) : w;
      memcpy(&z[k][4 * j], &w, 4);
    }
  }
}

#define DATA 0x10000000UL
#define DLEN 0x2000UL
#define W4G 0xfffff000UL
#define WLEN 0x2000UL

/* the data bytes of a memory seed: DATA's 8 KiB, then W4G's 8 KiB, four bytes per draw */
static void region_bytes(uint64_t seed, uint8_t *d, uint8_t *w) {
  uint64_t s = seed;
  uint64_t sel = nxt(&s) % 12;
  for (unsigned j = 0; j < DLEN; j += 4) { uint32_t v = lane32(&s, sel); memcpy(d + j, &v, 4); }
  for (unsigned j = 0; j < WLEN; j += 4) { uint32_t v = lane32(&s, sel); memcpy(w + j, &v, 4); }
}

static sigjmp_buf env;
static volatile int running;
static uint64_t insn_at;
static struct {
  int sig, code;
  uint64_t addr, rip, efl, gpr[16];
  unsigned mx;
} res;

static void on_sig(int sig, siginfo_t *si, void *ucv) {
  ucontext_t *uc = ucv;
  greg_t *g = uc->uc_mcontext.gregs;
  if (!running) _exit(99);
  res.sig = sig; res.code = si->si_code; res.addr = (uint64_t)si->si_addr;
  res.rip = g[REG_RIP]; res.efl = g[REG_EFL];
  res.mx = uc->uc_mcontext.fpregs ? uc->uc_mcontext.fpregs->mxcsr : 0;
  static const int map[16] = {REG_RAX, REG_RCX, REG_RDX, REG_RBX, REG_RSP, REG_RBP, REG_RSI,
                              REG_RDI, REG_R8, REG_R9, REG_R10, REG_R11, REG_R12, REG_R13,
                              REG_R14, REG_R15};
  for (int k = 0; k < 16; k++) res.gpr[k] = g[map[k]];
  if (sig == SIGALRM || res.rip == insn_at) {
    running = 0;
    siglongjmp(env, 1);
  }
  running = 0;
  g[REG_RIP] = (greg_t)(uintptr_t)&sk_dump;
}

static void *map_at(uint64_t a, size_t n, int prot) {
  void *p = mmap((void *)a, n, prot, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
  if (p != (void *)a) { perror("mmap"); fprintf(stderr, "at %lx\n", (unsigned long)a); exit(1); }
  return p;
}

int main(void) {
  uint8_t *clo = map_at(0x10004000UL, 4096, PROT_READ | PROT_WRITE | PROT_EXEC);
  map_at(0x10005000UL, 4096, PROT_NONE);
  uint8_t *chi = map_at(0x110004000UL, 4096, PROT_READ | PROT_WRITE | PROT_EXEC);
  map_at(0x110005000UL, 4096, PROT_NONE);
  uint8_t *data = map_at(DATA, DLEN, PROT_READ | PROT_WRITE);
  map_at(DATA - 4096, 4096, PROT_NONE);
  map_at(DATA + DLEN, 4096, PROT_NONE);
  uint8_t *w4g = map_at(W4G, WLEN, PROT_READ | PROT_WRITE);
  map_at(W4G - 4096, 4096, PROT_NONE);
  map_at(W4G + WLEN, 4096, PROT_NONE);
  if (!__builtin_cpu_supports("avx512f") || !__builtin_cpu_supports("avx512vl")) {
    fprintf(stderr, "needs AVX-512F and AVX-512VL\n");
    return 1;
  }
  static uint8_t altstack[1 << 16];
  stack_t ss = {.ss_sp = altstack, .ss_size = sizeof altstack, .ss_flags = 0};
  if (sigaltstack(&ss, NULL)) { perror("sigaltstack"); return 1; }
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = on_sig;
  sa.sa_flags = SA_SIGINFO | SA_ONSTACK | SA_NODEFER;
  int sigs[] = {SIGSEGV, SIGBUS, SIGILL, SIGTRAP, SIGFPE, SIGALRM};
  for (unsigned i = 0; i < sizeof sigs / sizeof *sigs; i++) sigaction(sigs[i], &sa, NULL);
  int noop = getenv("SK_NOOP") != NULL;
  static uint8_t d0[DLEN], w0[WLEN];
  static uint8_t z0[32][64];
  static char line[1 << 16];
  while (fgets(line, sizeof line, stdin)) {
    char name[256], hex[256], gprs[1024], pokes[1024];
    unsigned codesel;
    unsigned long long fl, zs, ms;
    if (sscanf(line, "%255s %255s %u %llx %llx %llx %1023s %1023s", name, hex, &codesel, &fl, &zs,
               &ms, gprs, pokes) != 8) {
      continue;
    }
    uint8_t *page = codesel ? chi : clo;
    uint64_t pbase = codesel ? 0x110004000UL : 0x10004000UL;
    memset(clo, 0xcc, 4096);
    memset(chi, 0xcc, 4096);
    size_t n = strlen(hex) / 2;
    for (size_t i = 0; i < n; i++) {
      unsigned v;
      sscanf(hex + 2 * i, "%2x", &v);
      page[4096 - n + i] = v;
    }
    /* SK_NOOP: run a 2-byte `xchg %ax,%ax`-free no-op in place of the bytes: `66 90` */
    if (noop) { page[4094] = 0x66; page[4095] = 0x90; n = 2; }
    __builtin___clear_cache((char *)page, (char *)page + 4096);
    insn_at = pbase + 4096 - n;
    zmm_state(zs, st.zmm);
    memcpy(z0, st.zmm, sizeof z0);
    region_bytes(ms, data, w4g);
    /* pokes: `addr=value` (8 bytes, little endian) inside DATA or W4G */
    for (char *p = pokes; *p && *p != '-';) {
      uint64_t a = strtoull(p, &p, 16), v = 0;
      if (*p == '=') v = strtoull(p + 1, &p, 16);
      uint8_t *dst = (a >= DATA && a + 8 <= DATA + DLEN) ? data + (a - DATA)
                   : (a >= W4G && a + 8 <= W4G + WLEN) ? w4g + (a - W4G) : NULL;
      if (dst) memcpy(dst, &v, 8);
      if (*p == ',') p++;
    }
    memcpy(d0, data, DLEN);
    memcpy(w0, w4g, WLEN);
    char *g = gprs;
    for (int k = 0; k < 16; k++) { st.gpr[k] = strtoull(g, &g, 16); if (*g == ',') g++; }
    sk_flags_in = (fl & 0xcd5) | 0x202;
    memset(&res, 0, sizeof res);
    printf("%s\t", name);
    if (sigsetjmp(env, 1)) {
      alarm(0);
      if (res.sig == SIGALRM) printf("fault\ttimeout\t0\t0\t0\n");
      else printf("fault\t%d\t%d\t%llx\t%llx\n", res.sig, res.code, (unsigned long long)res.addr,
                  (unsigned long long)res.rip);
      fflush(stdout);
      continue;
    }
    running = 1;
    alarm(2);
    sk_call(&st, (void *)insn_at);
    alarm(0);
    unsigned mx = res.mx;
    printf("ok\t%llx\t%llx\t", (unsigned long long)res.rip, (unsigned long long)(res.efl & 0xcd5));
    for (int k = 0; k < 16; k++) printf("%s%llx", k ? "," : "", (unsigned long long)res.gpr[k]);
    printf("\t");
    int any = 0;
    for (int k = 0; k < 32; k++) {
      if (memcmp(sk_zout[k], z0[k], 64) == 0) continue;
      printf("%s%d=", any++ ? "," : "", k);
      for (int j = 63; j >= 0; j--) printf("%02x", sk_zout[k][j]);
    }
    if (!any) printf("-");
    printf("\t");
    any = 0;
    for (unsigned j = 0; j < DLEN; j++)
      if (data[j] != d0[j]) printf("%s%lx=%02x", any++ ? "," : "", DATA + j, data[j]);
    for (unsigned j = 0; j < WLEN; j++)
      if (w4g[j] != w0[j]) printf("%s%lx=%02x", any++ ? "," : "", W4G + j, w4g[j]);
    if (!any) printf("-");
    printf("\t%x\n", mx);
    fflush(stdout);
  }
  return 0;
}
