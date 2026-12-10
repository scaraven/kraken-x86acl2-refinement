/* Round 4 stage P3: run the memory-form cases of EmitP3.lean on this CPU (needs AVX-512F/VL,
   SSSE3, SSE4.1, SHA). The U2 runner (test/hw/u2/u2_hw.c) with a data region and fault capture.
   Input lines (EmitP3.lean): name \t seed \t hexbytes \t class \t kraken \t manual \t model \t
   gprs. For each case: zmm0..zmm31 get the start state of the seed, the 16 general registers the
   last column (the start state with the operand's base and index registers set), the
   512 bytes at DATA = 0x10000e00 (the end of the page 0x10000000, mapped; the page 0x10001000 is
   not) get the region bytes of the seed (`startRegs`/`regionBytes` in EmitP3.lean), the bytes run
   from the page CODE = 0x10004000 and jump back, and every register and the region are read
   back. A SIGSEGV or SIGBUS (#GP, #PF, #AC) is caught on an alternate stack.
   Output: name \t `fault`, or FNV-1a 64 of zmm0..31 (64 bytes each), the general registers in
   encoding order (8 bytes each) and the 512 region bytes \t `flags-kept` or `flags-changed`
   (the six status flags are preset, set for an odd seed and clear for an even one, as in
   u2_hw.c; no operation of the stage writes a flag). With P3_NOOP=1 the bytes are not run
   (self-test). */
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <setjmp.h>
#include <signal.h>

struct state {
  uint64_t gpr[16]; /* rax rcx rdx rbx rsp rbp rsi rdi r8..r15 */
  uint8_t zmm[32][64];
} __attribute__((aligned(64)));

static struct state st __attribute__((aligned(64)));
void p3_call(struct state *s, void *code);
void p3_back(void);
extern uint64_t p3_flags_in, p3_flags_out;
#define STATUS_FLAGS 0x8d5ULL /* CF PF AF ZF SF OF */

__asm__(
  ".intel_syntax noprefix\n"
  ".data\n.balign 8\n"
  "p3_saved_rsp: .quad 0\np3_state: .quad 0\np3_code: .quad 0\np3_tmp: .quad 0\n"
  ".globl p3_flags_in\n.globl p3_flags_out\np3_flags_in: .quad 0\np3_flags_out: .quad 0\n"
  ".text\n.globl p3_call\n.globl p3_back\n"
  "p3_call:\n"
  "  push rbx\n push rbp\n push r12\n push r13\n push r14\n push r15\n"
  "  mov [rip+p3_saved_rsp], rsp\n mov [rip+p3_state], rdi\n mov [rip+p3_code], rsi\n"
  /* rflags := p3_flags_in; only mov/vmovdqu64 (which write no flag) follow until the bytes */
  "  push qword ptr [rip+p3_flags_in]\n popfq\n"
#define LD(k) "  vmovdqu64 zmm" #k ", [rdi+128+64*" #k "]\n"
  LD(0) LD(1) LD(2) LD(3) LD(4) LD(5) LD(6) LD(7) LD(8) LD(9) LD(10) LD(11) LD(12) LD(13)
  LD(14) LD(15) LD(16) LD(17) LD(18) LD(19) LD(20) LD(21) LD(22) LD(23) LD(24) LD(25) LD(26)
  LD(27) LD(28) LD(29) LD(30) LD(31)
  "  mov rax, [rdi]\n mov rcx, [rdi+8]\n mov rdx, [rdi+16]\n mov rbx, [rdi+24]\n"
  "  mov rsp, [rdi+32]\n mov rbp, [rdi+40]\n mov rsi, [rdi+48]\n"
  "  mov r8, [rdi+64]\n mov r9, [rdi+72]\n mov r10, [rdi+80]\n mov r11, [rdi+88]\n"
  "  mov r12, [rdi+96]\n mov r13, [rdi+104]\n mov r14, [rdi+112]\n mov r15, [rdi+120]\n"
  "  mov rdi, [rdi+56]\n"
  "  jmp qword ptr [rip+p3_code]\n"
  "p3_back:\n"
  "  mov [rip+p3_tmp], rdi\n mov rdi, [rip+p3_state]\n"
  "  mov [rdi], rax\n mov [rdi+8], rcx\n mov [rdi+16], rdx\n mov [rdi+24], rbx\n"
  "  mov [rdi+32], rsp\n mov [rdi+40], rbp\n mov [rdi+48], rsi\n"
  "  mov [rdi+64], r8\n mov [rdi+72], r9\n mov [rdi+80], r10\n mov [rdi+88], r11\n"
  "  mov [rdi+96], r12\n mov [rdi+104], r13\n mov [rdi+112], r14\n mov [rdi+120], r15\n"
  "  mov rax, [rip+p3_tmp]\n mov [rdi+56], rax\n"
#define ST(k) "  vmovdqu64 [rdi+128+64*" #k "], zmm" #k "\n"
  ST(0) ST(1) ST(2) ST(3) ST(4) ST(5) ST(6) ST(7) ST(8) ST(9) ST(10) ST(11) ST(12) ST(13)
  ST(14) ST(15) ST(16) ST(17) ST(18) ST(19) ST(20) ST(21) ST(22) ST(23) ST(24) ST(25) ST(26)
  ST(27) ST(28) ST(29) ST(30) ST(31)
  "  mov rsp, [rip+p3_saved_rsp]\n"
  /* only mov/vmovdqu64 since the bytes ran: rflags is still theirs */
  "  pushfq\n pop qword ptr [rip+p3_flags_out]\n"
  "  pop r15\n pop r14\n pop r13\n pop r12\n pop rbp\n pop rbx\n"
  "  vzeroupper\n ret\n"
  ".att_syntax prefix\n");

static uint64_t mix(uint64_t z) {
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}
static uint64_t nxt(uint64_t *s) { *s += 0x9e3779b97f4a7c15ULL; return mix(*s); }

static uint64_t start_state(uint64_t seed, struct state *t) {
  uint64_t s = seed;
  for (int k = 0; k < 32; k++) {
    uint64_t sel = nxt(&s) % 8;
    for (int j = 0; j < 8; j++) {
      uint64_t w = nxt(&s);
      w = sel == 0 ? 0 : sel == 1 ? ~0ULL : sel == 2 ? (w | 0x8080808080808080ULL)
        : sel == 3 ? (w & 0x0f0f0f0f0f0f0f0fULL) : w;
      memcpy(&t->zmm[k][8 * j], &w, 8);
    }
  }
  for (int k = 0; k < 16; k++) {
    uint64_t sel = nxt(&s) % 4, x = nxt(&s);
    t->gpr[k] = sel == 0 ? (x & 0xffffffffULL) : sel == 1 ? (x | 0x80000000ULL) : x;
  }
  return s;
}

static uint64_t fnv(uint64_t h, const uint8_t *p, size_t n) {
  for (size_t i = 0; i < n; i++) h = (h ^ p[i]) * 0x100000001b3ULL;
  return h;
}

#define CODE 0x10004000UL
#define PAGE 0x10000000UL
#define DATA 0x10000e00UL
#define DLEN 512

static sigjmp_buf env;
static void on_fault(int sig, siginfo_t *si, void *uc) {
  (void)sig; (void)si; (void)uc;
  siglongjmp(env, 1);
}

int main(void) {
  uint8_t *page = mmap((void *)CODE, 4096, PROT_READ | PROT_WRITE | PROT_EXEC,
                       MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
  uint8_t *dpage = mmap((void *)PAGE, 4096, PROT_READ | PROT_WRITE,
                        MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
  if (page != (void *)CODE || dpage != (void *)PAGE) { perror("mmap"); return 1; }
  uint8_t *data = (uint8_t *)DATA;
  if (!__builtin_cpu_supports("avx512f") || !__builtin_cpu_supports("avx512vl")) {
    fprintf(stderr, "needs AVX-512F and AVX-512VL\n");
    return 1;
  }
  static uint8_t altstack[65536];
  stack_t ss = { .ss_sp = altstack, .ss_size = sizeof altstack, .ss_flags = 0 };
  if (sigaltstack(&ss, NULL)) { perror("sigaltstack"); return 1; }
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = on_fault;
  sa.sa_flags = SA_SIGINFO | SA_ONSTACK | SA_NODEFER;
  sigaction(SIGSEGV, &sa, NULL);
  sigaction(SIGBUS, &sa, NULL);
  int noop = getenv("P3_NOOP") != NULL;
  static char line[16384];
  while (fgets(line, sizeof line, stdin)) {
    char name[128], seedh[32], hex[128], cls[16], kr[32], man[64], mod[32], gprs[512];
    if (sscanf(line, "%127s %31s %127s %15s %31s %63s %31s %511s", name, seedh, hex, cls, kr, man,
               mod, gprs) != 8) continue;
    size_t n = noop ? 0 : strlen(hex) / 2;
    for (size_t i = 0; i < n; i++) { unsigned v; sscanf(hex + 2 * i, "%2x", &v); page[i] = v; }
    /* jmp qword ptr [rip+0]; .quad p3_back */
    page[n] = 0xff; page[n + 1] = 0x25; memset(page + n + 2, 0, 4);
    uint64_t back = (uint64_t)(uintptr_t)&p3_back;
    memcpy(page + n + 6, &back, 8);
    uint64_t seed = strtoull(seedh, NULL, 16);
    uint64_t s = start_state(seed, &st);
    for (int j = 0; j < DLEN; j++) data[j] = (uint8_t)nxt(&s);
    /* the general registers after the operand's base and index were set (last column) */
    char *g = gprs;
    for (int k = 0; k < 16; k++) { st.gpr[k] = strtoull(g, &g, 16); if (*g == ',') g++; }
    p3_flags_in = 0x202 | ((seed & 1) ? STATUS_FLAGS : 0);
    printf("%s\t", name);
    if (sigsetjmp(env, 1)) {
      printf("fault\t-\n");
      fflush(stdout);
      continue;
    }
    p3_call(&st, page);
    uint64_t h = 0xcbf29ce484222325ULL;
    for (int k = 0; k < 32; k++) h = fnv(h, st.zmm[k], 64);
    for (int k = 0; k < 16; k++) h = fnv(h, (uint8_t *)&st.gpr[k], 8);
    h = fnv(h, data, DLEN);
    printf("%016llx\t%s\n", (unsigned long long)h,
           ((p3_flags_out ^ p3_flags_in) & STATUS_FLAGS) ? "flags-changed" : "flags-kept");
    fflush(stdout);
  }
  return 0;
}
