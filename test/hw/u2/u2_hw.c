/* Stage U2: run the cases of EmitU2.lean on this CPU (needs AVX-512F/VL, SSSE3, SSE4.1, SHA).
   Input lines (EmitU2.lean): name \t seed \t hexbytes \t dst-kind (z|g) \t dst-index \t ...
   For each case: the 16 general registers (rsp included) and zmm0..zmm31 get the start state of
   the seed (`startState` in EmitU2.lean, the same generator), the bytes run from an executable
   page and jump back, and every register is read back.
   Output: name \t dst value (hex, most significant digit first) \t FNV-1a 64 of zmm0..31 (64
   bytes each, byte 0 first) then the general registers in encoding order (8 bytes each) \t
   `flags-kept` or `flags-changed`: rflags is set to a pattern before the bytes run (status flags
   CF PF AF ZF SF OF all set for an odd seed, all clear for an even one) and read back after; no
   operation of the stage writes a flag (SDM: "Flags Affected: None"), so all six must be kept.
   With U2_NOOP=1 the bytes are not run (self-test: the registers come back unchanged). */
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

struct state {
  uint64_t gpr[16]; /* rax rcx rdx rbx rsp rbp rsi rdi r8..r15 */
  uint8_t zmm[32][64];
} __attribute__((aligned(64)));

static struct state st __attribute__((aligned(64)));
void u2_call(struct state *s, void *code);
void u2_back(void);
extern uint64_t u2_flags_in, u2_flags_out;
#define STATUS_FLAGS 0x8d5ULL /* CF PF AF ZF SF OF */

__asm__(
  ".intel_syntax noprefix\n"
  ".data\n.balign 8\n"
  "u2_saved_rsp: .quad 0\nu2_state: .quad 0\nu2_code: .quad 0\nu2_tmp: .quad 0\n"
  ".globl u2_flags_in\n.globl u2_flags_out\nu2_flags_in: .quad 0\nu2_flags_out: .quad 0\n"
  ".text\n.globl u2_call\n.globl u2_back\n"
  "u2_call:\n"
  "  push rbx\n push rbp\n push r12\n push r13\n push r14\n push r15\n"
  "  mov [rip+u2_saved_rsp], rsp\n mov [rip+u2_state], rdi\n mov [rip+u2_code], rsi\n"
  /* rflags := u2_flags_in; only mov/vmovdqu64 (which write no flag) follow until the bytes */
  "  push qword ptr [rip+u2_flags_in]\n popfq\n"
#define LD(k) "  vmovdqu64 zmm" #k ", [rdi+128+64*" #k "]\n"
  LD(0) LD(1) LD(2) LD(3) LD(4) LD(5) LD(6) LD(7) LD(8) LD(9) LD(10) LD(11) LD(12) LD(13)
  LD(14) LD(15) LD(16) LD(17) LD(18) LD(19) LD(20) LD(21) LD(22) LD(23) LD(24) LD(25) LD(26)
  LD(27) LD(28) LD(29) LD(30) LD(31)
  "  mov rax, [rdi]\n mov rcx, [rdi+8]\n mov rdx, [rdi+16]\n mov rbx, [rdi+24]\n"
  "  mov rsp, [rdi+32]\n mov rbp, [rdi+40]\n mov rsi, [rdi+48]\n"
  "  mov r8, [rdi+64]\n mov r9, [rdi+72]\n mov r10, [rdi+80]\n mov r11, [rdi+88]\n"
  "  mov r12, [rdi+96]\n mov r13, [rdi+104]\n mov r14, [rdi+112]\n mov r15, [rdi+120]\n"
  "  mov rdi, [rdi+56]\n"
  "  jmp qword ptr [rip+u2_code]\n"
  "u2_back:\n"
  "  mov [rip+u2_tmp], rdi\n mov rdi, [rip+u2_state]\n"
  "  mov [rdi], rax\n mov [rdi+8], rcx\n mov [rdi+16], rdx\n mov [rdi+24], rbx\n"
  "  mov [rdi+32], rsp\n mov [rdi+40], rbp\n mov [rdi+48], rsi\n"
  "  mov [rdi+64], r8\n mov [rdi+72], r9\n mov [rdi+80], r10\n mov [rdi+88], r11\n"
  "  mov [rdi+96], r12\n mov [rdi+104], r13\n mov [rdi+112], r14\n mov [rdi+120], r15\n"
  "  mov rax, [rip+u2_tmp]\n mov [rdi+56], rax\n"
#define ST(k) "  vmovdqu64 [rdi+128+64*" #k "], zmm" #k "\n"
  ST(0) ST(1) ST(2) ST(3) ST(4) ST(5) ST(6) ST(7) ST(8) ST(9) ST(10) ST(11) ST(12) ST(13)
  ST(14) ST(15) ST(16) ST(17) ST(18) ST(19) ST(20) ST(21) ST(22) ST(23) ST(24) ST(25) ST(26)
  ST(27) ST(28) ST(29) ST(30) ST(31)
  "  mov rsp, [rip+u2_saved_rsp]\n"
  /* only mov/vmovdqu64 since the bytes ran: rflags is still theirs */
  "  pushfq\n pop qword ptr [rip+u2_flags_out]\n"
  "  pop r15\n pop r14\n pop r13\n pop r12\n pop rbp\n pop rbx\n"
  "  vzeroupper\n ret\n"
  ".att_syntax prefix\n");

static uint64_t mix(uint64_t z) {
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}
static uint64_t nxt(uint64_t *s) { *s += 0x9e3779b97f4a7c15ULL; return mix(*s); }

static void start_state(uint64_t seed, struct state *t) {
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
}

static uint64_t fnv(uint64_t h, const uint8_t *p, size_t n) {
  for (size_t i = 0; i < n; i++) h = (h ^ p[i]) * 0x100000001b3ULL;
  return h;
}

int main(void) {
  uint8_t *page = mmap(NULL, 4096, PROT_READ | PROT_WRITE | PROT_EXEC,
                       MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (page == MAP_FAILED) { perror("mmap"); return 1; }
  if (!__builtin_cpu_supports("avx512f") || !__builtin_cpu_supports("avx512vl")) {
    fprintf(stderr, "needs AVX-512F and AVX-512VL\n");
    return 1;
  }
  int noop = getenv("U2_NOOP") != NULL;
  static char line[16384];
  while (fgets(line, sizeof line, stdin)) {
    char name[128], seedh[32], hex[128], kind[4];
    int idx;
    if (sscanf(line, "%127s %31s %127s %3s %d", name, seedh, hex, kind, &idx) != 5) continue;
    size_t n = noop ? 0 : strlen(hex) / 2;
    for (size_t i = 0; i < n; i++) { unsigned v; sscanf(hex + 2 * i, "%2x", &v); page[i] = v; }
    /* jmp qword ptr [rip+0]; .quad u2_back */
    page[n] = 0xff; page[n + 1] = 0x25; memset(page + n + 2, 0, 4);
    uint64_t back = (uint64_t)(uintptr_t)&u2_back;
    memcpy(page + n + 6, &back, 8);
    uint64_t seed = strtoull(seedh, NULL, 16);
    start_state(seed, &st);
    u2_flags_in = 0x202 | ((seed & 1) ? STATUS_FLAGS : 0);
    u2_call(&st, page);
    printf("%s\t", name);
    if (kind[0] == 'z')
      for (int j = 63; j >= 0; j--) printf("%02x", st.zmm[idx][j]);
    else
      printf("%016llx", (unsigned long long)st.gpr[idx]);
    uint64_t h = 0xcbf29ce484222325ULL;
    for (int k = 0; k < 32; k++) h = fnv(h, st.zmm[k], 64);
    for (int k = 0; k < 16; k++) h = fnv(h, (uint8_t *)&st.gpr[k], 8);
    printf("\t%016llx\t%s\n", (unsigned long long)h,
           ((u2_flags_out ^ u2_flags_in) & STATUS_FLAGS) ? "flags-changed" : "flags-kept");
  }
  return 0;
}
