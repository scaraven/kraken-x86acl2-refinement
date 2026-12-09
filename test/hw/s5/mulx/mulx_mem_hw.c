/* Stage S5: test/hw/vex/vex_gpr_hw.c with a data page. Run one instruction on this CPU with all
 * GPRs but rsp seeded and the 16 data bytes at DATA, and print the sixteen GPRs afterwards (rsp
 * printed as 0). Input lines (EmitMulxM.lean): name, hex bytes, sixteen hex GPR values in encoding
 * order (rax rcx rdx rbx rsp rbp rsi rdi r8..r15), sixteen more (ignored), the data bytes in hex.
 * Output: name, then the sixteen values after, tab-separated.
 * The generated function saves the callee-saved registers and the output pointer, loads the
 * fifteen GPRs with movabs, runs the instruction, pushes the fifteen GPRs, and stores them. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

static uint8_t *p;
static void b(int x) { *p++ = (uint8_t)x; }
static void q(uint64_t v) { memcpy(p, &v, 8); p += 8; }
static void push(int r) { if (r >= 8) b(0x41); b(0x50 + (r & 7)); }
static void pop(int r) { if (r >= 8) b(0x41); b(0x58 + (r & 7)); }

#define DATA 0x7ffe00002000ULL

int main(void) {
  uint8_t *data = mmap((void *)DATA, 4096, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
  if (data != (uint8_t *)DATA) { perror("mmap data"); return 1; }
  uint8_t *code = mmap(NULL, 4096, PROT_READ | PROT_WRITE | PROT_EXEC,
                       MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (code == MAP_FAILED) { perror("mmap"); return 1; }
  static char line[1 << 16];
  while (fgets(line, sizeof line, stdin)) {
    char *save, *name = strtok_r(line, "\t\n", &save), *hx = strtok_r(NULL, "\t\n", &save);
    if (!name || !hx) continue;
    uint64_t in[16], out[16];
    for (int k = 0; k < 16; k++) {
      char *f = strtok_r(NULL, "\t\n", &save);
      if (!f) { fprintf(stderr, "%s: short line\n", name); return 1; }
      in[k] = strtoull(f, NULL, 16);
    }
    for (int k = 0; k < 16; k++) strtok_r(NULL, "\t\n", &save);   /* Kraken's result */
    char *dh = strtok_r(NULL, "\t\n", &save);
    if (!dh || strlen(dh) != 32) { fprintf(stderr, "%s: no data bytes\n", name); return 1; }
    for (int j = 0; j < 16; j++) {
      char t[3] = {dh[2 * j], dh[2 * j + 1], 0};
      data[j] = (uint8_t)strtol(t, NULL, 16);
    }
    p = code;
    int cs[6] = {3, 5, 12, 13, 14, 15};           /* rbx rbp r12-r15 */
    for (int j = 0; j < 6; j++) push(cs[j]);
    push(7);                                        /* rdi = out */
    for (int k = 0; k < 16; k++) {
      if (k == 4) continue;
      b(0x48 | (k >= 8)); b(0xb8 + (k & 7)); q(in[k]);  /* movabs */
    }
    for (size_t j = 0; j + 1 < strlen(hx); j += 2) {
      char t[3] = {hx[j], hx[j + 1], 0};
      b((int)strtol(t, NULL, 16));
    }
    for (int k = 15; k >= 0; k--) if (k != 4) push(k);  /* rax on top */
    b(0x48); b(0x8b); b(0x84); b(0x24); uint32_t d = 15 * 8; memcpy(p, &d, 4); p += 4; /* mov rax,[rsp+120] */
    for (int k = 0; k < 16; k++) {
      if (k == 4) continue;
      pop(1);                                       /* rcx = value of register k */
      b(0x48); b(0x89); b(0x88); uint32_t o = 8 * k; memcpy(p, &o, 4); p += 4; /* mov [rax+o],rcx */
    }
    pop(7);
    for (int j = 5; j >= 0; j--) pop(cs[j]);
    b(0xc3);
    out[4] = 0;
    ((void (*)(uint64_t *))code)(out);
    out[4] = 0;
    printf("%s", name);
    for (int k = 0; k < 16; k++) printf("\t%016llx", (unsigned long long)out[k]);
    printf("\n");
  }
  return 0;
}
