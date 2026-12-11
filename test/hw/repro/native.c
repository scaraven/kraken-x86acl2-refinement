/* Standalone native check of the non-agree reproducers (doc/evidence/hw-model.md): each case
 * runs one instruction directly on the CPU (no ptrace, no runner) with rflags set by popfq
 * and read back by pushfq, and prints the destination and the flags next to the values Kraken
 * and the x86isa model before stage P4's I-6 fix (round 4) gave for the same input (from the
 * vectors of RunCases.lean); the fixed model's values are in the runner section of repro.out.
 *
 * Build and run: gcc -O1 -o native test/hw/repro/native.c && ./native
 * Exit status: the number of cases where the CPU differs from the expected CPU column.
 */
#include <stdint.h>
#include <stdio.h>

#define FLAGS 0xcd5ULL /* CF PF AF ZF SF DF OF */

/* One instruction on rax (dest al/ax), count in cl when the text uses %cl. */
#define CASE(name, insn)                                                                \
  static void name(uint64_t *a, uint64_t c, uint64_t *f) {                             \
    uint64_t x = *a, fl = *f;                                                          \
    __asm__ volatile("pushq %[fl]\n\tpopfq\n\t" insn "\n\tpushfq\n\tpopq %[fl]"        \
                     : "+a"(x), [fl] "+r"(fl) : "c"(c) : "cc");                        \
    *a = x; *f = fl;                                                                   \
  }

CASE(rolb9, "rolb $9, %%al")
CASE(rorb9, "rorb $9, %%al")
CASE(rolw17, "rolw $17, %%ax")
CASE(rorw255, "rorw $255, %%ax")
CASE(rolbcl, "rolb %%cl, %%al")
CASE(rorwcl, "rorw %%cl, %%ax")

struct t {
  const char *text;
  void (*fn)(uint64_t *, uint64_t, uint64_t *);
  uint64_t a, c;
  uint64_t cpu_a, model_a, kraken_a; /* expected low 16 bits of rax; model_a: pre-fix model */
  int cpu_cf, model_cf;
};

int main(void) {
  /* Expected values: CPU per the Intel SDM (tempCOUNT = (COUNT & 0x1f) mod SIZE) and as the
   * runner measured; model = the pre-fix x86isa model's rotate_left_bits/rotate_right_bits,
   * which used the unreduced count (issue I-6, fixed in the translator in stage P4);
   * Kraken = BitVec.rotateLeft/rotateRight (count mod size). */
  struct t ts[] = {
    {"rolb $9, %al     al=0x80", rolb9, 0x80, 0, 0x01, 0x00, 0x01, 1, 0},
    {"rorb $9, %al     al=0x01", rorb9, 0x01, 0, 0x80, 0x00, 0x80, 1, 0},
    {"rolw $17, %ax    ax=0x8000", rolw17, 0x8000, 0, 0x0001, 0x0000, 0x0001, 1, 0},
    {"rorw $255, %ax   ax=0x0001", rorw255, 0x0001, 0, 0x0002, 0x0000, 0x0002, 0, 0},
    {"rolb %cl, %al    al=0x80 cl=9", rolbcl, 0x80, 9, 0x01, 0x00, 0x01, 1, 0},
    {"rorw %cl, %ax    ax=0x0001 cl=31", rorwcl, 0x0001, 31, 0x0002, 0x0000, 0x0002, 0, 0},
  };
  int bad = 0;
  for (unsigned i = 0; i < sizeof ts / sizeof ts[0]; i++) {
    struct t *t = &ts[i];
    uint64_t a = t->a, f = 0x202;
    t->fn(&a, t->c, &f);
    int ok = (a & 0xffff) == t->cpu_a && (int)(f & 1) == t->cpu_cf;
    bad += !ok;
    printf("%-34s CPU: %#06llx CF=%llu flags=%#05llx | expected CPU %#06llx CF=%d | pre-fix model %#06llx CF=%d | Kraken %#06llx  %s\n",
           t->text, (unsigned long long)(a & 0xffff), (unsigned long long)(f & 1),
           (unsigned long long)(f & FLAGS), (unsigned long long)t->cpu_a, t->cpu_cf,
           (unsigned long long)t->model_a, t->model_cf, (unsigned long long)t->kraken_a, ok ? "ok" : "UNEXPECTED");
  }
  return bad;
}
