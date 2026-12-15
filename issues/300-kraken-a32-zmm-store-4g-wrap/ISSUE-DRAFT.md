<!--
DRAFT: a new issue for https://github.com/AeneasVerif/kraken. Not posted.
Duplicate search (2026-12-15, gh search issues --include-prs, queries: "4 GiB", "addr32", "storeAvx",
"address size", "wrap", "AVX-512"): no issue covers this. Closest: #330 (fuzz AVX-512), #90 (address-size
inference, closed), #247 and #252 (addr32 rep string instructions).

Suggested title:
  x64: a 512-bit store with a 32-bit address that crosses 4 GiB completes in Kraken; Zen 4 faults

Kraken CONTRIBUTING.md ("Automatically generated content") requires:
  - generated prose in GitHub text goes inside a <details> block, so nobody has to guess what is human;
  - the workflow and the parts it produced are disclosed;
  - the author has reviewed, understood and can defend everything;
  - a human reply gets a human reply (no automated follow-up).
So, before posting:
  1. Rewrite the visible part above the <details> block in your own words. The text there is only a
     suggestion and was itself generated.
  2. Fill in the disclosure line: say what you checked yourself.
  3. Run the reproducer on an AVX-512 machine: gcc -O1 -mavx512f -o a32wrap a32wrap.c && ./a32wrap
     (issues/300-kraken-a32-zmm-store-4g-wrap/ in kraken-x86acl2-refinement) and compare with a32wrap.out.
  4. Delete this HTML comment.
-->

Kraken's `storeAvx` ([`Semantics.lean` L291](https://github.com/AeneasVerif/kraken/blob/2d43729d743c5c28a1f66ccb71de275c95ddcc2e/Kraken/X64/Semantics.lean#L291)) writes the bytes `[EA, EA+64)` of a zmm store in a straight line, and the address-size truncation ([L318](https://github.com/AeneasVerif/kraken/blob/2d43729d743c5c28a1f66ccb71de275c95ddcc2e/Kraken/X64/Semantics.lean#L318)) is applied to EA only. With a `67` prefix and EA in the last 32 bytes below 2^32, the store therefore completes in Kraken, writing above 4 GiB. On an AMD Zen 4 CPU the same instruction faults: the upper 32-byte half's address is computed mod 2^32 and lands in page 0. Since the manuals do not say what one access that runs past 4 GiB should do, it may be best to return `unimplemented` for this case rather than pick one behaviour.

Disclosure: Claude Code (Claude Opus 5.5) wrote the hardware differential test that found this, the C reproducer, and everything inside the details block. I checked: _<fill in>_.

<details>
<summary>generated explanation</summary>

### The case

`vmovdqu32` or `vmovups` storing a zmm register, with the address-size prefix `67`, at EA = 2^32 − k:

| k | Kraken (main `2d43729d`) | AMD EPYC 9254 (Zen 4) |
|---|---|---|
| 1 to 32 | writes `[EA, EA+64)`, including bytes at `0x100000000` and above; the step completes | SIGSEGV at `si_addr = 32 − k` (page 0, never mapped on Linux) |
| 33 to 63 | writes `[EA, EA+64)` | the same: writes across 4 GiB, no fault |

For example, `67 62 f1 7e 48 7f 34 25 ee ff ff ff` (`addr32 vmovdqu32 %zmm6, 0xffffffee`): Kraken writes `0xffffffee` to `0x10000002d` and continues; the CPU faults at `0xe`, which is `(EA + 32) mod 2^32`.

On the same CPU, every other access we tried crosses 4 GiB in a straight line, as Kraken says: the 512-bit load, 256- and 128-bit EVEX and VEX loads and stores, and GPR `movq`. Only the 512-bit store wraps, and only when its upper half starts at or above 2^32. This matches a store executed as two 256-bit halves, each with its start address formed in 32 bits.

In Kraken, `require_access` ([`Effects.lean` L36](https://github.com/AeneasVerif/kraken/blob/2d43729d743c5c28a1f66ccb71de275c95ddcc2e/Kraken/Effects.lean#L36)) splits an access only where it wraps at 2^64.

### Reproduction

`a32wrap.c` maps `0xfffff000` to `0x100001000`, runs each access at EA = 2^32 − k for k = 1 up to its size, and prints `ok` or the fault address:

```
$ gcc -O1 -mavx512f -o a32wrap a32wrap.c && ./a32wrap      # AMD EPYC 9254, Linux
vmovdqu32 zmm store        k=1:fault@0x1f k=2:fault@0x1e ... k=31:fault@0x1 k=32:fault@0
vmovdqu32 zmm load         all ok (no wrap)
vmovups zmm store          k=1:fault@0x1f ... k=32:fault@0
vmovdqu32 ymm store        all ok (no wrap)
vmovdqu32 ymm load         all ok (no wrap)
vmovdqu ymm store (VEX)    all ok (no wrap)
vmovdqu32 xmm store        all ok (no wrap)
movq store                 all ok (no wrap)
movq load                  all ok (no wrap)
```

<details><summary>a32wrap.c</summary>

```c
#define _GNU_SOURCE
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>

static sigjmp_buf env;
static volatile uint64_t faddr;
static void h(int s, siginfo_t *si, void *u) { (void)s; (void)u; faddr = (uint64_t)si->si_addr; siglongjmp(env, 1); }

#define OP(name, insn) static void name(uint32_t ea) { __asm__ volatile(insn :: "a"(ea) : "memory", "rcx"); }
OP(st64, "addr32 vmovdqu32 %%zmm0, (%%eax)")
OP(ld64, "addr32 vmovdqu32 (%%eax), %%zmm1")
OP(st64u, "addr32 vmovups %%zmm0, (%%eax)")
OP(st32, "addr32 vmovdqu32 %%ymm0, (%%eax)")
OP(ld32, "addr32 vmovdqu32 (%%eax), %%ymm1")
OP(st16, "addr32 vmovdqu32 %%xmm0, (%%eax)")
OP(st8g, "addr32 movq %%rcx, (%%eax)")
OP(ld8g, "addr32 movq (%%eax), %%rcx")
OP(st32v, "addr32 vmovdqu %%ymm0, (%%eax)")

struct op { const char *name; void (*f)(uint32_t); int size; };

int main(void) {
  if (mmap((void *)0xfffff000UL, 0x2000, PROT_READ | PROT_WRITE,
           MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0) != (void *)0xfffff000UL) {
    perror("mmap"); return 1;
  }
  struct sigaction sa; memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = h; sa.sa_flags = SA_SIGINFO | SA_NODEFER;
  sigaction(SIGSEGV, &sa, 0); sigaction(SIGBUS, &sa, 0);
  struct op ops[] = {{"vmovdqu32 zmm store", st64, 64}, {"vmovdqu32 zmm load", ld64, 64},
                     {"vmovups zmm store", st64u, 64}, {"vmovdqu32 ymm store", st32, 32},
                     {"vmovdqu32 ymm load", ld32, 32}, {"vmovdqu ymm store (VEX)", st32v, 32},
                     {"vmovdqu32 xmm store", st16, 16},
                     {"movq store", st8g, 8}, {"movq load", ld8g, 8}};
  for (unsigned i = 0; i < sizeof ops / sizeof *ops; i++) {
    printf("%-26s", ops[i].name);
    int faults = 0;
    for (int k = 1; k <= 64; k++) {
      if (k >= ops[i].size + 1) break;
      uint32_t ea = (uint32_t)(0x100000000ULL - k);
      if (sigsetjmp(env, 1)) { printf(" k=%d:fault@%#lx", k, (unsigned long)faddr); faults++; continue; }
      ops[i].f(ea);
    }
    printf("%s\n", faults ? "" : " all ok (no wrap)");
  }
  return 0;
}
```

</details>

### What the manuals say

Intel SDM (325462-084US), Vol. 1 §3.3.7: "Address calculations are first truncated to the effective address size of the current mode [...], as overridden by any address-size prefix. The result is then zero-extended to the full 64-bit address width. [...] a 32-bit address generated in 64-bit mode can access only the low 4 GBytes of the 64-bit mode effective addresses." AMD APM Vol. 1 §2.2.3.1 says the same.

Neither says what happens to the bytes of one access that runs past 2^32. Read per byte, Kraken's linear write is wrong, but Zen 4 breaks that reading too (the k = 33 to 63 stores, 256-bit stores, `movq`). Read as a statement about the computed address, it supports Kraken, and Zen 4's wrap of the second half is a microarchitectural behaviour. The `VMOVDQU32` pseudocode treats the destination as one 512-bit operand, and its exception class (E4.nb) says nothing about 4 GiB.

### Possible changes

- Return `unimplemented` for an address-size-32 access whose bytes cross 2^32. This is vendor-neutral.
- Or exclude such accesses in the step relation.

Modelling Zen 4's two halves would make Kraken AMD-specific.

### How it was found

A hardware differential test ran generated instructions on the CPU and in Kraken's interpreter and compared the results. It found 23 vectors of this shape (`vmovdqu32` and `vmovups`, zmm0-15 and zmm16-31); in each, the fault address was Kraken's first written byte + 32 − 2^32. The 108 vectors of the same shapes with EA below 2^32 − 32 agreed. Part of the [kraken-x86acl2-refinement](https://github.com/scaraven/kraken-x86acl2-refinement) repository.

### Not checked

- An Intel CPU with AVX-512, and other AMD generations.
- Kraken's side was executed at an older revision (`5b3a3cbd` plus #274). On main `2d43729d` it was checked by reading: `storeAvx` is unchanged and `require_access` has the same logic.
- Compilers essentially never emit a `67`-prefixed AVX-512 store, so this matters for hand-written assembly.

</details>
