In x86_64, `bt`/`bts`/`btr`/`btc` allow you to add an address-size override value (`67`) in order to truncate address calculations to only 32-bits. Therefore any address offset calculation will wrap around mod 2^32. However, x86isa ignores the address-size override and instead wraps mod 2^64, which causes the specifications to flip/clear/set the wrong bit address 

**Disclosure:** I found this with Claude Code (Claude Opus 5.5), which read the source, wrote the reproducers and drafted the rest of the text. Corrections are welcome. I have reviewed the text but cannot guarantee that the solution is the best one (or 100% correct). 

See the AI-generated report below.

<details>
<summary>generated report</summary>

**Where:** `books/projects/x86isa/machine/instructions/bit.lisp` (read at acl2 `7b6e9d0703`), in the memory (mod ≠ #b11) arm of `x86-bt-0F-A3`, `x86-bts-0F-AB`, `x86-btr-0F-B3` and `x86-btc-0F-BB`. The same line is at lines 174, 294, 427 and 560:

    (byte-addr (+ addr (floor bitOffset-int 8)))

`addr` comes from `x86-effective-addr`, which already reduces the base, index and displacement to the address size (32 bits under `67`). The term `(floor bitOffset-int 8)` can be as large as ±2^28 for a 32-bit offset and ±2^60 for a 64-bit one. It is then added with no reduction. The only check is `(signed-byte-p 64 byte-addr)`, followed by the canonical-address check in `rme-size-opt`.

**What the SDM says:** Vol. 1 §3.3.7: "In 64-bit mode, the effective address components are added and the effective address is truncated … before adding the full 64-bit segment base." For a bit-string operand the bit offset is one of those components. Vol. 2A §3.1.1.9 and the BT page give the accessed address as "Effective Address + (4 ∗ (BitOffset DIV 32))" for a 32-bit operand. The CPU computes that sum at the address size; the reproducer below shows it wrapping.

**Suggested fix:** reduce `byte-addr` to the effective address size before the access. That is `(loghead 32 …)` when the address size is 32, as under `67` in 64-bit mode or in 32-bit code, and `(loghead 16 …)` at 16. It should happen at all four sites, before the segment base is applied. In 64-bit mode without `67` nothing changes.

**Minimal reproducer (silicon):** `btc_addr32_wrap.c` (source at the end). It maps the pages at 0xFFFFF000 and 0x10000 and presets the target byte to 0x01. It then runs `addr32 bt*/btc dword [eax], ecx` (`67 0F xx 08`):

    btc wrap down eax=0x10 ecx=-0x100 [67 0F BB 08] completed, CF=1, byte at 0xfffffff0: 01 -> 00 (x86isa uses byte 0xfffffffffffffff0)
    bt  wrap down                     [67 0F A3 08] completed, CF=1, byte at 0xfffffff0: 01 -> 01 (x86isa uses byte 0xfffffffffffffff0)
    bts wrap down                     [67 0F AB 08] completed, CF=1, byte at 0xfffffff0: 01 -> 01 (x86isa uses byte 0xfffffffffffffff0)
    btr wrap down                     [67 0F B3 08] completed, CF=1, byte at 0xfffffff0: 01 -> 00 (x86isa uses byte 0xfffffffffffffff0)
    btc wrap up eax=0xfffffff0 ecx=0x80100         completed, CF=1, byte at 0x10010: 01 -> 00 (x86isa uses byte 0x100010010)
    btc control eax=0x10000 ecx=8                  completed, CF=1, byte at 0x10001: 01 -> 00 (x86isa uses byte 0x10001)

With eax = 0x10 and ecx = −0x100, the byte offset is −32. The CPU accesses 0x10 − 0x20 = 0xFFFFFFF0 (mod 2^32). With eax = 0xFFFFFFF0 and ecx = 0x80100, the byte offset is 0x10020 and the CPU accesses 0x10010. Nothing is mapped at the addresses x86isa computes, so the CPU never touched them.

**The model** (acl2 `7b6e9d0703`, `projects/x86isa/tools/execution/top`; `init-x86-state-64`, app-view, CR4 = 0x600, then `(x86-run 1 x86)`; script at the end):

    D1 addr32 btc dword [eax], ecx; eax = 0x10, ecx = -0x100:
      ms = NIL  fault = NIL  rip = 401004
      mem[FFFFFFF0]: 0 -> 0          mem[FFFFFFFFFFFFFFF0]: 0 -> 1
    D2 addr32 btc dword [eax], ecx; eax = 0xFFFFFFF0, ecx = 0x80100:
      ms = NIL  fault = NIL  rip = 401004
      mem[10010]: 0 -> 0             mem[100010010]: 0 -> 1
    D3 control, eax = 0x10000, ecx = 8:  mem[10001]: 0 -> 1

x86isa toggles the bit at 0xFFFFFFFFFFFFFFF0 and at 0x100010010, and leaves the bytes the CPU changes untouched. `bts` (case D4 in the script) behaves the same way.

**Wider evidence:** in a differential harness over a Lean translation of x86isa, three `addr32 btc` probes that wrap fault in the model, which has finite memory, and complete on the CPU. Five probes that do not wrap agree.

Found while proving a refinement between an x86-64 semantics in Lean ([Kraken](https://github.com/AeneasVerif/kraken)) and x86isa. Kraken wraps the address, so the two disagree on these inputs. The fix is independent of #2066, which corrected the bit number for negative offsets.

</details>

<details>
<summary>ACL2 script</summary>

Run with `(ld "caseD.lsp")` in a `saved_acl2` built from acl2 `7b6e9d0703` with `projects/x86isa/tools/execution/top` certified.

```lisp
; addr32 bt*/btc [m], r: the bit-string address is not wrapped at 2^32 (cases D1-D4).
(include-book "projects/x86isa/tools/execution/top" :dir :system :ttags :all)
(in-package "X86ISA")
(set-inhibit-output-lst '(proof-tree prove event summary))

(defun read-bytes (addr n x86)
  (declare (xargs :mode :program :stobjs x86))
  (if (zp n) nil
    (cons (memi (logand addr #xFFFFFFFFFFFF) x86) (read-bytes (1+ addr) (1- n) x86))))

(defun code-alist (addr code)
  (declare (xargs :mode :program))
  (if (endp code) nil (cons (cons addr (car code)) (code-alist (1+ addr) (cdr code)))))

(defun show (label addrs x86)
  (declare (xargs :mode :program :stobjs x86))
  (if (endp addrs) nil
    (prog2$ (cw "  ~s0 mem[~x1] = ~x2~%" label (car addrs) (memi (logand (car addrs) #xFFFFFFFFFFFF) x86))
            (show label (cdr addrs) x86))))

(defun run-case (name code gprs cr4 mem watch x86)
  (declare (xargs :mode :program :stobjs x86))
  (b* ((start #x401000)
       ((mv flg x86)
        (init-x86-state-64 nil start gprs (acons #.*cr4* cr4 nil)
                           nil nil nil nil nil 2
                           (append (code-alist start code) mem) x86))
       (- (cw "~%==== ~s0 ====~%" name))
       (- (cw "init flg = ~x0  app-view = ~x1  64-bit-modep = ~x2  cr4 = ~x3~%"
              flg (app-view x86) (64-bit-modep x86) (ctri #.*cr4* x86)))
       (- (show "before" watch x86))
       (x86 (x86-run 1 x86))
       (- (cw "after : ms = ~x0~%" (ms x86)))
       (- (cw "after : fault = ~x0~%" (fault x86)))
       (- (cw "after : rip = ~x0  CF = ~x1~%" (rip x86) (flgi :cf x86)))
       (- (show "after " watch x86)))
    x86))

(set-print-base 16 state)

; D1: addr32 btc dword [eax], ecx (67 0F BB 08), eax = 0x10, ecx = -0x100 (bit offset -256 = byte -32).
; The CPU computes the address in 32 bits: 0x10 - 0x20 = 0xFFFFFFF0.
(run-case "D1 addr32 btc dword [eax], ecx; eax = 0x10, ecx = -0x100 (wraps down)"
          '(#x67 #x0F #xBB #x08)
          (acons #.*rax* #x10 (acons #.*rcx* #xFFFFFF00 (acons #.*rsp* #x7FFFFFFF0000 nil)))
          #x600 nil '(#xFFFFFFF0 #xFFFFFFFFFFFFFFF0) x86)
; D2: addr32 btc dword [eax], ecx, eax = 0xFFFFFFF0, ecx = 0x80100 (byte +0x10020).
; The CPU's address is (0xFFFFFFF0 + 0x10020) mod 2^32 = 0x10010.
(run-case "D2 addr32 btc dword [eax], ecx; eax = 0xFFFFFFF0, ecx = 0x80100 (wraps up)"
          '(#x67 #x0F #xBB #x08)
          (acons #.*rax* #xFFFFFFF0 (acons #.*rcx* #x80100 (acons #.*rsp* #x7FFFFFFF0000 nil)))
          #x600 nil '(#x10010 #x100010010) x86)
; D3: control without a wrap: eax = 0x10000, ecx = 8 -> bit 0 of byte 0x10001.
(run-case "D3 control: addr32 btc dword [eax], ecx; eax = 0x10000, ecx = 8"
          '(#x67 #x0F #xBB #x08)
          (acons #.*rax* #x10000 (acons #.*rcx* 8 (acons #.*rsp* #x7FFFFFFF0000 nil)))
          #x600 nil '(#x10001) x86)

; D4 (memory is kept from D1, so "before" is already 1 here): the same as D1 for bts (67 0F AB 08): the set lands on the unwrapped byte too.
(run-case "D4 addr32 bts dword [eax], ecx; eax = 0x10, ecx = -0x100 (wraps down)"
          '(#x67 #x0F #xAB #x08)
          (acons #.*rax* #x10 (acons #.*rcx* #xFFFFFF00 (acons #.*rsp* #x7FFFFFFF0000 nil)))
          #x600 nil '(#xFFFFFFF0 #xFFFFFFFFFFFFFFF0) x86)
```

</details>

<details>
<summary>btc_addr32_wrap.c</summary>

```c
// addr32 bt/bts/btr/btc dword [eax], ecx in 64-bit mode: the CPU wraps the
// bit-string address (base + offset DIV 8) at 2^32. Build: gcc -O1 -o btc_addr32_wrap btc_addr32_wrap.c
#define _GNU_SOURCE
#include <stdio.h>
#include <stdint.h>
#include <signal.h>
#include <setjmp.h>
#include <sys/mman.h>
static sigjmp_buf jb; static volatile void *fault_addr;
static void on_segv(int s, siginfo_t *si, void *u) { (void)s; (void)u; fault_addr = si->si_addr; siglongjmp(jb, 1); }
static void *map_at(uintptr_t a) {
  void *p = mmap((void *)a, 0x1000, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
  if (p != (void *)a) { perror("mmap"); return 0; }
  return p;
}
#define RUN(name, insn, eax, ecx, cpu_byte, acl2_byte) do { \
  volatile uint8_t *b_ = (volatile uint8_t *)(uintptr_t)(cpu_byte); *b_ = 0x01; uint8_t before_ = *b_; \
  unsigned char cf_ = 9; \
  if (sigsetjmp(jb, 1) == 0) { \
    __asm__ volatile(insn "\n\tsetc %0" : "=r"(cf_) : "a"((uint64_t)(eax)), "c"((uint64_t)(ecx)) : "memory", "cc"); \
    printf("%-46s completed, CF=%u, byte at 0x%lx: %02x -> %02x (x86isa uses byte 0x%lx)\n", \
           name, cf_, (unsigned long)(cpu_byte), before_, *b_, (unsigned long)(acl2_byte)); \
  } else printf("%-46s SIGSEGV at %p\n", name, fault_addr); } while (0)
int main(void) {
  struct sigaction sa = {0}; sa.sa_sigaction = on_segv; sa.sa_flags = SA_SIGINFO; sigaction(SIGSEGV, &sa, 0);
  if (!map_at(0xfffff000) || !map_at(0x10000)) return 1;
  // The selected byte is preset to 0x01 (bit 0 set), so CF = 1 shows which byte the CPU read.
  // eax = 0x10, ecx = -0x100: bit offset -256 -> byte offset -32; 0x10 - 0x20 = 0xFFFFFFF0 (mod 2^32).
  RUN("btc wrap down eax=0x10 ecx=-0x100 [67 0F BB 08]", ".byte 0x67,0x0f,0xbb,0x08", 0x10, 0xffffff00u, 0xfffffff0, 0xfffffffffffffff0ul);
  RUN("bt  wrap down                     [67 0F A3 08]", ".byte 0x67,0x0f,0xa3,0x08", 0x10, 0xffffff00u, 0xfffffff0, 0xfffffffffffffff0ul);
  RUN("bts wrap down                     [67 0F AB 08]", ".byte 0x67,0x0f,0xab,0x08", 0x10, 0xffffff00u, 0xfffffff0, 0xfffffffffffffff0ul);
  RUN("btr wrap down                     [67 0F B3 08]", ".byte 0x67,0x0f,0xb3,0x08", 0x10, 0xffffff00u, 0xfffffff0, 0xfffffffffffffff0ul);
  // eax = 0xFFFFFFF0, ecx = 0x80100: byte offset 0x10020; (0xFFFFFFF0 + 0x10020) mod 2^32 = 0x10010.
  RUN("btc wrap up eax=0xfffffff0 ecx=0x80100",          ".byte 0x67,0x0f,0xbb,0x08", 0xfffffff0u, 0x80100, 0x10010, 0x100010010ul);
  // control: no wrap.
  RUN("btc control eax=0x10000 ecx=8",                   ".byte 0x67,0x0f,0xbb,0x08", 0x10000, 8, 0x10001, 0x10001);
  return 0;
}
```

</details>
