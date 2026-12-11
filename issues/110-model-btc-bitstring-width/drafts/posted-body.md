When executing `bt`/`bts`/`btr`/`btc` with a memory bit base and a register bit offset, x86isa will only fetch/read/write the byte that holds the selected bit. However, real processors will access the operand-size word that holds the bit. Therefore a word that spills over into unmapped/non-canonical memory will fault on a CPU, while x86isa completes. 

Intel's SDM states that the CPU "may access 4 bytes, ... even when only a single byte needs to be accessed", so this is a vague issue, however, my hardware does indeed fault and I'm treating the real behaviour as the ground truth.  

**Evidence:** found while comparing x86isa with the [Kraken x86 semantics](https://github.com/AeneasVerif/kraken). Confirmed on an AMD EPYC 9254 under Linux 7.0, and by running the ACL2 model at acl2 `7b6e9d0703`.

**Disclosure:** I found this with Claude Code (Claude Opus 5.5), which read the source, wrote the reproducers and drafted the rest of the text. I reviewed the issue and wrote most of the text above. Corrections are welcome.

See the AI-generated report below.

<details>
<summary>generated report</summary>

**Where:** `books/projects/x86isa/machine/instructions/bit.lisp` (read at acl2 `7b6e9d0703`), in the memory arm of `x86-bt-0F-A3`, `x86-bts-0F-AB`, `x86-btr-0F-B3` and `x86-btc-0F-BB`. In `x86-btc-0F-BB` (lines 554–566 and 596–597):

    (bitNumber (mod bitOffset-int 8))
    (byte-addr (+ addr (floor bitOffset-int 8)))
    ... (rme-size-opt proc-mode 1 byte-addr seg-reg :r inst-ac? x86 :check-canonicity t)
    ...
    (wme-size proc-mode 1 byte-addr seg-reg (loghead 8 val) inst-ac? x86)

The bit and CF are right. Only the width of the access differs from hardware.

**What the SDM says:** BT (and BTS/BTR/BTC), Vol. 2A: "When accessing a bit in memory, the processor may access 4 bytes starting from the memory address for a 32-bit operand size, using by the following relationship: Effective Address + (4 ∗ (BitOffset DIV 32)) Or, it may access 2 bytes … Effective Address + (2 ∗ (BitOffset DIV 16)). It may do so even when only a single byte needs to be accessed to reach the given bit. When using this bit addressing mechanism, software should avoid referencing areas of memory close to address space holes."

So the SDM allows both widths. The processor tested here always uses the wide one, for every operand size including 16 bits.

**Possible fixes,** for the maintainers to choose from:
1. Access the operand-size word at `addr + operand-size * floor(bitOffset-int / (8 * operand-size))`, as the SDM's relationship gives it. A read-modify-write of that word would match the processor tested here.
2. Keep the one-byte access, and document it next to the other places where x86isa picks one of the SDM's permitted behaviours.

**Minimal reproducer (silicon):** `btc_word_access.c` (source at the end). It maps one page with the next page unmapped, and points `rdi` at the page's last byte with bit offset 0. Only bit 0 of that byte is involved.

    btcw %cx,(%rdi)  [66 0F BB 0F]       rdi=0x7c90808c9fff: SIGSEGV at 0x7c90808ca000
    btcl %ecx,(%rdi) [0F BB 0F]          rdi=0x7c90808c9fff: SIGSEGV at 0x7c90808ca000
    btcq %rcx,(%rdi) [48 0F BB 0F]       rdi=0x7c90808c9fff: SIGSEGV at 0x7c90808ca000
    btq  %rcx,(%rdi) [48 0F A3 0F]       rdi=0x7c90808c9fff: SIGSEGV at 0x7c90808ca000
    btsq %rcx,(%rdi) [48 0F AB 0F]       rdi=0x7c90808c9fff: SIGSEGV at 0x7c90808ca000
    btrq %rcx,(%rdi) [48 0F B3 0F]       rdi=0x7c90808c9fff: SIGSEGV at 0x7c90808ca000
    control: btcq, word inside page      rdi=0x7c90808c9ff8: completed, byte 00 -> 01

The fault address is the first byte of the next page. The processor touched bytes beyond the one that holds the bit.

**The model** (acl2 `7b6e9d0703`, app-view; script at the end). App-view has no unmapped pages, so the analogue of the hole is the end of the canonical range: the 8-byte word at 0x7FFFFFFFFFFF runs into the non-canonical 0x800000000000.

    C1 btc qword [rdi], rcx (48 0F BB 0F); rdi = 0x7FFFFFFFFFFF, rcx = 0:
      ms = NIL  fault = NIL  rip = 401004  CF = 0
      mem[7FFFFFFFFFFF]: 0 -> 1
    C3 bt qword [rdi], rcx (48 0F A3 0F), same address:
      ms = NIL  fault = NIL  CF = 1

A processor with 48-bit linear addresses accesses the 8 bytes from 0x7FFFFFFFFFFF and raises #GP for the non-canonical part. The host above has 5-level paging, so the silicon reproducer uses a page hole instead.

**Wider evidence:** in a differential harness over a Lean translation of x86isa, six probes at the start and end of a mapped heap (`btc` at 16, 32 and 64 bits, offsets 0 and −1) raise #PF on the CPU and complete in the model. 98 in-range `btc` probes agree.

Found while proving a refinement between an x86-64 semantics in Lean ([Kraken](https://github.com/AeneasVerif/kraken)) and x86isa. Kraken accesses the operand word, so the two disagree on these inputs. Kraken faults there, so no proof is affected.

</details>

<details>
<summary>ACL2 script</summary>

Run with `(ld "caseCw.lsp")` in a `saved_acl2` built from acl2 `7b6e9d0703` with `projects/x86isa/tools/execution/top` certified.

```lisp
; bt*/btc [m], r access one byte (cases C1-C3).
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

; C1: btc [rdi], rcx (48 0F BB 0F), rdi = 2^47 - 1, rcx = 0. The bit is bit 0 of byte 0x7FFFFFFFFFFF.
; The 8-byte operand word starts at 0x7FFFFFFFFFFF and runs into the non-canonical 0x800000000000.
(run-case "C1 btc qword [rdi], rcx; rdi = 0x7FFFFFFFFFFF (word crosses the canonical boundary)"
          '(#x48 #x0F #xBB #x0F)
          (acons #.*rdi* #x7FFFFFFFFFFF (acons #.*rcx* 0 (acons #.*rsp* #x7FFFFFFF0000 nil)))
          #x600 nil '(#x7FFFFFFFFFFF) x86)
; C3: bt qword [rdi], rcx (48 0F A3 0F), the same address: a read-only access, also one byte.
(run-case "C3 bt qword [rdi], rcx; rdi = 0x7FFFFFFFFFFF"
          '(#x48 #x0F #xA3 #x0F)
          (acons #.*rdi* #x7FFFFFFFFFFF (acons #.*rcx* 0 (acons #.*rsp* #x7FFFFFFF0000 nil)))
          #x600 '((#x7FFFFFFFFFFF . 1)) '(#x7FFFFFFFFFFF) x86)
; C2: control, btc qword [rdi], rcx with the word inside canonical memory.
(run-case "C2 control: btc qword [rdi], rcx; rdi = 0x10000"
          '(#x48 #x0F #xBB #x0F)
          (acons #.*rdi* #x10000 (acons #.*rcx* 0 (acons #.*rsp* #x7FFFFFFF0000 nil)))
          #x600 nil '(#x10000) x86)
```

</details>

<details>
<summary>btc_word_access.c</summary>

```c
// btc [rdi], rcx (0F BB /r) with the bit in the last byte of a mapped page:
// the CPU accesses the whole operand word and faults on the unmapped next page.
// Build: gcc -O1 -o btc_word_access btc_word_access.c
#define _GNU_SOURCE
#include <stdio.h>
#include <stdint.h>
#include <signal.h>
#include <setjmp.h>
#include <sys/mman.h>
static sigjmp_buf jb; static volatile void *fault_addr;
static void on_segv(int s, siginfo_t *si, void *u) { (void)s; (void)u; fault_addr = si->si_addr; siglongjmp(jb, 1); }
#define CASE(name, insn, ptr, off) do { \
  volatile uint8_t *b_ = (volatile uint8_t *)(ptr); uint8_t before_ = *b_; \
  if (sigsetjmp(jb, 1) == 0) { \
    __asm__ volatile(insn :: "D"(ptr), "c"((uint64_t)(off)) : "memory", "cc"); \
    printf("%-36s rdi=%p: completed, byte %02x -> %02x\n", name, (void *)(ptr), before_, *b_); \
  } else printf("%-36s rdi=%p: SIGSEGV at %p\n", name, (void *)(ptr), fault_addr); } while (0)
int main(void) {
  struct sigaction sa = {0}; sa.sa_sigaction = on_segv; sa.sa_flags = SA_SIGINFO; sigaction(SIGSEGV, &sa, 0);
  uint8_t *p = mmap(0, 0x2000, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (p == MAP_FAILED) { perror("mmap"); return 1; }
  munmap(p + 0x1000, 0x1000);              // the page after p is unmapped
  uint8_t *last = p + 0xfff;                // bit 0 of this byte is the selected bit (offset 0)
  CASE("btcw %cx,(%rdi)  [66 0F BB 0F]",  ".byte 0x66,0x0f,0xbb,0x0f", last, 0);
  CASE("btcl %ecx,(%rdi) [0F BB 0F]",     ".byte 0x0f,0xbb,0x0f", last, 0);
  CASE("btcq %rcx,(%rdi) [48 0F BB 0F]",  ".byte 0x48,0x0f,0xbb,0x0f", last, 0);
  CASE("btq  %rcx,(%rdi) [48 0F A3 0F]",  ".byte 0x48,0x0f,0xa3,0x0f", last, 0);
  CASE("btsq %rcx,(%rdi) [48 0F AB 0F]",  ".byte 0x48,0x0f,0xab,0x0f", last, 0);
  CASE("btrq %rcx,(%rdi) [48 0F B3 0F]",  ".byte 0x48,0x0f,0xb3,0x0f", last, 0);
  CASE("control: btcq, word inside page", ".byte 0x48,0x0f,0xbb,0x0f", p + 0xff8, 0);
  return 0;
}
```

</details>
