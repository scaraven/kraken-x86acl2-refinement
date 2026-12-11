**Title:** x86isa: `bt`/`bts`/`btr`/`btc` with a memory bit base access one byte, so an operand straddling into an unmapped or non-canonical address does not fault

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

**Minimal reproducer (silicon):** `btc_word_access.c` (attached). It maps one page with the next page unmapped, and points `rdi` at the page's last byte with bit offset 0. Only bit 0 of that byte is involved.

    btcw %cx,(%rdi)  [66 0F BB 0F]       rdi=0x7c90808c9fff: SIGSEGV at 0x7c90808ca000
    btcl %ecx,(%rdi) [0F BB 0F]          rdi=0x7c90808c9fff: SIGSEGV at 0x7c90808ca000
    btcq %rcx,(%rdi) [48 0F BB 0F]       rdi=0x7c90808c9fff: SIGSEGV at 0x7c90808ca000
    btq  %rcx,(%rdi) [48 0F A3 0F]       rdi=0x7c90808c9fff: SIGSEGV at 0x7c90808ca000
    btsq %rcx,(%rdi) [48 0F AB 0F]       rdi=0x7c90808c9fff: SIGSEGV at 0x7c90808ca000
    btrq %rcx,(%rdi) [48 0F B3 0F]       rdi=0x7c90808c9fff: SIGSEGV at 0x7c90808ca000
    control: btcq, word inside page      rdi=0x7c90808c9ff8: completed, byte 00 -> 01

The fault address is the first byte of the next page. The processor touched bytes beyond the one that holds the bit.

**The model** (acl2 `7b6e9d0703`, app-view; script attached). App-view has no unmapped pages, so the analogue of the hole is the end of the canonical range: the 8-byte word at 0x7FFFFFFFFFFF runs into the non-canonical 0x800000000000.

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

See `issues/acl2-runs/caseC.lsp`, cases C1–C3; output in `caseC.out`. <<paste the script here before posting>>

</details>
