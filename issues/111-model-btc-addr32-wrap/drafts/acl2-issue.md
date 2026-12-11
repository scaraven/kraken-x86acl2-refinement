**Title:** x86isa: `bt`/`bts`/`btr`/`btc` with a register bit offset and a 32-bit address size do not wrap the bit-string address at 2^32

With the address-size override (`67`) in 64-bit mode, x86isa adds the byte part of the bit offset to the 32-bit effective address as an unbounded integer. Real processors compute the whole address in 32 bits, so it wraps at 2^32. Where the sum leaves the 32-bit range, x86isa reads and writes a different byte from the one the CPU reads and writes, and CF differs.

**Evidence:** found while comparing x86isa with the [Kraken x86 semantics](https://github.com/AeneasVerif/kraken). Confirmed on an AMD EPYC 9254 under Linux 7.0, and by running the ACL2 model at acl2 `7b6e9d0703`.

**Disclosure:** <<your own sentence on what you checked yourself>> I found this with Claude Code (Claude Opus 5.5), which read the source, wrote the reproducers and drafted the rest of the text. I reviewed it and reran the reproducers. Corrections are welcome.

See the AI-generated report below.

<details>
<summary>generated report</summary>

**Where:** `books/projects/x86isa/machine/instructions/bit.lisp` (read at acl2 `7b6e9d0703`), in the memory (mod ≠ #b11) arm of `x86-bt-0F-A3`, `x86-bts-0F-AB`, `x86-btr-0F-B3` and `x86-btc-0F-BB`. The same line is at lines 174, 294, 427 and 560:

    (byte-addr (+ addr (floor bitOffset-int 8)))

`addr` comes from `x86-effective-addr`, which already reduces the base, index and displacement to the address size (32 bits under `67`). The term `(floor bitOffset-int 8)` can be as large as ±2^28 for a 32-bit offset and ±2^60 for a 64-bit one. It is then added with no reduction. The only check is `(signed-byte-p 64 byte-addr)`, followed by the canonical-address check in `rme-size-opt`.

**What the SDM says:** Vol. 1 §3.3.7: "In 64-bit mode, the effective address components are added and the effective address is truncated … before adding the full 64-bit segment base." For a bit-string operand the bit offset is one of those components. Vol. 2A §3.1.1.9 and the BT page give the accessed address as "Effective Address + (4 ∗ (BitOffset DIV 32))" for a 32-bit operand. The CPU computes that sum at the address size; the reproducer below shows it wrapping.

**Suggested fix:** reduce `byte-addr` to the effective address size before the access. That is `(loghead 32 …)` when the address size is 32, as under `67` in 64-bit mode or in 32-bit code, and `(loghead 16 …)` at 16. It should happen at all four sites, before the segment base is applied. In 64-bit mode without `67` nothing changes.

**Minimal reproducer (silicon):** `btc_addr32_wrap.c` (attached). It maps the pages at 0xFFFFF000 and 0x10000 and presets the target byte to 0x01. It then runs `addr32 bt*/btc dword [eax], ecx` (`67 0F xx 08`):

    btc wrap down eax=0x10 ecx=-0x100 [67 0F BB 08] completed, CF=1, byte at 0xfffffff0: 01 -> 00 (x86isa uses byte 0xfffffffffffffff0)
    bt  wrap down                     [67 0F A3 08] completed, CF=1, byte at 0xfffffff0: 01 -> 01 (x86isa uses byte 0xfffffffffffffff0)
    bts wrap down                     [67 0F AB 08] completed, CF=1, byte at 0xfffffff0: 01 -> 01 (x86isa uses byte 0xfffffffffffffff0)
    btr wrap down                     [67 0F B3 08] completed, CF=1, byte at 0xfffffff0: 01 -> 00 (x86isa uses byte 0xfffffffffffffff0)
    btc wrap up eax=0xfffffff0 ecx=0x80100         completed, CF=1, byte at 0x10010: 01 -> 00 (x86isa uses byte 0x100010010)
    btc control eax=0x10000 ecx=8                  completed, CF=1, byte at 0x10001: 01 -> 00 (x86isa uses byte 0x10001)

With eax = 0x10 and ecx = −0x100, the byte offset is −32. The CPU accesses 0x10 − 0x20 = 0xFFFFFFF0 (mod 2^32). With eax = 0xFFFFFFF0 and ecx = 0x80100, the byte offset is 0x10020 and the CPU accesses 0x10010. Nothing is mapped at the addresses x86isa computes, so the CPU never touched them.

**The model** (acl2 `7b6e9d0703`, `projects/x86isa/tools/execution/top`; `init-x86-state-64`, app-view, CR4 = 0x600, then `(x86-run 1 x86)`; script attached):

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

See `issues/acl2-runs/caseC.lsp`, cases D1–D4; output in `caseC.out`. <<paste the script here before posting>>

</details>
