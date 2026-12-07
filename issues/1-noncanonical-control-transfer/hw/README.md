# Issue 1 on real hardware

Native execution, not simulation. Host: AMD EPYC 9254 (Zen 4), Linux 7.0.0-42, **5-level paging
active** (`probe_width.c`: an mmap with a 2^56 hint returns an address above 2^47). So on this host
canonical means 57-bit: 2^47 is canonical, 2^56 is not. x86isa models 48-bit canonicality, which is
what a 4-level-paging machine has.

```sh
gcc -O0 probe_width.c -o probe_width && ./probe_width
gcc -O0 -no-pie -Wall probe.c -o probe && ./probe
```

`probe.c` runs each case in an asm stub. A fault arrives as a signal on an alternate stack. The handler
records `REG_TRAPNO` (13 #GP, 12 #SS, 14 #PF), `REG_RIP` and `REG_RSP` and siglongjmps back.
`probe.out` holds one run. Three runs were identical up to ASLR stack addresses.

| case | result | meaning |
|---|---|---|
| `jmp *%rdi`, `call *%rdi`, `ret` to 2^56 (non-canonical) | #GP(0), RIP = the branch instruction; for `call` RSP unchanged (nothing pushed); for `ret` RSP unchanged (nothing popped) | The fault is precise and belongs to the branch, not the target: the SDM's "IF tempRIP is not canonical THEN #GP(0)" |
| same three to 0x1000 (canonical, unmapped) | #PF, RIP = target; `call` pushed its return address | control: a canonical target transfers, then faults on fetch |
| `jmp`/`ret` to 2^47 | #PF at the target | 2^47 is canonical under LA57; on a 4-level machine (and in x86isa) it is not |
| `ret $0x2000` from RSP = 2^56-4112, leaving RSP = 2^56+0xff8 | **no fault**; execution continues with non-canonical RSP | RSP itself is not checked. The SDM's RET pseudocode does `RSP := RSP + SRC` with no check |
| then `push %rax` through that RSP | #SS(0) (SIGBUS), RIP = the push | the fault comes on the first stack *access* through a non-canonical address |

The exact witness states of `ForkRet.lean` (plain `ret` or `pop` at RSP = top-8) cannot be built in
Linux user space: the kernel never maps the last page below the canonical boundary. `ret imm16` uses
the same RSP update with a larger addend, so it is the closest executable analogue.

## Consequences for I-1

- **Branch targets: a genuine Kraken over-approximation.** Hardware, the SDM and x86isa agree that a
  near jmp/call/ret to a non-canonical target faults (#GP, at the branch). Kraken steps.
- **RSP: x86isa is stricter than hardware.** x86isa's `add-to-*sp` model-errors as soon as RSP would
  become non-canonical (its own doc string calls this a conservative choice). Hardware faults only
  on a later access, and Kraken's `dmem` check mirrors that when `dmem` is canonical (MemAgree requires
  it). Kraken's `ret_rsp_noncanonical` is correct x86 behaviour.

Not tested: Intel hardware or Intel SDE (this host is AMD; AMD's APM is the relevant manual here),
far transfers, `iret`/`sysret`, and LAM/LASS (which change which bits are checked).
