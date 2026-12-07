Soundness note on `verify_correct` and `verify_confined` (x86-64), related to [AeneasVerif/kraken#301](https://github.com/AeneasVerif/kraken/issues/301). I post it here and not as a new issue because #301 already reports the Kraken side. The kevaundray fork has issues disabled, and this PR adds the affected statements. PR #992 keeps them unchanged.

## Summary

The x86-64 XMSS theorems `verify_correct` and `verify_confined` (`formal/lean_sig_asm/NativeRustcX64/Xmss.lean`) take a return address `retAddr : Int64` and conclude that the program returns to it (`finalState.pc = retAddr`). Nothing constrains `retAddr` to be a canonical address. On real x86-64 hardware, a `ret` to a non-canonical address raises a general-protection fault (#GP) at the `ret`, so the processor never reaches `retAddr`. The theorems are true about Kraken's semantics, but for a non-canonical `retAddr` they claim behaviour that hardware does not have.

The cause is in Kraken. The fork that leanVM pins (`kevaundray/kraken` at `6930e39c`) has the same code as upstream, which reports this as [AeneasVerif/kraken#301](https://github.com/AeneasVerif/kraken/issues/301). This comment is about what leanVM's statements need, whatever Kraken decides.

This is not a practical attack. A real caller always passes a canonical return address. It is a gap between what the theorem says and what hardware does.

## Background: canonical addresses

An x86-64 address is a 64-bit number, but processors implement only 48 address bits (4-level paging) or 57 bits (5-level paging). An address is canonical when all bits above the highest implemented bit are copies of that bit. With 48 bits, the canonical addresses are `0x0000_0000_0000_0000` to `0x0000_7FFF_FFFF_FFFF` (user space) and `0xFFFF_8000_0000_0000` to `0xFFFF_FFFF_FFFF_FFFF` (kernel). Everything in between is non-canonical.

The Intel Software Developer's Manual (SDM), Order Number 325462-084US, June 2024, states the rule in these places:

- Vol. 1, section 3.3.7.1 "Canonical Addressing", page 3-10: "If a linear-memory reference is not in canonical form, the implementation should generate an exception. In most cases, a general-protection exception (#GP) is generated. However, in the case of explicit or implied stack references, a stack fault (#SS) is generated."
- Vol. 2B, RET, 64-Bit Mode Exceptions, page 4-570: "#GP(0) If the return instruction pointer is non-canonical."
- Vol. 2A, JMP, Operation, page 3-557: "IF 64-bit mode and tempRIP is not canonical THEN #GP(0);"
- Vol. 2A, CALL, 64-Bit Mode Exceptions, page 3-154: "#GP(0) ... If target offset in destination operand is non-canonical."

## What the theorems say

In [`Xmss.lean` at `ae850bda`](https://github.com/leanEthereum/leanVM/blob/ae850bda6fcb8fbab2f950dad2c27e4abbebdd6a/formal/lean_sig_asm/NativeRustcX64/Xmss.lean#L136-L177) (the head of this PR):

- `retAddr : Int64` is a parameter.
- `hRetAddr` says only that the 8 bytes at RSP encode `retAddr`.
- `hStackOk : StackOk initState xmssStackSize` bounds RSP by `2^64` only (`StackOk` in `formal/elf`).
- The conclusion includes `finalState.pc = retAddr`.

In `formal/lean_sig_asm` and `formal/elf`, the word "canonical" appears only for byte encodings. No hypothesis constrains an address to be canonical. So `retAddr`, the stack span and the buffer addresses can all be non-canonical.

## Why Kraken proves this

In the fork's [`Operation.interp`](https://github.com/kevaundray/kraken/blob/6930e39c710ac5e5307612e985f97520858023ab/Kraken/X64/Semantics.lean#L931-L941), `ret` loads 8 bytes from RSP and passes them to the `jmp` continuation as the new program counter. `jmp r/m` and `call r/m` do the same with their operand. None of them checks canonicity. This Lean proof against the fork (Lean v4.36.0) shows that Kraken proves the step:

```lean
-- rsp = 0x1000, and the 8 bytes there hold 0x0000_8000_0000_0000 (not canonical).
def sBad : MachineData :=
  { regs := { rsp := 0x1000 }, dmem := (0x0000800000000000 : UInt64).At (0x1000 : BitVec 64) }

theorem ret_to_noncanonical [Layout] [Labels] :
    step1 retExe ⟨sBad, 0x20⟩ (fun s' => s'.pc = 0x0000800000000000) := ...
```

The full file proves it for every `[Layout] [Labels]`, so for every `Host`. It has no `sorry` and no `native_decide`, and `#print axioms` gives `propext, Classical.choice, Quot.sound`. The same file proves the case `jmp *%rax` with `rax = 0x0000_8000_0000_0000`. The file can be shared on request.

## Hardware check

We ran the instructions natively on an AMD EPYC 9254 (Zen 4) under Linux 7.0.0 in user mode. 5-level paging was active on that machine, so the canonical width there is 57 bits. A signal handler on an alternate stack recorded the trap number, the faulting instruction pointer and RSP. Three runs gave the same results apart from address randomisation.

| Case | Result |
|---|---|
| `jmp *%rdi`, `call *%rdi` and `ret` to 2^56 (not canonical) | #GP(0) at the branch instruction. The `call` pushed nothing, and the `ret` popped nothing. |
| The same three to `0x1000` (canonical, not mapped) | Page fault at the target. Here the `call` pushed its return address. |
| `ret $0x2000` that leaves RSP at 2^56 + 0xff8 (not canonical) | No fault. Execution continues. |
| Then `push %rax` | #SS(0) at the `push` |

So a non-canonical branch target faults at the branch. A non-canonical RSP faults only on the next stack access, which matches the SDM text above.

## Proposed change in leanVM

Add hypotheses to `verify_correct` and `verify_confined` that `retAddr` is a canonical user-space address. The simplest form is `retAddr.toBitVec.toNat < 2^47`. It is conservative under both 4-level and 5-level paging, and every real caller satisfies it.

- This is needed whatever Kraken does. If Kraken adds the check (option 1 in #301), the final `ret` becomes a failure in Kraken for a non-canonical `retAddr`, and the theorem then needs this hypothesis to stay provable. If Kraken keeps its semantics (option 2 in #301), the hypothesis is what makes the theorem's hardware reading true at the final `ret`.
- The same reasoning applies to memory. Kraken's loads and stores check only that the address is in `dmem`. Hardware raises #GP or #SS for a non-canonical data or stack address. Hypotheses that the stack span and the input and output buffers are canonical would close that gap. We have not checked what this costs in the existing proofs.

## Checks done

- A Lean proof that Kraken proves `ret` and `jmp *%rax` to `0x0000_8000_0000_0000`. Fork `6930e39c` on Lean v4.36.0, and upstream at `566929d1` and at `120924f9` (current `main`).
- Native execution on the AMD machine described above.
- The same bytes in the ACL2 x86isa model (commit `78cd95e`, translated to Lean through Sail), from a related state. `ret`, `jmp *%rax` and `call *%rax` raise #GP there too.
- Reading of `verify_correct`, `verify_confined` and `StackOk` at `ae850bda` and at `554e31c2` (#992), and a `grep` for "canonical" in `formal/lean_sig_asm` and `formal/elf`.

## Checks not done

- No Lean proof for indirect `call` on the Kraken side. It uses the same continuation, so this case is by reading only.
- No test on Intel hardware or with Intel SDE. The reporter of #301 saw SDE report the fault at the target instead of at the branch.
- No check of how hard the proposed hypotheses are to add, or of how they compose with callers of `verify_correct`.
- The internal branch targets of `xmss_verify` come from the program layout. We assumed, but did not check, that leanVM's layouts are canonical. The witnesses that `elf_witness.py` emits are.

## Authorship

Claude Code (Claude Opus 5.5) wrote this comment, the Lean proofs and the hardware probe. I posted it after a discussion of the findings. The text has not been reviewed line by line by a human.
