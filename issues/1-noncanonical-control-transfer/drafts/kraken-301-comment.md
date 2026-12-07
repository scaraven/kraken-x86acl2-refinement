<!--
DRAFT: a comment on https://github.com/AeneasVerif/kraken/issues/301, NOT a new issue.
#301 (zrlk, 2026-12-05, open, self-assigned) already reports the branch-target bug and lists both fixes.
A new issue would be a duplicate.

Kraken CONTRIBUTING.md ("Automatically generated content") requires:
  - generated prose in GitHub text goes inside a <details> block, so nobody has to guess what is human;
  - the workflow and the parts it produced are disclosed;
  - the author has reviewed, understood and can defend everything;
  - a human reply gets a human reply (no automated follow-up).
So, before posting:
  1. Rewrite the visible part above the <details> block in your own words. The text there is only a
     suggestion and was itself generated.
  2. Fill in the disclosure line: say what you checked yourself.
  3. Check the claims in the block. At least: open the SDM pages cited, run the Lean reproduction
     (issues/1-noncanonical-control-transfer/UpstreamRet.lean), and read hw/probe.out.
  4. Delete this HTML comment.
-->

We ran into this independently and have a few things to add. Most of it is generated and collapsed below.

- **Concrete reproduction.** A self-contained Lean proof shows that Kraken proves `ret` moves to `0x0000_8000_0000_0000`. It uses only the standard axioms, and it holds on current `main`.
- **Native hardware.** AMD Zen 4 with 5-level paging. Indirect `jmp`, indirect `call` and `ret` to a non-canonical target each raise #GP at the branch. The faulting `call` pushes nothing.
- **Scope of a fix: RSP.** Please do not also add a check when RSP becomes non-canonical. Hardware only faults on the next stack access, and the SDM agrees.
- **A user that cares now.** leanVM's x86 XMSS theorem (on the kevaundray fork) ends in `pc = retAddr` with `retAddr` unconstrained. So option 2 in the issue (a canonical return address as a precondition) already matters to someone. Under option 1, leanVM would need that hypothesis too.

Disclosure: Claude Code (Claude Opus 5.5) wrote the Lean reproduction, the hardware probe and everything inside the details block. I checked: _<fill in>_.

<details>
<summary>generated explanation</summary>

### 1. Reproduction (Lean)

Checked on `566929d1` and on current `main` (`120924f9`). The block below compiles on its own with `lake env lean` against `main`. `#print axioms` gives `propext, Classical.choice, Quot.sound`. There is no `sorry` and no `native_decide`.

```lean
import Kraken.X64.OmniSemantics
open Kraken (Layout)

def retProg : Program := [.instr (.regular .W64 .W64 .ret)]
instance retLayout : Layout retProg := ⟨0x20, fun _ => 1, fun _ => Nat.one_pos⟩
def retExe : Executable :=
  { startAddr := 0x20, program := [{ directive := .instr (.regular .W64 .W64 .ret), size := 1 }] }
theorem retExe_eq : retProg.toExecutable = retExe := rfl

theorem ret_step_eq (s : MachineData) (post : MachineState → Prop) :
    step1 retExe ⟨s, 0x20⟩ post =
    letI := retExe.labels
    (s.load (s.regs.get64 .rsp) .W64 (fun ra s' =>
      .done ⟨{ s' with regs := s'.regs.set64 .rsp (s.regs.get64 .rsp + 8) }, .ofBitVec ra⟩)).All post := by
  simp only [step1, Executable.step, retExe, Kraken.Executable.directivesAtAddress,
    Kraken.Executable.withAddresses.eq_1, Kraken.Executable.withAddresses.eq_2]
  rfl

-- rsp = 0x1000; the 8 bytes there hold 0x0000_8000_0000_0000 (bit 47 set, bits 63..48 clear).
def sBad : MachineData :=
  { regs := { rsp := 0x1000 }, dmem := (0x0000800000000000 : UInt64).At (0x1000 : BitVec 64) }

theorem sBad_load : Mem.loadInt sBad.dmem (sBad.regs.get64 .rsp) 8 =
    some (0x0000800000000000 : BitVec 64).toInt := by
  simp only [sBad, Reg64s.get64, Mem.loadInt, Mem.loadBytes]
  simp (disch := decide) only [UInt64.At, Std.ExtHashMap.get?_eq_getElem?, get?_At,
    List.range_succ, List.range_zero]
  decide

-- Kraken proves the step reaches the non-canonical pc; hardware raises #GP(0) at the `ret`.
theorem ret_to_noncanonical :
    step1 retExe ⟨sBad, 0x20⟩ (fun s' => s'.pc = 0x0000800000000000) := by
  rw [ret_step_eq]
  simp only [MachineData.load, Effects.All_require_read_access, sBad_load, Width.bytes]
  simp [Effects.All, Width.bits]
```

The same file proves the analogue for `jmp *%rax` with `rax = 0x0000_8000_0000_0000`. Indirect `call` has no Lean proof. It goes through the same `jmp (.ofBitVec a)` continuation (`Kraken/X64/Semantics.lean`, `.call` in `Operation.interp`), so that case is by reading only.

### 2. SDM references

Order Number 325462-084US, June 2024, combined volumes.

| Where | Text |
|---|---|
| Vol. 1 §3.3.7.1 "Canonical Addressing", p. 3-10 | "If a linear-memory reference is not in canonical form, the implementation should generate an exception. In most cases, a general-protection exception (#GP) is generated. However, in the case of explicit or implied stack references, a stack fault (#SS) is generated." |
| Vol. 2A JMP, Operation, p. 3-557 | "IF 64-bit mode and tempRIP is not canonical THEN #GP(0);" |
| Vol. 2A JMP, 64-Bit Mode Exceptions, p. 3-562 | "#GP(0) … If target offset in destination operand is non-canonical." |
| Vol. 2A CALL, 64-Bit Mode Exceptions, p. 3-154 | "#GP(0) … If target offset in destination operand is non-canonical." |
| Vol. 2B RET, 64-Bit Mode Exceptions, p. 4-570 | "#GP(0) If the return instruction pointer is non-canonical." and "#SS(0) … If an attempt to pop a value off the stack causes a non-canonical address to be referenced." |
| Vol. 2B RET, Operation (`imm16`), p. 4-560 | "RSP := RSP + SRC;" with no canonicity check |

A small correction to the issue text: only JMP has the check in its *Operation* section. The near CALL (p. 3-144) and near RET (p. 4-559) Operation sections have no canonicity test. For those two the rule is stated only in the exception lists.

### 3. Native hardware

- **Machine:** AMD EPYC 9254 (Zen 4), Linux 7.0.0, user mode.
- **Paging:** 5-level paging is active (an `mmap` with a 2^56 hint returns an address above 2^47). So the canonical width on this machine is 57 bits.
- **Method:** each case is a small asm stub. The fault is caught by a SIGSEGV/SIGBUS handler on an alternate stack, which records `REG_TRAPNO`, `REG_RIP` and `REG_RSP`. Three runs gave identical results apart from ASLR addresses.

| Case | Result |
|---|---|
| `jmp *%rdi`, `call *%rdi` and `ret` to 2^56 (non-canonical) | #GP(0). `REG_RIP` is the branch instruction. The `call` did not push and the `ret` did not pop (RSP unchanged). |
| The same three to `0x1000` (canonical, unmapped) | #PF with `REG_RIP` = `0x1000`. Here `call` pushed its return address. |
| `jmp` and `ret` to 2^47 | #PF at the target, because 2^47 is canonical under 5-level paging. On a 4-level machine it would be #GP at the branch. |
| `ret $0x2000` from RSP = 2^56 − 4112, which leaves RSP = 2^56 + 0xff8 | No fault. Execution continues with a non-canonical RSP. |
| Then `push %rax` | #SS(0), at the push |

- **Paging mode:** the #301 probe (a branch to 2^47 + 0x1000 faulting at the branch) must have run with 4-level paging. Under 5-level paging that target is canonical. A fix that checks for user-half 48-bit canonicity ("below 2^47") is conservative under both modes, as the issue says.
- **Not tested:** Intel silicon, Intel SDE, `jcc`, far transfers.

### 4. RSP should not be checked at the update

- **Hardware and SDM:** a non-canonical RSP faults only when memory is accessed through it (§3.3.7.1 speaks of "linear-memory references"; RET `imm16` adds to RSP with no check). The hardware run above agrees.
- **Why x86isa is not a guide here:** the ACL2 x86isa model checks RSP when it is updated (`add-to-*sp` in `machine/decoding-and-spec-utils.lisp`). Its own doc string says the manuals are unclear and that faulting early is the "safe" choice.
- **Where Kraken already fails:** Kraken's `ret` and `pop` give a non-canonical RSP, like the hardware. The next access through it fails in Kraken whenever `dmem` holds only canonical addresses.
- **Related point, by reading:** Kraken's loads and stores check only `dmem` membership. So a specification whose `dmem` contains a non-canonical address gets successful accesses where hardware raises #GP or #SS. This is the data-access counterpart of this issue.

### 5. Independent cross-check

The ACL2 x86isa model (commit `78cd95e`, translated to Lean through Sail) raises #GP on the same bytes from a related state:
- `ret` gives `:BAD-RETURN-ADDRESS TOS`;
- `jmp *%rax` gives `JMP-ADDR`;
- `call *%rax` gives `CALL-RIP`.

### 6. A downstream statement that is affected

leanVM's [`verify_correct`](https://github.com/leanEthereum/leanVM/blob/554e31c2033040062205f5d5bfc421a5c4413489/formal/lean_sig_asm/NativeRustcX64/Xmss.lean#L136-L177) (branch `feat/xmss-asm-host-migration`, Kraken fork [`6930e39c`](https://github.com/kevaundray/kraken/blob/6930e39c710ac5e5307612e985f97520858023ab/Kraken/X64/Semantics.lean#L931-L941)):
- it takes `retAddr : Int64`, constrained only by `hRetAddr`, which says the 8 bytes at RSP encode it;
- it concludes `finalState.pc = retAddr`;
- nothing in `formal/lean_sig_asm` or `formal/elf` mentions canonicity.

For a non-canonical `retAddr` the theorem claims a return that hardware turns into #GP. In practice it is harmless, because a real caller passes a canonical address. But it is a false hardware claim on part of the theorem's domain.

</details>
