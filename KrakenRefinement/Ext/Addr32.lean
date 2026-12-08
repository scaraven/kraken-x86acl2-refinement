import KrakenRefinement.Ext.Set
import KrakenRefinement.Sim.Forms.Addr32.Sound

/-!
# Stage E5 (`Addr32`): the batch in `S_ext`, and its classifier on a test program

* `addr32_le_ext`: `S_addr32 ⊆ S_ext`, by `ext_embed` (independent of where the batch's disjunct
  sits in `S_B`);
* `progIn_ext_of_addr32`: `ProgIn S_ext p` from the Boolean classifier `addr32B`;
* `addr32Prog`: instructions of every `S_addr32` form, with and without an index register and a
  REX prefix (the last three: the register-only `…AW` forms at address size 32);
  `addr32Prog_classified` checks it by kernel evaluation and `addr32B_rejects` checks that the
  classifier rejects neighbouring forms outside the batch (address size 64 and 16,
  a `rip` or absent base, a 16-bit `lea` destination, an `ah` store source, `movzx` to a 64-bit
  register from memory or a register, `xor` at width 32, an `add`).
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.Addr32
open KrakenRefinement.Sim.Addr32.Classify

/-- The batch `S_addr32` is contained in `S_ext`. -/
theorem addr32_le_ext : ∀ i, S_addr32 i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_addr32 {p : Program} (h : allInstrs addr32B p = true) : ProgIn S_ext p :=
  Programs3a20.progIn_mono addr32_le_ext (progIn_of_all (fun _ => addr32B_sound) h)

/-- One or more instructions of each `S_addr32` form. -/
def addr32Prog : Program :=
  [.instr (.regular .W32 .W64 (.lea (.low .rax .W64) ⟨some (.reg .rbx), none, .int64 8⟩)),
   .instr (.regular .W32 .W32 (.lea (.low .r9 .W32) ⟨some (.reg .rcx), some ⟨.r12, .W8⟩,
     .int64 (-1)⟩)),
   .instr (.regular .W32 .W64 (.lea (.low .rdx .W64) ⟨some (.reg .r13), some ⟨.rsi, .W32⟩,
     .int64 0x12345678⟩)),
   .instr (.regular .W32 .W32 (.lea (.low .rcx .W32) ⟨some (.reg .rsp), none, .int64 0⟩)),
   .instr (.regular .W32 .W64 (.mov (.reg (.low .rax .W64))
     (.regOrMem (.mem ⟨some (.reg .rdi), some ⟨.rcx, .W64⟩, .int64 16⟩)))),
   .instr (.regular .W32 .W32 (.mov (.reg (.low .r10 .W32))
     (.regOrMem (.mem ⟨some (.reg .rbp), none, .int64 0⟩)))),
   .instr (.regular .W32 .W64 (.mov (.mem ⟨some (.reg .rsi), none, .int64 (-8)⟩)
     (.regOrMem (.reg (.low .rdx .W64))))),
   .instr (.regular .W32 .W32 (.mov (.mem ⟨some (.reg .r8), some ⟨.r9, .W32⟩, .int64 0⟩)
     (.regOrMem (.reg (.low .rax .W32))))),
   .instr (.regular .W32 .W16 (.mov (.mem ⟨some (.reg .rdi), none, .int64 2⟩)
     (.regOrMem (.reg (.low .rcx .W16))))),
   .instr (.regular .W32 .W8 (.mov (.mem ⟨some (.reg .rdi), none, .int64 0⟩)
     (.regOrMem (.reg (.low .rsi .W8))))),
   .instr (.regular .W32 .W64 (.mov (.mem ⟨some (.reg .rsp), none, .int64 8⟩)
     (.imm (.int64 (-1))))),
   .instr (.regular .W32 .W32 (.mov (.mem ⟨some (.reg .rax), some ⟨.rbx, .W16⟩, .int64 4⟩)
     (.imm (.int64 0x11223344)))),
   .instr (.regular .W32 .W16 (.mov (.mem ⟨some (.reg .r11), none, .int64 0⟩) (.imm (.int64 7)))),
   .instr (.regular .W32 .W8 (.mov (.mem ⟨some (.reg .rdx), none, .int64 1⟩) (.imm (.int64 0x5a)))),
   .instr (.regular .W32 .W32 (.movzx (.reg (.low .rax .W32))
     (.mem ⟨some (.reg .rsi), none, .int64 0⟩ : RegOrMem .W8))),
   .instr (.regular .W32 .W32 (.movzx (.reg (.low .r15 .W32))
     (.mem ⟨some (.reg .rbx), some ⟨.r14, .W16⟩, .int64 0x40⟩ : RegOrMem .W16))),
   .instr (.regular .W32 .W8 (.xor (.mem ⟨some (.reg .rcx), none, .int64 3⟩) (.imm (.int64 0x0f)))),
   .instr (.regular .W32 .W8 (.cmp (.mem ⟨some (.reg .r12), some ⟨.rdx, .W8⟩, .int64 0⟩)
     (.imm (.int64 (-1))))),
   .instr (.regular .W32 .W64 (.xor (.reg (.low .r8 .W64))
     (.regOrMem (.mem ⟨some (.reg .rsi), some ⟨.rdi, .W64⟩, .int64 (-0x80)⟩)))),
   .instr (.regular .W32 .W64 (.xor (.mem ⟨some (.reg .r13), none, .int64 0⟩)
     (.regOrMem (.reg (.low .rax .W64))))),
   .instr (.regular .W32 .W32 (.movzx (.reg (.low .rcx .W32))
     (.reg (.low .rsi .W8) : RegOrMem .W8))),
   .instr (.regular .W32 .W32 (.movzx (.reg (.low .rdx .W32)) (.reg .ah : RegOrMem .W8))),
   .instr (.regular .W32 .W32 (.movzx (.reg (.low .r9 .W32))
     (.reg (.low .rax .W16) : RegOrMem .W16)))]

/-- The classifier accepts every instruction of `addr32Prog` (and none is `pop rsp`). -/
theorem addr32Prog_classified : allInstrs addr32B addr32Prog = true := by decide +kernel

theorem addr32Prog_progIn : ProgIn S_ext addr32Prog :=
  progIn_ext_of_addr32 addr32Prog_classified

/-- The classifier rejects the neighbouring forms that the batch does not cover. -/
theorem addr32B_rejects :
    [Instr.regular .W64 .W64 (.lea (.low .rax .W64) ⟨some (.reg .rbx), none, .int64 8⟩),
     .regular .W16 .W64 (.lea (.low .rax .W64) ⟨some (.reg .rbx), none, .int64 8⟩),
     .regular .W32 .W64 (.lea (.low .rax .W64) ⟨some .rip, none, .int64 8⟩),
     .regular .W32 .W64 (.lea (.low .rax .W64) ⟨none, some ⟨.rbx, .W64⟩, .int64 8⟩),
     .regular .W32 .W16 (.lea (.low .rax .W16) ⟨some (.reg .rbx), none, .int64 8⟩),
     .regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem ⟨some (.reg .rbx), none,
       .int64 8⟩))),
     .regular .W32 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem ⟨some .rip, none,
       .int64 8⟩))),
     .regular .W32 .W8 (.mov (.mem ⟨some (.reg .rdi), none, .int64 0⟩) (.regOrMem (.reg .ah))),
     .regular .W32 .W64 (.movzx (.reg (.low .rax .W64))
       (.mem ⟨some (.reg .rsi), none, .int64 0⟩ : RegOrMem .W8)),
     .regular .W32 .W64 (.movzx (.reg (.low .rax .W64)) (.reg (.low .rsi .W8) : RegOrMem .W8)),
     .regular .W32 .W32 (.xor (.reg (.low .rax .W32)) (.regOrMem (.mem ⟨some (.reg .rbx), none,
       .int64 8⟩))),
     .regular .W32 .W64 (.add (.reg (.low .rax .W64)) (.regOrMem (.mem ⟨some (.reg .rbx), none,
       .int64 8⟩)))].all
      (fun i => !addr32B i) = true := by
  decide +kernel

end KrakenRefinement.Ext
