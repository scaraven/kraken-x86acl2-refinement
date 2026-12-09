import KrakenRefinement.Ext.Set
import KrakenRefinement.Sim.Forms.BitCount.Sound

/-!
# Stage S1 (`BitCount`): the batch in `S_ext`, and its classifier on a test program

* `bitCount_le_ext`: `S_bitCount ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_bitCount`: `ProgIn S_ext p` from the Boolean classifier `bitCountB`;
* `bitCountProg`: 26 instructions covering the 24 forms, with and without a REX prefix and with
  registers among `r8`-`r15`; `bitCountProg_classified` checks it by kernel evaluation and
  `bitCountB_rejects` checks that the classifier rejects neighbouring forms outside the batch
  (8-bit forms, address size 32, rip-relative and base-less memory operands, `btc`, `xchg`).
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.BitCount
open KrakenRefinement.Sim.BitCount.Classify

/-- The batch `S_bitCount` is contained in `S_ext`. -/
theorem bitCount_le_ext : ∀ i, S_bitCount i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_bitCount {p : Program} (h : allInstrs bitCountB p = true) :
    ProgIn S_ext p :=
  Programs3a20.progIn_mono bitCount_le_ext (progIn_of_all (fun _ => bitCountB_sound) h)

/-- 26 instructions of `S_bitCount`, every form at least once. -/
def bitCountProg : Program :=
  [.instr (.regular .W64 .W64 (.tzcnt (.low .rax .W64) (.reg (.low .rcx .W64)))),
   .instr (.regular .W64 .W32 (.tzcnt (.low .r9 .W32) (.reg (.low .rdx .W32)))),
   .instr (.regular .W64 .W64 (.lzcnt (.low .rbx .W64) (.reg (.low .r15 .W64)))),
   .instr (.regular .W64 .W32 (.lzcnt (.low .rcx .W32) (.reg (.low .rsi .W32)))),
   .instr (.regular .W64 .W64 (.popcnt (.low .r10 .W64) (.reg (.low .r11 .W64)))),
   .instr (.regular .W64 .W32 (.popcnt (.low .rdi .W32) (.reg (.low .rax .W32)))),
   .instr (.regular .W64 .W64 (.bsr (.low .rdx .W64) (.reg (.low .rax .W64)))),
   .instr (.regular .W64 .W32 (.bsr (.low .r8 .W32) (.reg (.low .r12 .W32)))),
   .instr (.regular .W64 .W32 (.bsr (.low .rax .W32) (.reg (.low .rax .W32)))),
   .instr (.regular .W64 .W64 (.tzcnt (.low .rsp .W64) (.reg (.low .rbp .W64)))),
   .instr (.regular .W64 .W16 (.tzcnt (.low .rax .W16) (.reg (.low .r9 .W16)))),
   .instr (.regular .W64 .W16 (.lzcnt (.low .r14 .W16) (.reg (.low .rdx .W16)))),
   .instr (.regular .W64 .W16 (.popcnt (.low .rsi .W16) (.reg (.low .rdi .W16)))),
   .instr (.regular .W64 .W16 (.bsr (.low .r11 .W16) (.reg (.low .r12 .W16)))),
   .instr (.regular .W64 .W64 (.tzcnt (.low .rax .W64) (.mem ⟨some (.reg .rbx), none, .int64 8⟩))),
   .instr (.regular .W64 .W64 (.lzcnt (.low .r9 .W64)
     (.mem ⟨some (.reg .rsi), some ⟨.rcx, .W64⟩, .int64 16⟩))),
   .instr (.regular .W64 .W64 (.popcnt (.low .rdx .W64) (.mem ⟨some (.reg .r12), none, .int64 0⟩))),
   .instr (.regular .W64 .W64 (.bsr (.low .r11 .W64)
     (.mem ⟨some (.reg .rsp), some ⟨.rdi, .W16⟩, .int64 (-8)⟩))),
   .instr (.regular .W64 .W32 (.tzcnt (.low .rcx .W32) (.mem ⟨some (.reg .r13), none, .int64 256⟩))),
   .instr (.regular .W64 .W32 (.lzcnt (.low .rax .W32) (.mem ⟨some (.reg .rbp), none, .int64 0⟩))),
   .instr (.regular .W64 .W32 (.popcnt (.low .r8 .W32)
     (.mem ⟨some (.reg .rdx), some ⟨.r14, .W32⟩, .int64 0⟩))),
   .instr (.regular .W64 .W32 (.bsr (.low .rsi .W32)
     (.mem ⟨some (.reg .rax), some ⟨.rbx, .W8⟩, .int64 0⟩))),
   .instr (.regular .W64 .W16 (.tzcnt (.low .rdx .W16) (.mem ⟨some (.reg .rdi), none, .int64 2⟩))),
   .instr (.regular .W64 .W16 (.lzcnt (.low .r10 .W16)
     (.mem ⟨some (.reg .rcx), some ⟨.rax, .W16⟩, .int64 6⟩))),
   .instr (.regular .W64 .W16 (.popcnt (.low .rax .W16) (.mem ⟨some (.reg .rbx), none, .int64 0⟩))),
   .instr (.regular .W64 .W16 (.bsr (.low .rbp .W16)
     (.mem ⟨some (.reg .r15), some ⟨.r8, .W64⟩, .int64 64⟩)))]

/-- The classifier accepts every instruction of `bitCountProg` (and none is `pop rsp`). -/
theorem bitCountProg_classified : allInstrs bitCountB bitCountProg = true := by decide +kernel

theorem bitCountProg_progIn : ProgIn S_ext bitCountProg :=
  progIn_ext_of_bitCount bitCountProg_classified

/-- The classifier rejects the neighbouring forms that the batch does not cover. -/
theorem bitCountB_rejects :
    [Instr.regular .W64 .W8 (.tzcnt (.low .rax .W8) (.reg (.low .rcx .W8))),
     .regular .W64 .W8 (.popcnt (.low .rax .W8) (.reg (.low .rcx .W8))),
     .regular .W64 .W8 (.bsr (.low .rax .W8) (.reg (.low .rcx .W8))),
     .regular .W32 .W64 (.lzcnt (.low .rax .W64) (.mem ⟨some (.reg .rbx), none, .int64 8⟩)),
     .regular .W32 .W16 (.bsr (.low .rax .W16) (.mem ⟨some (.reg .rbx), none, .int64 0⟩)),
     .regular .W64 .W32 (.tzcnt (.low .rax .W32) (.mem ⟨some .rip, none, .int64 0⟩)),
     .regular .W64 .W64 (.popcnt (.low .rax .W64) (.mem ⟨none, some ⟨.rcx, .W64⟩, .int64 0⟩)),
     .regular .W64 .W64 (.btc (.reg (.low .rax .W64)) (.reg (.low .rcx .W64))),
     .regular .W64 .W64 (.xchg (.reg (.low .rax .W64)) (.low .rcx .W64))].all
      (fun i => !bitCountB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
