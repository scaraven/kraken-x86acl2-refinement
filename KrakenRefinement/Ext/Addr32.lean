import KrakenRefinement.Ext.Set
import KrakenRefinement.Sim.Forms.Addr32.Sound

/-!
# Stage E5 (`Addr32`): the batch in `S_ext`, and its classifier on a test program

* `addr32_le_ext`: `S_addr32 ⊆ S_ext`, by `ext_embed` (independent of where the batch's disjunct
  sits in `S_B`);
* `progIn_ext_of_addr32`: `ProgIn S_ext p` from the Boolean classifier `addr32B`;
* `addr32Prog`: instructions of every `S_addr32` form, with and without an index register and a
  REX prefix; `addr32Prog_classified` checks it by kernel evaluation and `addr32B_rejects` checks
  that the classifier rejects neighbouring forms outside the batch (address size 64 and 16,
  a `rip` or absent base, a 16-bit destination).
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.Addr32
open KrakenRefinement.Sim.Addr32.Classify

/-- The batch `S_addr32` is contained in `S_ext`. -/
theorem addr32_le_ext : ∀ i, S_addr32 i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_addr32 {p : Program} (h : allInstrs addr32B p = true) : ProgIn S_ext p :=
  Programs3a20.progIn_mono addr32_le_ext (progIn_of_all (fun _ => addr32B_sound) h)

/-- Instructions of the `S_addr32` forms. -/
def addr32Prog : Program :=
  [.instr (.regular .W32 .W64 (.lea (.low .rax .W64) ⟨some (.reg .rbx), none, .int64 8⟩)),
   .instr (.regular .W32 .W32 (.lea (.low .r9 .W32) ⟨some (.reg .rcx), some ⟨.r12, .W8⟩,
     .int64 (-1)⟩)),
   .instr (.regular .W32 .W64 (.lea (.low .rdx .W64) ⟨some (.reg .r13), some ⟨.rsi, .W32⟩,
     .int64 0x12345678⟩)),
   .instr (.regular .W32 .W32 (.lea (.low .rcx .W32) ⟨some (.reg .rsp), none, .int64 0⟩))]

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
     .regular .W32 .W16 (.lea (.low .rax .W16) ⟨some (.reg .rbx), none, .int64 8⟩)].all
      (fun i => !addr32B i) = true := by
  decide +kernel

end KrakenRefinement.Ext
