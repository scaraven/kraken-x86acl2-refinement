import KrakenRefinement.Ext.Set
import KrakenRefinement.Sim.Forms.Unary2.Sound

/-!
# Stage E2 (`Unary2`): the batch in `S_ext`, and its classifier on a test program

* `unary2_le_ext`: `S_unary2 ⊆ S_ext`, by `ext_embed` (independent of where the batch's disjunct
  sits in `S_A`);
* `progIn_ext_of_unary2`: `ProgIn S_ext p` from the Boolean classifier `unary2B`;
* `unary2Prog`: one instruction of each of the eight forms, the 32-bit ones with and without a
  REX prefix (`r9d`, `r11d`; `edx`, `ecx`); `unary2Prog_classified` checks it by kernel evaluation
  and `unary2B_rejects` checks that the classifier rejects neighbouring forms outside the batch
  (8-bit and 16-bit widths, a memory operand, `not`, `inc`).
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.Unary2
open KrakenRefinement.Sim.Unary2.Classify

/-- The batch `S_unary2` is contained in `S_ext`. -/
theorem unary2_le_ext : ∀ i, S_unary2 i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_unary2 {p : Program} (h : allInstrs unary2B p = true) : ProgIn S_ext p :=
  Programs3a20.progIn_mono unary2_le_ext (progIn_of_all (fun _ => unary2B_sound) h)

/-- One instruction of each `S_unary2` form. -/
def unary2Prog : Program :=
  [.instr (.regular .W64 .W64 (.neg (.reg (.low .rax .W64)))),
   .instr (.regular .W64 .W32 (.neg (.reg (.low .r9 .W32)))),
   .instr (.regular .W64 .W64 (.dec (.reg (.low .rbx .W64)))),
   .instr (.regular .W64 .W32 (.dec (.reg (.low .rdx .W32)))),
   .instr (.regular .W64 .W64 (.mul (.reg (.low .rcx .W64)))),
   .instr (.regular .W64 .W32 (.mul (.reg (.low .r11 .W32)))),
   .instr (.regular .W64 .W64 (.imul1 (.reg (.low .rdx .W64)))),
   .instr (.regular .W64 .W32 (.imul1 (.reg (.low .rcx .W32))))]

/-- The classifier accepts every instruction of `unary2Prog` (and none is `pop rsp`). -/
theorem unary2Prog_classified : allInstrs unary2B unary2Prog = true := by decide +kernel

theorem unary2Prog_progIn : ProgIn S_ext unary2Prog :=
  progIn_ext_of_unary2 unary2Prog_classified

/-- The classifier rejects the neighbouring forms that the batch does not cover. -/
theorem unary2B_rejects :
    [Instr.regular .W64 .W8 (.neg (.reg (.low .rax .W8))),
     .regular .W64 .W16 (.dec (.reg (.low .rax .W16))),
     .regular .W64 .W64 (.mul (.mem ⟨some (.reg .rsp), none, .int64 8⟩)),
     .regular .W64 .W32 (.imul1 (.mem ⟨some (.reg .rsp), none, .int64 8⟩)),
     .regular .W64 .W64 (.not (.reg (.low .rax .W64))),
     .regular .W64 .W64 (.inc (.reg (.low .rax .W64)))].all (fun i => !unary2B i) = true := by
  decide +kernel

end KrakenRefinement.Ext
