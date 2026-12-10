import KrakenRefinement.Ext.Set
import KrakenRefinement.Sim.Forms.PushPop.Sound

/-!
# Stage P1 (`S_p1`): the batch in `S_ext`, and its classifier on a test program

* `p1_le_ext`: `S_p1 ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_p1`: `ProgIn S_ext p` from the Boolean classifier `p1B`;
* `p1Prog`: `push -128`, `push 0x12345678`, `push word 0x1234`, `push word -1`,
  `push qword [rsp + 8]`, `push word [rbx + rcx*2 + 4]`, `pop qword [rsp]`, `pop word [rbx + 2]`,
  `push qword [rip + 16]`, `pop qword [r13*8 - 8]`; `p1Prog_classified` checks it by kernel
  evaluation;
* `p1B_rejects`: the classifier rejects the neighbouring forms: `push [m]` and `pop [m]` at
  address size 32 (batch `S_p1a32`, classifier `p1a32B`), `push imm`, `push [m]` and `pop [m]` at
  width 32 and 8 (no encoding in 64-bit mode), `push r64` (stage C1), `push r16` and `pop r16`
  (stage T3).
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.PushPop
open KrakenRefinement.Sim.PushPop.Classify

/-- The batch `S_p1` is contained in `S_ext`. -/
theorem p1_le_ext : ∀ i, S_p1 i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_p1 {p : Program} (h : allInstrs p1B p = true) : ProgIn S_ext p :=
  Programs3a20.progIn_mono p1_le_ext (progIn_of_all (fun _ => p1B_sound) h)

/-- Each `S_p1` cell at least once. `P1Witness` lays out the first eight, in this order. -/
def p1Prog : Program :=
  [.instr (.regular .W64 .W64 (.push (.imm (.int64 (-128))))),
   .instr (.regular .W64 .W64 (.push (.imm (.int64 0x12345678)))),
   .instr (.regular .W64 .W16 (.push (.imm (.int64 0x1234)))),
   .instr (.regular .W64 .W16 (.push (.imm (.int64 (-1))))),
   .instr (.regular .W64 .W64 (.push (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 8⟩)))),
   .instr (.regular .W64 .W16 (.push (.regOrMem
      (.mem ⟨some (.reg .rbx), some ⟨.rcx, .W16⟩, .int64 4⟩)))),
   .instr (.regular .W64 .W64 (.pop (.mem ⟨some (.reg .rsp), none, .int64 0⟩))),
   .instr (.regular .W64 .W16 (.pop (.mem ⟨some (.reg .rbx), none, .int64 2⟩))),
   .instr (.regular .W64 .W64 (.push (.regOrMem (.mem ⟨some .rip, none, .int64 16⟩)))),
   .instr (.regular .W64 .W64 (.pop (.mem ⟨none, some ⟨.r13, .W64⟩, .int64 (-8)⟩)))]

/-- The classifier accepts every instruction of `p1Prog`. -/
theorem p1Prog_classified : allInstrs p1B p1Prog = true := by
  decide +kernel

theorem p1Prog_progIn : ProgIn S_ext p1Prog :=
  progIn_ext_of_p1 p1Prog_classified

/-- The classifier rejects the neighbouring forms. -/
theorem p1B_rejects :
    [Instr.regular .W32 .W64 (.push (.regOrMem (.mem ⟨some (.reg .rbx), none, .int64 8⟩))),
     .regular .W32 .W16 (.push (.regOrMem (.mem ⟨some (.reg .rbx), none, .int64 8⟩))),
     .regular .W32 .W64 (.pop (.mem ⟨some (.reg .rbx), none, .int64 8⟩)),
     .regular .W32 .W16 (.pop (.mem ⟨some (.reg .rbx), none, .int64 8⟩)),
     .regular .W64 .W32 (.push (.imm (.int64 3))),
     .regular .W64 .W8 (.push (.imm (.int64 3))),
     .regular .W64 .W32 (.push (.regOrMem (.mem ⟨some (.reg .rbx), none, .int64 8⟩))),
     .regular .W64 .W32 (.pop (.mem ⟨some (.reg .rbx), none, .int64 8⟩)),
     .regular .W64 .W64 (.push (.regOrMem (.reg (.low .rax .W64)))),
     .regular .W64 .W16 (.push (.regOrMem (.reg (.low .rax .W16)))),
     .regular .W64 .W16 (.pop (.reg (.low .rdx .W16)))].all
      (fun i => !p1B i) = true := by
  decide +kernel

end KrakenRefinement.Ext
