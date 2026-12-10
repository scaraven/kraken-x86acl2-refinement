import KrakenRefinement.Ext.Set
import KrakenRefinement.Sim.Forms.PushPop.Sound32

/-!
# Stage P1 (`S_p1a32`): the batch in `S_ext`, and its classifier on a test program

* `p1a32_le_ext`: `S_p1a32 ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_p1a32`: `ProgIn S_ext p` from the Boolean classifier `p1a32B`;
* `p1a32Prog`: `push qword [ebx + 8]`, `push word [0x600004]`, `pop qword [esp]`,
  `pop word [ecx*2 + 0x600000]`, `push qword [r13d + r9d*8 + 3]`, `pop word [ebp]`;
  `p1a32Prog_classified` checks it by kernel evaluation;
* `p1a32B_rejects`: the classifier rejects the neighbouring forms: a `rip` base at address size 32
  (no encoding), address size 16, width 32, the address-size-64 forms (batch `S_p1`), `push imm`,
  and `push`/`pop` of a register.
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.PushPop
open KrakenRefinement.Sim.PushPop.Classify

/-- The batch `S_p1a32` is contained in `S_ext`. -/
theorem p1a32_le_ext : ∀ i, S_p1a32 i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_p1a32 {p : Program} (h : allInstrs p1a32B p = true) : ProgIn S_ext p :=
  Programs3a20.progIn_mono p1a32_le_ext (progIn_of_all (fun _ => p1a32B_sound) h)

/-- Each `S_p1a32` cell at least once. `P1A32Witness` lays out the first four, in this order. -/
def p1a32Prog : Program :=
  [.instr (.regular .W32 .W64 (.push (.regOrMem (.mem ⟨some (.reg .rbx), none, .int64 8⟩)))),
   .instr (.regular .W32 .W16 (.push (.regOrMem (.mem ⟨none, none, .int64 0x600004⟩)))),
   .instr (.regular .W32 .W64 (.pop (.mem ⟨some (.reg .rsp), none, .int64 0⟩))),
   .instr (.regular .W32 .W16 (.pop (.mem ⟨none, some ⟨.rcx, .W16⟩, .int64 0x600000⟩))),
   .instr (.regular .W32 .W64 (.push (.regOrMem
      (.mem ⟨some (.reg .r13), some ⟨.r9, .W64⟩, .int64 3⟩)))),
   .instr (.regular .W32 .W16 (.pop (.mem ⟨some (.reg .rbp), none, .int64 0⟩)))]

/-- The classifier accepts every instruction of `p1a32Prog`. -/
theorem p1a32Prog_classified : allInstrs p1a32B p1a32Prog = true := by
  decide +kernel

theorem p1a32Prog_progIn : ProgIn S_ext p1a32Prog :=
  progIn_ext_of_p1a32 p1a32Prog_classified

/-- The classifier rejects the neighbouring forms. -/
theorem p1a32B_rejects :
    [Instr.regular .W32 .W64 (.push (.regOrMem (.mem ⟨some .rip, none, .int64 8⟩))),
     .regular .W32 .W16 (.pop (.mem ⟨some .rip, none, .int64 8⟩)),
     .regular .W16 .W64 (.push (.regOrMem (.mem ⟨some (.reg .rbx), none, .int64 8⟩))),
     .regular .W16 .W16 (.pop (.mem ⟨some (.reg .rbx), none, .int64 8⟩)),
     .regular .W32 .W32 (.push (.regOrMem (.mem ⟨some (.reg .rbx), none, .int64 8⟩))),
     .regular .W32 .W32 (.pop (.mem ⟨some (.reg .rbx), none, .int64 8⟩)),
     .regular .W64 .W64 (.push (.regOrMem (.mem ⟨some (.reg .rbx), none, .int64 8⟩))),
     .regular .W64 .W16 (.pop (.mem ⟨some (.reg .rbx), none, .int64 8⟩)),
     .regular .W32 .W64 (.push (.imm (.int64 3))),
     .regular .W32 .W64 (.push (.regOrMem (.reg (.low .rax .W64)))),
     .regular .W32 .W16 (.pop (.reg (.low .rdx .W16)))].all
      (fun i => !p1a32B i) = true := by
  decide +kernel

end KrakenRefinement.Ext
