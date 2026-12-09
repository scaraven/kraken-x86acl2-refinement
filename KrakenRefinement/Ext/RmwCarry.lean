import KrakenRefinement.Ext.Rmw
import KrakenRefinement.Sim.Forms.Rmw.SoundCarry

/-!
# Stage S4 (read-modify-write): the `adc`/`sbb` batch in `S_ext`, and its classifier

* `rmwCarry_le_ext`: `S_rmwCarry ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_rmwCarry`: `ProgIn S_ext p` from the Boolean classifier `rmwCarryB`;
* `rmwCarryProg`: 10 instructions, every (operation, kind) of the batch, every width, the
  immediate encodings `48 81`, `66 83`, `80`, `83`, operands `[b]`, `[b + d8]`, `[b + d32]`,
  `[b + x*s + d]`, bases `rsp`, `rbp`, `r13`, `r12`, registers `ah`, `sil`, `r9w`, `r10d`.
  `rmwCarryProg_classified` checks it by kernel evaluation; `rmwCarryB_rejects` checks that the
  classifier rejects neighbouring forms outside the batch.
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.Rmw
open KrakenRefinement.Sim.Rmw.Classify

/-- The batch `S_rmwCarry` is contained in `S_ext`. -/
theorem rmwCarry_le_ext : ∀ i, S_rmwCarry i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_rmwCarry {p : Program} (h : allInstrs rmwCarryB p = true) :
    ProgIn S_ext p :=
  Programs3a20.progIn_mono rmwCarry_le_ext (progIn_of_all (fun _ => rmwCarryB_sound) h)

/-- 10 instructions of `S_rmwCarry`. -/
def rmwCarryProg : Program :=
  [.instr (.regular .W64 .W32 (.adc (.mem (rmwM .rsi none 0)) (.reg (.low .rax .W32)))),
   .instr (.regular .W64 .W8 (.sbb (.mem (rmwM .rdi (some ⟨.rcx, .W32⟩) 8)) (.reg .ah))),
   .instr (.regular .W64 .W16 (.adc (.reg (.low .r9 .W16)) (.mem (rmwM .rbx none (-4))))),
   .instr (.regular .W64 .W64 (.sbb (.reg (.low .rax .W64))
     (.mem (rmwM .r12 (some ⟨.rdx, .W64⟩) 0x100)))),
   .instr (.regular .W64 .W64 (.adc (.mem (rmwM .rsi none 8)) (.imm (.int64 0x12345678)))),
   .instr (.regular .W64 .W16 (.sbb (.mem (rmwM .rsi none 0)) (.imm (.int64 0xFFF0)))),
   .instr (.regular .W64 .W8 (.adc (.mem (rmwM .rsp none 8)) (.imm (.int64 5)))),
   .instr (.regular .W64 .W32 (.sbb (.mem (rmwM .rbp none 0)) (.imm (.int64 (-2))))),
   .instr (.regular .W64 .W8 (.adc (.reg (.low .rsi .W8)) (.mem (rmwM .r13 none 0)))),
   .instr (.regular .W64 .W32 (.sbb (.mem (rmwM .rbx (some ⟨.rcx, .W8⟩) 0x7f))
     (.reg (.low .r10 .W32))))]

/-- The classifier accepts every instruction of `rmwCarryProg`. -/
theorem rmwCarryProg_classified : allInstrs rmwCarryB rmwCarryProg = true := by decide +kernel

theorem rmwCarryProg_progIn : ProgIn S_ext rmwCarryProg :=
  progIn_ext_of_rmwCarry rmwCarryProg_classified

/-- The classifier rejects neighbouring forms outside the batch: `add` (another batch), address
size 32, rip-relative and base-less operands, register forms. -/
theorem rmwCarryB_rejects :
    [Instr.regular .W64 .W32 (.add (.mem (rmwM .rsi none 0)) (.reg (.low .rax .W32))),
     .regular .W32 .W32 (.adc (.mem (rmwM .rsi none 0)) (.reg (.low .rax .W32))),
     .regular .W64 .W32 (.adc (.mem ⟨some .rip, none, .int64 0⟩) (.reg (.low .rax .W32))),
     .regular .W64 .W32 (.sbb (.mem ⟨none, some ⟨.rcx, .W32⟩, .int64 0⟩) (.reg (.low .rax .W32))),
     .regular .W64 .W32 (.adc (.reg (.low .rbx .W32)) (.reg (.low .rax .W32))),
     .regular .W64 .W8 (.sbb (.reg (.low .rbx .W8)) (.imm (.int64 1)))].all
      (fun i => !rmwCarryB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
