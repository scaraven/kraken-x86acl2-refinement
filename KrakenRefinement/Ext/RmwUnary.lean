import KrakenRefinement.Ext.Rmw
import KrakenRefinement.Sim.Forms.Rmw.SoundUnary

/-!
# Stage S4 (read-modify-write): the unary batch in `S_ext`, and its classifier

* `rmwUnary_le_ext`: `S_rmwUnary ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_rmwUnary`: `ProgIn S_ext p` from the Boolean classifier `rmwUnaryB`;
* `rmwUnaryProg`: 8 instructions, each of `inc dec neg not` at two widths, every width twice,
  operands `[b]`, `[b + d8]`, `[b + x*s + d]`, bases `rsp`, `rbp`, `r13`, `r12`.
  `rmwUnaryProg_classified` checks it by kernel evaluation; `rmwUnaryB_rejects` checks that the
  classifier rejects neighbouring forms outside the batch.
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.Rmw
open KrakenRefinement.Sim.Rmw.Classify

/-- The batch `S_rmwUnary` is contained in `S_ext`. -/
theorem rmwUnary_le_ext : ∀ i, S_rmwUnary i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_rmwUnary {p : Program} (h : allInstrs rmwUnaryB p = true) :
    ProgIn S_ext p :=
  Programs3a20.progIn_mono rmwUnary_le_ext (progIn_of_all (fun _ => rmwUnaryB_sound) h)

/-- 8 instructions of `S_rmwUnary`. -/
def rmwUnaryProg : Program :=
  [.instr (.regular .W64 .W32 (.neg (.mem (rmwM .rsi none 0)))),
   .instr (.regular .W64 .W8 (.inc (.mem (rmwM .rdi (some ⟨.rcx, .W32⟩) 8)))),
   .instr (.regular .W64 .W16 (.dec (.mem (rmwM .rbx none (-4))))),
   .instr (.regular .W64 .W64 (.not (.mem (rmwM .r12 (some ⟨.rdx, .W64⟩) 0x100)))),
   .instr (.regular .W64 .W64 (.inc (.mem (rmwM .rsp none 8)))),
   .instr (.regular .W64 .W8 (.neg (.mem (rmwM .rbp none 0)))),
   .instr (.regular .W64 .W16 (.not (.mem (rmwM .r13 none 0)))),
   .instr (.regular .W64 .W32 (.dec (.mem (rmwM .rbx (some ⟨.rcx, .W8⟩) 0x7f))))]

/-- The classifier accepts every instruction of `rmwUnaryProg`. -/
theorem rmwUnaryProg_classified : allInstrs rmwUnaryB rmwUnaryProg = true := by decide +kernel

theorem rmwUnaryProg_progIn : ProgIn S_ext rmwUnaryProg :=
  progIn_ext_of_rmwUnary rmwUnaryProg_classified

/-- The classifier rejects neighbouring forms outside the batch: address size 32, rip-relative
and base-less operands, register forms, another operation on memory. -/
theorem rmwUnaryB_rejects :
    [Instr.regular .W32 .W32 (.neg (.mem (rmwM .rsi none 0))),
     .regular .W64 .W32 (.inc (.mem ⟨some .rip, none, .int64 0⟩)),
     .regular .W64 .W32 (.not (.mem ⟨none, some ⟨.rcx, .W32⟩, .int64 0⟩)),
     .regular .W64 .W32 (.dec (.reg (.low .rax .W32))),
     .regular .W64 .W32 (.mul (.mem (rmwM .rsi none 0)))].all
      (fun i => !rmwUnaryB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
