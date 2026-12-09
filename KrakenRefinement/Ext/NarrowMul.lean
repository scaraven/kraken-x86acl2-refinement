import KrakenRefinement.Ext.Set
import KrakenRefinement.Sim.Forms.NarrowMul.Sound

/-!
# Stage S6 (`NarrowMul`): the batch in `S_ext`, and its classifier on a test program

* `narrowMul_le_ext`: `S_narrowMul ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_narrowMul`: `ProgIn S_ext p` from the Boolean classifier `narrowMulB`;
* `narrowMulProg`: one instruction of each of the 4 cells, with a high-byte source (`ah`, the
  high half of the implicit operand), REX.B sources (`r9b`, `r10w`), and `dx` as the source of a
  16-bit `imul` that also writes `dx`; `narrowMulProg_classified` checks it by kernel evaluation;
* `narrowMulB_rejects`: the classifier rejects the neighbouring forms: a memory source, the 32-
  and 64-bit forms (batch `Unary2`), `mulx`, two- and three-operand `imul`, and `neg`.
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.NarrowMul
open KrakenRefinement.Sim.NarrowMul.Classify

/-- The batch `S_narrowMul` is contained in `S_ext`. -/
theorem narrowMul_le_ext : ∀ i, S_narrowMul i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_narrowMul {p : Program} (h : allInstrs narrowMulB p = true) :
    ProgIn S_ext p :=
  Programs3a20.progIn_mono narrowMul_le_ext (progIn_of_all (fun _ => narrowMulB_sound) h)

/-- One instruction of each `S_narrowMul` cell. -/
def narrowMulProg : Program :=
  [.instr (.regular .W64 .W8 (.mul (.reg .ah))),
   .instr (.regular .W64 .W8 (.imul1 (.reg (.low .r9 .W8)))),
   .instr (.regular .W64 .W16 (.mul (.reg (.low .rsi .W16)))),
   .instr (.regular .W64 .W16 (.imul1 (.reg (.low .r10 .W16)))),
   .instr (.regular .W64 .W16 (.imul1 (.reg (.low .rdx .W16))))]

/-- The classifier accepts every instruction of `narrowMulProg` (and none is `pop rsp`). -/
theorem narrowMulProg_classified : allInstrs narrowMulB narrowMulProg = true := by
  decide +kernel

theorem narrowMulProg_progIn : ProgIn S_ext narrowMulProg :=
  progIn_ext_of_narrowMul narrowMulProg_classified

/-- The classifier rejects the neighbouring forms. -/
theorem narrowMulB_rejects :
    [Instr.regular .W64 .W8 (.mul (.mem ⟨some (.reg .rsp), none, .int64 8⟩)),
     .regular .W64 .W16 (.imul1 (.mem ⟨some (.reg .rsp), none, .int64 8⟩)),
     .regular .W64 .W32 (.mul (.reg (.low .rbx .W32))),
     .regular .W64 .W64 (.imul1 (.reg (.low .rbx .W64))),
     .regular .W64 .W16 (.mulx (.low .rax .W16) (.low .rbx .W16) (.reg (.low .rcx .W16))),
     .regular .W64 .W16 (.imul none (.reg (.low .rax .W16)) (.regOrMem (.reg (.low .rbx .W16)))),
     .regular .W64 .W8 (.neg (.reg (.low .rax .W8)))].all
      (fun i => !narrowMulB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
