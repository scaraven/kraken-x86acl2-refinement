import KrakenRefinement.Ext.Set
import KrakenRefinement.Sim.Forms.NarrowCarry.Sound

/-!
# Stage S6 (`NarrowCarry`): the batch in `S_ext`, and its classifier on a test program

* `narrowCarry_le_ext`: `S_narrowCarry ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_narrowCarry`: `ProgIn S_ext p` from the Boolean classifier `narrowCarryB`;
* `narrowCarryProg`: one instruction of each of the 8 cells, with a high-byte pair (`ah`, `bh`),
  an empty REX (`sil`), REX.B/REX.R (`r9b`, `r9w`, `r10w`), and the immediate encodings: the
  accumulator forms (`14`, `66 15`), the general forms (`80 /3`, `66 81 /2`) and the sign-extended
  byte (`66 83 /3`); `narrowCarryProg_classified` checks it by kernel evaluation;
* `narrowCarryB_rejects`: the classifier rejects the neighbouring forms: a memory operand, the
  32-bit forms (batch `AluCarry`), `adcx`, and `add`.
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.NarrowCarry
open KrakenRefinement.Sim.NarrowCarry.Classify

/-- The batch `S_narrowCarry` is contained in `S_ext`. -/
theorem narrowCarry_le_ext : ∀ i, S_narrowCarry i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_narrowCarry {p : Program} (h : allInstrs narrowCarryB p = true) :
    ProgIn S_ext p :=
  Programs3a20.progIn_mono narrowCarry_le_ext (progIn_of_all (fun _ => narrowCarryB_sound) h)

/-- An immediate operand. -/
abbrev cimm {w : Width} (n : Int64) : Operand w := .imm (.int64 n)

/-- One instruction of each `S_narrowCarry` cell (and each immediate encoding). -/
def narrowCarryProg : Program :=
  [.instr (.regular .W64 .W8 (.adc (.reg .ah) (.regOrMem (.reg .bh)))),
   .instr (.regular .W64 .W8 (.sbb (.reg (.low .rsi .W8)) (.regOrMem (.reg (.low .r9 .W8))))),
   .instr (.regular .W64 .W16 (.adc (.reg (.low .r9 .W16)) (.regOrMem (.reg (.low .rdx .W16))))),
   .instr (.regular .W64 .W16 (.sbb (.reg (.low .rax .W16)) (.regOrMem (.reg (.low .rcx .W16))))),
   .instr (.regular .W64 .W8 (.adc (.reg (.low .rax .W8)) (cimm 0x12))),
   .instr (.regular .W64 .W8 (.sbb (.reg .bh) (cimm 0x80))),
   .instr (.regular .W64 .W16 (.adc (.reg (.low .rax .W16)) (cimm 0x1234))),
   .instr (.regular .W64 .W16 (.sbb (.reg (.low .r10 .W16)) (cimm (-2)))),
   .instr (.regular .W64 .W16 (.adc (.reg (.low .rsi .W16)) (cimm 0x1234)))]

/-- The classifier accepts every instruction of `narrowCarryProg` (and none is `pop rsp`). -/
theorem narrowCarryProg_classified : allInstrs narrowCarryB narrowCarryProg = true := by
  decide +kernel

theorem narrowCarryProg_progIn : ProgIn S_ext narrowCarryProg :=
  progIn_ext_of_narrowCarry narrowCarryProg_classified

/-- The classifier rejects the neighbouring forms. -/
theorem narrowCarryB_rejects :
    [Instr.regular .W64 .W8 (.adc (.mem ⟨some (.reg .rsp), none, .int64 8⟩) (.regOrMem (.reg .al))),
     .regular .W64 .W16 (.sbb (.reg (.low .rax .W16))
       (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 8⟩))),
     .regular .W64 .W16 (.adc (.mem ⟨some (.reg .rsp), none, .int64 8⟩) (cimm 1)),
     .regular .W64 .W32 (.adc (.reg (.low .rax .W32)) (.regOrMem (.reg (.low .rbx .W32)))),
     .regular .W64 .W32 (.sbb (.reg (.low .rax .W32)) (cimm 3)),
     .regular .W64 .W64 (.adcx (.low .rax .W64) (.reg (.low .rbx .W64))),
     .regular .W64 .W8 (.add (.reg (.low .rax .W8)) (.regOrMem (.reg (.low .rbx .W8))))].all
      (fun i => !narrowCarryB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
