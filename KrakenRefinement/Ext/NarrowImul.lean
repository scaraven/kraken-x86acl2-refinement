import KrakenRefinement.Ext.Set
import KrakenRefinement.Sim.Forms.NarrowImul.Sound

/-!
# Stage S6 (`NarrowImul`): the batch in `S_ext`, and its classifier on a test program

* `narrowImul_le_ext`: `S_narrowImul ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_narrowImul`: `ProgIn S_ext p` from the Boolean classifier `narrowImulB`;
* `narrowImulProg`: `imul r16, r16` without and with REX, `imul r16, r16, imm` with a byte (`6B`)
  and a word (`69`) immediate, `imul r16, imm` (two-operand spelling) with a negative byte and with
  an immediate in `2^16 - 128 .. 2^16` (`6B`, the byte `80`); `narrowImulProg_classified` checks it
  by kernel evaluation;
* `narrowImulB_rejects`: the classifier rejects the neighbouring forms: a memory source, the 8-,
  32- and 64-bit forms, and one-operand `imul`.
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.NarrowImul
open KrakenRefinement.Sim.NarrowImul.Classify

/-- The batch `S_narrowImul` is contained in `S_ext`. -/
theorem narrowImul_le_ext : ∀ i, S_narrowImul i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_narrowImul {p : Program} (h : allInstrs narrowImulB p = true) :
    ProgIn S_ext p :=
  Programs3a20.progIn_mono narrowImul_le_ext (progIn_of_all (fun _ => narrowImulB_sound) h)

/-- One instruction of each `S_narrowImul` cell, and the encoder's other immediate forms. -/
def narrowImulProg : Program :=
  [.instr (.regular .W64 .W16 (.imul none (.reg (.low .rax .W16))
      (.regOrMem (.reg (.low .rbx .W16))))),
   .instr (.regular .W64 .W16 (.imul none (.reg (.low .r9 .W16))
      (.regOrMem (.reg (.low .r10 .W16))))),
   .instr (.regular .W64 .W16 (.imul (some (.reg (.low .rcx .W16))) (.reg (.low .rdx .W16))
      (.imm (.int64 5)))),
   .instr (.regular .W64 .W16 (.imul (some (.reg (.low .rsi .W16))) (.reg (.low .r8 .W16))
      (.imm (.int64 0x1234)))),
   .instr (.regular .W64 .W16 (.imul none (.reg (.low .rdi .W16)) (.imm (.int64 (-2))))),
   .instr (.regular .W64 .W16 (.imul none (.reg (.low .rbx .W16)) (.imm (.int64 0xff80))))]

/-- The classifier accepts every instruction of `narrowImulProg` (and none is `pop rsp`). -/
theorem narrowImulProg_classified : allInstrs narrowImulB narrowImulProg = true := by
  decide +kernel

theorem narrowImulProg_progIn : ProgIn S_ext narrowImulProg :=
  progIn_ext_of_narrowImul narrowImulProg_classified

/-- The classifier rejects the neighbouring forms. -/
theorem narrowImulB_rejects :
    [Instr.regular .W64 .W16 (.imul none (.reg (.low .rax .W16))
        (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 8⟩))),
     .regular .W64 .W16 (.imul none (.mem ⟨some (.reg .rsp), none, .int64 8⟩) (.imm (.int64 3))),
     .regular .W64 .W16 (.imul (some (.reg (.low .rax .W16)))
        (.mem ⟨some (.reg .rsp), none, .int64 8⟩) (.imm (.int64 3))),
     .regular .W64 .W8 (.imul none (.reg (.low .rax .W8)) (.regOrMem (.reg (.low .rbx .W8)))),
     .regular .W64 .W32 (.imul none (.reg (.low .rax .W32)) (.regOrMem (.reg (.low .rbx .W32)))),
     .regular .W64 .W64 (.imul none (.reg (.low .rax .W64)) (.imm (.int64 3))),
     .regular .W64 .W16 (.imul1 (.reg (.low .rbx .W16)))].all
      (fun i => !narrowImulB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
