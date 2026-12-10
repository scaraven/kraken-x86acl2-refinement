import KrakenRefinement.Ext.MemSrc
import KrakenRefinement.Sim.Forms.T4.Sound

/-!
# Stage T4 (round 3, `S_t4Mul`): the batch in `S_ext`, and its classifier on a test program

* `t4Mul_le_ext`: `S_t4Mul ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_t4Mul`: `ProgIn S_ext p` from the Boolean classifier `t4MulB`;
* `t4MulProg`: one instruction of each cell (`mul`/`imul` on a byte and on a word in memory,
  `imul r16, word [m]`, `imul r16, word [m], imm` with a word and with a byte immediate), with and
  without an index; `t4MulProg_classified` checks it by kernel evaluation;
* `t4MulB_rejects`: the classifier rejects the neighbouring forms: address size 32, a `rip` or
  absolute operand, the register forms (S6), the 32- and 64-bit memory forms (S5), and the 8-bit
  two-operand `imul` (no such instruction).
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.T4
open KrakenRefinement.Sim.T4.Classify

/-- The batch `S_t4Mul` is contained in `S_ext`. -/
theorem t4Mul_le_ext : ∀ i, S_t4Mul i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_t4Mul {p : Program} (h : allInstrs t4MulB p = true) : ProgIn S_ext p :=
  Programs3a20.progIn_mono t4Mul_le_ext (progIn_of_all (fun _ => t4MulB_sound) h)

/-- One instruction of each `S_t4Mul` cell (the `imul r16, [m], imm` cell twice: word and byte
immediate). -/
def t4MulProg : Program :=
  [.instr (.regular .W64 .W8 (.mul (.mem (mRsi 0)))),
   .instr (.regular .W64 .W8 (.imul1 (.mem ⟨some (.reg .rsi), some ⟨.r8, .W8⟩, .int64 2⟩))),
   .instr (.regular .W64 .W16 (.mul (.mem (mRsi 4)))),
   .instr (.regular .W64 .W16 (.imul1 (.mem (mRsiR8 .W16 4)))),
   .instr (.regular .W64 .W16 (.imul none (.reg (.low .rcx .W16)) (.regOrMem (.mem (mRsi 8))))),
   .instr (.regular .W64 .W16 (.imul (some (.reg (.low .r9 .W16))) (.mem (mRsiR8 .W16 8))
     (.imm (.int64 0x1234)))),
   .instr (.regular .W64 .W16 (.imul (some (.reg (.low .rdx .W16))) (.mem (mRsi 0))
     (.imm (.int64 (-3)))))]

/-- The classifier accepts every instruction of `t4MulProg` (and none is `pop rsp`). -/
theorem t4MulProg_classified : allInstrs t4MulB t4MulProg = true := by
  decide +kernel

theorem t4MulProg_progIn : ProgIn S_ext t4MulProg :=
  progIn_ext_of_t4Mul t4MulProg_classified

/-- The classifier rejects the neighbouring forms that the batch does not cover. -/
theorem t4MulB_rejects :
    [Instr.regular .W32 .W8 (.mul (.mem (mRsi 0))),
     .regular .W32 .W16 (.imul1 (.mem (mRsi 0))),
     .regular .W32 .W16 (.imul none (.reg (.low .rax .W16)) (.regOrMem (.mem (mRsi 0)))),
     .regular .W64 .W16 (.mul (.mem ⟨some .rip, none, .int64 0⟩)),
     .regular .W64 .W8 (.imul1 (.mem ⟨none, none, .int64 0x600000⟩)),
     .regular .W64 .W16 (.imul (some (.reg (.low .rax .W16))) (.mem ⟨some .rip, none, .int64 0⟩)
       (.imm (.int64 3))),
     .regular .W64 .W8 (.mul (.reg (.low .rcx .W8))),
     .regular .W64 .W16 (.imul1 (.reg (.low .rcx .W16))),
     .regular .W64 .W16 (.imul none (.reg (.low .rax .W16)) (.regOrMem (.reg (.low .rcx .W16)))),
     .regular .W64 .W32 (.mul (.mem (mRsi 0))),
     .regular .W64 .W64 (.imul1 (.mem (mRsi 0))),
     .regular .W64 .W32 (.imul none (.reg (.low .rax .W32)) (.regOrMem (.mem (mRsi 0)))),
     .regular .W64 .W8 (.imul none (.reg (.low .rax .W8)) (.regOrMem (.mem (mRsi 0))))
    ].all (fun i => !t4MulB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
