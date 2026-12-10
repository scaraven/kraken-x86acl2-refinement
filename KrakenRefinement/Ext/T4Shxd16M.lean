import KrakenRefinement.Ext.T4Shxd16
import KrakenRefinement.Sim.Forms.T4.SoundShxd16M

/-!
# Stage T4 (round 3, `S_t4Shxd16M`): the batch in `S_ext`, and its classifier on a test program

* `t4Shxd16M_le_ext`: `S_t4Shxd16M ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_t4Shxd16M`: `ProgIn S_ext p` from the Boolean classifier `t4Shxd16MB`;
* `t4Shxd16MProg`: one instruction of each cell, one with an immediate count above 16 and one with
  an index register; `t4Shxd16MProg_classified` checks it by kernel evaluation;
* `t4Shxd16MB_rejects`: the classifier rejects the register forms (`S_t4Shxd16`), the 32-bit
  memory form (stage S4b), the address-size-32 memory form and a memory form without a base.
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.T4
open KrakenRefinement.Sim.T4.Classify

/-- The batch `S_t4Shxd16M` is contained in `S_ext`. -/
theorem t4Shxd16M_le_ext : ∀ i, S_t4Shxd16M i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_t4Shxd16M {p : Program} (h : allInstrs t4Shxd16MB p = true) :
    ProgIn S_ext p :=
  Programs3a20.progIn_mono t4Shxd16M_le_ext (progIn_of_all (fun _ => t4Shxd16MB_sound) h)

/-- One instruction of each `S_t4Shxd16M` cell: `shld word [rsi], cx, 4`,
`shld word [rsi + 2], dx, cl`, `shrd word [rsi + r8*2 + 4], bx, cl`,
`shrd word [rsi + 6], r10w, 20` (a count above 16). -/
def t4Shxd16MProg : Program :=
  [.instr (.regular .W64 .W16 (.shld (.mem (mRsi 0)) (.low .rcx .W16) (.imm8 (.int64 4)))),
   .instr (.regular .W64 .W16 (.shld (.mem (mRsi 2)) (.low .rdx .W16) .cl)),
   .instr (.regular .W64 .W16 (.shrd (.mem (mRsiR8 .W16 4)) (.low .rbx .W16) .cl)),
   .instr (.regular .W64 .W16 (.shrd (.mem (mRsi 6)) (.low .r10 .W16) (.imm8 (.int64 20))))]

/-- The classifier accepts every instruction of `t4Shxd16MProg` (and none is `pop rsp`). -/
theorem t4Shxd16MProg_classified : allInstrs t4Shxd16MB t4Shxd16MProg = true := by
  decide +kernel

theorem t4Shxd16MProg_progIn : ProgIn S_ext t4Shxd16MProg :=
  progIn_ext_of_t4Shxd16M t4Shxd16MProg_classified

/-- The classifier rejects the neighbouring forms that the batch does not cover. -/
theorem t4Shxd16MB_rejects :
    [Instr.regular .W64 .W16 (.shld (.reg (.low .rax .W16)) (.low .rcx .W16) (.imm8 (.int64 4))),
     .regular .W64 .W32 (.shrd (.mem (mRsi 0)) (.low .rcx .W32) .cl),
     .regular .W32 .W16 (.shld (.mem (mRsi 0)) (.low .rcx .W16) (.imm8 (.int64 4))),
     .regular .W64 .W16 (.shrd (.mem ⟨none, none, .int64 0x1000⟩) (.low .rcx .W16) .cl)
    ].all (fun i => !t4Shxd16MB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
