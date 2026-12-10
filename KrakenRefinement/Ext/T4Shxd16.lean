import KrakenRefinement.Ext.T4Mul
import KrakenRefinement.Sim.Forms.T4.SoundShxd16

/-!
# Stage T4 (round 3, `S_t4Shxd16`): the batch in `S_ext`, and its classifier on a test program

* `t4Shxd16_le_ext`: `S_t4Shxd16 ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_t4Shxd16`: `ProgIn S_ext p` from the Boolean classifier `t4Shxd16B`;
* `t4Shxd16Prog`: one instruction of each cell, the last with an immediate count above 16;
  `t4Shxd16Prog_classified` checks it by kernel evaluation;
* `t4Shxd16B_rejects`: the classifier rejects the memory forms (not in this batch), the 32- and
  64-bit register forms (stage E3) and the 16-bit `shl` by `cl` (stage S6).
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.T4
open KrakenRefinement.Sim.T4.Classify

/-- The batch `S_t4Shxd16` is contained in `S_ext`. -/
theorem t4Shxd16_le_ext : ∀ i, S_t4Shxd16 i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_t4Shxd16 {p : Program} (h : allInstrs t4Shxd16B p = true) :
    ProgIn S_ext p :=
  Programs3a20.progIn_mono t4Shxd16_le_ext (progIn_of_all (fun _ => t4Shxd16B_sound) h)

/-- One instruction of each `S_t4Shxd16` cell: `shld ax, cx, 4`, `shld dx, si, cl`,
`shrd bx, dx, cl`, `shrd r9w, r10w, 20` (a count above 16). -/
def t4Shxd16Prog : Program :=
  [.instr (.regular .W64 .W16 (.shld (.reg (.low .rax .W16)) (.low .rcx .W16)
     (.imm8 (.int64 4)))),
   .instr (.regular .W64 .W16 (.shld (.reg (.low .rdx .W16)) (.low .rsi .W16) .cl)),
   .instr (.regular .W64 .W16 (.shrd (.reg (.low .rbx .W16)) (.low .rdx .W16) .cl)),
   .instr (.regular .W64 .W16 (.shrd (.reg (.low .r9 .W16)) (.low .r10 .W16)
     (.imm8 (.int64 20))))]

/-- The classifier accepts every instruction of `t4Shxd16Prog` (and none is `pop rsp`). -/
theorem t4Shxd16Prog_classified : allInstrs t4Shxd16B t4Shxd16Prog = true := by
  decide +kernel

theorem t4Shxd16Prog_progIn : ProgIn S_ext t4Shxd16Prog :=
  progIn_ext_of_t4Shxd16 t4Shxd16Prog_classified

/-- The classifier rejects the neighbouring forms that the batch does not cover. -/
theorem t4Shxd16B_rejects :
    [Instr.regular .W64 .W16 (.shld (.mem (mRsi 0)) (.low .rcx .W16) (.imm8 (.int64 4))),
     .regular .W64 .W16 (.shrd (.mem (mRsi 0)) (.low .rcx .W16) .cl),
     .regular .W64 .W32 (.shld (.reg (.low .rax .W32)) (.low .rcx .W32) (.imm8 (.int64 4))),
     .regular .W64 .W64 (.shrd (.reg (.low .rax .W64)) (.low .rcx .W64) .cl),
     .regular .W64 .W16 (.shl (.reg (.low .rax .W16)) .cl)
    ].all (fun i => !t4Shxd16B i) = true := by
  decide +kernel

end KrakenRefinement.Ext
