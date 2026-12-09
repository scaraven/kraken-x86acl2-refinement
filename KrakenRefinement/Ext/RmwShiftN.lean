import KrakenRefinement.Ext.Rmw
import KrakenRefinement.Sim.Forms.Rmw.SoundShiftN

/-!
# Stage S4 (read-modify-write): the narrow group-2 batch in `S_ext`, and its classifier

* `rmwShiftN_le_ext`: `S_rmwShiftN ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_rmwShiftN`: `ProgIn S_ext p` from the Boolean classifier `rmwShiftNB`;
* `rmwShiftNProg`: 12 instructions, each of the seven operations at least once, both widths,
  every count kind (`1`, `imm8`, `cl`), the rotates at their largest admitted counts (8, 16, 9,
  17), operands `[b]`, `[b + d8]`, `[b + x*s + d]` with scales 1, 2, 4, 8, bases `rsp`, `rbp`,
  `r13`, `r12`. `rmwShiftNProg_classified` checks it by kernel evaluation;
  `rmwShiftNB_rejects` checks that the classifier rejects neighbouring forms outside the batch,
  among them the rotates by `cl` and by a literal one above the rotation width.
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.Rmw
open KrakenRefinement.Sim.Rmw.Classify

/-- The batch `S_rmwShiftN` is contained in `S_ext`. -/
theorem rmwShiftN_le_ext : ∀ i, S_rmwShiftN i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_rmwShiftN {p : Program} (h : allInstrs rmwShiftNB p = true) :
    ProgIn S_ext p :=
  Programs3a20.progIn_mono rmwShiftN_le_ext (progIn_of_all (fun _ => rmwShiftNB_sound) h)

/-- 12 instructions of `S_rmwShiftN`. -/
def rmwShiftNProg : Program :=
  [.instr (.regular .W64 .W8 (.rol (.mem (rmwM .rsi none 0)) (.imm8 (.int64 4)))),
   .instr (.regular .W64 .W16 (.shl (.mem (rmwM .rdi (some ⟨.rcx, .W32⟩) 8)) (.imm8 (.int64 1)))),
   .instr (.regular .W64 .W8 (.sar (.mem (rmwM .rbx none (-4))) .cl)),
   .instr (.regular .W64 .W16 (.rcr (.mem (rmwM .r12 (some ⟨.rdx, .W64⟩) 0x100))
     (.imm8 (.int64 17)))),
   .instr (.regular .W64 .W8 (.shr (.mem (rmwM .rsp none 8)) .cl)),
   .instr (.regular .W64 .W16 (.ror (.mem (rmwM .rbp none 0)) (.imm8 (.int64 1)))),
   .instr (.regular .W64 .W8 (.rcl (.mem (rmwM .r13 none 0)) (.imm8 (.int64 9)))),
   .instr (.regular .W64 .W16 (.sar (.mem (rmwM .rbx (some ⟨.rcx, .W8⟩) 0x7f))
     (.imm8 (.int64 31)))),
   .instr (.regular .W64 .W8 (.shl (.mem (rmwM .rsi (some ⟨.r8, .W16⟩) 0)) .cl)),
   .instr (.regular .W64 .W8 (.ror (.mem (rmwM .rdi none 0)) (.imm8 (.int64 8)))),
   .instr (.regular .W64 .W16 (.rol (.mem (rmwM .rax none 0)) (.imm8 (.int64 16)))),
   .instr (.regular .W64 .W16 (.shr (.mem (rmwM .rsi none 0)) (.imm8 (.int64 20))))]

/-- The classifier accepts every instruction of `rmwShiftNProg`. -/
theorem rmwShiftNProg_classified : allInstrs rmwShiftNB rmwShiftNProg = true := by decide +kernel

theorem rmwShiftNProg_progIn : ProgIn S_ext rmwShiftNProg :=
  progIn_ext_of_rmwShiftN rmwShiftNProg_classified

/-- The classifier rejects neighbouring forms outside the batch: narrow rotates by `cl` (I-6)
and by a literal count one above the rotation width (9, 17, 10, 18), and with a literal whose
masked value is large (`0x3f` masks to 31); widths 32 and 64 (batch `S_rmwShift`); address size
32, rip-relative and base-less operands, register forms. -/
theorem rmwShiftNB_rejects :
    [Instr.regular .W64 .W8 (.rol (.mem (rmwM .rsi none 0)) .cl),
     .regular .W64 .W16 (.rcr (.mem (rmwM .rsi none 0)) .cl),
     .regular .W64 .W8 (.ror (.mem (rmwM .rsi none 0)) (.imm8 (.int64 9))),
     .regular .W64 .W16 (.rol (.mem (rmwM .rsi none 0)) (.imm8 (.int64 17))),
     .regular .W64 .W8 (.rcl (.mem (rmwM .rsi none 0)) (.imm8 (.int64 10))),
     .regular .W64 .W16 (.rcr (.mem (rmwM .rsi none 0)) (.imm8 (.int64 18))),
     .regular .W64 .W16 (.rcl (.mem (rmwM .rsi none 0)) (.imm8 (.int64 0x3f))),
     .regular .W64 .W32 (.shl (.mem (rmwM .rsi none 0)) .cl),
     .regular .W32 .W8 (.sar (.mem (rmwM .rsi none 0)) .cl),
     .regular .W64 .W16 (.shr (.mem ⟨some .rip, none, .int64 0⟩) .cl),
     .regular .W64 .W8 (.shl (.mem ⟨none, some ⟨.rcx, .W32⟩, .int64 0⟩) .cl),
     .regular .W64 .W8 (.shl (.reg (.low .rax .W8)) .cl)].all
      (fun i => !rmwShiftNB i) = true := by
  decide +kernel

/-- The classifier accepts the rotates exactly up to the rotation width: for each of the eight
(rotate, width) pairs and each of the 256 low bytes `n` of a literal count, `op [rsi], n` is
accepted iff `n % 32` (the masked count) is at most 8/16 (`rol ror`) or 9/17 (`rcl rcr`). -/
theorem rmwShiftNB_rot_bound :
    (List.range 256).all (fun n =>
      let i := fun (w : Width) (op : RegOrMem w → ShiftCountExpr → Operation w) =>
        rmwShiftNB (.regular .W64 w (op (.mem (rmwM .rsi none 0)) (.imm8 (.int64 (.ofNat n)))))
      i .W8 .rol == decide (n % 32 ≤ 8) && i .W8 .ror == decide (n % 32 ≤ 8) &&
      i .W8 .rcl == decide (n % 32 ≤ 9) && i .W8 .rcr == decide (n % 32 ≤ 9) &&
      i .W16 .rol == decide (n % 32 ≤ 16) && i .W16 .ror == decide (n % 32 ≤ 16) &&
      i .W16 .rcl == decide (n % 32 ≤ 17) && i .W16 .rcr == decide (n % 32 ≤ 17)) = true := by
  decide +kernel

end KrakenRefinement.Ext
