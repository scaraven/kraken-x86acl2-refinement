import KrakenRefinement.Ext.Set
import KrakenRefinement.Sim.Forms.Rot816.Sound

/-!
# Stage E7 (`Rot816`): the batch in `S_ext`, and its classifier on a test program

* `rot816_le_ext`: `S_rot816 ⊆ S_ext`, by `ext_embed` (independent of where the batch's disjunct
  sits in `S_B`);
* `progIn_ext_of_rot816`: `ProgIn S_ext p` from the Boolean classifier `rot816B`;
* `rot816Prog`: one instruction of each of the 8 forms, with registers that need no REX, an
  empty REX (`sil`) or REX.B (`r9b`, `r10w`), counts 1 (`D0`/`D1`), 2 and 3, and the bound
  of `rol`/`rcl` (8, 9, 16, 17; `ror`/`rcr` appear only below theirs);
  `rot816Prog_classified` checks it by kernel evaluation;
* `rot816B_rejects`: the classifier rejects the smallest excluded literal count of each form
  (9, 10, 17, 18), a literal whose low byte masks to an excluded count (`0x2a`: 10), the `%cl`
  forms, a memory destination and the 32-bit forms (in `S_xmss` or `S_shift2`).
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.Rot816
open KrakenRefinement.Sim.Rot816.Classify

/-- The batch `S_rot816` is contained in `S_ext`. -/
theorem rot816_le_ext : ∀ i, S_rot816 i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_rot816 {p : Program} (h : allInstrs rot816B p = true) : ProgIn S_ext p :=
  Programs3a20.progIn_mono rot816_le_ext (progIn_of_all (fun _ => rot816B_sound) h)

/-- An imm8 count. -/
abbrev rcnt (n : Int64) : ShiftCountExpr := .imm8 (.int64 n)

/-- One instruction of each `S_rot816` form. -/
def rot816Prog : Program :=
  [.instr (.regular .W64 .W8 (.rol (.reg (.low .rax .W8)) (rcnt 8))),
   .instr (.regular .W64 .W8 (.ror (.reg (.low .rsi .W8)) (rcnt 1))),
   .instr (.regular .W64 .W8 (.rcl (.reg (.low .r9 .W8)) (rcnt 9))),
   .instr (.regular .W64 .W8 (.rcr (.reg (.low .rbx .W8)) (rcnt 2))),
   .instr (.regular .W64 .W16 (.rol (.reg (.low .rax .W16)) (rcnt 16))),
   .instr (.regular .W64 .W16 (.ror (.reg (.low .r10 .W16)) (rcnt 3))),
   .instr (.regular .W64 .W16 (.rcl (.reg (.low .rdx .W16)) (rcnt 17))),
   .instr (.regular .W64 .W16 (.rcr (.reg (.low .rcx .W16)) (rcnt 1)))]

/-- The classifier accepts every instruction of `rot816Prog` (and none is `pop rsp`). -/
theorem rot816Prog_classified : allInstrs rot816B rot816Prog = true := by decide +kernel

theorem rot816Prog_progIn : ProgIn S_ext rot816Prog :=
  progIn_ext_of_rot816 rot816Prog_classified

/-- The classifier rejects the excluded counts and the neighbouring forms. -/
theorem rot816B_rejects :
    [Instr.regular .W64 .W8 (.rol (.reg (.low .rax .W8)) (rcnt 9)),
     .regular .W64 .W8 (.ror (.reg (.low .rax .W8)) (rcnt 9)),
     .regular .W64 .W8 (.rcl (.reg (.low .rax .W8)) (rcnt 10)),
     .regular .W64 .W8 (.rcr (.reg (.low .rax .W8)) (rcnt 10)),
     .regular .W64 .W16 (.rol (.reg (.low .rax .W16)) (rcnt 17)),
     .regular .W64 .W16 (.ror (.reg (.low .rax .W16)) (rcnt 17)),
     .regular .W64 .W16 (.rcl (.reg (.low .rax .W16)) (rcnt 18)),
     .regular .W64 .W16 (.rcr (.reg (.low .rax .W16)) (rcnt 18)),
     .regular .W64 .W8 (.rol (.reg (.low .rax .W8)) (rcnt 0x2a)),
     .regular .W64 .W8 (.rol (.reg (.low .rax .W8)) .cl),
     .regular .W64 .W16 (.rcr (.reg (.low .rax .W16)) .cl),
     .regular .W64 .W8 (.ror (.mem ⟨some (.reg .rsp), none, .int64 8⟩) (rcnt 1)),
     .regular .W64 .W32 (.rol (.reg (.low .rax .W32)) (rcnt 3)),
     .regular .W64 .W32 (.rcl (.reg (.low .rax .W32)) (rcnt 3))].all
      (fun i => !rot816B i) = true := by
  decide +kernel

end KrakenRefinement.Ext
