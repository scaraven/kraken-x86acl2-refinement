import KrakenRefinement.Ext.Set
import KrakenRefinement.Sim.Forms.Shift2.Sound

/-!
# Stage E3 (`Shift2`): the batch in `S_ext`, and its classifier on a test program

* `shift2_le_ext`: `S_shift2 ⊆ S_ext`, by `ext_embed` (independent of where the batch's disjunct
  sits in `S_A`);
* `progIn_ext_of_shift2`: `ProgIn S_ext p` from the Boolean classifier `shift2B`;
* `shift2Prog`: one instruction of each of the 27 forms, with registers that need REX.B, REX.R,
  both or neither (`r9`, `r10`/`r11`, `r8d`, `r12d`, `r9d`, `r10d`, `r13`, `r11d`);
  `shift2Prog_classified` checks it by kernel evaluation and `shift2B_rejects` checks that the
  classifier rejects neighbouring forms outside the batch (8- and 16-bit widths, a memory
  destination, `shrd r64, r64, cl` and `rol r64, imm8`, which are in `S_xmss`).
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.Shift2
open KrakenRefinement.Sim.Shift2.Classify

/-- The batch `S_shift2` is contained in `S_ext`. -/
theorem shift2_le_ext : ∀ i, S_shift2 i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_shift2 {p : Program} (h : allInstrs shift2B p = true) : ProgIn S_ext p :=
  Programs3a20.progIn_mono shift2_le_ext (progIn_of_all (fun _ => shift2B_sound) h)

/-- An imm8 count. -/
abbrev cnt (n : Int64) : ShiftCountExpr := .imm8 (.int64 n)

/-- One instruction of each `S_shift2` form. -/
def shift2Prog : Program :=
  [.instr (.regular .W64 .W64 (.sar (.reg (.low .rax .W64)) (cnt 4))),
   .instr (.regular .W64 .W64 (.sar (.reg (.low .r9 .W64)) .cl)),
   .instr (.regular .W64 .W64 (.ror (.reg (.low .rbx .W64)) (cnt 1))),
   .instr (.regular .W64 .W64 (.ror (.reg (.low .rdx .W64)) .cl)),
   .instr (.regular .W64 .W64 (.rol (.reg (.low .rsi .W64)) .cl)),
   .instr (.regular .W64 .W64 (.shld (.reg (.low .rax .W64)) (.low .rbx .W64) (cnt 3))),
   .instr (.regular .W64 .W64 (.shld (.reg (.low .r10 .W64)) (.low .r11 .W64) .cl)),
   .instr (.regular .W64 .W64 (.shrd (.reg (.low .rcx .W64)) (.low .rdx .W64) (cnt 7))),
   .instr (.regular .W64 .W32 (.sar (.reg (.low .rax .W32)) (cnt 2))),
   .instr (.regular .W64 .W32 (.sar (.reg (.low .r8 .W32)) .cl)),
   .instr (.regular .W64 .W32 (.ror (.reg (.low .rcx .W32)) (cnt 9))),
   .instr (.regular .W64 .W32 (.ror (.reg (.low .rdi .W32)) .cl)),
   .instr (.regular .W64 .W32 (.rol (.reg (.low .rbx .W32)) .cl)),
   .instr (.regular .W64 .W32 (.shl (.reg (.low .rdx .W32)) .cl)),
   .instr (.regular .W64 .W32 (.shr (.reg (.low .r12 .W32)) .cl)),
   .instr (.regular .W64 .W32 (.shld (.reg (.low .rax .W32)) (.low .rcx .W32) (cnt 5))),
   .instr (.regular .W64 .W32 (.shld (.reg (.low .r9 .W32)) (.low .rax .W32) .cl)),
   .instr (.regular .W64 .W32 (.shrd (.reg (.low .rdx .W32)) (.low .r10 .W32) (cnt 6))),
   .instr (.regular .W64 .W32 (.shrd (.reg (.low .rsi .W32)) (.low .rbx .W32) .cl)),
   .instr (.regular .W64 .W64 (.rcl (.reg (.low .rax .W64)) (cnt 1))),
   .instr (.regular .W64 .W64 (.rcl (.reg (.low .r13 .W64)) .cl)),
   .instr (.regular .W64 .W64 (.rcr (.reg (.low .rbx .W64)) (cnt 3))),
   .instr (.regular .W64 .W64 (.rcr (.reg (.low .rcx .W64)) .cl)),
   .instr (.regular .W64 .W32 (.rcl (.reg (.low .rdx .W32)) (cnt 2))),
   .instr (.regular .W64 .W32 (.rcl (.reg (.low .rsi .W32)) .cl)),
   .instr (.regular .W64 .W32 (.rcr (.reg (.low .r11 .W32)) (cnt 1))),
   .instr (.regular .W64 .W32 (.rcr (.reg (.low .rdi .W32)) .cl))]

/-- The classifier accepts every instruction of `shift2Prog` (and none is `pop rsp`). -/
theorem shift2Prog_classified : allInstrs shift2B shift2Prog = true := by decide +kernel

theorem shift2Prog_progIn : ProgIn S_ext shift2Prog :=
  progIn_ext_of_shift2 shift2Prog_classified

/-- The classifier rejects the neighbouring forms that the batch does not cover. -/
theorem shift2B_rejects :
    [Instr.regular .W64 .W8 (.sar (.reg (.low .rax .W8)) (cnt 1)),
     .regular .W64 .W16 (.rcl (.reg (.low .rax .W16)) .cl),
     .regular .W64 .W16 (.shld (.reg (.low .rax .W16)) (.low .rbx .W16) (cnt 3)),
     .regular .W64 .W64 (.sar (.mem ⟨some (.reg .rsp), none, .int64 8⟩) (cnt 1)),
     .regular .W64 .W32 (.shrd (.mem ⟨some (.reg .rsp), none, .int64 8⟩) (.low .rax .W32) .cl),
     .regular .W64 .W64 (.shrd (.reg (.low .rax .W64)) (.low .rbx .W64) .cl),
     .regular .W64 .W64 (.rol (.reg (.low .rax .W64)) (cnt 3))].all
      (fun i => !shift2B i) = true := by
  decide +kernel

end KrakenRefinement.Ext
