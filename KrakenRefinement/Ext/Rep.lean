import KrakenRefinement.Ext.Set
import KrakenRefinement.Sim.Forms.Rep.Sound

/-!
# Stage E6 (`String`): the batch in `S_ext`, and its classifier on a test program

* `string_le_ext`: `S_string ⊆ S_ext`, by `ext_embed` (independent of where the batch's disjunct
  sits in `S_B`);
* `progIn_ext_of_string`: `ProgIn S_ext p` from the Boolean classifier `stringB`;
* `stringProg`: all 32 forms of `S_string` (`movs`/`stos`, `rep` or not, widths 8-64, address
  sizes 64 and 32), `rep movsb` first; `stringProg_classified` checks it by kernel evaluation and
  `stringB_rejects` checks that the classifier rejects the forms at address size 16.
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.Rep
open KrakenRefinement.Sim.Rep.Classify

/-- The batch `S_string` is contained in `S_ext`. -/
theorem string_le_ext : ∀ i, S_string i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_string {p : Program} (h : allInstrs stringB p = true) : ProgIn S_ext p :=
  Programs3a20.progIn_mono string_le_ext (progIn_of_all (fun _ => stringB_sound) h)

/-- Every `S_string` form once: `rep movsb` first, then the rest by address size, operation,
`rep` and width. -/
def stringProg : Program :=
  [.instr (.regular .W64 .W8 (.movs true)),
   .instr (.regular .W64 .W16 (.movs true)), .instr (.regular .W64 .W32 (.movs true)),
   .instr (.regular .W64 .W64 (.movs true)),
   .instr (.regular .W64 .W8 (.movs false)), .instr (.regular .W64 .W16 (.movs false)),
   .instr (.regular .W64 .W32 (.movs false)), .instr (.regular .W64 .W64 (.movs false)),
   .instr (.regular .W64 .W8 (.stos true)), .instr (.regular .W64 .W16 (.stos true)),
   .instr (.regular .W64 .W32 (.stos true)), .instr (.regular .W64 .W64 (.stos true)),
   .instr (.regular .W64 .W8 (.stos false)), .instr (.regular .W64 .W16 (.stos false)),
   .instr (.regular .W64 .W32 (.stos false)), .instr (.regular .W64 .W64 (.stos false)),
   .instr (.regular .W32 .W8 (.movs true)), .instr (.regular .W32 .W16 (.movs true)),
   .instr (.regular .W32 .W32 (.movs true)), .instr (.regular .W32 .W64 (.movs true)),
   .instr (.regular .W32 .W8 (.movs false)), .instr (.regular .W32 .W16 (.movs false)),
   .instr (.regular .W32 .W32 (.movs false)), .instr (.regular .W32 .W64 (.movs false)),
   .instr (.regular .W32 .W8 (.stos true)), .instr (.regular .W32 .W16 (.stos true)),
   .instr (.regular .W32 .W32 (.stos true)), .instr (.regular .W32 .W64 (.stos true)),
   .instr (.regular .W32 .W8 (.stos false)), .instr (.regular .W32 .W16 (.stos false)),
   .instr (.regular .W32 .W32 (.stos false)), .instr (.regular .W32 .W64 (.stos false))]

/-- The classifier accepts every instruction of `stringProg` (and none is `pop rsp`). -/
theorem stringProg_classified : allInstrs stringB stringProg = true := by decide +kernel

theorem stringProg_progIn : ProgIn S_ext stringProg :=
  progIn_ext_of_string stringProg_classified

/-- The classifier rejects the forms the batch does not cover: address size 16, and a
neighbouring non-string operation. -/
theorem stringB_rejects :
    [Instr.regular .W16 .W8 (.movs true), .regular .W16 .W64 (.movs false),
     .regular .W16 .W8 (.stos true), .regular .W16 .W32 (.stos false),
     .regular .W8 .W8 (.movs true),
     .regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rbx .W64))))].all
      (fun i => !stringB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
