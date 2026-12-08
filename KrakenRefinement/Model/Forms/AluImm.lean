import KrakenRefinement.Model.Forms.AluImm.Acc
import KrakenRefinement.Model.Forms.AluImm.AluRI32
import KrakenRefinement.Model.Forms.AluImm.AluRI8
import KrakenRefinement.Model.Forms.AluImm.Inc8
import KrakenRefinement.Model.Forms.AluImm.AluSpec32
import KrakenRefinement.Model.Forms.AluImm.AluSpec8
import KrakenRefinement.Model.Forms.AluImm.Rflags
import KrakenRefinement.Model.Forms.AluImm.Rr08
import KrakenRefinement.Model.Forms.AluImm.Shift
import KrakenRefinement.Model.Forms.AluImm.ShiftSpec
import KrakenRefinement.Model.Forms.AluImm.Shift32
import KrakenRefinement.Model.Forms.AluImm.Shift8
import KrakenRefinement.Model.Forms.AluImm.ShiftSpec32
import KrakenRefinement.Model.Forms.AluImm.Shrd
import KrakenRefinement.Model.Forms.AluImm.Unary

/-!
# Batch B2 (`AluImm`): the model-side lemmas

Root of `Model/Forms/AluImm/`: the accumulator forms (`Acc`); group 1 and the accumulator form
at operand size 4 (`AluRI32`) with the size-4 `cmp`/`or` spec runs (`AluSpec32`); group 1/3 and
the accumulator form at operand size 1 (`AluRI8`); `inc r8` with the 8-bit add flags (`Inc8`);
the 8-bit logical spec runs `gpr_and_spec_1_run`/`gpr_xor_spec_1_run` with `logicFlags8`
(`AluSpec8`, also for B4); `write_user_rflags` for any undefined mask (`Rflags`); the 8-bit
register read `rr08` (`Rr08`, also for B4); group-2 dispatch and runs (`Shift`) with the 64-bit
`rol`/`shl`/`shr` specs per count (`ShiftSpec`); group 2 on a 32-bit register (`Shift32`) with
the 32-bit `rol`/`shl`/`shr` specs (`ShiftSpec32`); `shl`/`shr` on a low-byte register with the
8-bit specs (`Shift8`); `shrd r64, r64, cl` with its specs per count (`Shrd`); groups 3/4/5 with
`not`/`inc` (`Unary`).
-/
