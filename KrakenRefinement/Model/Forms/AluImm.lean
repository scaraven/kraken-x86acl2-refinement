import KrakenRefinement.Model.Forms.AluImm.Acc
import KrakenRefinement.Model.Forms.AluImm.AluSpec8
import KrakenRefinement.Model.Forms.AluImm.Rflags
import KrakenRefinement.Model.Forms.AluImm.Rr08
import KrakenRefinement.Model.Forms.AluImm.Shift
import KrakenRefinement.Model.Forms.AluImm.ShiftSpec
import KrakenRefinement.Model.Forms.AluImm.Unary

/-!
# Batch B2 (`AluImm`): the model-side lemmas

Root of `Model/Forms/AluImm/`: the accumulator forms (`Acc`), the 8-bit logical spec runs
`gpr_and_spec_1_run`/`gpr_xor_spec_1_run` with `logicFlags8` (`AluSpec8`, for B4), `write_user_rflags` for any undefined
mask (`Rflags`), the 8-bit register read `rr08` (`Rr08`, also for B4), group-2 dispatch and runs
(`Shift`) with the 64-bit `rol`/`shl`/`shr` specs per count (`ShiftSpec`), and groups 3/4/5 with
`not`/`inc` (`Unary`).
-/
