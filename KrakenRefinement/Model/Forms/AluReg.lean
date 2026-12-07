import KrakenRefinement.Model.Forms.AluReg.Spec32
import KrakenRefinement.Model.Forms.AluReg.Mov
import KrakenRefinement.Model.Forms.AluReg.Cmov
import KrakenRefinement.Model.Forms.AluReg.Imul

/-!
# Batch B1 (`AluReg`), model side

The size-4 `or`/`and`/`add` spec runs (`Spec32`), the `mov` handlers at mod 11 for sizes 8 and 4
(`Mov`), and the two-byte handlers `0F 40..4F` (`Cmov`) and `0F AF` (`Imul`).
-/
