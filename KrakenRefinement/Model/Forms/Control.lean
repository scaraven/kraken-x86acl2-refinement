import KrakenRefinement.Model.Forms.Control.Jmp
import KrakenRefinement.Model.Forms.Control.CallFF

/-!
# B5 `Control`, model side

`jmp rel8`/`jmp rel32` (`Control/Jmp.lean`) and the indirect near call `FF /2` with a register or
a `[rip + disp32]` operand (`Control/CallFF.lean`).
-/
