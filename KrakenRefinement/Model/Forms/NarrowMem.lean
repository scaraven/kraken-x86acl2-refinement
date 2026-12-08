import KrakenRefinement.Model.Forms.NarrowMem.Mem
import KrakenRefinement.Model.Forms.NarrowMem.Decode
import KrakenRefinement.Model.Forms.NarrowMem.Store
import KrakenRefinement.Model.Forms.NarrowMem.MovMI
import KrakenRefinement.Model.Forms.NarrowMem.Movzx
import KrakenRefinement.Model.Forms.NarrowMem.Alu8

/-!
# Stage C2, batch B4 `NarrowMem`: model side

* `Mem.lean`: 1- and 2-byte memory writes and reads (`wrN`, `wme_size1/2_run`, `rme_size2_run`)
  and the operand-size-2 register read;
* `Decode.lean`: decode after a prefix scan of any length, and the two-byte (`0F`) stage;
* `Store.lean`: the `88`/`89` store handlers at sizes 1 and 2, `lea` at size 4;
* `MovMI.lean`: `C6 /0` / `C7 /0` with a memory operand at sizes 1, 2 and 8;
* `Movzx.lean`: `0F B6` / `0F B7` (`x86_movzx`) from a register or memory operand;
* `Alu8.lean`: `80 /d ib` with a memory operand (8-bit `cmp` and `xor`).
-/
