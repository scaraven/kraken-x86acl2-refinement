import KrakenRefinement.Sim.Forms.Xchg.MR
import KrakenRefinement.Sim.Forms.Narrow

/-!
# Stage T1 (`S_xchg`): `xchg` at every width

The eight `xchg` cells: `xchg r, r` (`XchgRR w`, every register pair of the width, `ah`..`bh`
included, every encoding the encoder picks: `86`/`87 /r` in either field order, `90+r`, and the
`nop` encodings `90` and `66 90`) and `xchg [b + ix + e], r` at address size 64 (`XchgMR w`), at
`w` = 8, 16, 32 and 64. `instrSim_xchg` is the one-step simulation. The batch enters `S_ext`
through `S_A`.
-/

namespace KrakenRefinement.Sim.Xchg

open KrakenRefinement.Sim.Narrow

/-- The instructions of batch T1 (`xchg`). -/
def S_xchg (i : Instr) : Prop := ∃ w : Width, XchgRR w i ∨ XchgMR w i

theorem instrSim_xchg : InstrSimFor Enc.enc S_xchg :=
  instrSim_exists fun w => instrSim_or (instrSim_xchgRR w) (instrSim_xchgMR w)

end KrakenRefinement.Sim.Xchg
