import KrakenRefinement.Sim.Forms.Xchg.MR
import KrakenRefinement.Sim.Forms.Xchg.MR32
import KrakenRefinement.Sim.Forms.Narrow

/-!
# Stage T1 (`S_xchg`): `xchg` at every width

The eight `xchg` cells: `xchg r, r` (`XchgRR w`, every register pair of the width, `ah`..`bh`
included, every encoding the encoder picks: `86`/`87 /r` in either field order, `90+r`, and the
`nop` encodings `90` and `66 90`) and `xchg [b + ix + e], r` at address size 64 (`XchgMR w`), at
`w` = 8, 16, 32 and 64. Pass 2 added the memory form at every address-size-64 operand
(`XchgMRAny w`: also rip-relative, absolute and index-only) and at address size 32 with a base
register or none (`XchgMR32Any w`). `XchgMR w` is contained in `XchgMRAny w` and stays as a
disjunct so that the set only grows. `instrSim_xchg` is the one-step simulation. The batch enters
`S_ext` through `S_A`.
-/

namespace KrakenRefinement.Sim.Xchg

open KrakenRefinement.Sim.Narrow

/-- The instructions of batch T1 (`xchg`). -/
def S_xchg (i : Instr) : Prop :=
  ∃ w : Width, XchgRR w i ∨ XchgMR w i ∨ XchgMRAny w i ∨ XchgMR32Any w i

theorem instrSim_xchg : InstrSimFor Enc.enc S_xchg :=
  instrSim_exists fun w => instrSim_or (instrSim_xchgRR w) <| instrSim_or (instrSim_xchgMR w) <|
    instrSim_or (instrSim_xchgMRAny w) (instrSim_xchgMR32Any w)

end KrakenRefinement.Sim.Xchg
