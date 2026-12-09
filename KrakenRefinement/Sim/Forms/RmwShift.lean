import KrakenRefinement.Sim.Forms.Rmw.ShiftMem
import KrakenRefinement.Sim.Forms.Narrow

/-!
# Stage S4 (read-modify-write): the batch `S_rmwShift`

`S_rmwShift`: `rol ror rcl rcr shl shr sar [m], count` (`SOp`) at widths 32 and 64, count 1, an
`imm8` or `cl`, address size 64, memory operand `[b + ix + e]` (a base register, an optional
index, a displacement). `instrSim_rmwShift` is the one-step simulation, from `instrSim_sopM` and
the fourteen agreement lemmas (`sagree_*`). The batch enters `S_ext` through `S_A`
(`KR/Ext/Set.lean`), after `S_rmwUnary`. Widths 8 and 16 are not in the batch.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out

namespace KrakenRefinement.Sim.Rmw

open KrakenRefinement.Sim.Narrow

/-- The width of a group-2 memory cell of the batch: 64 if `W`, else 32. -/
def sopW (W : Bool) : Width := if W then .W64 else .W32

theorem sagree_all [SailChoice] (o : SOp) (W : Bool) : SAgree o (sopW W) := by
  cases o <;> cases W
  · exact sagree_rol32
  · exact sagree_rol64
  · exact sagree_ror32
  · exact sagree_ror64
  · exact sagree_rcl32
  · exact sagree_rcl64
  · exact sagree_rcr32
  · exact sagree_rcr64
  · exact sagree_shl32
  · exact sagree_shl64
  · exact sagree_shr32
  · exact sagree_shr64
  · exact sagree_sar32
  · exact sagree_sar64

/-- The group-2 memory forms of stage S4. -/
def S_rmwShift (i : Instr) : Prop :=
  ∃ (p : SOp × Bool), SopM p.1 (sopW p.2) i

theorem instrSim_rmwShift : InstrSimFor Enc.enc S_rmwShift :=
  instrSim_exists fun p =>
    instrSim_sopM p.1 (sopW p.2) (by cases p.2 <;> simp [sopW]) (sagree_all p.1 p.2)

end KrakenRefinement.Sim.Rmw
