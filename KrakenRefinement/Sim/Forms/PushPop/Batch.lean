import KrakenRefinement.Sim.Forms.PushPop.PushI
import KrakenRefinement.Sim.Forms.PushPop.PopM

/-!
# Stage P1 (`S_p1`): `push imm`, `push [m]` and `pop [m]` at widths 64 and 16

The cells of `doc/design/EXTEND-4.md` ("Stage P1 as landed"):
* `push imm` at width 64 (`PushI64`, encodings `6A ib` and `68 id`, the immediate sign-extended
  to 64 bits) and at width 16 (`PushI16`, `66 6A ib` and `66 68 iw`), any address size;
* `push [m]` at width 64 (`PushM64Any`, `FF /6`) and 16 (`PushM16Any`, `66 FF /6`), any operand
  at address size 64; the operand is read before `rsp` moves;
* `pop [m]` at width 64 (`PopM64Any`, `8F /0`) and 16 (`PopM16Any`, `66 8F /0`), any operand at
  address size 64; the address is computed after `rsp` moves (SDM POP), on both sides.
`instrSim_p1` is the one-step simulation. The batch enters `S_ext` through `S_A`.
-/

namespace KrakenRefinement.Sim.PushPop

/-- The instructions of batch P1. -/
def S_p1 (i : Instr) : Prop :=
  PushI64 i ∨ PushI16 i ∨ PushM64Any i ∨ PushM16Any i ∨ PopM64Any i ∨ PopM16Any i

theorem instrSim_p1 : InstrSimFor Enc.enc S_p1 :=
  instrSim_or instrSim_pushI64 <| instrSim_or instrSim_pushI16 <|
    instrSim_or instrSim_pushM64Any <| instrSim_or instrSim_pushM16Any <|
    instrSim_or instrSim_popM64Any instrSim_popM16Any

end KrakenRefinement.Sim.PushPop
