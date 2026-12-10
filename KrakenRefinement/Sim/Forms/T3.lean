import KrakenRefinement.Sim.Forms.NarrowMov.Cmov
import KrakenRefinement.Sim.Forms.NarrowMov.MovRI

/-!
# Stage T3 (`S_t3`): narrow and small register forms of `mov`, `movzx` and `movsx`

The cells of `doc/design/EXTEND-3.md` ("Stage T3 as landed") that T3 proves:
* `movzx r64, r8` (`Movzx8R64`), `movzx r64, r16` (`Movzx16R64`), `movzx r16, r8` (`Movzx8R16`) and
  `movsx r16, r8` (`Movsx8R16`), register sources, every register the encoder accepts;
* `mov r, r` at widths 8 and 16 (`NarrowMovRR`), both encodings (`88`/`89` and, under the `swap`
  hint, `8A`/`8B`), the high-byte registers included;
* `mov r, [b + ix + e]` at widths 8 and 16, address size 64 (`NarrowMovLoad`);
* `cmovcc r16, r16` (`Cmov16RR`), every condition;
* `mov r, imm` at widths 8 and 16 (`NarrowMovRI`), the high-byte registers included.
`instrSim_t3` is the one-step simulation. The batch enters `S_ext` through `S_A`.
-/

namespace KrakenRefinement.Sim.T3

open NarrowMovx NarrowMov

/-- The instructions of batch T3. -/
def S_t3 (i : Instr) : Prop :=
  Movzx8R64 i ∨ Movzx16R64 i ∨ Movzx8R16 i ∨ Movsx8R16 i ∨
    NarrowMovRR .W8 i ∨ NarrowMovRR .W16 i ∨ NarrowMovLoad .W8 i ∨ NarrowMovLoad .W16 i ∨
    Cmov16RR i ∨ NarrowMovRI .W8 i ∨ NarrowMovRI .W16 i

theorem instrSim_t3 : InstrSimFor Enc.enc S_t3 :=
  instrSim_or instrSim_movzx8R64 <| instrSim_or instrSim_movzx16R64 <|
    instrSim_or instrSim_movzx8R16 <| instrSim_or instrSim_movsx8R16 <|
    instrSim_or (instrSim_movRR (.inl rfl)) <| instrSim_or (instrSim_movRR (.inr rfl)) <|
    instrSim_or instrSim_movLoad8 <| instrSim_or instrSim_movLoad16 <|
    instrSim_or instrSim_cmov16RR <|
    instrSim_or (instrSim_movRI (.inl rfl)) (instrSim_movRI (.inr rfl))

end KrakenRefinement.Sim.T3
