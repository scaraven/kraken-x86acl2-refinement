import KrakenRefinement.Sim.Forms.NarrowMov.Cmov
import KrakenRefinement.Sim.Forms.NarrowMov.MovRI
import KrakenRefinement.Sim.Forms.NarrowMovx.Mem
import KrakenRefinement.Sim.Forms.NarrowMov.CmovMem
import KrakenRefinement.Sim.Forms.Bt.Forms16
import KrakenRefinement.Sim.Forms.NarrowMov.Lea16
import KrakenRefinement.Sim.Forms.NarrowMov.SetccMem
import KrakenRefinement.Sim.Forms.NarrowMov.Pop16
import KrakenRefinement.Sim.Forms.NarrowMov.Store8

/-!
# Stage T3 (`S_t3`): narrow and small forms of `mov`, `movzx`, `movsx`, `cmovcc`, `bt`, `lea`,
  `setcc`, `push` and `pop`

The cells of `doc/design/EXTEND-3.md` ("Stage T3 as landed") that T3 proves:
* `movzx r64, r8` (`Movzx8R64`), `movzx r64, r16` (`Movzx16R64`), `movzx r16, r8` (`Movzx8R16`) and
  `movsx r16, r8` (`Movsx8R16`), register sources, every register the encoder accepts;
* `mov r, r` at widths 8 and 16 (`NarrowMovRR`), both encodings (`88`/`89` and, under the `swap`
  hint, `8A`/`8B`), the high-byte registers included;
* `mov r, [b + ix + e]` at widths 8 and 16, address size 64 (`NarrowMovLoad`);
* `cmovcc r16, r16` (`Cmov16RR`), every condition;
* `mov r, imm` at widths 8 and 16 (`NarrowMovRI`), the high-byte registers included;
* `movzx r16, byte [m]` (`Movzx8M16`) and `movsx r16, byte [m]` (`Movsx8M16`), any operand at
  address size 64;
* `cmovcc r16, word [m]` (`Cmov16M`), every condition, any operand at address size 64;
* `bt r16, r16` (`Bt.BtRR16`) and `bt r16, imm8` (`Bt.BtRI16`);
* `lea r16, m` (`Lea16`), any operand at address size 64;
* `setcc byte [m]` (`SetccM`), every condition, any operand at address size 64;
* `push r16` (`Push16`) and `pop r16` (`Pop16`; `pop sp` is excluded by `¬ PopToRsp`);
* `mov byte [m], r8` from any byte register, `ah`..`bh` included (`MovStore8R`), any operand at
  address size 64.
`instrSim_t3` is the one-step simulation. The batch enters `S_ext` through `S_A`.
-/

namespace KrakenRefinement.Sim.T3

open NarrowMovx NarrowMov

/-- The instructions of batch T3. -/
def S_t3 (i : Instr) : Prop :=
  Movzx8R64 i ∨ Movzx16R64 i ∨ Movzx8R16 i ∨ Movsx8R16 i ∨
    NarrowMovRR .W8 i ∨ NarrowMovRR .W16 i ∨ NarrowMovLoad .W8 i ∨ NarrowMovLoad .W16 i ∨
    Cmov16RR i ∨ NarrowMovRI .W8 i ∨ NarrowMovRI .W16 i ∨ Movzx8M16 i ∨ Movsx8M16 i ∨
    Cmov16M i ∨ Bt.BtRR16 i ∨ Bt.BtRI16 i ∨ Lea16 i ∨ SetccM i ∨ Push16 i ∨ Pop16 i ∨ MovStore8R i

theorem instrSim_t3 : InstrSimFor Enc.enc S_t3 :=
  instrSim_or instrSim_movzx8R64 <| instrSim_or instrSim_movzx16R64 <|
    instrSim_or instrSim_movzx8R16 <| instrSim_or instrSim_movsx8R16 <|
    instrSim_or (instrSim_movRR (.inl rfl)) <| instrSim_or (instrSim_movRR (.inr rfl)) <|
    instrSim_or instrSim_movLoad8 <| instrSim_or instrSim_movLoad16 <|
    instrSim_or instrSim_cmov16RR <|
    instrSim_or (instrSim_movRI (.inl rfl)) <| instrSim_or (instrSim_movRI (.inr rfl)) <|
    instrSim_or instrSim_movzx8M16 <| instrSim_or instrSim_movsx8M16 <|
    instrSim_or instrSim_cmov16M <| instrSim_or Bt.instrSim_btRR16 <|
    instrSim_or Bt.instrSim_btRI16 <| instrSim_or instrSim_lea16 <|
    instrSim_or instrSim_setccM <| instrSim_or instrSim_push16 <|
    instrSim_or instrSim_pop16 instrSim_movStore8R

end KrakenRefinement.Sim.T3
