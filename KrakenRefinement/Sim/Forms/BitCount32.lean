import KrakenRefinement.Sim.Forms.BitCount32.Forms

/-!
# Stage T5 (pass 3): the batch `S_bitCountAny32` (bit counts with a memory source at address
size 32)

`tzcnt`, `lzcnt`, `popcnt` and `bsr` at 64, 32 and 16 bits with a memory source at address size
32 (`Instr.regular .W32 w`, the `67` prefix), any operand but a `rip` base (a base register with
an optional index, absolute `[disp32]`, index-only `[x*s + disp32]`): the twelve predicates of
`Sim/Forms/BitCount32/Forms.lean`. `instrSim_bitCountAny32` is the one-step simulation; the
batch enters `S_ext` through `S_A` (`KR/Ext/Set.lean`).
-/

namespace KrakenRefinement.Sim.BitCount32

/-- The bit counts at 64, 32 and 16 bits with a memory source at address size 32, any operand
but `rip`. -/
def S_bitCountAny32 (i : Instr) : Prop :=
  TzcntRM64Any32 i ∨
    LzcntRM64Any32 i ∨
    PopcntRM64Any32 i ∨
    BsrRM64Any32 i ∨
    TzcntRM32Any32 i ∨
    LzcntRM32Any32 i ∨
    PopcntRM32Any32 i ∨
    BsrRM32Any32 i ∨
    TzcntRM16Any32 i ∨
    LzcntRM16Any32 i ∨
    PopcntRM16Any32 i ∨
    BsrRM16Any32 i

theorem instrSim_bitCountAny32 : InstrSimFor Enc.enc S_bitCountAny32 :=
  instrSim_or instrSim_tzcntRM64Any32
  (instrSim_or instrSim_lzcntRM64Any32
  (instrSim_or instrSim_popcntRM64Any32
  (instrSim_or instrSim_bsrRM64Any32
  (instrSim_or instrSim_tzcntRM32Any32
  (instrSim_or instrSim_lzcntRM32Any32
  (instrSim_or instrSim_popcntRM32Any32
  (instrSim_or instrSim_bsrRM32Any32
  (instrSim_or instrSim_tzcntRM16Any32
  (instrSim_or instrSim_lzcntRM16Any32
  (instrSim_or instrSim_popcntRM16Any32
    (instrSim_bsrRM16Any32)))))))))))

end KrakenRefinement.Sim.BitCount32
