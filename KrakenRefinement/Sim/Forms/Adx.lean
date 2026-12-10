import KrakenRefinement.Sim.Forms.Adx.Mem

/-!
# Stage P5 (round 4): the batch `S_adx` (`adcx`, `adox`)

`adcx` and `adox` at 64 and 32 bits, with a register source (any address-size tag: the operand
bytes carry none) and with any address-size-64 memory source: the eight predicates of
`Sim/Forms/Adx/{Reg,Mem}.lean`. The model executes them since stage U1 (three-byte map
`0F 38 F6`, `x86_adcx_adox`); they need the ADX CPU feature (`Features/Defs.lean`). The batch
enters `S_ext` through `S_A` (`KR/Ext/Set.lean`).
-/

namespace KrakenRefinement.Sim.Adx

/-- `adcx`/`adox` at 64 and 32 bits, register or address-size-64 memory source. -/
def S_adx (i : Instr) : Prop :=
  AdcxRR64 i ∨
    AdcxRR32 i ∨
    AdoxRR64 i ∨
    AdoxRR32 i ∨
    AdcxRM64Any i ∨
    AdcxRM32Any i ∨
    AdoxRM64Any i ∨
    AdoxRM32Any i

theorem instrSim_adx : InstrSimFor Enc.enc S_adx :=
  instrSim_or instrSim_adcxRR64
  (instrSim_or instrSim_adcxRR32
  (instrSim_or instrSim_adoxRR64
  (instrSim_or instrSim_adoxRR32
  (instrSim_or instrSim_adcxRM64Any
  (instrSim_or instrSim_adcxRM32Any
  (instrSim_or instrSim_adoxRM64Any
    instrSim_adoxRM32Any))))))

end KrakenRefinement.Sim.Adx
