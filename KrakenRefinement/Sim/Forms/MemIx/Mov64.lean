import KrakenRefinement.Sim.Forms.MovIdx

/-!
# Stage S2 (`MemIx`): `mov r64, [b + ix + e]` and `mov [b + ix + e], r64` as one predicate each

`MovLoad64Ix`/`MovStore64Ix` take `ix : Option AddrIndex`, as the other `MemIx` forms do. They add
no new instruction: `ix = none` is `MovLoad`/`MovStore` and `ix = some ⟨x, s⟩` is
`MovLoadIdx`/`MovStoreIdx` (all four in `S_xmss`), and the proofs are those
(`instrSim_mono`). `xor r64, m` and `lea r64, m` already have such a predicate (`XorRM64`,
`Lea64`, `Sim/Forms/MemAlu/`).
-/

namespace KrakenRefinement.Sim.MemIx

def MovLoad64Ix (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W64 .W64 (.mov (.reg (.low d .W64))
    (.regOrMem (.mem ⟨some (.reg b), ix, e⟩)))

def MovStore64Ix (i : Instr) : Prop :=
  ∃ r b ix e, i = .regular .W64 .W64 (.mov (.mem ⟨some (.reg b), ix, e⟩)
    (.regOrMem (.reg (.low r .W64))))

theorem instrSim_movLoad64Ix : InstrSimFor Enc.enc MovLoad64Ix :=
  instrSim_mono (fun _ ⟨d, b, ix, e, h⟩ => match ix with
      | none => .inl ⟨d, b, e, h⟩
      | some ⟨x, s⟩ => .inr ⟨d, b, x, s, e, h⟩)
    (instrSim_or instrSim_movLoad instrSim_movLoadIdx)

theorem instrSim_movStore64Ix : InstrSimFor Enc.enc MovStore64Ix :=
  instrSim_mono (fun _ ⟨r, b, ix, e, h⟩ => match ix with
      | none => .inl ⟨r, b, e, h⟩
      | some ⟨x, s⟩ => .inr ⟨r, b, x, s, e, h⟩)
    (instrSim_or instrSim_movStore instrSim_movStoreIdx)

end KrakenRefinement.Sim.MemIx
