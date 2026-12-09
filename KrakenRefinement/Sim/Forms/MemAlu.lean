import KrakenRefinement.Sim.Forms.MemAlu.XorMR
import KrakenRefinement.Sim.Forms.MemAlu.XorRM
import KrakenRefinement.Sim.Forms.MemAlu.Lea
import KrakenRefinement.Model.Forms.MemAlu

/-!
# Stage C2, batch B3 `MemAlu`: 64-bit memory `xor` and 64-bit `lea`

`S_memAlu` is the disjunction of the batch's form predicates (`doc/evidence/stageC-plan.md`,
section 2, B3), each proved as `InstrSimFor Enc.enc` for every register, hint and value:
* `XorMR64`: `xor [b + e], r64` (`REX.W 31 /r`, `Sim/Forms/MemAlu/XorMR.lean`);
* `XorRM64`: `xor r64, m`, `m` base+disp or base+index (`REX.W 33 /r`, `XorRM.lean`);
* `Lea64`: `lea r64, m`, `m` base+disp or base+index (`REX.W 8d /r`, `Lea.lean`).
The Boolean mirror `memAluB` is in `MemAlu/Classify.lean`, its soundness in `MemAlu/Sound.lean`.
-/

namespace KrakenRefinement.Sim.MemAlu

def S_memAlu (i : Instr) : Prop := XorMR64 i ∨ XorRM64 i ∨ Lea64 i

theorem instrSim_memAlu : InstrSimFor Enc.enc S_memAlu :=
  instrSim_or instrSim_xorMR64 (instrSim_or instrSim_xorRM64 instrSim_lea64)

/-! ## Non-vacuity: each form has an encodable instance (census examples)

`xor [rsp - 120], rax` is `48 31 44 24 88`; `xor rdi, [rsi + r15*1 - 8]` is `4a 33 7c 3e f8`;
`lea rbp, [rsp + 32]` is `48 8d 6c 24 20`. -/

example : S_memAlu (.regular .W64 .W64 (.xor (.mem ⟨some (.reg .rsp), none, .int64 (-120)⟩)
      (.regOrMem (.reg (.low .rax .W64))))) ∧
    Enc.encode ⟨fun _ => some 0, fun _ => some 0⟩ 0x401000 5 {} (.regular .W64 .W64 (.xor
      (.mem ⟨some (.reg .rsp), none, .int64 (-120)⟩) (.regOrMem (.reg (.low .rax .W64))))) =
      some [0x48, 0x31, 0x44, 0x24, 0x88] :=
  ⟨.inl ⟨_, _, _, rfl⟩, by decide +kernel⟩

example : S_memAlu (.regular .W64 .W64 (.xor (.reg (.low .rdi .W64))
      (.regOrMem (.mem ⟨some (.reg .rsi), some ⟨.r15, .W8⟩, .int64 (-8)⟩)))) ∧
    Enc.encode ⟨fun _ => some 0, fun _ => some 0⟩ 0x401000 5 {} (.regular .W64 .W64 (.xor
      (.reg (.low .rdi .W64)) (.regOrMem (.mem ⟨some (.reg .rsi), some ⟨.r15, .W8⟩,
        .int64 (-8)⟩)))) = some [0x4a, 0x33, 0x7c, 0x3e, 0xf8] :=
  ⟨.inr (.inl (.inr ⟨_, _, _, _, _, rfl⟩)), by decide +kernel⟩

example :
    S_memAlu (.regular .W64 .W64 (.lea (.low .rbp .W64) ⟨some (.reg .rsp), none, .int64 32⟩)) ∧
    Enc.encode ⟨fun _ => some 0, fun _ => some 0⟩ 0x401000 5 {} (.regular .W64 .W64
      (.lea (.low .rbp .W64) ⟨some (.reg .rsp), none, .int64 32⟩)) =
      some [0x48, 0x8d, 0x6c, 0x24, 0x20] :=
  ⟨.inr (.inr (.inl ⟨_, _, _, rfl⟩)), by decide +kernel⟩

end KrakenRefinement.Sim.MemAlu
