import KrakenRefinement.Sim.Forms.NarrowMem.MovStore
import KrakenRefinement.Sim.Forms.NarrowMem.MovMI
import KrakenRefinement.Sim.Forms.NarrowMem.Movzx
import KrakenRefinement.Sim.Forms.NarrowMem.AluMI8
import KrakenRefinement.Sim.Forms.NarrowMem.Lea32
import KrakenRefinement.Model.Forms.NarrowMem

/-!
# Stage C2, batch B4 `NarrowMem`: 8/16-bit memory, `mov m, imm`, `movzx`, 8-bit memory ALU, `lea r32`

`S_narrowMem` is the disjunction of the batch's form predicates (`doc/evidence/stageC-plan.md`,
section 2, B4), each proved as `InstrSimFor Enc.enc` for every register, hint and value; `m` is
`[b + e]` or `[b + x*s + e]` (address size 64) where the plan allows both:
* `MovStore8`, `MovStore16`: `mov m, r8` / `mov m, r16` (`MovStore.lean`);
* `MovMI64`, `MovMI16`, `MovMI8`: `mov [b + e], imm` (`MovMI.lean`);
* `Movzx8R`, `Movzx16R`, `Movzx8M`, `Movzx16M`, `Movzx8H`: `movzx r32, r/m8` / `r/m16`
  (`Movzx.lean`; `Movzx8R` is a low-byte source, `Movzx8H` an `ah`..`bh` source);
* `XorMI8`, `CmpMI8`: `xor m, imm8` / `cmp m, imm8` at 8 bits (`AluMI8.lean`);
* `Lea32`: `lea r32, m` (`Lea32.lean`).
The Boolean mirror `narrowMemB` is in `NarrowMem/Classify.lean`, its soundness in
`NarrowMem/Sound.lean`.
-/

namespace KrakenRefinement.Sim.NarrowMem

def S_narrowMem (i : Instr) : Prop :=
  MovStore8 i ∨ MovStore16 i ∨ MovMI64 i ∨ MovMI16 i ∨ MovMI8 i ∨ Movzx8R i ∨ Movzx16R i ∨
    Movzx8M i ∨ Movzx16M i ∨ XorMI8 i ∨ CmpMI8 i ∨ Lea32 i ∨ Movzx8H i

theorem instrSim_narrowMem : InstrSimFor Enc.enc S_narrowMem :=
  instrSim_or instrSim_movStore8 (instrSim_or instrSim_movStore16 (instrSim_or instrSim_movMI64
    (instrSim_or instrSim_movMI16 (instrSim_or instrSim_movMI8 (instrSim_or instrSim_movzx8R
      (instrSim_or instrSim_movzx16R (instrSim_or instrSim_movzx8M (instrSim_or instrSim_movzx16M
        (instrSim_or instrSim_xorMI8 (instrSim_or instrSim_cmpMI8 (instrSim_or instrSim_lea32
          instrSim_movzx8H)))))))))))

/-! ## Non-vacuity: encodable census instances

`cmpb $1, 112(%rsp)` is `80 7c 24 70 01`; `movzbl (%rsi,%rcx,1), %edi` is `0f b6 3c 0e`;
`movw %ax, 8(%rdi)` is `66 89 47 08`. The two forms with no census instance also have encodable
instances: `movzbl %ah, %eax` is `0f b6 c4`; `movzwl %r10w, %r9d` is `45 0f b7 ca`. -/

example : S_narrowMem (.regular .W64 .W8 (.cmp (.mem ⟨some (.reg .rsp), none, .int64 112⟩)
      (.imm (.int64 1)))) ∧
    Enc.encode ⟨fun _ => some 0, fun _ => some 0⟩ 0x401000 5 {} (.regular .W64 .W8
      (.cmp (.mem ⟨some (.reg .rsp), none, .int64 112⟩) (.imm (.int64 1)))) =
      some [0x80, 0x7c, 0x24, 0x70, 0x01] :=
  ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩)))))))))),
    by decide +kernel⟩

example : S_narrowMem (.regular .W64 .W32 (.movzx (.reg (.low .rdi .W32))
      (.mem ⟨some (.reg .rsi), some ⟨.rcx, .W8⟩, .int64 0⟩ : RegOrMem .W8))) ∧
    Enc.encode ⟨fun _ => some 0, fun _ => some 0⟩ 0x401000 4 {} (.regular .W64 .W32 (.movzx
      (.reg (.low .rdi .W32)) (.mem ⟨some (.reg .rsi), some ⟨.rcx, .W8⟩, .int64 0⟩ :
        RegOrMem .W8))) = some [0x0f, 0xb6, 0x3c, 0x0e] :=
  ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩))))))), by decide +kernel⟩

example : S_narrowMem (.regular .W64 .W16 (.mov (.mem ⟨some (.reg .rdi), none, .int64 8⟩)
      (.regOrMem (.reg (.low .rax .W16))))) ∧
    Enc.encode ⟨fun _ => some 0, fun _ => some 0⟩ 0x401000 4 {} (.regular .W64 .W16
      (.mov (.mem ⟨some (.reg .rdi), none, .int64 8⟩) (.regOrMem (.reg (.low .rax .W16))))) =
      some [0x66, 0x89, 0x47, 0x08] :=
  ⟨.inr (.inl ⟨_, _, _, _, rfl⟩), by decide +kernel⟩

example : S_narrowMem (.regular .W64 .W32 (.movzx (.reg (.low .rax .W32)) (.reg .ah : RegOrMem .W8))) ∧
    Enc.encode ⟨fun _ => some 0, fun _ => some 0⟩ 0x401000 3 {} (.regular .W64 .W32
      (.movzx (.reg (.low .rax .W32)) (.reg .ah : RegOrMem .W8))) = some [0x0f, 0xb6, 0xc4] :=
  ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    ⟨_, _, .inl rfl, rfl⟩))))))))))), by decide +kernel⟩

example : S_narrowMem (.regular .W64 .W32 (.movzx (.reg (.low .r9 .W32))
      (.reg (.low .r10 .W16) : RegOrMem .W16))) ∧
    Enc.encode ⟨fun _ => some 0, fun _ => some 0⟩ 0x401000 4 {} (.regular .W64 .W32 (.movzx
      (.reg (.low .r9 .W32)) (.reg (.low .r10 .W16) : RegOrMem .W16))) =
      some [0x45, 0x0f, 0xb7, 0xca] :=
  ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩)))))), by decide +kernel⟩

end KrakenRefinement.Sim.NarrowMem
