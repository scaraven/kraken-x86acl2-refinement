import KrakenRefinement.Sim.Forms.T4.Shxd16Start

/-!
# Stage T4 (round 3, `S_t4Shxd16`): `shld`/`shrd` on 16-bit registers

Four cells: `shld r16, r16, imm8`, `shld r16, r16, cl`, `shrd r16, r16, imm8`, `shrd r16, r16, cl`
(`ShxdI16 l`, `ShxdCL16 l`; `l` = `shld`), any registers, any address-size tag, any count
expression. Encodings `66 [REX] 0F A4|AC /r ib` and `66 [REX] 0F A5|AD /r`. Every masked count is
admitted, 17..31 included: there the model's result is an `undef_read` draw and its six status
flags are draws, which instantiate Kraken's `undefined` result and status (`shxd16_sim`).
Each `InstrSimFor` proof is the fetch, the start lemma (`Shxd16Start.lean`) and `shxd16_sim`.
`S_t4Shxd16` is the batch; it enters `S_ext` through `S_A`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Sim.Shift2 KrakenRefinement.Sim.Rot816

namespace KrakenRefinement.Sim.T4

/-- `shld` (`l`) / `shrd r16, r16, imm8`. -/
def ShxdI16 (l : Bool) (i : Instr) : Prop :=
  ∃ aw d r e, i = .regular aw .W16 (shxdOperation l (.reg (.low d .W16)) (.low r .W16) (.imm8 e))

/-- `shld` (`l`) / `shrd r16, r16, cl`. -/
def ShxdCL16 (l : Bool) (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W16 (shxdOperation l (.reg (.low d .W16)) (.low r .W16) .cl)

theorem instrSim_shxdI16 (l : Bool) : InstrSimFor Enc.enc (ShxdI16 l) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shxd16_imm_start l (k := k) (aw := aw) (d := d)
    (r := r) (e := e) hbs hlen hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d) (hR.regs.1 r) hf
  simp only [← get_low16] at hpre
  exact shxd16_sim l hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_shxdCL16 (l : Bool) : InstrSimFor Enc.enc (ShxdCL16 l) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shxd16_cl_start l (k := k) (aw := aw) (d := d)
    (r := r) hbs hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d) (hR.regs.1 r) (hR.regs.1 .rcx) hf
  simp only [← get_low16] at hpre
  exact shxd16_sim l hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

/-- The instructions of batch T4 `shld`/`shrd` at width 16 on registers. -/
def S_t4Shxd16 (i : Instr) : Prop :=
  ShxdI16 true i ∨ ShxdCL16 true i ∨ ShxdI16 false i ∨ ShxdCL16 false i

theorem instrSim_t4Shxd16 : InstrSimFor Enc.enc S_t4Shxd16 :=
  instrSim_or (instrSim_shxdI16 true) <| instrSim_or (instrSim_shxdCL16 true) <|
    instrSim_or (instrSim_shxdI16 false) (instrSim_shxdCL16 false)

end KrakenRefinement.Sim.T4
