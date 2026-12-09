import KrakenRefinement.Sim.Lib.Push
import KrakenRefinement.Sim.Forms.Jcc
import KrakenRefinement.Model.Lib.Setcc

/-!
# Layer (b), Stage C1 library use: `setcc r8` and the 8-bit register merge

`SetccR i`: `setcc` into a low-byte register (al..dil, r8b..r15b). The encoder emits
`0F 90+cc /0` (mod = 11) for al..bl, `40 0F 90+cc /0` for spl..dil (REX needed to name them)
and `41 0F 90+cc /0` for r8b..r15b. Kraken writes `cc.interp status` (0 or 1) into the low byte
with `replaceLow`; the model's `wr08` merges the byte with `changeSlice_bits` (`mergeLow8`).
Library pieces: `mergeLow8_eq` (the two merges agree), `write_rgfi_size1_run`,
`setcc_exec_run` (two-byte decode with ModRM), `setcc_cond_run` (reuses the pilot's
`jcc_cond_run` and `ccHolds_ccNum`). Model lemmas: `setcc_step_plain`, `setcc_step_rex`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

/-- The model's low-byte merge is Kraken's `replaceLow`. -/
theorem mergeLow8_eq (old : BitVec 64) (b : BitVec 8) : mergeLow8 old b = old.replaceLow b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold BitVec.replaceLow BitVec.drop
  rw [BitVec.getLsbD_setWidth, show (BitVec.extractLsb' 8 (64 - 8) old).append b =
    BitVec.extractLsb' 8 (64 - 8) old ++ b from rfl, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb']
  simp only [mergeLow8, changeSlice_bits, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  have e7 : (((0 : Nat) : Int) + ((8 : Nat) : Int) - 1).toNat = 7 := by decide
  rw [e7]
  by_cases h8 : i < 8
  · simp [h8, hi]
  · simp [h8, show 8 + (i - 8) = i by omega,
      show i - 8 < 64 - 8 by omega]

/-- `setcc r8` on a low-byte register (al..dil, r8b..r15b; not ah..bh). -/
def SetccR (i : Instr) : Prop := ∃ aw cc d, i = .regular aw .W8 (.setcc cc (.reg (.low d .W8)))

theorem setcc_instrEffect [Host] (k : Nat) (aw : Width) (cc : CondCode) (d : Reg64)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W8 (.setcc cc (.reg (.low d .W8)))) dat).All P ↔
    P ⟨{ dat with
          regs := dat.regs.set64 d
            ((dat.regs.get64 d).replaceLow (BitVec.ofNat 8 (cc.interp dat.status).toNat)) },
       Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

/-- The REX part of `setcc r8`: none for al..bl, `40` for spl..dil, `41` for r8b..r15b. -/
def setccRex (d : Reg64) : List UInt8 :=
  if 8 ≤ Enc.regNum d then [0x41] else if 4 ≤ Enc.regNum d then [0x40] else []

/-- The encoder's bytes for `setcc r8`. -/
theorem enc_setcc {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width} {cc : CondCode}
    {d : Reg64} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw .W8 (.setcc cc (.reg (.low d .W8)))) = some bs) :
    bs = setccRex d ++ [0x0F, UInt8.ofNat (0x90 + Enc.ccNum cc), Enc.modrm 3 0 (Enc.regNum d)] := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.rmMod, Enc.regMod, Enc.withModRM,
    Enc.digit, Enc.regCode, Enc.lits] at he
  cases d <;>
  · simp [Enc.rex, Enc.regNum, Enc.firstFit, Enc.resolve, Enc.Piece.len] at he
    obtain ⟨-, rfl⟩ := he
    simp [setccRex, Enc.regNum]

/-- Decode facts of the destination register, for every register. -/
theorem setcc_decode (d : Reg64) :
    _get_modr_m_mod (Enc.modrm 3 0 (Enc.regNum d)).toBitVec = 3#2 ∧
    (Enc.regNum d < 4 →
      (reg_index (_get_modr_m_r_m (Enc.modrm 3 0 (Enc.regNum d)).toBitVec) 0#8 0#2).toNat < 4 ∧
      regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 0 (Enc.regNum d)).toBitVec) 0#8 0#2) = d) ∧
    (4 ≤ Enc.regNum d → Enc.regNum d < 8 →
      regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 0 (Enc.regNum d)).toBitVec) 0x40#8 0#2) = d) ∧
    (8 ≤ Enc.regNum d →
      regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 0 (Enc.regNum d)).toBitVec) 0x41#8 0#2) = d) := by
  cases d <;> decide

theorem setcc_opcode (cc : CondCode) :
    0x90 ≤ (UInt8.ofNat (0x90 + Enc.ccNum cc)).toBitVec.toNat ∧
    (UInt8.ofNat (0x90 + Enc.ccNum cc)).toBitVec.toNat ≤ 0x9F ∧
    (UInt8.ofNat (0x90 + Enc.ccNum cc)).toBitVec.setWidth 4 = BitVec.ofNat 4 (Enc.ccNum cc) := by
  cases cc <;> decide

theorem byte_of_bool (c : Bool) : (if c then 1#8 else 0#8) = BitVec.ofNat 8 c.toNat := by
  cases c <;> rfl

theorem instrSim_setccR : InstrSimFor Enc.enc SetccR := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, cc, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hshape := enc_setcc hbs
  rw [setcc_instrEffect] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hpc' : s.pc.toBitVec = (Host.addrOf k).toBitVec := by rw [hpc]
  have hb' := bytes_getD hbytes
  obtain ⟨f, hf, -⟩ := hR.flags
  have hcond := ccHolds_ccNum cc hR.flags hf
  have hold : gprGet? σ.regs d = some (s.data.regs.get64 d) := hR.regs.1 d
  obtain ⟨o1, o2, o3⟩ := setcc_opcode cc
  obtain ⟨hmod, hlow, hmid, hhigh⟩ := setcc_decode d
  have hnext : s.pc.toBitVec + BitVec.ofNat 64 bs.length =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [toBitVec_add_ofNat, hpc', hlen]
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (gprSet σ.regs d (mergeLow8 (s.data.regs.get64 d)
          (if cc.interp s.data.status then 1#8 else 0#8))).insert .rip
          (s.pc.toBitVec + BitVec.ofNat 64 bs.length) } := by
    by_cases h8 : 8 ≤ Enc.regNum d
    · simp only [setccRex, h8, ↓reduceIte] at hshape
      have hl : bs.length = 4 := by rw [hshape]; rfl
      have h0 := hb' 0 (by omega)
      have h1 := hb' 1 (by omega)
      have h2 := hb' 2 (by omega)
      have h3 := hb' 3 (by omega)
      rw [hshape] at h0 h1 h2 h3
      have := setcc_step_rex hm hrip (fun j hj => hcan j (by omega)) (by simpa using h0)
        (by simpa using h1) (by simpa using h2) (by simpa using h3) (by decide) (by decide) o1 o2
        hmod (by rw [hhigh h8]; exact hold) hf
      rw [hhigh h8, o3, hcond] at this
      rw [hl]
      exact this
    · by_cases h4 : 4 ≤ Enc.regNum d
      · simp only [setccRex, h8, h4, ↓reduceIte] at hshape
        have hl : bs.length = 4 := by rw [hshape]; rfl
        have h0 := hb' 0 (by omega)
        have h1 := hb' 1 (by omega)
        have h2 := hb' 2 (by omega)
        have h3 := hb' 3 (by omega)
        rw [hshape] at h0 h1 h2 h3
        have := setcc_step_rex hm hrip (fun j hj => hcan j (by omega)) (by simpa using h0)
          (by simpa using h1) (by simpa using h2) (by simpa using h3) (by decide) (by decide) o1
          o2 hmod (by rw [hmid h4 (by omega)]; exact hold) hf
        rw [hmid h4 (by omega), o3, hcond] at this
        rw [hl]
        exact this
      · simp only [setccRex, h8, h4, ↓reduceIte, List.nil_append] at hshape
        have hl : bs.length = 3 := by rw [hshape]; rfl
        have h0 := hb' 0 (by omega)
        have h1 := hb' 1 (by omega)
        have h2 := hb' 2 (by omega)
        rw [hshape] at h0 h1 h2
        obtain ⟨hlt, hix⟩ := hlow (by omega)
        have := setcc_step_plain hm hrip (fun j hj => hcan j (by omega)) (by simpa using h0)
          (by simpa using h1) (by simpa using h2) o1 o2 hmod hlt (by rw [hix]; exact hold) hf
        rw [hix, o3, hcond] at this
        rw [hl]
        exact this
  rw [hnext, mergeLow8_eq, byte_of_bool] at hrun
  exact sim_gpr_rip hR d hrun hQ rfl rfl rfl rfl rfl rfl hC.1

end KrakenRefinement.Sim
