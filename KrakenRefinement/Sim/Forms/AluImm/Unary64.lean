import KrakenRefinement.Sim.Forms.AluImm.AluRI64
import KrakenRefinement.Model.Forms.AluImm.Unary

/-!
# Stage C2 (B2 `AluImm`): `not r64` and `inc r64`

* `Not64`: `REX.W F7 /2` on any 64-bit register; no flag changes (`sim_gpr_rip`).
* `Inc64`: `REX.W FF /0` on any 64-bit register; the add-by-one flags with CF kept.
The encoder has a single form for each (`unaryOp`, register operand), three bytes.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Sim.AluImm

/-- `not r64`. -/
def Not64 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W64 (.not (.reg (.low d .W64)))

/-- `inc r64`. -/
def Inc64 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W64 (.inc (.reg (.low d .W64)))

/-- The encoder's bytes for a 64-bit unary group operation on a register. -/
theorem enc_unary64 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {i : Instr} (op8 op : UInt8) (dg : Nat) (hdg : dg < 8) {d : Reg64} {bs : List UInt8}
    (hop : ∀ L a h, Enc.encodeAt L a h i = Enc.unaryOp op8 op dg aw h (.reg (.low d .W64)) >>=
      Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    bs = [rexRB .rax d, op, Enc.modrm 3 dg (Enc.regNum d)] := by
  have hdg' : ¬ 8 ≤ dg := by omega
  simp only [Enc.encode, hop L a h, Enc.unaryOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode,
    Enc.regMod, Enc.opsz, Enc.lits] at he
  cases d <;>
  · simp [Enc.rex, Enc.regNum, hdg', Enc.firstFit, Enc.resolve, Enc.Piece.len] at he
    obtain ⟨-, rfl⟩ := he
    simp [rexB, Enc.regNum]

theorem enc_not64 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width} {d : Reg64}
    {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw .W64 (.not (.reg (.low d .W64)))) = some bs) :
    bs = [rexRB .rax d, 0xf7, Enc.modrm 3 2 (Enc.regNum d)] :=
  enc_unary64 0xf6 0xf7 2 (by omega) (fun _ _ _ => rfl) he

theorem enc_inc64 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width} {d : Reg64}
    {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw .W64 (.inc (.reg (.low d .W64)))) = some bs) :
    bs = [rexRB .rax d, 0xff, Enc.modrm 3 0 (Enc.regNum d)] :=
  enc_unary64 0xfe 0xff 0 (by omega) (fun _ _ _ => rfl) he

theorem unary64_decode (dg : Nat) (hdg : dg < 8) (d : Reg64) :
    0x48 ≤ (rexRB .rax d).toBitVec.toNat ∧ (rexRB .rax d).toBitVec.toNat ≤ 0x4F ∧
    _get_modr_m_mod (Enc.modrm 3 dg (Enc.regNum d)).toBitVec = 3#2 ∧
    _get_modr_m_reg (Enc.modrm 3 dg (Enc.regNum d)).toBitVec = BitVec.ofNat 3 dg ∧
    regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 dg (Enc.regNum d)).toBitVec)
      (rexRB .rax d).toBitVec 0#2) = d := by
  obtain ⟨dg, rfl⟩ : ∃ x : Fin 8, x.val = dg := ⟨⟨dg, hdg⟩, rfl⟩
  revert dg; cases d <;> decide

/-! ## Kraken side -/

section Kraken
variable [Host] (k : Nat) (aw : Width) (d : Reg64) (dat : MachineData) (P : MachineState → Prop)

theorem not_instrEffect :
    (instrEffect k (.regular aw .W64 (.not (.reg (.low d .W64)))) dat).All P ↔
    P ⟨{ dat with regs := dat.regs.set64 d (~~~dat.regs.get64 d) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64]
  exact Iff.rfl

theorem inc_instrEffect :
    (instrEffect k (.regular aw .W64 (.inc (.reg (.low d .W64)))) dat).All P ↔
    P ⟨{ dat with
          status := .from_result (dat.regs.get64 d + 1) {
            cf := dat.status.cf
            af := ((dat.regs.get64 d + 1).take 4).unsigned !=
              ((dat.regs.get64 d).take 4).unsigned + 1,
            of := (dat.regs.get64 d + 1).signed != (dat.regs.get64 d).signed + 1 }
          regs := dat.regs.set64 d (dat.regs.get64 d + 1) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64]
  exact Iff.rfl

end Kraken

/-- Writing CF over `updFlags`. -/
theorem update_cf_updFlags (f : BitVec 32) (c c' p a z s o : BitVec 1) :
    _update_rflagsbits_cf (updFlags f c p a z s o) c' = updFlags f c' p a z s o := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [updFlags, _update_rflagsbits_cf, _update_rflagsbits_pf, _update_rflagsbits_af,
    _update_rflagsbits_zf, _update_rflagsbits_sf, _update_rflagsbits_of, Sail.BitVec.updateSubrange,
    getLsbD_updateSubrange']
  by_cases h0 : i = 0
  · subst h0; simp
  · simp [h0]

/-- Kraken's `inc` status, in the model's `addFlags a 1` shape with CF from `c`. -/
theorem inc_status (x : BitVec 64) (c : Bool) :
    StatusFlags.from_result (x + 1) {
      cf := c
      af := ((x + 1).take 4).unsigned != (x.take 4).unsigned + 1,
      of := (x + 1).signed != x.signed + 1 } =
    ⟨c, bitCount ((x + 1#64).toNat % 256) % 2 == 0,
      (x + 1#64).toNat % 16 != x.toNat % 16 + (1#64).toNat % 16, x + 1#64 == 0, (x + 1#64).msb,
      (x + 1#64).toInt != x.toInt + (1#64).toInt⟩ := by
  rw [status_from_result]
  have e1 : (1#64) = (1 : BitVec 64) := rfl
  simp only [e1, BitVec.unsigned, BitVec.signed, BitVec.take, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero, StatusFlags.mk.injEq, true_and]
  rw [Bool.eq_iff_iff, show BitVec.toInt (1 : BitVec 64) = 1 from rfl]
  simp only [bne_iff_ne, ne_eq, Decidable.not_iff_not, and_true]
  rw [show (1 : BitVec 64).toNat % 16 = 1 from rfl]
  omega

/-! ## The two forms -/

theorem instrSim_not64 : InstrSimFor Enc.enc Not64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_not64 (h := hints k) (aw := aw) (d := d) (L := inferInstance)
    (a := Host.addrOf k) (n := Host.layout.instrSize k) hbs
  rw [not_instrEffect] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  obtain ⟨f, hf, -⟩ := hR.flags
  subst hbs'
  obtain ⟨hr1, hr2, hmod, hreg, hd⟩ := unary64_decode 2 (by omega) d
  have h0 := hbytes 0 (by simp); have h1 := hbytes 1 (by simp); have h2 := hbytes 2 (by simp)
  simp only [BitVec.add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at h0 h1 h2
  have hrun := not64_run hm hR.pc.1 (fun j hj => hcan j (by simp; omega)) h0 h1 h2 hr1 hr2 hmod
    hreg hf (by rw [hd]; exact hR.regs.1 d)
  rw [hd] at hrun
  exact sim_gpr_rip hR d hrun hQ rfl rfl rfl rfl rfl (by simp [← hlen, ← hpc]) hC.1

theorem instrSim_inc64 : InstrSimFor Enc.enc Inc64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_inc64 (h := hints k) (aw := aw) (d := d) (L := inferInstance)
    (a := Host.addrOf k) (n := Host.layout.instrSize k) hbs
  rw [inc_instrEffect] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  obtain ⟨f, hf, hf0, -⟩ := hR.flags
  subst hbs'
  obtain ⟨hr1, hr2, hmod, hreg, hd⟩ := unary64_decode 0 (by omega) d
  have h0 := hbytes 0 (by simp); have h1 := hbytes 1 (by simp); have h2 := hbytes 2 (by simp)
  simp only [BitVec.add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at h0 h1 h2
  have hrun := inc64_run hm hR.pc.1 (fun j hj => hcan j (by simp; omega)) h0 h1 h2 hr1 hr2 hmod
    hreg hf (by rw [hd]; exact hR.regs.1 d)
  rw [hd] at hrun
  generalize s.data.regs.get64 d = A at hrun hQ hC
  have hcf : _get_rflagsbits_cf f = bool_to_bits s.data.status.cf := by
    rw [_get_rflagsbits_cf, extractLsb_eq_ofBool, BitVec.getLsbD_eq_getElem (by omega), hf0]
    cases s.data.status.cf <;> rfl
  rw [incFlags, addOut_flags, addFlags_eq, hcf, update_cf_updFlags, rflagsMerge_updFlags] at hrun
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ _ hrun hQ rfl rfl (inc_status A _) rfl rfl
    (by simp [← hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.AluImm
