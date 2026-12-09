import KrakenRefinement.Sim.Forms.BitCount.Forms
import KrakenRefinement.Sim.Forms.Narrow.Kraken

/-!
# Stage S1 (`BitCount`): `tzcnt`, `lzcnt`, `popcnt`, `bsr` with 16-bit register operands

`66 F3 [REX] 0F BC|BD|B8 /r` (`tzcnt`, `lzcnt`, `popcnt`) and `66 [REX] 0F BD /r` (`bsr`), the
destination in ModRM `reg` and the source register in `rm` (mod = 11), no REX.W, every
destination and source register and every address-size tag.

Kraken writes the 16-bit result into the low word of the destination and keeps bits 16..63
(`Reg64s.set` of a `.W16` register, `nmerge_low16`); the model's operand-size-2 write
`write_rgfi_size` does the same (`mergeLow16`). Flags as in the 32/64-bit forms
(`Sim/Forms/BitCount/Forms.lean`), computed on the 16-bit source; `bsr` with a zero 16-bit source
leaves the destination unchanged in both (and on this machine's CPU, `test/hw/s1`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Sse
open KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.NopAlign
open KrakenRefinement.Model.BitCount
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse

namespace KrakenRefinement.Sim.BitCount

/-- The prefix vector after the scan of `pre` (`66`, or `66 F3`) and an optional REX byte. -/
def pfPre16 : List UInt8 → BitVec 4 → BitVec 52
  | [0x66] => pf66 0x0F#8
  | _ => pf66F3 0x0F#8

variable [SailChoice] in
/-- The decode of `pre [REX] 0F op ModRM` (register `rm`) for `pre` = `66` or `66 F3`, up to
`two_byte_opcode_execute` with the prefix vector `pfPre16 pre pn`. -/
theorem decode_pre16 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {pre rx : List UInt8} {op mb : UInt8} {bs : List UInt8}
    (hpre : pre = [0x66] ∨ pre = [0x66, 0xF3])
    (hrx : rx = [] ∨ ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F)
    (hbs : bs = pre ++ rx ++ [0x0F, op, mb])
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j))
    (hmod : _get_modr_m_mod mb.toBitVec = 3#2) (mp : BitVec 8)
    (hok : ∀ n, compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op.toBitVec
      (pfPre16 pre n) = mp ∧ two_byte_opcode_modr_m_p .Mode_64bit mp op.toBitVec = true)
    (hcr : (op.toBitVec == 32#8 || (op.toBitVec == 33#8 || (op.toBitVec == 34#8 ||
      op.toBitVec == 35#8))) = false) :
    ∃ pn, (x86_fetch_decode_execute ()).run σ =
        (two_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 bs.length).setWidth 48) (pfPre16 pre pn) mp (rxv rx)
          op.toBitVec mb.toBitVec 0#8).run σ := by
  subst hbs
  have hb' : ∀ j (hj : j < (pre ++ rx ++ [0x0F, op, mb]).length) (v : UInt8),
      (pre ++ rx ++ [(0x0F : UInt8), op, mb])[j] = v →
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some v.toBitVec := fun j hj v hv => by
    rw [hb j hj, hv]
  have hlen : (pre ++ rx ++ [(0x0F : UInt8), op, mb]).length = pre.length + rx.length + 3 := by
    simp; omega
  have h0 : ∀ (hj : 0 < (pre ++ rx ++ [0x0F, op, mb]).length) (v : UInt8),
      (pre ++ rx ++ [(0x0F : UInt8), op, mb])[0] = v →
      σ.mem[memKey pc]? = some v.toBitVec := fun hj v hv => by simpa using hb' 0 hj v hv
  rw [hlen] at hc ⊢
  have hpl : pre.length ≤ 2 := by rcases hpre with rfl | rfl <;> simp
  have hrl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  have dec := fun (pf : BitVec 52) (rex : BitVec 8) (p : Nat) (hp : p = pre.length + rx.length)
      (hpre' : (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ = .ok (pf, rex) σ)
      (hnum : _get_prefixes_num pf = BitVec.ofNat 4 p) (hnxt : _get_prefixes_nxt pf = 0x0F#8)
      (hadr : _get_prefixes_adr pf = 0#8)
      (hmp : compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op.toBitVec pf = mp) =>
    hmp ▸ sse_decode_rr h hrip p (by omega) (fun k hk => hc k (by omega)) hpre' hnum hnxt hadr
      (hb' (p + 1) (by simp; omega) op (by
        subst hp; rw [List.getElem_append_right (by simp)]; simp))
      (hb' (p + 2) (by simp; omega) mb (by
        subst hp; rw [List.getElem_append_right (by simp)]; simp))
      (hmp ▸ (hok 0).2) hcr hmod
  rcases hpre with rfl | rfl <;> rcases hrx with rfl | ⟨y, rfl, hy1, hy2⟩
  · have hp := pre1_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (h0 (by simp) 0x66 rfl) (hb' 1 (by simp) 0x0F rfl) (by decide) (by decide)
    exact ⟨1#4, dec _ _ 1 rfl hp (pf66_num _ _) (pf66_nxt _ _) (pf66_adr _ _) (hok 1#4).1⟩
  · have hp := pre_66_rex_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (h0 (by simp) 0x66 rfl) (hb' 1 (by simp) y rfl) (hb' 2 (by simp) 0x0F rfl) hy1 hy2
      (by decide) (by decide)
    exact ⟨2#4, dec _ _ 2 rfl hp (pf66_num _ _) (pf66_nxt _ _) (pf66_adr _ _) (hok 2#4).1⟩
  · have hp := pre_66_F3_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (h0 (by simp) 0x66 rfl) (hb' 1 (by simp) 0xF3 rfl) (hb' 2 (by simp) 0x0F rfl)
      (by decide) (by decide)
    exact ⟨2#4, dec _ _ 2 rfl hp (pf66F3_num _ _) (pf66F3_nxt _ _) (pf66F3_adr _ _) (hok 2#4).1⟩
  · have hp := pre_66_F3_rex_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (h0 (by simp) 0x66 rfl) (hb' 1 (by simp) 0xF3 rfl) (hb' 2 (by simp) y rfl)
      (hb' 3 (by simp) 0x0F rfl) hy1 hy2 (by decide) (by decide)
    exact ⟨3#4, dec _ _ 3 rfl hp (pf66F3_num _ _) (pf66F3_nxt _ _) (pf66F3_adr _ _) (hok 3#4).1⟩

theorem pfPre16_fields (pre : List UInt8) (hpre : pre = [0x66] ∨ pre = [0x66, 0xF3])
    (n : BitVec 4) :
    _get_prefixes_seg (pfPre16 pre n) = 0 ∧ _get_prefixes_adr (pfPre16 pre n) = 0 ∧
      _get_prefixes_opr (pfPre16 pre n) = 0x66#8 ∧ _get_prefixes_lck (pfPre16 pre n) = 0 := by
  rcases hpre with rfl | rfl
  · exact ⟨pf66_seg _ _, pf66_adr _ _, pf66_opr _ _, pf66_lck _ _⟩
  · exact ⟨pf66F3_seg _ _, pf66F3_adr _ _, pf66F3_opr _ _, pf66F3_lck _ _⟩

/-! ## Kraken -/

/-- Kraken's write of a 16-bit register: the low word of its base register. -/
theorem set_low16 (m : Reg64s) (d : Reg64) (v : BitVec 16) :
    m.set (.low d .W16) v = m.set64 d (Narrow.mergeLow16 (m.get64 d) v) := by
  rw [Narrow.set_narrow (Or.inr rfl), Narrow.nmerge_low16]; rfl

section Kraken
variable [Host] (k : Nat) (aw : Width) (d r : Reg64) (dat : MachineData) (P : MachineState → Prop)

theorem tzcnt16_instrEffect :
    (instrEffect k (.regular aw .W16 (.tzcnt (.low d .W16) (.reg (.low r .W16)))) dat).All P ↔
    ∀ st : StatusFlags, P ⟨{ dat with
        regs := dat.regs.set64 d (Narrow.mergeLow16 (dat.regs.get64 d)
          ((dat.regs.get64 r).setWidth 16).ctz)
        status := { st with
          cf := (dat.regs.get64 r).setWidth 16 == 0
          zf := ((dat.regs.get64 r).setWidth 16).ctz == 0 } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← set_low16, ← Narrow.get_low16]
  exact Iff.rfl

theorem lzcnt16_instrEffect :
    (instrEffect k (.regular aw .W16 (.lzcnt (.low d .W16) (.reg (.low r .W16)))) dat).All P ↔
    ∀ st : StatusFlags, P ⟨{ dat with
        regs := dat.regs.set64 d (Narrow.mergeLow16 (dat.regs.get64 d)
          ((dat.regs.get64 r).setWidth 16).clz)
        status := { st with
          cf := (dat.regs.get64 r).setWidth 16 == 0
          zf := ((dat.regs.get64 r).setWidth 16).clz == 0 } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← set_low16, ← Narrow.get_low16]
  exact Iff.rfl

theorem popcnt16_instrEffect :
    (instrEffect k (.regular aw .W16 (.popcnt (.low d .W16) (.reg (.low r .W16)))) dat).All P ↔
    P ⟨{ dat with
        regs := dat.regs.set64 d (Narrow.mergeLow16 (dat.regs.get64 d)
          ((dat.regs.get64 r).setWidth 16).cpop)
        status := ⟨false, false, false, (dat.regs.get64 r).setWidth 16 == 0, false, false⟩ },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← set_low16, ← Narrow.get_low16]
  exact Iff.rfl

theorem bsr16_instrEffect :
    (instrEffect k (.regular aw .W16 (.bsr (.low d .W16) (.reg (.low r .W16)))) dat).All P ↔
    ∀ st : StatusFlags, P ⟨{ (if (dat.regs.get64 r).setWidth 16 == 0 then dat else { dat with
          regs := dat.regs.set64 d (Narrow.mergeLow16 (dat.regs.get64 d)
            (BitVec.ofNat 16 (16 - 1) - ((dat.regs.get64 r).setWidth 16).clz)) }) with
        status := { st with zf := (dat.regs.get64 r).setWidth 16 == 0 } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← set_low16, ← Narrow.get_low16]
  exact Iff.rfl

end Kraken

/-! ## Values -/

theorem zext16_beq_zero (y : BitVec 16) : (y.setWidth 64 == 0) = (y == 0) := by
  rw [← beq_zero_toNat, ← beq_zero_toNat y]
  have : y.toNat < 2 ^ 64 := by have := y.isLt; omega
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt this]

theorem toNat_zext16 (a : BitVec 64) :
    ((a.setWidth 16).setWidth 64).toNat = (a.setWidth 16).toNat := by
  simp [BitVec.toNat_setWidth]; omega

theorem ofNat_toNat16 (y : BitVec 16) : (BitVec.ofNat 64 y.toNat).setWidth 16 = y := by
  apply BitVec.eq_of_toNat_eq
  have := y.isLt
  simp

/-! ## The forms -/

set_option hygiene false in
/-- `bc_sim_pre` (`Forms.lean`) for the 16-bit forms: `pre` is `66` or `66 F3`; in addition
`hdst`, the model's destination register holds Kraken's `d`. -/
local macro "bc16_sim_pre" pre:term:max hpre:term:max mp:term:max opc:term:max eff:ident :
    tactic => `(tactic| (
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨rx, hrex, hbs'⟩ := enc_rr (pre := $pre) (W := false) (opc := [0x0f, $opc])
    (rc := Enc.regCode (.low d .W16)) (r := Reg.low r .W16)
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.bitCountOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change bs = $pre ++ rx ++ [0x0f, $opc] ++ [Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)] at hbs'
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, -, hB, -, hrx⟩ := rex_rxv hrex
  rw [$eff:ident, ← hlen] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hmd3, hreg, hrm⟩ := modrm_fields_any 3 (Enc.regNum d) (Enc.regNum r) (by decide)
  obtain ⟨pn, hfde⟩ := decode_pre16 (op := $opc)
    (mb := Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)) hm hrip $hpre hrx
    (by rw [hbs']; simp) hbytes hcan (by rw [hmd3]) $mp (fun n => by revert n; decide)
    (by decide)
  obtain ⟨hs0, ha0, ho0, hl0⟩ := pfPre16_fields $pre $hpre pn
  have hbi := regIdx_bit (k := 0#2) r hB
  have hri := regIdx_bit (k := 2#2) d hRb
  have hLen : bs.length ≤ 15 := by rw [hbs']; simp; omega
  have hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m
      (Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)).toBitVec) (rxv rx) 0#2)) =
      some (s.data.regs.get64 r) := by
    rw [hrm, hbi.1]; exact hR.regs.1 r
  have hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg
      (Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)).toBitVec) (rxv rx) 2#2)) =
      some (s.data.regs.get64 d) := by
    rw [hreg, hri.1]; exact hR.regs.1 d))

/-- `tzcnt r16, r16`. -/
def TzcntRR16 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W16 (.tzcnt (.low d .W16) (.reg (.low r .W16)))

theorem instrSim_tzcntRR16 : InstrSimFor Enc.enc TzcntRR16 := by
  bc16_sim_pre [0x66, 0xf3] (Or.inr rfl) 0xF3#8 0xbc tzcnt16_instrEffect
  obtain ⟨p, ac, sg, o, cs, hexec⟩ := tzcnt16_exec_run (sib := 0#8) hm bs.length hLen hcan hs0
    ha0 ho0 hW hmd3 hf hsrc hdst
  have hrun := hfde.trans ((dispatch_BC_F3 hl0 σ).trans hexec)
  rw [hreg, hri.1, toNat_zext16, ← toNat_ctz, ofNat_toNat16, zext16_beq_zero, beq_zero_toNat,
    zcFlags_eq, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD ac,
    ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o] at hrun
  obtain ⟨hQ, hC⟩ := hstep ⟨false, p.getLsbD 0, ac.getLsbD 0, false, sg.getLsbD 0, o.getLsbD 0⟩
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

/-- `lzcnt r16, r16`. -/
def LzcntRR16 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W16 (.lzcnt (.low d .W16) (.reg (.low r .W16)))

theorem instrSim_lzcntRR16 : InstrSimFor Enc.enc LzcntRR16 := by
  bc16_sim_pre [0x66, 0xf3] (Or.inr rfl) 0xF3#8 0xbd lzcnt16_instrEffect
  obtain ⟨p, ac, sg, o, cs, hexec⟩ := lzcnt16_exec_run (sib := 0#8) hm bs.length hLen hcan hs0
    ha0 ho0 hW hmd3 hf hsrc hdst
  have hrun := hfde.trans ((dispatch_BD_F3 hl0 σ).trans hexec)
  rw [hreg, hri.1, toNat_zext16, ← toNat_clz, ofNat_toNat16, zext16_beq_zero, beq_zero_toNat,
    zcFlags_eq, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD ac,
    ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o] at hrun
  obtain ⟨hQ, hC⟩ := hstep ⟨false, p.getLsbD 0, ac.getLsbD 0, false, sg.getLsbD 0, o.getLsbD 0⟩
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

/-- `popcnt r16, r16`. -/
def PopcntRR16 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W16 (.popcnt (.low d .W16) (.reg (.low r .W16)))

theorem instrSim_popcntRR16 : InstrSimFor Enc.enc PopcntRR16 := by
  bc16_sim_pre [0x66, 0xf3] (Or.inr rfl) 0xF3#8 0xb8 popcnt16_instrEffect
  have hexec := popcnt16_exec_run (sib := 0#8) hm bs.length hLen hcan hs0 ha0 ho0 hW hmd3 hf hsrc
    hdst
  have hrun := hfde.trans ((dispatch_B8_F3 hl0 σ).trans hexec)
  rw [hreg, hri.1, toNat_zext16, ← toNat_cpop', ofNat_toNat16, zext16_beq_zero] at hrun
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr_flags_rip hR d hf false false false _ false false σ.choiceState hrun hQ rfl rfl rfl
    rfl rfl (by simp [hlen, ← hpc]) hC.1

/-- `bsr r16, r16`. -/
def BsrRR16 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W16 (.bsr (.low d .W16) (.reg (.low r .W16)))

theorem instrSim_bsrRR16 : InstrSimFor Enc.enc BsrRR16 := by
  bc16_sim_pre [0x66] (Or.inl rfl) 0x00#8 0xbd bsr16_instrEffect
  by_cases hz : (s.data.regs.get64 r).setWidth 16 = 0
  · obtain ⟨c, p, ac, sg, o, cs, hexec⟩ := bsr16_zero_exec_run (sib := 0#8) hm bs.length hLen
      hcan hs0 ha0 ho0 hW hmd3 hf hsrc (by rw [hz]; rfl)
    have hrun := hfde.trans ((dispatch_BD_none hl0 σ).trans hexec)
    rw [zcFlags_eq, ← bool_to_bits_getLsbD c, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD ac,
      ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o] at hrun
    obtain ⟨hQ, hC⟩ := hstep ⟨c.getLsbD 0, p.getLsbD 0, ac.getLsbD 0, false, sg.getLsbD 0,
      o.getLsbD 0⟩
    simp only [hz, beq_self_eq_true, ↓reduceIte] at hQ hC
    exact sim_flags_rip hR hf _ _ _ true _ _ cs hrun hQ rfl rfl rfl rfl rfl
      (by simp [hlen, ← hpc]) hC.1
  · obtain ⟨c, p, ac, sg, o, cs, hexec⟩ := bsr16_exec_run (sib := 0#8) hm bs.length hLen hcan
      hs0 ha0 ho0 hW hmd3 hf hsrc hdst (fun h0 => hz (by
        have e := zext16_beq_zero ((s.data.regs.get64 r).setWidth 16)
        rw [h0] at e; simpa using e.symm))
    have hrun := hfde.trans ((dispatch_BD_none hl0 σ).trans hexec)
    rw [hreg, hri.1, toNat_zext16, ← toNat_bsr _ hz, ofNat_toNat16, zcFlags_eq,
      ← bool_to_bits_getLsbD c, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD ac,
      ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o] at hrun
    obtain ⟨hQ, hC⟩ := hstep ⟨c.getLsbD 0, p.getLsbD 0, ac.getLsbD 0, false, sg.getLsbD 0,
      o.getLsbD 0⟩
    simp only [show ((s.data.regs.get64 r).setWidth 16 == 0) = false by simpa using hz,
        Bool.false_eq_true, ↓reduceIte]
      at hQ hC
    exact sim_gpr_flags_rip hR d hf _ _ _ false _ _ cs hrun hQ rfl rfl rfl rfl rfl
      (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.BitCount
