import KrakenRefinement.Sim.Forms.Narrow.UnaryK

/-!
# Stage E8 (`Narrow`): `inc dec not neg r` at widths 8 and 16 (A-13)

`NarrowUn u w`: `u d` with `d` any register of width `w` = 8 (including `ah ch dh bh`) or 16.
`instrSim_un u hw` proves all eight forms at once. The encoder emits `pre REX opc ModRM` with
`/digit` in the ModRM `reg` field (`enc_uop`); the model's `inc`/`dec` handler writes the flags of
`x ± 1` with CF kept, then the register; `neg` the flags of `0 - x` with CF := `x ≠ 0`; `not`
only the register (`Model/Forms/Narrow/Unary.lean`). Kraken's status is `UOp.kst`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Narrow KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.NarrowMem KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Narrow

/-- `u d` on a register of width `w`. -/
def NarrowUn (u : UOp) (w : Width) (i : Instr) : Prop :=
  ∃ (aw : Width) (d : Reg w), i = .regular aw w (u.mk (.reg d))

theorem enc_uop {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} (u : UOp) {w : Width}
    (hw : Narrow w) {aw : Width} {d : Reg w} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw w (u.mk (.reg d))) = some bs) :
    ∃ rx, Enc.rex false (decide (8 ≤ (Enc.digit u.digit).num)) false
        (decide (8 ≤ (Enc.regCode d).num))
        ((Enc.digit u.digit).needRex || (Enc.regCode d).needRex)
        ((Enc.digit u.digit).noRex || (Enc.regCode d).noRex) = some rx ∧
      bs = (Enc.opsz w).1 ++ rx ++ [uOpc u w] ++
        [Enc.modrm 3 (Enc.digit u.digit).num (Enc.regCode d).num] := by
  refine enc_rr ?_ he
  rcases hw with rfl | rfl <;> cases u <;>
    simp [Enc.encodeAt, Enc.operationForms, UOp.mk, Enc.unaryOp, Enc.opsz, Enc.rmMod, uOpc,
      UOp.digit]

/-- The byte-operand flag of the unary handlers is the width. -/
def ByteFlagU (op : UInt8) (w : Width) : Prop :=
  (0x00#8 == (0x01#8 &&& op.toBitVec)) = decide (w = .W8)

theorem uOpc_facts (u : UOp) {w : Width} (hw : Narrow w) :
    OpFacts (uOpc u w) ∧ ByteFlagU (uOpc u w) w ∧
      ((u = .inc ∨ u = .dec) → ((uOpc u w).toBitVec = 0xFE#8 ∨ (uOpc u w).toBitVec = 0xFF#8)) ∧
      ((u = .not ∨ u = .neg) → ((uOpc u w).toBitVec = 0xF6#8 ∨ (uOpc u w).toBitVec = 0xF7#8)) := by
  rcases hw with rfl | rfl <;> cases u <;>
    exact ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by unfold ByteFlagU; decide,
      by decide, by decide⟩

variable [SailChoice]

theorem select_size_u {w : Width} (hw : Narrow w) {op : UInt8} (hbf : ByteFlagU op w)
    {rex : BitVec 8} (hW : logbitp_bits 3 rex = false) {pf : BitVec 52}
    (hopr : _get_prefixes_opr pf = if (Enc.opsz w).1 = [] then 0#8 else 0x66#8) (σ : XState) :
    (select_operand_size .Mode_64bit (0x00#8 == (0x01#8 &&& op.toBitVec)) rex
      false pf false false false).run σ = .ok ((wsz w : Nat) : Int) σ := by
  unfold ByteFlagU at hbf
  rcases hw with rfl | rfl
  · rw [hbf]; rfl
  · rw [hbf]
    simp [select_operand_size, in_64bit_mode, hW, hopr, Enc.opsz, wsz]

/-- Fetch and decode of `pre REX opc ModRM` with `/dg` in `reg` and a register in `rm`. -/
theorem ur_decode {σ : XState} (hm : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {w : Width} (hw : Narrow w) (dg : Nat)
    (rm : Reg w) {opc : UInt8} (hfa : OpFacts opc) {rx bs : List UInt8}
    (hrex : Enc.rex false (decide (8 ≤ (Enc.digit dg).num)) false
      (decide (8 ≤ (Enc.regCode rm).num)) ((Enc.digit dg).needRex || (Enc.regCode rm).needRex)
      ((Enc.digit dg).noRex || (Enc.regCode rm).noRex) = some rx)
    (hbs : bs = (Enc.opsz w).1 ++ rx ++ [opc] ++
      [Enc.modrm 3 (Enc.digit dg).num (Enc.regCode rm).num])
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) :
    ∃ pf, (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 bs.length).setWidth 48) pf (rxv rx) opc.toBitVec
        (Enc.modrm 3 (Enc.digit dg).num (Enc.regCode rm).num).toBitVec 0#8).run σ ∧
      _get_prefixes_lck pf = 0 ∧ _get_prefixes_adr pf = 0 ∧ _get_prefixes_seg pf = 0 ∧
      _get_prefixes_opr pf = (if (Enc.opsz w).1 = [] then 0#8 else 0x66#8) ∧
      logbitp_bits 3 (rxv rx) = false ∧
      _get_modr_m_mod (Enc.modrm 3 (Enc.digit dg).num (Enc.regCode rm).num).toBitVec = 3#2 ∧
      _get_modr_m_reg (Enc.modrm 3 (Enc.digit dg).num (Enc.regCode rm).num).toBitVec =
        BitVec.ofNat 3 dg ∧
      NCorr w rm (reg_index (_get_modr_m_r_m
        (Enc.modrm 3 (Enc.digit dg).num (Enc.regCode rm).num).toBitVec) (rxv rx) 0#2) (rxv rx) ∧
      bs.length ≤ 15 := by
  obtain ⟨hW, -, -, hB, hnd, hrx⟩ := rex_rxv hrex
  obtain ⟨hmod, hreg, hrm⟩ := modrm_fields_any 3 (Enc.digit dg).num (Enc.regCode rm).num
    (by decide)
  have hpre : (Enc.opsz w).1 = [] ∨ (Enc.opsz w).1 = [0x66] := by
    rcases hw with rfl | rfl <;> simp [Enc.opsz]
  have hpl : (Enc.opsz w).1.length ≤ 1 := by rcases hpre with h | h <;> simp [h]
  have hrxl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  have hl : bs.length = (Enc.opsz w).1.length + rx.length + 2 := by subst hbs; simp; omega
  have hns : x86_decode_sib_p (Enc.modrm 3 (Enc.digit dg).num (Enc.regCode rm).num).toBitVec
      false = false := by
    simp [x86_decode_sib_p, hmod]
  have hmb := bytes_getD hbytes ((Enc.opsz w).1 ++ rx ++ [opc]).length (by simp; omega)
  rw [hbs] at hmb
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr⟩ := decode_one hm hrip (pre := (Enc.opsz w).1) hpre hrx
    ⟨[Enc.modrm 3 (Enc.digit dg).num (Enc.regCode rm).num], by rw [hbs]; simp⟩ hbytes 0
    (by simp; omega) (fun j hj => hcan j (by simp at hj; omega)) hfa.code hfa.nrex hfa.vex
    hfa.evex hfa.mp (by simpa [List.getElem?_append_right] using hmb) (.inl ⟨rfl, hns, rfl⟩)
    bs.length (by simp; omega)
  refine ⟨pf, hfde, hlck, hadr, hseg, hopr, hW, hmod, by rw [hreg]; rfl, ?_, by omega⟩
  rw [hrm]
  exact ncorr_enc hw rm (by rw [show BitVec.toNatInt (0#2) = 0 from rfl]; exact hB)
    (fun h => hnd (by simp [h])) (fun h => rex_noforbid hrex (by simp [h]))

/-- The end of `inc`/`dec`/`neg`: flags, then the register, then `rip`. -/
theorem un_finish_flags {E : Encoder} {hints : Nat → E.Hint} [Host] {s : MachineState}
    {σ : XState} {Q : MachineState → Prop} (hR : R E hints s σ) (u : UOp) {w : Width}
    (hw : Narrow w) (k : Nat) (d : Reg w) {idx : BitVec 4} {rex : BitVec 8}
    (hc : NCorr w d idx rex) {X : BitVec 32} {v : BitVec 64} {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f)
    (hrun : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags X 0#32
          write_rgfi_size (bits_of_int ((wsz w : Nat) : Int) 4) idx v rex
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64
            (Host.layout.instrSize k)).setWidth 48)).run σ)
    (hX : X = stUpd f (u.kst (s.data.regs.get d) s.data.status))
    (hv : v.setWidth w.bits = u.res (s.data.regs.get d))
    (hcan : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)))
    (hpc : s.pc = Host.addrOf k)
    (hstep : Q (uopNext k u d s.data) ∧ CanonSucc (uopNext k u d s.data)) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  have hlog := hR.mode.log_register_writes
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  have hrun2 : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d.base (nmerge s.data.regs d (u.res (s.data.regs.get d)))).insert
          .rflags (stUpd f (u.kst (s.data.regs.get d) s.data.status))).insert .rip
          (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k))
        choiceState := σ.choiceState } := by
    rw [hrun, run_bind, write_user_rflags_run _ hf, hX, stUpd, rflagsMerge_updFlags]
    dsimp only
    rw [run_bind, hc.write _ s.data.regs v (by rw [get?_insert_ne (by decide)]; exact hlog)
        (by rw [gprGet?_insert_rflags]; exact hA _), hv]
    dsimp only
    rw [write_iptr_run hcan (by
      rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide), get?_insert_ne (by decide)]
      exact hlog), gprSet_insert_rflags]
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr_flags_rip hR d.base hf _ _ _ _ _ _ _ hrun2 hQ (set_narrow hw _ _ _) rfl rfl rfl
    rfl (by simp [uopNext, hpc]) hC.1

/-- The end of `not`: the register, then `rip`. -/
theorem un_finish_not {E : Encoder} {hints : Nat → E.Hint} [Host] {s : MachineState}
    {σ : XState} {Q : MachineState → Prop} (hR : R E hints s σ) {w : Width}
    (hw : Narrow w) (k : Nat) (d : Reg w) {idx : BitVec 4} {rex : BitVec 8}
    (hc : NCorr w d idx rex) {v : BitVec 64}
    (hrun : (x86_fetch_decode_execute ()).run σ =
      (do write_rgfi_size (bits_of_int ((wsz w : Nat) : Int) 4) idx v rex
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64
            (Host.layout.instrSize k)).setWidth 48)).run σ)
    (hv : v.setWidth w.bits = UOp.not.res (s.data.regs.get d))
    (hcan : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)))
    (hpc : s.pc = Host.addrOf k)
    (hstep : Q (uopNext k .not d s.data) ∧ CanonSucc (uopNext k .not d s.data)) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  have hlog := hR.mode.log_register_writes
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  have hrun2 : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (gprSet σ.regs d.base
          (nmerge s.data.regs d (UOp.not.res (s.data.regs.get d)))).insert
          .rip (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)) } := by
    rw [hrun, run_bind, hc.write _ s.data.regs v hlog (hA _), hv]
    dsimp only
    exact write_iptr_run hcan (by
      rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hlog)
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr_rip hR d.base hrun2 hQ (set_narrow hw _ _ _) rfl rfl rfl rfl
    (by simp [uopNext, hpc]) hC.1

omit [SailChoice] in
theorem not_res {w : Width} (hw : Narrow w) (x : BitVec w.bits) :
    (sail_mask 64 (trunc (wsz w) (Complement.complement
      (Sail.BitVec.zeroExtend (x.setWidth 64) 512)))).setWidth w.bits = UOp.not.res x := by
  rcases hw with rfl | rfl <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Width.bits] at hi
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, sail_mask, trunc, Sail.BitVec.length, hi,
      UOp.res, wsz]

omit [SailChoice] in
theorem neg_cf {w : Width} (hw : Narrow w) (x : BitVec w.bits) :
    (if x.setWidth 64 = 0 then 0#1 else 1#1) = bool_to_bits (x != 0) := by
  by_cases hx : x = 0
  · subst hx; simp [bool_to_bits]
  · have h64 : x.setWidth 64 ≠ 0 := by
      intro h0; apply hx; apply BitVec.eq_of_toNat_eq
      have h1 := congrArg BitVec.toNat h0
      have := x.isLt
      rcases hw with rfl | rfl <;>
      · simp only [Width.bits, BitVec.toNat_setWidth] at h1 this ⊢
        simp at h1 ⊢
        omega
    simp only [h64, ↓reduceIte, show (x != 0) = true from bne_iff_ne.mpr hx]
    rfl

omit [SailChoice] in
theorem instrSim_un (u : UOp) {w : Width} (hw : Narrow w) : InstrSimFor Enc.enc (NarrowUn u w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  rw [uop_instrEffect] at hstep
  have hm := hR.mode
  obtain ⟨f, hf, hf0, -⟩ := hR.flags
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  have hcanL : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)) := by
    rw [← hlen]; exact hcan _ (Nat.le_refl _)
  obtain ⟨rx, hrex, hbsq⟩ := enc_uop u hw hbs
  obtain ⟨hfa, hbf, hid, hnn⟩ := uOpc_facts u hw
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, hW, hmod, hreg, hce, hL⟩ :=
    ur_decode hm hR.pc.1 hw u.digit d hfa hrex hbsq hbytes hcan
  have hsz := select_size_u hw hbf hW hopr
  have hcf : _get_rflagsbits_cf f = bool_to_bits s.data.status.cf := by
    rw [_get_rflagsbits_cf, extractLsb_eq_ofBool, BitVec.getLsbD_eq_getElem (by omega), hf0]
    cases s.data.status.cf <;> rfl
  have hrd := hce.read σ s.data.regs (hA _)
  cases u
  · have hrun := hfde.trans (nincdec_exec_run hm bs.length hL hcan hseg hadr (wsz w) hsz hmod
        (fun sr tr => dispatch_incdec _ _ _ _ _ _ _ (hid (.inl rfl)) (by rw [hreg]; decide) hlck)
        hf hrd (fun σ' => by
          rw [hreg, show (BitVec.ofNat 3 UOp.inc.digit == 0#3) = true from rfl, one_setWidth hw]
          simp only [↓reduceIte]
          exact arith_spec .add (.inl rfl) hw _ _ f σ'))
    rw [hlen] at hrun
    refine un_finish_flags hR .inc hw k d hce hf hrun ?_ ?_ hcanL hpc hstep
    · rw [hcf, stUpd_cf, inc_kst hw]
    · rw [setWidth_res hw]; simp only [BOp.res, UOp.res, BitVec.add_comm]
  · have hrun := hfde.trans (nincdec_exec_run hm bs.length hL hcan hseg hadr (wsz w) hsz hmod
        (fun sr tr => dispatch_incdec _ _ _ _ _ _ _ (hid (.inr rfl)) (by rw [hreg]; decide) hlck)
        hf hrd (fun σ' => by
          rw [hreg, show (BitVec.ofNat 3 UOp.dec.digit == 0#3) = false from rfl, one_setWidth hw]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact arith_spec .sub (.inr rfl) hw _ _ f σ'))
    rw [hlen] at hrun
    refine un_finish_flags hR .dec hw k d hce hf hrun ?_ ?_ hcanL hpc hstep
    · rw [hcf, stUpd_cf, dec_kst hw]
    · rw [setWidth_res hw]; rfl
  · have hrun := hfde.trans (nnot_exec_run bs.length hL hcan hseg hadr (wsz w) hsz hmod
      (by rw [hreg]; rfl)
      (fun sr tr => dispatch_notneg _ _ _ _ _ _ _ (hnn (.inl rfl)) (by rw [hreg]; decide) hlck)
      hf hrd)
    rw [hlen] at hrun
    exact un_finish_not hR hw k d hce hrun (not_res hw _) hcanL hpc hstep
  · have hrun := hfde.trans (nneg_exec_run hm bs.length hL hcan hseg hadr (wsz w) hsz hmod
        (by rw [hreg]; rfl)
        (fun sr tr => dispatch_notneg _ _ _ _ _ _ _ (hnn (.inr rfl)) (by rw [hreg]; decide) hlck)
        hf hrd (fun σ' => by
          rw [zero_setWidth hw]
          exact arith_spec .sub (.inr rfl) hw _ _ f σ'))
    rw [hlen] at hrun
    refine un_finish_flags hR .neg hw k d hce hf hrun ?_ ?_ hcanL hpc hstep
    · rw [neg_cf hw, stUpd_cf, neg_kst hw]
    · rw [setWidth_res hw]; simp [BOp.res, UOp.res]

end KrakenRefinement.Sim.Narrow
