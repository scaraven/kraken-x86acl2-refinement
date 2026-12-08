import KrakenRefinement.Sim.Forms.Narrow.Enc

/-!
# Stage E8 (`Narrow`): `op r, r` at widths 8 and 16 (A-12, register-register half)

`NarrowRR o w`: `op d, s` with `op` one of `add or and sub xor cmp test` and `d`, `s` any
registers of width `w` = 8 (`al`..`r15b` and `ah ch dh bh`) or 16. `instrSim_rr o hw` proves
all fourteen forms at once:
* the encoder emits the E-G form (`egOpc`, `s` in `reg`, `d` in `rm`) or under `swap` the G-E
  form (`geOpc`, `d` in `reg`); for `test` the swapped form is E-G with the fields exchanged
  (`test` commutes: `res_test_comm`, `kst_test_comm`);
* the REX byte the encoder writes (or omits, as `ah`..`bh` require) makes the model's register
  numbers name `d` and `s` (`ncorr_enc`);
* the model's handler (`nalu_eg_exec_run`, `nalu_ge_exec_run`) reads both, computes
  `gpr_arith_logic_spec`, writes the destination unless `cmp`/`test`, and writes the flags;
  `bop_spec` matches that to Kraken's result and status, with AF drawn from the model's choice
  source for the logical operations (`bop_reg_instrEffect` quantifies Kraken's AF).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Narrow KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Narrow

/-- `op d, s` on two registers of width `w`. -/
def NarrowRR (o : BOp) (w : Width) (i : Instr) : Prop :=
  ∃ (aw : Width) (d s : Reg w), i = .regular aw w (o.mk (.reg d) (.regOrMem (.reg s)))

theorem writes_eg (o : BOp) : (o.n == 8 || o.n == 7) = !o.writes := by cases o <;> rfl

theorem writes_ge (o : BOp) (ho : o ≠ .test) : (o.n == 8) = !o.writes := by
  cases o <;> first | rfl | exact absurd rfl ho

theorem n_ne_38 (o : BOp) : (o.n == 38) = false := by cases o <;> rfl

theorem res_test_comm {k : Nat} (x y : BitVec k) : BOp.test.res x y = BOp.test.res y x :=
  BitVec.and_comm ..

theorem kst_test_comm {k : Nat} (x y : BitVec k) (af : Bool) :
    BOp.test.kst x y af = BOp.test.kst y x af := by
  simp only [BOp.kst, BitVec.and_comm x y]

theorem setWidth_res {w : Width} (hw : Narrow w) (v : BitVec w.bits) :
    (v.setWidth 64).setWidth w.bits = v := by
  rcases hw with rfl | rfl <;>
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have := v.isLt
    simp only [Width.bits] at this ⊢
    omega

theorem rex_forbid {W R X B nd : Bool} {rx : List UInt8} (h : Enc.rex W R X B nd true = some rx) :
    rxv rx = 0#8 := by
  cases W <;> cases R <;> cases X <;> cases B <;> cases nd <;> simp [Enc.rex] at h <;> subst h <;>
    rfl

theorem rex_noforbid {W R X B nd fb : Bool} {rx : List UInt8} (h : Enc.rex W R X B nd fb = some rx)
    (hf : fb = true) : rxv rx = 0#8 := by
  subst hf; exact rex_forbid h

variable [SailChoice]

theorem select_size {w : Width} (hw : Narrow w) {op : UInt8} (hbf : ByteFlag op w) {rex : BitVec 8}
    (hW : logbitp_bits 3 rex = false) {pf : BitVec 52}
    (hopr : _get_prefixes_opr pf = if (Enc.opsz w).1 = [] then 0#8 else 0x66#8) (σ : XState) :
    (select_operand_size .Mode_64bit (0#1 == Sail.BitVec.truncate (0x01#8 &&& op.toBitVec) 1) rex
      false pf false false false).run σ = .ok ((wsz w : Nat) : Int) σ := by
  unfold ByteFlag at hbf
  rcases hw with rfl | rfl
  · rw [hbf]; rfl
  · rw [hbf]
    simp [select_operand_size, in_64bit_mode, hW, hopr, Enc.opsz, wsz]

/-- The common end of the three cases: the model reached its flags write after writing the
destination (or not), and Kraken's step has the matching outcome for every AF. -/
theorem rr_finish {E : Encoder} {hints : Nat → E.Hint} [Host] {s : MachineState} {σ : XState}
    {Q : MachineState → Prop} (hR : R E hints s σ) (o : BOp) {w : Width} (hw : Narrow w)
    (k : Nat) (d : Reg w) (y : BitVec w.bits) {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    {out undef : BitVec 32}
    (hflags : ∀ σ : XState, σ.regs.get? .rflags = some f → ∃ (af : Bool) (cs : SailChoice.src.α),
      (write_user_rflags out undef).run σ =
        .ok () { σ with regs := σ.regs.insert .rflags (stUpd f (o.kst (s.data.regs.get d) y af)),
                        choiceState := cs })
    (hrun : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64
            (Host.layout.instrSize k)).setWidth 48)).run
        (if o.writes then
            { σ with
              regs := gprSet σ.regs d.base (nmerge s.data.regs d (o.res (s.data.regs.get d) y)) }
          else σ))
    (hcan : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)))
    (hpc : s.pc = Host.addrOf k)
    (hstep : ∀ af : Bool, Q (bopNext k o d y af s.data) ∧ CanonSucc (bopNext k o d y af s.data)) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  have hlog := hR.mode.log_register_writes
  have hpc' : ∀ af, s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k) =
      (bopNext k o d y af s.data).pc.toBitVec := by
    intro af; simp [bopNext, hpc]
  cases hwr : o.writes
  · simp only [hwr, Bool.false_eq_true, ↓reduceIte] at hrun
    obtain ⟨af, cs, hfl⟩ := hflags σ hf
    have hrun2 : (x86_fetch_decode_execute ()).run σ = .ok ()
        { σ with
          regs := (σ.regs.insert .rflags (stUpd f (o.kst (s.data.regs.get d) y af))).insert .rip
            (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k))
          choiceState := cs } := by
      rw [hrun, run_bind, hfl]
      exact write_iptr_run hcan (by rw [get?_insert_ne (by decide)]; exact hlog)
    obtain ⟨hQ, hC⟩ := hstep af
    exact sim_flags_rip hR hf _ _ _ _ _ _ cs hrun2 hQ (by simp [bopNext, hwr]) rfl rfl rfl rfl
      (hpc' af) hC.1
  · simp only [hwr, ↓reduceIte] at hrun
    have hfW : ({ σ with
          regs := gprSet σ.regs d.base (nmerge s.data.regs d (o.res (s.data.regs.get d) y)) } :
        XState).regs.get? .rflags = some f := by
      rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hf
    obtain ⟨af, cs, hfl⟩ := hflags _ hfW
    have hrun2 : (x86_fetch_decode_execute ()).run σ = .ok ()
        { σ with
          regs := ((gprSet σ.regs d.base
            (nmerge s.data.regs d (o.res (s.data.regs.get d) y))).insert
            .rflags (stUpd f (o.kst (s.data.regs.get d) y af))).insert .rip
            (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k))
          choiceState := cs } := by
      rw [hrun, run_bind, hfl]
      exact write_iptr_run hcan (by
        rw [get?_insert_ne (by decide),
          get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]
        exact hlog)
    obtain ⟨hQ, hC⟩ := hstep af
    exact sim_gpr_flags_rip hR d.base hf _ _ _ _ _ _ cs hrun2 hQ
      (by simp only [bopNext, hwr, ↓reduceIte]; exact set_narrow hw _ _ _) rfl rfl rfl rfl
      (hpc' af) hC.1

/-- Fetch and decode of `pre REX opc ModRM` with both ModRM fields registers: the model reaches
`one_byte_opcode_execute`, and its two register numbers name `rg` (the `reg` field) and `rm`. -/
theorem rr_decode {σ : XState} (hm : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {w : Width} (hw : Narrow w) (rg rm : Reg w) {opc : UInt8}
    (hfa : OpFacts opc) {rx bs : List UInt8}
    (hrex : Enc.rex false (decide (8 ≤ (Enc.regCode rg).num)) false
      (decide (8 ≤ (Enc.regCode rm).num)) ((Enc.regCode rg).needRex || (Enc.regCode rm).needRex)
      ((Enc.regCode rg).noRex || (Enc.regCode rm).noRex) = some rx)
    (hbs : bs = (Enc.opsz w).1 ++ rx ++ [opc] ++
      [Enc.modrm 3 (Enc.regCode rg).num (Enc.regCode rm).num])
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) :
    ∃ pf, (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 bs.length).setWidth 48) pf (rxv rx) opc.toBitVec
        (Enc.modrm 3 (Enc.regCode rg).num (Enc.regCode rm).num).toBitVec 0#8).run σ ∧
      _get_prefixes_lck pf = 0 ∧ _get_prefixes_adr pf = 0 ∧ _get_prefixes_seg pf = 0 ∧
      _get_prefixes_opr pf = (if (Enc.opsz w).1 = [] then 0#8 else 0x66#8) ∧
      logbitp_bits 3 (rxv rx) = false ∧
      _get_modr_m_mod (Enc.modrm 3 (Enc.regCode rg).num (Enc.regCode rm).num).toBitVec = 3#2 ∧
      NCorr w rg (reg_index (_get_modr_m_reg
        (Enc.modrm 3 (Enc.regCode rg).num (Enc.regCode rm).num).toBitVec) (rxv rx) 2#2) (rxv rx) ∧
      NCorr w rm (reg_index (_get_modr_m_r_m
        (Enc.modrm 3 (Enc.regCode rg).num (Enc.regCode rm).num).toBitVec) (rxv rx) 0#2) (rxv rx) ∧
      bs.length ≤ 15 := by
  obtain ⟨hW, hR, -, hB, hnd, hrx⟩ := rex_rxv hrex
  obtain ⟨hmod, hreg, hrm⟩ := modrm_fields_any 3 (Enc.regCode rg).num (Enc.regCode rm).num
    (by decide)
  have hpre : (Enc.opsz w).1 = [] ∨ (Enc.opsz w).1 = [0x66] := by
    rcases hw with rfl | rfl <;> simp [Enc.opsz]
  have hpl : (Enc.opsz w).1.length ≤ 1 := by rcases hpre with h | h <;> simp [h]
  have hrxl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  have hl : bs.length = (Enc.opsz w).1.length + rx.length + 2 := by subst hbs; simp; omega
  have hns : x86_decode_sib_p (Enc.modrm 3 (Enc.regCode rg).num (Enc.regCode rm).num).toBitVec
      false = false := by
    simp [x86_decode_sib_p, hmod]
  have hmb := bytes_getD hbytes ((Enc.opsz w).1 ++ rx ++ [opc]).length (by simp; omega)
  rw [hbs] at hmb
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr⟩ := decode_one hm hrip (pre := (Enc.opsz w).1) hpre hrx
    ⟨[Enc.modrm 3 (Enc.regCode rg).num (Enc.regCode rm).num], by rw [hbs]; simp⟩ hbytes 0
    (by simp; omega) (fun j hj => hcan j (by simp at hj; omega)) hfa.code hfa.nrex hfa.vex
    hfa.evex hfa.mp (by simpa [List.getElem?_append_right] using hmb) (.inl ⟨rfl, hns, rfl⟩)
    bs.length (by simp; omega)
  refine ⟨pf, hfde, hlck, hadr, hseg, hopr, hW, hmod, ?_, ?_, by omega⟩
  · rw [hreg]
    refine ncorr_enc hw rg (by rw [show BitVec.toNatInt (2#2) = 2 from rfl]; exact hR)
      (fun h => hnd (by simp [h])) (fun h => rex_noforbid hrex (by simp [h]))
  · rw [hrm]
    refine ncorr_enc hw rm (by rw [show BitVec.toNatInt (0#2) = 0 from rfl]; exact hB)
      (fun h => hnd (by simp [h])) (fun h => rex_noforbid hrex (by simp [h]))

omit [SailChoice] in
theorem instrSim_rr (o : BOp) {w : Width} (hw : Narrow w) : InstrSimFor Enc.enc (NarrowRR o w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  rw [bop_reg_instrEffect] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hlog := hm.log_register_writes
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  have hcanL : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)) := by
    rw [← hlen]; exact hcan _ (Nat.le_refl _)
  rcases enc_bop_rr o hw hbs with ⟨rx, hrex, hbsq⟩ | ⟨rx, hrex, hbsq⟩
  · -- E-G: `r` in `reg`, `d` in `rm`
    obtain ⟨hfa, hisEG, hnum, hbf⟩ := egOpc_facts o hw
    obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, hW, hmod, hcg, hce, hL⟩ :=
      rr_decode hm hrip hw r d hfa hrex hbsq hbytes hcan
    obtain ⟨out, undef, hspec, hflags⟩ := bop_spec o hw (s.data.regs.get d) (s.data.regs.get r) f
    refine rr_finish hR o hw k d _ hf hflags ?_ hcanL hpc hstep
    rw [hfde, ← hlen]
    refine nalu_eg_exec_run hm bs.length hL hcan hseg hadr (wsz w) (select_size hw hbf hW hopr) hmod
      o.n (n_ne_38 o) (fun sr tr => by rw [dispatch_eg _ _ _ _ _ _ _ hisEG hlck, hnum]) hf
      (hce.read σ s.data.regs (hA _)) (hcg.read σ s.data.regs (hA _)) hspec ?_
    rw [writes_eg]
    cases hwr : o.writes
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hce.write σ s.data.regs _ hlog (hA _), setWidth_res hw]
  · by_cases ht : o = .test
    · -- `test`, swapped: E-G with `d` in `reg`, `r` in `rm`
      subst ht
      simp only [↓reduceIte] at hbsq
      obtain ⟨hfa, hisEG, hnum, hbf⟩ := egOpc_facts .test hw
      obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, hW, hmod, hcg, hce, hL⟩ :=
        rr_decode hm hrip hw d r hfa hrex hbsq hbytes hcan
      obtain ⟨out, undef, hspec, hflags⟩ :=
        bop_spec .test hw (s.data.regs.get r) (s.data.regs.get d) f
      refine rr_finish hR .test hw k d _ hf
        (fun σ hσ => by simpa only [kst_test_comm] using hflags σ hσ) ?_ hcanL hpc hstep
      rw [hfde, ← hlen]
      exact nalu_eg_exec_run hm bs.length hL hcan hseg hadr (wsz w) (select_size hw hbf hW hopr)
        hmod BOp.test.n (n_ne_38 _)
        (fun sr tr => by rw [dispatch_eg _ _ _ _ _ _ _ hisEG hlck, hnum])
        hf (hce.read σ s.data.regs (hA _)) (hcg.read σ s.data.regs (hA _)) hspec rfl
    · -- G-E: `d` in `reg`, `r` in `rm`
      simp only [ht, ↓reduceIte] at hbsq
      obtain ⟨hfa, hisGE, hnum, hbf⟩ := geOpc_facts o ht hw
      obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, hW, hmod, hcg, hce, hL⟩ :=
        rr_decode hm hrip hw d r hfa hrex hbsq hbytes hcan
      obtain ⟨out, undef, hspec, hflags⟩ :=
        bop_spec o hw (s.data.regs.get d) (s.data.regs.get r) f
      refine rr_finish hR o hw k d _ hf hflags ?_ hcanL hpc hstep
      rw [hfde, ← hlen]
      refine nalu_ge_exec_run hm bs.length hL hcan hseg hadr (wsz w) (select_size hw hbf hW hopr)
        hmod o.n (fun sr tr => by rw [dispatch_ge _ _ _ _ _ _ _ hisGE hlck, hnum]) hf
        (hcg.read σ s.data.regs (hA _)) (hce.read σ s.data.regs (hA _)) hspec ?_
      rw [writes_ge o ht]
      cases hwr : o.writes
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hcg.write σ s.data.regs _ hlog (hA _), setWidth_res hw]

end KrakenRefinement.Sim.Narrow
