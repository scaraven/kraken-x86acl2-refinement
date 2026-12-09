import KrakenRefinement.Sim.Forms.NarrowCarry.RR
import KrakenRefinement.Sim.Forms.NarrowRI.RI

/-!
# Stage S6 (`NarrowCarry`): `adc`/`sbb r, imm` at widths 8 and 16

`NarrowCRI o w`: `op d, imm` with `op` one of `adc sbb` (`COp`), `d` any register of width
`w` = 8 (`al`..`r15b` and `ah ch dh bh`) or 16, every immediate the encoder accepts.
`instrSim_cri o hw` follows E11's `instrSim_ri`. The encoder emits one of three forms
(`enc_cop_ri`):
* general (`80 /2`, `80 /3`, `81 /2`, `81 /3`): the model's E-I handler (`nalu_ei_exec_run`), the
  immediate at full width;
* short (`66 83 /2 ib`, `66 83 /3 ib`, width 16): the same handler, the byte sign-extended;
* accumulator (`al`/`ax`: `14 15 1C 1D`): the model's `rax` handler (`nalu_acc_exec_run`).
In each case `cop_spec` gives the model's result and flags and `c_finish` closes the simulation
against Kraken's `cNext` with the immediate `immK` as the source.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Narrow KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Model.AluImm KrakenRefinement.Model.AluCarry KrakenRefinement.Model.NarrowCarry
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.AluCarry
open Kraken (Labels)

namespace KrakenRefinement.Sim.NarrowCarry

/-- `op d, imm` on a register of width `w`. -/
def NarrowCRI (o : COp) (w : Width) (i : Instr) : Prop :=
  ∃ (aw : Width) (d : Reg w) (e : ConstExpr), i = .regular aw w (o.mk (.reg d) (.imm e))

section Kraken
variable [Host]

theorem cri_instrEffect (k : Nat) (aw : Width) {w : Width} (o : COp) (d : Reg w)
    (e : ConstExpr) (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular aw w (o.mk (.reg d) (.imm e))) dat).All P ↔
      P (cNext k o d (immK k w.bits e) dat) := by
  cases o <;> exact Iff.rfl

end Kraken

/-! ## Encoder shapes -/

/-- The ModRM `/digit` in the immediate group 1 (`80 81 83`). -/
def COp.digit : COp → Nat
  | .adc => 2 | .sbb => 3

theorem cdigit_lt (o : COp) : o.digit < 8 := by cases o <;> decide

/-- The opcode of the accumulator form (`14 15 1C 1D`). -/
def caccOpc (o : COp) (w : Width) : UInt8 :=
  UInt8.ofNat (o.digit * 8 + if w = .W8 then 4 else 5)

/-- The encoder's bytes of `op d, imm`: accumulator, general (`80`/`81`, E11's `giOpc .add`), or
at width 16 the sign-extended byte (`83`). -/
def CRIShape (L : Labels) (a : Int64) (o : COp) {w : Width} (d : Reg w) (e : ConstExpr)
    (bs : List UInt8) : Prop :=
  (Enc.isAcc d = true ∧
    bs = (Enc.opsz w).1 ++ [caccOpc o w] ++ Enc.leBytes (immV L a bs e) (wsz w) ∧
    Enc.inSU w.bits (immV L a bs e) = true) ∨
  (∃ rx, rexOf d = some rx ∧
    bs = (Enc.opsz w).1 ++ rx ++ [giOpc .add w, Enc.modrm 3 o.digit (Enc.regCode d).num] ++
      Enc.leBytes (immV L a bs e) (wsz w) ∧ Enc.inSU w.bits (immV L a bs e) = true) ∨
  (w = .W16 ∧ ∃ rx, rexOf d = some rx ∧
    bs = [0x66] ++ rx ++ [0x83, Enc.modrm 3 o.digit (Enc.regCode d).num] ++
      Enc.leBytes (immV L a bs e) 1 ∧
    (Enc.inS 8 (immV L a bs e) || (2 ^ 16 - 128 ≤ immV L a bs e && immV L a bs e < 2 ^ 16)) =
      true)

/-- A candidate form of `op d, imm`. -/
def CRICand (o : COp) {w : Width} (d : Reg w) (e : ConstExpr) (rx : List UInt8)
    (c : List Enc.Piece) : Prop :=
  (Enc.isAcc d = true ∧ c = Enc.lits ((Enc.opsz w).1 ++ [caccOpc o w]) ++ [Enc.immFull w e]) ∨
  c = Enc.lits ((Enc.opsz w).1 ++ rx ++ [giOpc .add w, Enc.modrm 3 o.digit (Enc.regCode d).num]) ++
    [Enc.immFull w e] ∨
  (w = .W16 ∧
    c = Enc.lits ([0x66] ++ rx ++ [0x83, Enc.modrm 3 o.digit (Enc.regCode d).num]) ++
      [Enc.immS8 w e])

theorem forms_cri (o : COp) {w : Width} (hw : Narrow w) (aw : Width) (h : Enc.Hint) (d : Reg w)
    (e : ConstExpr) {rx : List UInt8} (hrx : rexOf d = some rx) :
    ∃ cs, Enc.operationForms aw h (o.mk (.reg d) (.imm e)) = some cs ∧
      ∀ c ∈ cs, CRICand o d e rx c := by
  rcases hw with rfl | rfl <;> cases o <;>
    simp (disch := decide) only [COp.mk, Enc.operationForms, Enc.aluOp, Enc.opsz,
      Enc.rmMod, Enc.byteOr, Option.bind_eq_bind, Option.bind_some,
      withModRM_reg (d := d) (hrx := hrx), reduceCtorEq, ↓reduceIte, Bool.false_eq_true,
      List.nil_append, List.map_cons, List.map_nil]
  all_goals
    first
    | refine ⟨_, rfl, ?_⟩
    | cases h.imm <;> refine ⟨_, rfl, ?_⟩
  all_goals
    intro c hc
    by_cases hacc : (Enc.isAcc d && !h.noAcc) = true
    · have hacc' : Enc.isAcc d = true := by simp at hacc; exact hacc.1
      simp only [hacc, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil,
        Option.getD_some, or_false] at hc
      rcases hc with rfl | rfl | rfl <;>
        simp [CRICand, hacc', caccOpc, giOpc, COp.digit, Enc.lits, Enc.opsz]
    · simp only [hacc, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, List.nil_append, Option.getD_some] at hc
      rcases hc with rfl | rfl | rfl <;>
        simp [CRICand, caccOpc, giOpc, COp.digit, Enc.lits, Enc.opsz]

theorem encodeAt_cop (L : Labels) (a : Int64) (h : Enc.Hint) (aw : Width) {w : Width} (o : COp)
    (d : RegOrMem w) (x : Operand w) :
    Enc.encodeAt L a h (.regular aw w (o.mk d x)) =
      Enc.operationForms aw h (o.mk d x) >>= Enc.firstFit L a := by
  cases o <;> rfl

theorem enc_cop_ri {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} (o : COp) {w : Width}
    (hw : Narrow w) {aw : Width} {d : Reg w} {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw w (o.mk (.reg d) (.imm e))) = some bs) :
    CRIShape L a o d e bs := by
  obtain ⟨rx, hrx⟩ := rex_reg_some d
  obtain ⟨cs, hcs, hall⟩ := forms_cri o hw aw h d e hrx
  simp only [Enc.encode, encodeAt_cop, hcs, Option.bind_eq_bind, Option.bind_some] at he
  split at he
  · rename_i bs' hff
    split at he
    · cases he
      obtain ⟨c, hc, hres⟩ := firstFit_mem hff
      rcases hall c hc with ⟨hacc, rfl⟩ | rfl | ⟨rfl, rfl⟩
      · rw [immFull_narrow hw] at hres
        obtain ⟨hb, hok⟩ := resolve_imm hres
        exact .inl ⟨hacc, hb, hok⟩
      · rw [immFull_narrow hw] at hres
        obtain ⟨hb, hok⟩ := resolve_imm hres
        exact .inr (.inl ⟨rx, hrx, by simpa using hb, hok⟩)
      · obtain ⟨hb, hok⟩ := resolve_imm hres
        refine .inr (.inr ⟨rfl, rx, hrx, by simpa using hb, ?_⟩)
        simpa [Width.bits, show (Width.W16 != Width.W64) = true from rfl] using hok
    · cases he
  · cases he

/-! ## Opcode facts -/

variable [SailChoice]

theorem cgi_dispatch (o : COp) {w : Width} (hw : Narrow w) (pf : BitVec 52) (rex modrm : BitVec 8)
    (hlck : _get_prefixes_lck pf = 0) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 o.digit)
    (sr tr : BitVec 48) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex (giOpc .add w).toBitVec modrm 0#8 =
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i o.n .Mode_64bit sr tr pf rex
        (giOpc .add w).toBitVec modrm 0#8 := by
  rcases hw with rfl | rfl <;> cases o
  all_goals first
    | (rw [show (giOpc .add .W8).toBitVec = 0x80#8 from rfl, dispatch_80_raw,
        grp1Chain_eq _ _ _ _ _ _ _ _ hlck, hreg]; rfl)
    | (rw [show (giOpc .add .W16).toBitVec = 0x81#8 from rfl, dispatch_81_raw,
        grp1Chain_eq _ _ _ _ _ _ _ _ hlck, hreg]; rfl)

theorem cdispatch83 (o : COp) (pf : BitVec 52) (rex modrm : BitVec 8)
    (hlck : _get_prefixes_lck pf = 0) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 o.digit)
    (sr tr : BitVec 48) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex (0x83 : UInt8).toBitVec modrm 0#8 =
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i o.n .Mode_64bit sr tr pf rex
        (0x83 : UInt8).toBitVec modrm 0#8 := by
  rw [show (0x83 : UInt8).toBitVec = 0x83#8 from rfl, dispatch_83_raw,
    grp1Chain_eq _ _ _ _ _ _ _ _ hlck, hreg]
  cases o <;> rfl

omit [SailChoice] in
theorem cacc_facts (o : COp) {w : Width} (hw : Narrow w) :
    get_one_byte_prefix_array_code (caccOpc o w).toBitVec = 0 ∧
    (bits_of_int (ash_int (BitVec.toNatInt (caccOpc o w).toBitVec) (-4)) 4 == 4#4) = false ∧
    ((caccOpc o w).toBitVec == 0xC5#8 || (caccOpc o w).toBitVec == 0xC4#8) = false ∧
    ((caccOpc o w).toBitVec == 0x62#8) = false ∧
    one_byte_opcode_modr_m_p .Mode_64bit (caccOpc o w).toBitVec = false ∧
    IsAccC (caccOpc o w).toBitVec ∧ acccNum (caccOpc o w).toBitVec = o.n := by
  rcases hw with rfl | rfl <;> cases o <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by unfold IsAccC; decide,
      by decide⟩

theorem cacc_size (o : COp) {w : Width} (hw : Narrow w) {pf : BitVec 52}
    (hopr : _get_prefixes_opr pf = if (Enc.opsz w).1 = [] then 0#8 else 0x66#8) (σ : XState) :
    (select_operand_size .Mode_64bit (0x00#8 == (0x01#8 &&& (caccOpc o w).toBitVec)) 0#8 true pf
      false false false).run σ = .ok ((wsz w : Nat) : Int) σ := by
  rcases hw with rfl | rfl <;> cases o <;>
    simp [select_operand_size, in_64bit_mode, hopr, caccOpc, COp.digit, Enc.opsz, wsz] <;> rfl

/-! ## The simulation -/

omit [SailChoice] in
theorem instrSim_cri (o : COp) {w : Width} (hw : Narrow w) :
    InstrSimFor Enc.enc (NarrowCRI o w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  rw [cri_instrEffect] at hstep
  obtain ⟨y, hyv⟩ : ∃ y, y = immK k w.bits e := ⟨_, rfl⟩
  rw [← hyv] at hstep
  have hy : y = BitVec.ofInt w.bits (immV inferInstance (Host.addrOf k) bs e) := by
    rw [hyv, immK_eq hw, immV, hlen]
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, h0, -⟩ := hR.flags
  have hlog := hm.log_register_writes
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  obtain ⟨hs1, hs2⟩ := wsz_pos hw
  have hspec := cop_spec o hw (s.data.regs.get d) y f
  refine c_finish hR o hw k d y hf (cfIn_eq h0) hlen (hcan _ (Nat.le_refl _)) hpc ?_ hstep
  have hwr : ∀ {idx : BitVec 4} {rex : BitVec 8}, NCorr w d idx rex →
      if (o.n == 8 || o.n == 7) = true then
        ({ σ with regs := gprSet σ.regs d.base (nmerge s.data.regs d
            (o.res (s.data.regs.get d) y (cfIn f))) } : XState) = σ else
        (write_rgfi_size (bits_of_int ((wsz w : Nat) : Int) 4) idx
          ((o.res (s.data.regs.get d) y (cfIn f)).setWidth 64) rex).run σ = .ok ()
          { σ with regs := gprSet σ.regs d.base (nmerge s.data.regs d
            (o.res (s.data.regs.get d) y (cfIn f))) } := by
    intro idx rex hc
    have : (o.n == 8 || o.n == 7) = false := by cases o <;> rfl
    rw [this]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hc.write σ s.data.regs _ hlog (hA _), setWidth_res hw]
  rcases enc_cop_ri o hw hbs with
    ⟨hacc, hbsq, -⟩ | ⟨rx, hrex, hbsq, -⟩ | ⟨rfl, rx, hrex, hbsq, hv⟩
  · -- accumulator: `14 15 1C 1D`, no REX, no ModRM
    obtain ⟨hcode, hnrex, hvex, hevex, hmp, hisacc, hnum⟩ := cacc_facts o hw
    have hpre : (Enc.opsz w).1 = [] ∨ (Enc.opsz w).1 = [0x66] := by
      rcases hw with rfl | rfl <;> simp [Enc.opsz]
    have hpl : (Enc.opsz w).1.length ≤ 1 := by rcases hpre with h | h <;> simp [h]
    have hl : bs.length = (Enc.opsz w).1.length + 1 + wsz w := by
      have := congrArg List.length hbsq; simp at this; omega
    obtain ⟨pf, hfde, hlck, hopr⟩ := acc_decode hm hrip hpre hbsq hcode hnrex hvex hevex hmp
      (by simp; omega) hbytes hcan
    rw [hfde, hl]
    have hc := ncorr_acc hw d hacc
    have hW0 : logbitp_bits 3 (0#8) = false := by decide
    have hrd := imm_read hm hrip (P := (Enc.opsz w).1 ++ [caccOpc o w])
        (by rcases hw with rfl | rfl <;> simp [wsz]) hbsq hbytes hcan
    simp only [List.length_append, List.length_singleton] at hrd
    have hdsp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf 0#8 (caccOpc o w).toBitVec
        0#8 0#8 = x86_add_adc_sub_sbb_or_and_xor_cmp_test_rax_i o.n .Mode_64bit sr tr pf 0#8
          (caccOpc o w).toBitVec 0#8 0#8 := fun sr tr => by
      rw [dispatchC_acc _ _ _ _ _ _ _ hisacc hlck, hnum]
    have hsp : ∀ σ', (gpr_arith_logic_spec (wsz w) o.n ((s.data.regs.get d).setWidth 64)
        (Sail.BitVec.zeroExtend (Sail.BitVec.truncate (Sail.BitVec.zeroExtend
          (BitVec.ofInt (8 * wsz w) (immV inferInstance (Host.addrOf k) bs e)) 256) 32) 64)
          f).run σ' = .ok ((o.res (s.data.regs.get d) y (cfIn f)).setWidth 64,
            o.flags (s.data.regs.get d) y (cfIn f) f, 0#32) σ' := by
      intro σ'
      rw [imm_acc hw, ← hy]
      exact hspec σ'
    exact nalu_acc_exec_run hm _ (wsz w) hs1 hs2 (by omega) (fun j hj => hcan j (by omega)) hW0
      (cacc_size o hw hopr) o.n hdsp hrd hf (hc.read σ s.data.regs (hA _)) hsp (hwr hc)
  · -- general: `[66] [REX] 80/81 ModRM(3, /d, d) imm`
    have hfa := giOpc_facts .add hw
    obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, hW, hmod, hreg, hce, hl, hL⟩ :=
      ri_decode hm hrip hw d hfa hrex o.digit (cdigit_lt o) hbsq (by simp; omega) hbytes hcan
    simp only [leBytes_length] at hl hL
    rw [hfde, hl]
    obtain ⟨hz, hb⟩ := imm_full hw (immV inferInstance (Host.addrOf k) bs e)
    have hrd := imm_read hm hrip
      (P := (Enc.opsz w).1 ++ rx ++ [giOpc .add w, Enc.modrm 3 o.digit (Enc.regCode d).num])
      (by rcases hw with rfl | rfl <;> simp [wsz]) hbsq hbytes hcan
    simp only [List.length_append, List.length_cons, List.length_nil] at hrd
    have hdsp := fun sr tr => cgi_dispatch o hw pf (rxv rx) _ hlck (by rw [hreg]) sr tr
    have hsp : ∀ σ', (gpr_arith_logic_spec (wsz w) o.n ((s.data.regs.get d).setWidth 64)
        ((BitVec.ofInt w.bits (immV inferInstance (Host.addrOf k) bs e)).setWidth 64)
          f).run σ' = .ok ((o.res (s.data.regs.get d) y (cfIn f)).setWidth 64,
            o.flags (s.data.regs.get d) y (cfIn f) f, 0#32) σ' := by
      intro σ'
      rw [← hy]
      exact hspec σ'
    exact nalu_ei_exec_run hm _ (wsz w) (by omega) hs1 (by omega) (fun j hj => hcan j (by omega))
      hseg hadr (wsz w) (fun σ' => (ei_size .add hw hW hopr σ').1)
      (fun σ' => (ei_size .add hw hW hopr σ').2) hmod o.n hdsp hrd hz hb
      hf (hce.read σ s.data.regs (hA _)) hsp (hwr hce)
  · -- short: `66 [REX] 83 ModRM(3, /d, d) ib`, width 16
    obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, hW, hmod, hreg, hce, hl, hL⟩ :=
      ri_decode hm hrip (.inr rfl) d op83_facts hrex o.digit (cdigit_lt o) hbsq (by simp) hbytes
        hcan
    have hopr' : _get_prefixes_opr pf = 0x66#8 := by simpa [Enc.opsz] using hopr
    simp only [leBytes_length] at hl hL
    rw [hfde, hl]
    have hb := imm_short _ hv
    have hrd := imm_read hm hrip
      (P := [0x66] ++ rx ++ [0x83, Enc.modrm 3 o.digit (Enc.regCode d).num]) (.inl rfl) hbsq
      hbytes hcan
    simp only [List.length_append, List.length_cons, List.length_nil] at hrd
    have hdsp := fun sr tr => cdispatch83 o pf (rxv rx) _ hlck (by rw [hreg]) sr tr
    have hsp : ∀ σ', (gpr_arith_logic_spec 2 o.n ((s.data.regs.get d).setWidth 64)
        ((BitVec.ofInt 16 (immV inferInstance (Host.addrOf k) bs e)).setWidth 64)
          f).run σ' = .ok ((o.res (s.data.regs.get d) y (cfIn f)).setWidth 64,
            o.flags (s.data.regs.get d) y (cfIn f) f, 0#32) σ' := by
      intro σ'
      rw [← hy]
      exact hspec σ'
    exact nalu_ei_exec_run hm _ 1 (by omega) (by omega) (by simpa [Enc.opsz] using hL)
      (fun j hj => hcan j (by simp [Enc.opsz] at hl ⊢; omega))
      hseg hadr 2 (fun σ' => (ei_size83 hW hopr' σ').1) (fun σ' => (ei_size83 hW hopr' σ').2)
      hmod o.n hdsp hrd (logext8 _) hb hf (hce.read σ s.data.regs (hA _)) hsp (hwr hce)

end KrakenRefinement.Sim.NarrowCarry
