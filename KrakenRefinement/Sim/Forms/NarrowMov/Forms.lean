import KrakenRefinement.Sim.Forms.NarrowMovx.Forms
import KrakenRefinement.Sim.Forms.NarrowMem.MovStore
import KrakenRefinement.Model.Forms.NarrowMov.Exec

/-!
# Stage T3 (`NarrowMov`): `mov r, r` and `mov r, [b + ix + e]` at widths 8 and 16

* `NarrowMovRR w`: `mov d, s` on two registers of width `w` = 8 (`al`..`r15b` and `ah`..`bh`) or
  16. The encoder emits `[66] [REX] 88/89 /r` (source in ModRM `reg`), or under `swap`
  `[66] [REX] 8A/8B /r` (destination in `reg`). The model's `x86_mov_op_en_mr`/`_rm`
  (`nmov_mr_exec_run`, `nmov_rm_exec_run`) copy the register at operand size 1 or 2 into the
  destination's low byte, high byte or low word, as Kraken's `Reg64s.set` does (`set_narrow`).
* `NarrowMovLoad w`: `mov d, [b + ix + e]` at address size 64, `d` any register of width `w`,
  base `b`, index none or any index register and scale, every displacement and hint
  (`[66] [REX] 8A/8B /r`). Kraken loads 1 or 2 bytes (`krAddrIx`, faulting outside its data
  memory); the model reads the same bytes (`operand_ix`, `rme_size1_run`/`rme_size2_run`).
No flag is read or written.
-/

open Kraken (Labels)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.MemSrc KrakenRefinement.Model.NarrowMov
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Narrow

namespace KrakenRefinement.Sim.NarrowMov

/-! ## The forms -/

/-- `mov d, s` on two registers of width `w`. -/
def NarrowMovRR (w : Width) (i : Instr) : Prop :=
  ∃ (aw : Width) (d s : Reg w), i = .regular aw w (.mov (.reg d) (.regOrMem (.reg s)))

/-- `mov d, [b + ix + e]` (address size 64) into a register of width `w`. -/
def NarrowMovLoad (w : Width) (i : Instr) : Prop :=
  ∃ (d : Reg w) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr),
    i = .regular .W64 w (.mov (.reg d) (.regOrMem (.mem ⟨some (.reg b), ix, e⟩)))

/-! ## Kraken -/

section Kraken
variable [Host] (k : Nat) (dat : MachineData) (P : MachineState → Prop)

theorem movRR_instrEffect (aw : Width) {w : Width} (d s : Reg w) :
    (instrEffect k (.regular aw w (.mov (.reg d) (.regOrMem (.reg s)))) dat).All P ↔
    P ⟨{ dat with regs := dat.regs.set d (dat.regs.get s) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

theorem movLoad_instrEffect {w : Width} (d : Reg w) (b : Reg64) (ix : Option AddrIndex)
    (e : ConstExpr) :
    (instrEffect k (.regular .W64 w (.mov (.reg d)
        (.regOrMem (.mem ⟨some (.reg b), ix, e⟩)))) dat).All P ↔
    (dat.load (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) w
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set d v },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

end Kraken

/-! ## Encoder -/

/-- The encoder's bytes for `mov d, s` at width 8 or 16: E-G (`88`/`89`, `s` in `reg`), or under
`swap` G-E (`8A`/`8B`, `d` in `reg`). -/
theorem enc_mov_rr {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {w : Width} (hw : Narrow w)
    {aw : Width} {d s : Reg w} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw w (.mov (.reg d) (.regOrMem (.reg s)))) = some bs) :
    (∃ rx, NarrowImul.rexRR s d = some rx ∧
      bs = (Enc.opsz w).1 ++ rx ++ Enc.byteOr w 0x88 0x89 ++
        [Enc.modrm 3 (Enc.regCode s).num (Enc.regCode d).num]) ∨
    (∃ rx, NarrowImul.rexRR d s = some rx ∧
      bs = (Enc.opsz w).1 ++ rx ++ Enc.byteOr w 0x8a 0x8b ++
        [Enc.modrm 3 (Enc.regCode d).num (Enc.regCode s).num]) := by
  cases hsw : h.swap
  · left
    refine enc_rr ?_ he
    rcases hw with rfl | rfl <;>
      simp [Enc.encodeAt, Enc.operationForms, Enc.movOp, hsw, Enc.opsz]
  · right
    refine enc_rr ?_ he
    rcases hw with rfl | rfl <;>
      simp [Enc.encodeAt, Enc.operationForms, Enc.movOp, hsw, Enc.opsz]

variable [SailChoice]

omit [SailChoice] in
theorem sw_sw {w : Width} (hw : Narrow w) (x : BitVec w.bits) : (x.setWidth 64).setWidth w.bits = x := by
  rcases hw with rfl | rfl <;> simp

/-- The opcode byte of `mov` at width `w`, with its decode facts. -/
theorem movOpc {w : Width} (hw : Narrow w) (b f : UInt8) (hb : OpFacts b) (hf : OpFacts f)
    (hbf : b.toBitVec ≠ f.toBitVec) :
    ∃ op : UInt8, Enc.byteOr w b.toNat f.toNat = [op] ∧ OpFacts op ∧
      (op.toBitVec = b.toBitVec ∨ op.toBitVec = f.toBitVec) ∧
      ∀ {rex : BitVec 8} {pf : BitVec 52}, logbitp_bits 3 rex = false →
        _get_prefixes_opr pf = (if (Enc.opsz w).1 = [] then 0#8 else 0x66#8) → ∀ σ : XState,
        (select_operand_size .Mode_64bit (op.toBitVec == b.toBitVec) rex false pf false false
          false).run σ = .ok ((wsz w : Nat) : Int) σ := by
  rcases hw with rfl | rfl
  · exact ⟨b, by simp [Enc.byteOr], hb, .inl rfl, fun _ _ σ => by simp [select_operand_size, wsz]⟩
  · refine ⟨f, by simp [Enc.byteOr], hf, .inr rfl, fun hW hopr σ => ?_⟩
    have : (f.toBitVec == b.toBitVec) = false := by simpa using fun h => hbf h.symm
    simp [select_operand_size, in_64bit_mode, hW, hopr, Enc.opsz, wsz, this]

omit [SailChoice] in
theorem instrSim_movRR {w : Width} (hw : Narrow w) : InstrSimFor Enc.enc (NarrowMovRR w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  rw [movRR_instrEffect, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hlog := hm.log_register_writes
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  have hfin : ∀ {V : BitVec 64}, V = (s.data.regs.get r).setWidth 64 →
      (x86_fetch_decode_execute ()).run σ = .ok ()
        { σ with regs := Std.ExtDHashMap.insert (gprSet σ.regs d.base
          (nmerge s.data.regs d (V.setWidth w.bits))) .rip (s.pc.toBitVec + BitVec.ofNat 64 bs.length) } →
      ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
    rintro V rfl hrun
    exact sim_gpr_rip hR d.base hrun hQ
      (by simp only; rw [sw_sw hw, set_narrow hw]) rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1
  rcases enc_mov_rr hw hbs with ⟨rx, hrex, hbsq⟩ | ⟨rx, hrex, hbsq⟩
  · obtain ⟨op, hop, hfa, hopv, hsz⟩ := movOpc hw 0x88 0x89 ⟨by decide, by decide, by decide,
      by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide, by decide⟩ (by decide)
    rw [show Enc.byteOr w 0x88 0x89 = [op] from hop] at hbsq
    obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, hW, hmod, hcs, hcd, hL⟩ :=
      rr_decode hm hR.pc.1 hw r d hfa hrex hbsq hbytes hcan
    have hrun := nmov_mr_exec_run bs.length hL (fun j hj => hcan j hj) hlck hseg hadr op.toBitVec
      hopv (wsz w) (hsz hW hopr) hmod (hcs.read σ s.data.regs (hA _))
      (hcd.write σ s.data.regs _ hlog (hA _))
      (by rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hlog)
    exact hfin rfl (hfde.trans hrun)
  · obtain ⟨op, hop, hfa, hopv, hsz⟩ := movOpc hw 0x8a 0x8b ⟨by decide, by decide, by decide,
      by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide, by decide⟩ (by decide)
    rw [show Enc.byteOr w 0x8a 0x8b = [op] from hop] at hbsq
    obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, hW, hmod, hcd, hcs, hL⟩ :=
      rr_decode hm hR.pc.1 hw d r hfa hrex hbsq hbytes hcan
    have hrun := nmov_rm_exec_run (sib := 0#8) hm bs.length 0 (by decide) (by omega)
      (fun j hj => hcan j (by omega)) hlck hseg hadr op.toBitVec hopv (wsz w) (hsz hW hopr)
      (fun seg _ => operand_reg_run _ seg true false _ hmod (hcs.read σ s.data.regs (hA _)))
      (hcd.write σ s.data.regs _ hlog (hA _))
    exact hfin (by simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]) (hfde.trans hrun)

omit [SailChoice] in
theorem load_val {n m : Nat} (hm : m ≤ 64) (v : Int) (hn : n = m) :
    (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend (BitVec.ofInt n v) 256)
      512) 64).setWidth m = BitVec.ofInt m v := by
  subst hn
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, hi,
    show i < 64 by omega]

omit [SailChoice] in
theorem instrSim_movLoad8 : InstrSimFor Enc.enc (NarrowMovLoad .W8) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix rfl hbs
  change AShape _ _ ([] ++ rx ++ [0x8a]) (Enc.regCode d).num b ix e T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, hnd, hrx⟩ := rex_rxv hrex
  rw [movLoad_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load8_all hstep
  rw [← hlen] at hl1 hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hlog := hm.log_register_writes
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, -⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  have hcd : NCorr .W8 d (reg_index (BitVec.ofNat 3 (Enc.regCode d).num) (rxv rx) 2#2) (rxv rx) :=
    ncorr_enc (.inl rfl) d (by rw [show BitVec.toNatInt (2#2) = 2 from rfl]; exact hRb)
      (fun h => hnd (by simp [h])) (fun h => rex_noforbid hrex (by simp [h]))
  have hm0 := hmb 0 (by decide)
  simp only [BitVec.add_zero] at hm0
  have hrun := nmov_rm_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega)) hlck hseg
    hadr 0x8A#8 (.inl rfl) 1 (fun σ' => by simp [select_operand_size])
    (fun seg hs => operand_mem_run hm 1 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size1_run hm hrip (by simpa using hcw 0 (by decide)) (fun j => (bs1[j]?.getD 0).toBitVec) hm0 seg hs _ _ _))
    (by rw [hreg]; exact hcd.write σ s.data.regs _ hlog (hR.regs.1 _))
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  refine sim_gpr_rip hR d.base hrun' hQ ?_ rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1
  simp only
  rw [set_narrow (.inl rfl), rbAccN_ofBytes, load_val (m := 8) (by decide) _ rfl]

omit [SailChoice] in
theorem instrSim_movLoad16 : InstrSimFor Enc.enc (NarrowMovLoad .W16) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix rfl hbs
  change AShape _ _ ([0x66] ++ rx ++ [0x8b]) (Enc.regCode d).num b ix e T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, hnd, hrx⟩ := rex_rxv hrex
  rw [movLoad_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load16_all hstep
  rw [← hlen] at hl1 hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hlog := hm.log_register_writes
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr⟩ := decode_one hm hrip (pre := [0x66]) (Or.inr rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  have hcd : NCorr .W16 d (reg_index (BitVec.ofNat 3 (Enc.regCode d).num) (rxv rx) 2#2)
      (rxv rx) :=
    ncorr_enc (.inr rfl) d (by rw [show BitVec.toNatInt (2#2) = 2 from rfl]; exact hRb)
      (fun h => hnd (by simp [h])) (fun h => rex_noforbid hrex (by simp [h]))
  have hrun := nmov_rm_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega)) hlck hseg
    hadr 0x8B#8 (.inr rfl) 2
    (fun σ' => by simp [select_operand_size, in_64bit_mode, hW,
      show _get_prefixes_opr pf = 0x66#8 by simpa using hopr])
    (fun seg hs => operand_mem_run hm 2 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size2_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _))
    (by rw [hreg]; exact hcd.write σ s.data.regs _ hlog (hR.regs.1 _))
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  refine sim_gpr_rip hR d.base hrun' hQ ?_ rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1
  simp only
  rw [set_narrow (.inr rfl), rbAccN_ofBytes, load_val (m := 16) (by decide) _ rfl]

end KrakenRefinement.Sim.NarrowMov
