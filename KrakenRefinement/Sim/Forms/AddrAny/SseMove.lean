import KrakenRefinement.Sim.Forms.AddrAny.EncX

/-!
# Stage S7: legacy SSE moves with any address-size-64 memory operand

`SseMovLoadAny`, `SseMovStoreAny`: `SseMovLoad`, `SseMovStore` (`Sim/Forms/Sse/MoveMem.lean`,
`movups`/`movaps`/`movdqu`/`movdqa` between an xmm register and 16 bytes of memory) with the
operand `[b + ix + e]` replaced by any `mA : AddrExpr` (rip-relative, base-less). The proofs are
those of `instrSim_sseLoadRow`/`instrSim_sseStoreRow` with `enc_sseMemAny`, `operand_any` and
`gshape_split` in place of `enc_sseMem`, `operand_ix` and `cshape_split`; the model's handler
reads the effective address with no immediate after the displacement (`0#3`), so the
rip-relative base is the end of the instruction. As for the base-register forms, Kraken's step
is `gp_unaligned` (`False`) at an unaligned address for `movaps`/`movdqa`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Sse
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse

namespace KrakenRefinement.Sim.AddrAny

/-! ## The forms -/

/-- `movups`, `movaps`, `movdqu` or `movdqa` from any memory operand to an xmm register. -/
def SseMovLoadAny (i : Instr) : Prop :=
  ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.movups (.avx (.xmm a)) (.mem mA)) ∨
    i = .avx .W64 .W128 (.movaps (.avx (.xmm a)) (.mem mA)) ∨
    i = .avx .W64 .W128 (.movdqu (.avx (.xmm a)) (.mem mA)) ∨
    i = .avx .W64 .W128 (.movdqa (.avx (.xmm a)) (.mem mA))

/-- `movups`, `movaps`, `movdqu` or `movdqa` from an xmm register to any memory operand. -/
def SseMovStoreAny (i : Instr) : Prop :=
  ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.movups (.mem mA) (.avx (.xmm a))) ∨
    i = .avx .W64 .W128 (.movaps (.mem mA) (.avx (.xmm a))) ∨
    i = .avx .W64 .W128 (.movdqu (.mem mA) (.avx (.xmm a))) ∨
    i = .avx .W64 .W128 (.movdqa (.mem mA) (.avx (.xmm a)))

/-! ## Encoding -/

theorem enc_sseLoadMemAny {L : Labels} {ad : Int64} {pre : List UInt8} {ld st : UInt8}
    {h : Enc.Hint} {a : RegMm} {mA : AddrExpr} {bs : List UInt8}
    (he : Enc.sseMove pre ld st .W64 h (.avx (.xmm a)) (.mem mA) >>= Enc.firstFit L ad =
      some bs) :
    Enc.mmNum a < 16 ∧ AOk mA ∧ ∃ rx,
      Enc.rex false (decide (8 ≤ Enc.mmNum a)) (ixX mA.idx) (baseB mA) false false = some rx ∧
      GShape L ad (pre ++ rx ++ [0x0f, ld]) (Enc.mmNum a) mA [] bs := by
  simp only [Enc.sseMove] at he
  cases hv : Enc.vecNum (.xmm a) with
  | none => simp [hv] at he
  | some n =>
    obtain ⟨rfl, h16⟩ := vecNum_xmm hv
    simp only [hv, Option.bind_eq_bind, Option.bind_some] at he
    obtain ⟨hok, rx, T, hrex, hT, hsh⟩ := enc_sseMemAny (pre := pre) (opc := ld) (tl := []) he
    obtain rfl := tail_nil hT
    exact ⟨h16, hok, rx, hrex, hsh⟩

theorem enc_sseStoreMemAny {L : Labels} {ad : Int64} {pre : List UInt8} {ld st : UInt8}
    {h : Enc.Hint} {a : RegMm} {mA : AddrExpr} {bs : List UInt8}
    (he : Enc.sseMove pre ld st .W64 h (.mem mA) (.avx (.xmm a)) >>= Enc.firstFit L ad =
      some bs) :
    Enc.mmNum a < 16 ∧ AOk mA ∧ ∃ rx,
      Enc.rex false (decide (8 ≤ Enc.mmNum a)) (ixX mA.idx) (baseB mA) false false = some rx ∧
      GShape L ad (pre ++ rx ++ [0x0f, st]) (Enc.mmNum a) mA [] bs := by
  simp only [Enc.sseMove] at he
  cases hv : Enc.vecNum (.xmm a) with
  | none => simp [hv] at he
  | some n =>
    obtain ⟨rfl, h16⟩ := vecNum_xmm hv
    simp only [hv, Option.bind_eq_bind, Option.bind_some] at he
    obtain ⟨hok, rx, T, hrex, hT, hsh⟩ := enc_sseMemAny (pre := pre) (opc := st) (tl := []) he
    obtain rfl := tail_nil hT
    exact ⟨h16, hok, rx, hrex, hsh⟩

/-! ## Kraken's effects -/

section Kraken
variable [Host] (k : Nat) (a : RegMm) (mA : AddrExpr) (dat : MachineData)
  (P : MachineState → Prop)

/-- Kraken's legacy SSE load of `xmm a` from `mA`, alignment check `ca`. -/
abbrev loadEffAny (ca : Bool) : Effects :=
  dat.loadAvx (krAddrAny dat.regs mA (rngOf k)) .W128
    (fun v d' => .done ⟨{ d' with zmms := d'.zmms.set512 a ((d'.zmms.get512 a).replaceLow v) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) ca

/-- Kraken's legacy SSE store of `xmm a` to `mA`, alignment check `ca`. -/
abbrev storeEffAny (ca : Bool) : Effects :=
  dat.storeAvx (krAddrAny dat.regs mA (rngOf k)) (w := .W128) ((dat.zmms.get512 a).take 128)
    (fun d' => .done ⟨d', Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) ca

end Kraken

/-! ## One row: a mnemonic in one direction -/

/-- The simulation of the load form of one mnemonic `mk` (mandatory prefix `pre`, load opcode
`ld`, Kraken alignment check `ca`), given the model's dispatch of `ld` to a load handler. -/
theorem instrSim_sseLoadRowAny (mk : AvxRegOrMem .W128 → AvxRegOrMem .W128 → AvxOperation .W128)
    (pre : List UInt8) (ld st : UInt8) (mp : BitVec 8) (ca : Bool)
    (henc : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.sseMove pre ld st aw h.1 d s)
    (heff : ∀ [Host] k a mA dat P, (instrEffect k (.avx .W64 .W128
      (mk (.avx (.xmm a)) (.mem mA))) dat).All P ↔ (loadEffAny k a mA dat ca).All P)
    (hpre : pre = [] ∨ pre = [0x66] ∨ pre = [0xF3])
    (hokL : ∀ n, compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit ld.toBitVec
      (pfPre pre n) = mp ∧ two_byte_opcode_modr_m_p .Mode_64bit mp ld.toBitVec = true)
    (hcrL : (ld.toBitVec == 32#8 || (ld.toBitVec == 33#8 || (ld.toBitVec == 34#8 ||
      ld.toBitVec == 35#8))) = false)
    (hdL : ∀ [SailChoice] (σ : XState), UserMode64 σ → ∀ sr tr pf rex modrm sib,
      _get_prefixes_lck pf = 0 → ∃ f, (f = x86_movups_movupd_movdqu_op_en_rm ∨
        f = x86_movaps_movapd_op_en_rm ∨ f = x86_movdqa_to_xmm) ∧
      (two_byte_opcode_execute .Mode_64bit sr tr pf mp rex ld.toBitVec modrm sib).run σ =
        (f .Mode_64bit sr tr pf rex ld.toBitVec modrm sib).run σ) :
    InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
      i = .avx .W64 .W128 (mk (.avx (.xmm a)) (.mem mA))) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨a, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := encX_avx hbs
  erw [henc] at hbs'
  obtain ⟨ha, hok, rx, hrex, hsh⟩ := enc_sseLoadMemAny hbs'
  obtain ⟨-, hR', hX, hB, -, hrx⟩ := rex_rxv hrex
  have hrxl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  rw [heff] at hstep
  obtain ⟨-, bs1, hl1, hstep⟩ := loadAvx_all hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]] at hl1
  rw [← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hpl : pre.length ≤ 1 := by rcases hpre with rfl | rfl | rfl <;> simp
  obtain ⟨M, hM⟩ : ∃ M, M = (pre ++ rx ++ [(0x0f : UInt8), ld]).length + 1 + sN :=
    ⟨_, rfl⟩
  have hP : (pre ++ rx ++ [(0x0f : UInt8), ld]).length = pre.length + rx.length + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  rw [hP] at hl hM
  simp only [List.length_nil, Nat.add_zero] at hl
  have hl' : bs.length = M + n := by omega
  have hMl : M ≤ 6 := by omega
  obtain ⟨pf, hadr, hseg, hlck, hfde⟩ := decode_sse_m hm hrip hpre hrx ⟨t, ht⟩ hbytes sN
    (by rw [hP]; omega) (fun j hj => hcan j (by rw [hP] at hj; omega)) mp hokL hcrL hmbm hsib M
    (by rw [hP]; omega)
  obtain ⟨f, hf, hd⟩ := hdL σ hm (s.pc.toBitVec.setWidth 48)
    ((s.pc.toBitVec + BitVec.ofNat 64 M).setWidth 48) pf (rxv rx)
    (Enc.modrm md (Enc.mmNum a) (rmG mA)).toBitVec sb hlck
  have hrun := sse_load_mem_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega)) hadr
    hseg hmod3 (hea M 0#3 (by rw [hP]; omega) rfl) (fun j hj => hcw j (by omega))
    (fun j => (bs1[j]?.getD 0).toBitVec) hmb
    hz ld.toBitVec f hf
  rw [hreg, regIdx_vec (k := 2#2) (Enc.mmNum a) ha hR', rbAccN_ofBytes,
    xmmLoad_zmmVec σ _ a ha] at hrun
  rw [← hl'] at hrun
  exact sim_zmm_rip hR (hfde.trans (hd.trans hrun)) hQ rfl rfl rfl rfl rfl
    (by rw [hpc]; generalize bs.length = L; simp) hC.1

/-- The simulation of the store form of one mnemonic `mk` (mandatory prefix `pre`, store opcode
`st`, Kraken alignment check `ca`), given the model's dispatch of `st` to a store handler. -/
theorem instrSim_sseStoreRowAny (mk : AvxRegOrMem .W128 → AvxRegOrMem .W128 → AvxOperation .W128)
    (pre : List UInt8) (ld st : UInt8) (mp : BitVec 8) (ca : Bool)
    (henc : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.sseMove pre ld st aw h.1 d s)
    (heff : ∀ [Host] k a mA dat P, (instrEffect k (.avx .W64 .W128
      (mk (.mem mA) (.avx (.xmm a)))) dat).All P ↔ (storeEffAny k a mA dat ca).All P)
    (hpre : pre = [] ∨ pre = [0x66] ∨ pre = [0xF3])
    (hokS : ∀ n, compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit st.toBitVec
      (pfPre pre n) = mp ∧ two_byte_opcode_modr_m_p .Mode_64bit mp st.toBitVec = true)
    (hcrS : (st.toBitVec == 32#8 || (st.toBitVec == 33#8 || (st.toBitVec == 34#8 ||
      st.toBitVec == 35#8))) = false)
    (hdS : ∀ [SailChoice] (σ : XState), UserMode64 σ → ∀ sr tr pf rex modrm sib,
      _get_prefixes_lck pf = 0 → ∃ f, (f = x86_movups_movupd_movdqu_op_en_mr ∨
        f = x86_movaps_movapd_op_en_mr ∨ f = x86_movdqa_from_xmm) ∧
      (two_byte_opcode_execute .Mode_64bit sr tr pf mp rex st.toBitVec modrm sib).run σ =
        (f .Mode_64bit sr tr pf rex st.toBitVec modrm sib).run σ) :
    InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
      i = .avx .W64 .W128 (mk (.mem mA) (.avx (.xmm a)))) := by
  intro _ _ hints k i s σ Q hk hS he hpc hE hR hstep
  obtain ⟨a, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc hE hR
  have hbs' := encX_avx hbs
  erw [henc] at hbs'
  obtain ⟨ha, hok, rx, hrex, hsh⟩ := enc_sseStoreMemAny hbs'
  obtain ⟨-, hR', hX, hB, -, hrx⟩ := rex_rxv hrex
  have hrxl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  rw [heff] at hstep
  obtain ⟨-, ⟨bs1, hl1⟩, hstep⟩ := storeAvx_all hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]] at hl1
  rw [← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hpl : pre.length ≤ 1 := by rcases hpre with rfl | rfl | rfl <;> simp
  obtain ⟨M, hM⟩ : ∃ M, M = (pre ++ rx ++ [(0x0f : UInt8), st]).length + 1 + sN :=
    ⟨_, rfl⟩
  have hP : (pre ++ rx ++ [(0x0f : UInt8), st]).length = pre.length + rx.length + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  rw [hP] at hl hM
  simp only [List.length_nil, Nat.add_zero] at hl
  have hl' : bs.length = M + n := by omega
  have hMl : M ≤ 6 := by omega
  obtain ⟨pf, hadr, hseg, hlck, hfde⟩ := decode_sse_m hm hrip hpre hrx ⟨t, ht⟩ hbytes sN
    (by rw [hP]; omega) (fun j hj => hcan j (by rw [hP] at hj; omega)) mp hokS hcrS hmbm hsib M
    (by rw [hP]; omega)
  obtain ⟨f, hf, hd⟩ := hdS σ hm (s.pc.toBitVec.setWidth 48)
    ((s.pc.toBitVec + BitVec.ofNat 64 M).setWidth 48) pf (rxv rx)
    (Enc.modrm md (Enc.mmNum a) (rmG mA)).toBitVec sb hlck
  have hrun := sse_store_mem_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega)) hadr
    hseg hmod3 (hea M 0#3 (by rw [hP]; omega) rfl) (fun j hj => hcw j (by omega)) hz st.toBitVec f hf
  have ea : (BitVec.ofNat 4 (Enc.mmNum a)).toNat = mmIdx a := by
    rw [mmIdx_eq, BitVec.toNat_ofNat]; omega
  rw [hreg, regIdx_vec (k := 2#2) (Enc.mmNum a) ha hR', xmmVal_zmmVec _ a ha, ← hl'] at hrun
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]]
    at hQ hC
  exact sim_store16_rip hR hE (mem_of_loadBytesN hl1) (hfde.trans (hd.trans hrun)) hQ rfl rfl rfl
    rfl rfl (by rw [hpc]; generalize bs.length = L; simp) hC.1

/-! ## The eight rows -/

theorem instrSim_movupsLoadAny : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.movups (.avx (.xmm a)) (.mem mA))) :=
  instrSim_sseLoadRowAny .movups [] 0x10 0x11 0x00#8 false (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl) (.inl rfl) (by decide) (by decide)
    (fun σ h _ _ _ _ _ _ hlck => ⟨_, .inl rfl, by
      rw [show (0x10 : UInt8).toBitVec = 0x10#8 from rfl, Model.Sse.dispatch_10,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

theorem instrSim_movupsStoreAny : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.movups (.mem mA) (.avx (.xmm a)))) :=
  instrSim_sseStoreRowAny .movups [] 0x10 0x11 0x00#8 false (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl) (.inl rfl) (by decide) (by decide)
    (fun σ h _ _ _ _ _ _ hlck => ⟨_, .inl rfl, by
      rw [show (0x11 : UInt8).toBitVec = 0x11#8 from rfl, Model.Sse.dispatch_11,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

theorem instrSim_movapsLoadAny : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.movaps (.avx (.xmm a)) (.mem mA))) :=
  instrSim_sseLoadRowAny .movaps [] 0x28 0x29 0x00#8 true (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl) (.inl rfl) (by decide) (by decide)
    (fun σ h _ _ _ _ _ _ hlck => ⟨_, .inr (.inl rfl), by
      rw [show (0x28 : UInt8).toBitVec = 0x28#8 from rfl, Model.Sse.dispatch_28,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

theorem instrSim_movapsStoreAny : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.movaps (.mem mA) (.avx (.xmm a)))) :=
  instrSim_sseStoreRowAny .movaps [] 0x28 0x29 0x00#8 true (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl) (.inl rfl) (by decide) (by decide)
    (fun σ h _ _ _ _ _ _ hlck => ⟨_, .inr (.inl rfl), by
      rw [show (0x29 : UInt8).toBitVec = 0x29#8 from rfl, Model.Sse.dispatch_29,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

theorem instrSim_movdquLoadAny : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.movdqu (.avx (.xmm a)) (.mem mA))) :=
  instrSim_sseLoadRowAny .movdqu [0xf3] 0x6f 0x7f 0xF3#8 false (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl) (.inr (.inr rfl)) (by decide) (by decide)
    (fun σ h _ _ _ _ _ _ hlck => ⟨_, .inl rfl, by
      rw [show (0x6f : UInt8).toBitVec = 0x6F#8 from rfl, dispatch_F3_6F,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

theorem instrSim_movdquStoreAny : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.movdqu (.mem mA) (.avx (.xmm a)))) :=
  instrSim_sseStoreRowAny .movdqu [0xf3] 0x6f 0x7f 0xF3#8 false (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl) (.inr (.inr rfl)) (by decide) (by decide)
    (fun σ h _ _ _ _ _ _ hlck => ⟨_, .inl rfl, by
      rw [show (0x7f : UInt8).toBitVec = 0x7F#8 from rfl, dispatch_F3_7F,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

theorem instrSim_movdqaLoadAny : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.movdqa (.avx (.xmm a)) (.mem mA))) :=
  instrSim_sseLoadRowAny .movdqa [0x66] 0x6f 0x7f 0x66#8 true (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl) (.inr (.inl rfl)) (by decide) (by decide)
    (fun σ h _ _ _ _ _ _ hlck => ⟨_, .inr (.inr rfl), by
      rw [show (0x6f : UInt8).toBitVec = 0x6F#8 from rfl, dispatch_66_6F,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

theorem instrSim_movdqaStoreAny : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.movdqa (.mem mA) (.avx (.xmm a)))) :=
  instrSim_sseStoreRowAny .movdqa [0x66] 0x6f 0x7f 0x66#8 true (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl) (.inr (.inl rfl)) (by decide) (by decide)
    (fun σ h _ _ _ _ _ _ hlck => ⟨_, .inr (.inr rfl), by
      rw [show (0x7f : UInt8).toBitVec = 0x7F#8 from rfl, dispatch_66_7F,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

theorem instrSim_sseMovLoadAny : InstrSimFor Enc.encX SseMovLoadAny := by
  refine instrSim_mono (fun i hi => ?_) (instrSim_or instrSim_movupsLoadAny (instrSim_or
    instrSim_movapsLoadAny (instrSim_or instrSim_movdquLoadAny instrSim_movdqaLoadAny)))
  obtain ⟨a, mA, h | h | h | h⟩ := hi
  · exact .inl ⟨a, mA, h⟩
  · exact .inr (.inl ⟨a, mA, h⟩)
  · exact .inr (.inr (.inl ⟨a, mA, h⟩))
  · exact .inr (.inr (.inr ⟨a, mA, h⟩))

theorem instrSim_sseMovStoreAny : InstrSimFor Enc.encX SseMovStoreAny := by
  refine instrSim_mono (fun i hi => ?_) (instrSim_or instrSim_movupsStoreAny (instrSim_or
    instrSim_movapsStoreAny (instrSim_or instrSim_movdquStoreAny instrSim_movdqaStoreAny)))
  obtain ⟨a, mA, h | h | h | h⟩ := hi
  · exact .inl ⟨a, mA, h⟩
  · exact .inr (.inl ⟨a, mA, h⟩)
  · exact .inr (.inr (.inl ⟨a, mA, h⟩))
  · exact .inr (.inr (.inr ⟨a, mA, h⟩))

end KrakenRefinement.Sim.AddrAny
