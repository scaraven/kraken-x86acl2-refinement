import KrakenRefinement.Sim.Forms.AddrAny.SseMove
import KrakenRefinement.Sim.Forms.AddrAny32X.VexMove
import KrakenRefinement.Sim.Lib.Sse67Decode

/-!
# Stage T2 (item 3): legacy SSE moves at address size 32

`SseMovLoadA32`, `SseMovStoreA32`: S7's `SseMovLoadAny`, `SseMovStoreAny`
(`Sim/Forms/AddrAny/SseMove.lean`) at address size 32 (`67 [pre] [REX] 0F op`), a base register
or none. The proofs are S7's with `enc_sseMemAny32`, `operand_any32`, `decode_sse_m67` and the
`67` twins of the model's handlers (`Model/Lib/Sse67.lean`). As at address size 64, Kraken's
step is `gp_unaligned` (`False`) at an unaligned address for `movaps`/`movdqa`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Sse
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse KrakenRefinement.Sim.AddrAny
open KrakenRefinement.Model.Sse67 KrakenRefinement.Sim.Sse67

namespace KrakenRefinement.Sim.AddrAny32X

/-! ## The forms -/

/-- `movups`, `movaps`, `movdqu` or `movdqa` to an xmm register from memory at address size 32
(no `rip` base). -/
def SseMovLoadA32 (i : Instr) : Prop :=
  ∃ (a : RegMm) (bo : Option Reg64) (ix : Option AddrIndex) (e : ConstExpr),
    i = .avx .W32 .W128 (.movups (.avx (.xmm a)) (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩)) ∨
    i = .avx .W32 .W128 (.movaps (.avx (.xmm a)) (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩)) ∨
    i = .avx .W32 .W128 (.movdqu (.avx (.xmm a)) (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩)) ∨
    i = .avx .W32 .W128 (.movdqa (.avx (.xmm a)) (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩))

/-- `movups`, `movaps`, `movdqu` or `movdqa` from an xmm register to memory at address size 32
(no `rip` base). -/
def SseMovStoreA32 (i : Instr) : Prop :=
  ∃ (a : RegMm) (bo : Option Reg64) (ix : Option AddrIndex) (e : ConstExpr),
    i = .avx .W32 .W128 (.movups (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩) (.avx (.xmm a))) ∨
    i = .avx .W32 .W128 (.movaps (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩) (.avx (.xmm a))) ∨
    i = .avx .W32 .W128 (.movdqu (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩) (.avx (.xmm a))) ∨
    i = .avx .W32 .W128 (.movdqa (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩) (.avx (.xmm a)))

/-! ## Encoding -/

theorem enc_sseLoadMem32 {L : Labels} {ad : Int64} {pre : List UInt8} {ld st : UInt8}
    {h : Enc.Hint} {a : RegMm} {mA : AddrExpr} {bs : List UInt8}
    (he : Enc.sseMove pre ld st .W32 h (.avx (.xmm a)) (.mem mA) >>= Enc.firstFit L ad =
      some bs) :
    Enc.mmNum a < 16 ∧ AOk mA ∧ mA.base ≠ some .rip ∧ ∃ rx,
      Enc.rex false (decide (8 ≤ Enc.mmNum a)) (ixX mA.idx) (baseB mA) false false = some rx ∧
      GShape L ad ([0x67] ++ pre ++ rx ++ [0x0f, ld]) (Enc.mmNum a)
        (dispA32 mA (@ConstExpr.interp! L mA.disp ⟨ad, ad + Int64.ofNat bs.length⟩).toInt) [] bs := by
  simp only [Enc.sseMove] at he
  cases hv : Enc.vecNum (.xmm a) with
  | none => simp [hv] at he
  | some n =>
    obtain ⟨rfl, h16⟩ := vecNum_xmm hv
    simp only [hv, Option.bind_eq_bind, Option.bind_some] at he
    obtain ⟨hok, hnr, rx, T, hrex, hT, hsh⟩ := enc_sseMemAny32 (pre := pre) (opc := ld) (tl := []) he
    obtain rfl := tail_nil hT
    exact ⟨h16, hok, hnr, rx, hrex, hsh⟩

theorem enc_sseStoreMem32 {L : Labels} {ad : Int64} {pre : List UInt8} {ld st : UInt8}
    {h : Enc.Hint} {a : RegMm} {mA : AddrExpr} {bs : List UInt8}
    (he : Enc.sseMove pre ld st .W32 h (.mem mA) (.avx (.xmm a)) >>= Enc.firstFit L ad =
      some bs) :
    Enc.mmNum a < 16 ∧ AOk mA ∧ mA.base ≠ some .rip ∧ ∃ rx,
      Enc.rex false (decide (8 ≤ Enc.mmNum a)) (ixX mA.idx) (baseB mA) false false = some rx ∧
      GShape L ad ([0x67] ++ pre ++ rx ++ [0x0f, st]) (Enc.mmNum a)
        (dispA32 mA (@ConstExpr.interp! L mA.disp ⟨ad, ad + Int64.ofNat bs.length⟩).toInt) [] bs := by
  simp only [Enc.sseMove] at he
  cases hv : Enc.vecNum (.xmm a) with
  | none => simp [hv] at he
  | some n =>
    obtain ⟨rfl, h16⟩ := vecNum_xmm hv
    simp only [hv, Option.bind_eq_bind, Option.bind_some] at he
    obtain ⟨hok, hnr, rx, T, hrex, hT, hsh⟩ := enc_sseMemAny32 (pre := pre) (opc := st) (tl := []) he
    obtain rfl := tail_nil hT
    exact ⟨h16, hok, hnr, rx, hrex, hsh⟩

/-! ## Kraken's effects -/

section Kraken
variable [Host] (k : Nat) (a : RegMm) (mA : AddrExpr) (dat : MachineData)
  (P : MachineState → Prop)

/-- Kraken's legacy SSE load of `xmm a` from `mA` at address size 32, alignment check `ca`. -/
abbrev sseLoadEff32 (ca : Bool) : Effects :=
  dat.loadAvx (krAddrAny32 dat.regs mA (rngOf k)) .W128
    (fun v d' => .done ⟨{ d' with zmms := d'.zmms.set512 a ((d'.zmms.get512 a).replaceLow v) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) ca

end Kraken

/-! ## One row: a mnemonic in one direction -/

/-- The simulation of the load form of one mnemonic `mk` (mandatory prefix `pre`, load opcode
`ld`, Kraken alignment check `ca`), given the model's dispatch of `ld` to a load handler. -/
theorem instrSim_sseLoadRow32 (mk : AvxRegOrMem .W128 → AvxRegOrMem .W128 → AvxOperation .W128)
    (pre : List UInt8) (ld st : UInt8) (mp : BitVec 8) (ca : Bool)
    (henc : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.sseMove pre ld st aw h.1 d s)
    (heff : ∀ [Host] k a mA dat P, (instrEffect k (.avx .W32 .W128
      (mk (.avx (.xmm a)) (.mem mA))) dat).All P ↔ (sseLoadEff32 k a mA dat ca).All P)
    (hpre : pre = [] ∨ pre = [0x66] ∨ pre = [0xF3])
    (hokL : ∀ n, compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit ld.toBitVec
      (pfPreA pre n) = mp ∧ two_byte_opcode_modr_m_p .Mode_64bit mp ld.toBitVec = true)
    (hcrL : (ld.toBitVec == 32#8 || (ld.toBitVec == 33#8 || (ld.toBitVec == 34#8 ||
      ld.toBitVec == 35#8))) = false)
    (hdL : ∀ [SailChoice] (σ : XState), UserMode64 σ → ∀ sr tr pf rex modrm sib,
      _get_prefixes_lck pf = 0 → ∃ f, (f = x86_movups_movupd_movdqu_op_en_rm ∨
        f = x86_movaps_movapd_op_en_rm ∨ f = x86_movdqa_to_xmm) ∧
      (two_byte_opcode_execute .Mode_64bit sr tr pf mp rex ld.toBitVec modrm sib).run σ =
        (f .Mode_64bit sr tr pf rex ld.toBitVec modrm sib).run σ) :
    InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
      i = .avx .W32 .W128 (mk (.avx (.xmm a)) (.mem mA))) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨a, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := encX_avx hbs
  erw [henc] at hbs'
  obtain ⟨ha, hok, hnr, rx, hrex, hsh⟩ := enc_sseLoadMem32 hbs'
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
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, -, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnr hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hpl : pre.length ≤ 1 := by rcases hpre with rfl | rfl | rfl <;> simp
  obtain ⟨M, hM⟩ : ∃ M, M = ([0x67] ++ pre ++ rx ++ [(0x0f : UInt8), ld]).length + 1 + sN :=
    ⟨_, rfl⟩
  have hP : ([0x67] ++ pre ++ rx ++ [(0x0f : UInt8), ld]).length = pre.length + rx.length + 3 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [hP] at hl hM
  simp only [List.length_nil, Nat.add_zero] at hl
  have hl' : bs.length = M + n := by omega
  have hMl : M ≤ 7 := by omega
  obtain ⟨pf, hadr, hseg, hlck, hfde⟩ := decode_sse_m67 hm hrip hpre hrx ⟨t, ht⟩ hbytes sN
    (by rw [hP]; omega) (fun j hj => hcan j (by rw [hP] at hj; omega)) mp hokL hcrL hmbm hsib M
    (by rw [hP]; omega)
  obtain ⟨f, hf, hd⟩ := hdL σ hm (s.pc.toBitVec.setWidth 48)
    ((s.pc.toBitVec + BitVec.ofNat 64 M).setWidth 48) pf (rxv rx)
    (Enc.modrm md (Enc.mmNum a) (rmG mA)).toBitVec sb hlck
  have hrun := sse_load_mem_run67 hm hrip M n hn (by omega) (fun j hj => hcan j (by omega)) hadr
    hseg hmod3 (hea M (by rw [hP]; omega)) (fun j hj => hcw j (by omega))
    (fun j => (bs1[j]?.getD 0).toBitVec) hmb
    hz ld.toBitVec f hf
  rw [hreg, regIdx_vec (k := 2#2) (Enc.mmNum a) ha hR', rbAccN_ofBytes,
    xmmLoad_zmmVec σ _ a ha] at hrun
  rw [← hl'] at hrun
  exact sim_zmm_rip hR (hfde.trans (hd.trans hrun)) hQ rfl rfl rfl rfl rfl
    (by rw [hpc]; generalize bs.length = L; simp) hC.1

/-- The simulation of the store form of one mnemonic `mk` (mandatory prefix `pre`, store opcode
`st`, Kraken alignment check `ca`), given the model's dispatch of `st` to a store handler. -/
theorem instrSim_sseStoreRow32 (mk : AvxRegOrMem .W128 → AvxRegOrMem .W128 → AvxOperation .W128)
    (pre : List UInt8) (ld st : UInt8) (mp : BitVec 8) (ca : Bool)
    (henc : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.sseMove pre ld st aw h.1 d s)
    (heff : ∀ [Host] k a mA dat P, (instrEffect k (.avx .W32 .W128
      (mk (.mem mA) (.avx (.xmm a)))) dat).All P ↔ (storeEff32 k a mA dat ca).All P)
    (hpre : pre = [] ∨ pre = [0x66] ∨ pre = [0xF3])
    (hokS : ∀ n, compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit st.toBitVec
      (pfPreA pre n) = mp ∧ two_byte_opcode_modr_m_p .Mode_64bit mp st.toBitVec = true)
    (hcrS : (st.toBitVec == 32#8 || (st.toBitVec == 33#8 || (st.toBitVec == 34#8 ||
      st.toBitVec == 35#8))) = false)
    (hdS : ∀ [SailChoice] (σ : XState), UserMode64 σ → ∀ sr tr pf rex modrm sib,
      _get_prefixes_lck pf = 0 → ∃ f, (f = x86_movups_movupd_movdqu_op_en_mr ∨
        f = x86_movaps_movapd_op_en_mr ∨ f = x86_movdqa_from_xmm) ∧
      (two_byte_opcode_execute .Mode_64bit sr tr pf mp rex st.toBitVec modrm sib).run σ =
        (f .Mode_64bit sr tr pf rex st.toBitVec modrm sib).run σ) :
    InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
      i = .avx .W32 .W128 (mk (.mem mA) (.avx (.xmm a)))) := by
  intro _ _ hints k i s σ Q hk hS he hpc hE hR hstep
  obtain ⟨a, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc hE hR
  have hbs' := encX_avx hbs
  erw [henc] at hbs'
  obtain ⟨ha, hok, hnr, rx, hrex, hsh⟩ := enc_sseStoreMem32 hbs'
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
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, -, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnr hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hpl : pre.length ≤ 1 := by rcases hpre with rfl | rfl | rfl <;> simp
  obtain ⟨M, hM⟩ : ∃ M, M = ([0x67] ++ pre ++ rx ++ [(0x0f : UInt8), st]).length + 1 + sN :=
    ⟨_, rfl⟩
  have hP : ([0x67] ++ pre ++ rx ++ [(0x0f : UInt8), st]).length = pre.length + rx.length + 3 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [hP] at hl hM
  simp only [List.length_nil, Nat.add_zero] at hl
  have hl' : bs.length = M + n := by omega
  have hMl : M ≤ 7 := by omega
  obtain ⟨pf, hadr, hseg, hlck, hfde⟩ := decode_sse_m67 hm hrip hpre hrx ⟨t, ht⟩ hbytes sN
    (by rw [hP]; omega) (fun j hj => hcan j (by rw [hP] at hj; omega)) mp hokS hcrS hmbm hsib M
    (by rw [hP]; omega)
  obtain ⟨f, hf, hd⟩ := hdS σ hm (s.pc.toBitVec.setWidth 48)
    ((s.pc.toBitVec + BitVec.ofNat 64 M).setWidth 48) pf (rxv rx)
    (Enc.modrm md (Enc.mmNum a) (rmG mA)).toBitVec sb hlck
  have hrun := sse_store_mem_run67 hm hrip M n hn (by omega) (fun j hj => hcan j (by omega)) hadr
    hseg hmod3 (hea M (by rw [hP]; omega)) (fun j hj => hcw j (by omega)) hz st.toBitVec f hf
  have ea : (BitVec.ofNat 4 (Enc.mmNum a)).toNat = mmIdx a := by
    rw [mmIdx_eq, BitVec.toNat_ofNat]; omega
  rw [hreg, regIdx_vec (k := 2#2) (Enc.mmNum a) ha hR', xmmVal_zmmVec _ a ha, ← hl'] at hrun
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]]
    at hQ hC
  exact sim_store16_rip hR hE (mem_of_loadBytesN hl1) (hfde.trans (hd.trans hrun)) hQ rfl rfl rfl
    rfl rfl (by rw [hpc]; generalize bs.length = L; simp) hC.1

/-! ## The eight rows -/

theorem instrSim_movupsLoadA32Any : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W32 .W128 (.movups (.avx (.xmm a)) (.mem mA))) :=
  instrSim_sseLoadRow32 .movups [] 0x10 0x11 0x00#8 false (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl) (.inl rfl) (by decide) (by decide)
    (fun σ h _ _ _ _ _ _ hlck => ⟨_, .inl rfl, by
      rw [show (0x10 : UInt8).toBitVec = 0x10#8 from rfl, Model.Sse.dispatch_10,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

theorem instrSim_movupsStoreA32Any : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W32 .W128 (.movups (.mem mA) (.avx (.xmm a)))) :=
  instrSim_sseStoreRow32 .movups [] 0x10 0x11 0x00#8 false (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl) (.inl rfl) (by decide) (by decide)
    (fun σ h _ _ _ _ _ _ hlck => ⟨_, .inl rfl, by
      rw [show (0x11 : UInt8).toBitVec = 0x11#8 from rfl, Model.Sse.dispatch_11,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

theorem instrSim_movapsLoadA32Any : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W32 .W128 (.movaps (.avx (.xmm a)) (.mem mA))) :=
  instrSim_sseLoadRow32 .movaps [] 0x28 0x29 0x00#8 true (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl) (.inl rfl) (by decide) (by decide)
    (fun σ h _ _ _ _ _ _ hlck => ⟨_, .inr (.inl rfl), by
      rw [show (0x28 : UInt8).toBitVec = 0x28#8 from rfl, Model.Sse.dispatch_28,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

theorem instrSim_movapsStoreA32Any : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W32 .W128 (.movaps (.mem mA) (.avx (.xmm a)))) :=
  instrSim_sseStoreRow32 .movaps [] 0x28 0x29 0x00#8 true (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl) (.inl rfl) (by decide) (by decide)
    (fun σ h _ _ _ _ _ _ hlck => ⟨_, .inr (.inl rfl), by
      rw [show (0x29 : UInt8).toBitVec = 0x29#8 from rfl, Model.Sse.dispatch_29,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

theorem instrSim_movdquLoadA32Any : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W32 .W128 (.movdqu (.avx (.xmm a)) (.mem mA))) :=
  instrSim_sseLoadRow32 .movdqu [0xf3] 0x6f 0x7f 0xF3#8 false (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl) (.inr (.inr rfl)) (by decide) (by decide)
    (fun σ h _ _ _ _ _ _ hlck => ⟨_, .inl rfl, by
      rw [show (0x6f : UInt8).toBitVec = 0x6F#8 from rfl, dispatch_F3_6F,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

theorem instrSim_movdquStoreA32Any : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W32 .W128 (.movdqu (.mem mA) (.avx (.xmm a)))) :=
  instrSim_sseStoreRow32 .movdqu [0xf3] 0x6f 0x7f 0xF3#8 false (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl) (.inr (.inr rfl)) (by decide) (by decide)
    (fun σ h _ _ _ _ _ _ hlck => ⟨_, .inl rfl, by
      rw [show (0x7f : UInt8).toBitVec = 0x7F#8 from rfl, dispatch_F3_7F,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

theorem instrSim_movdqaLoadA32Any : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W32 .W128 (.movdqa (.avx (.xmm a)) (.mem mA))) :=
  instrSim_sseLoadRow32 .movdqa [0x66] 0x6f 0x7f 0x66#8 true (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl) (.inr (.inl rfl)) (by decide) (by decide)
    (fun σ h _ _ _ _ _ _ hlck => ⟨_, .inr (.inr rfl), by
      rw [show (0x6f : UInt8).toBitVec = 0x6F#8 from rfl, dispatch_66_6F,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

theorem instrSim_movdqaStoreA32Any : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W32 .W128 (.movdqa (.mem mA) (.avx (.xmm a)))) :=
  instrSim_sseStoreRow32 .movdqa [0x66] 0x6f 0x7f 0x66#8 true (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl) (.inr (.inl rfl)) (by decide) (by decide)
    (fun σ h _ _ _ _ _ _ hlck => ⟨_, .inr (.inr rfl), by
      rw [show (0x7f : UInt8).toBitVec = 0x7F#8 from rfl, dispatch_66_7F,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

theorem instrSim_sseMovLoadA32 : InstrSimFor Enc.encX SseMovLoadA32 := by
  refine instrSim_mono (fun i hi => ?_) (instrSim_or instrSim_movupsLoadA32Any (instrSim_or
    instrSim_movapsLoadA32Any (instrSim_or instrSim_movdquLoadA32Any instrSim_movdqaLoadA32Any)))
  obtain ⟨a, _, _, _, h | h | h | h⟩ := hi
  · exact .inl ⟨a, _, h⟩
  · exact .inr (.inl ⟨a, _, h⟩)
  · exact .inr (.inr (.inl ⟨a, _, h⟩))
  · exact .inr (.inr (.inr ⟨a, _, h⟩))

theorem instrSim_sseMovStoreA32 : InstrSimFor Enc.encX SseMovStoreA32 := by
  refine instrSim_mono (fun i hi => ?_) (instrSim_or instrSim_movupsStoreA32Any (instrSim_or
    instrSim_movapsStoreA32Any (instrSim_or instrSim_movdquStoreA32Any instrSim_movdqaStoreA32Any)))
  obtain ⟨a, _, _, _, h | h | h | h⟩ := hi
  · exact .inl ⟨a, _, h⟩
  · exact .inr (.inl ⟨a, _, h⟩)
  · exact .inr (.inr (.inl ⟨a, _, h⟩))
  · exact .inr (.inr (.inr ⟨a, _, h⟩))

end KrakenRefinement.Sim.AddrAny32X
