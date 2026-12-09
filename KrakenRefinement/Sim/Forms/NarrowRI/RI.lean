import KrakenRefinement.Sim.Forms.NarrowRI.Facts

/-!
# Stage E11 (`NarrowRI`): `op r, imm` at widths 8 and 16 (A-12, register-immediate half)

`instrSim_ri o hw` proves `NarrowRI o w` for the seven operations of `BOp` at width 8 or 16, every
register of the width and every immediate the encoder accepts. The encoder emits one of three
forms (`enc_bop_ri`):
* general (`80 81 /d`, `F6 F7 /0`): the model's E-I handler (`nalu_ei_exec_run`) reads the
  register named by the ModRM `rm` field and the REX byte (`ncorr_enc`), and the immediate at full
  width;
* short (`66 83 /d ib`, width 16, not `test`): the same handler, the byte sign-extended to 16 bits
  (`imm_short`);
* accumulator (`al`/`ax`, `04+8k`, `05+8k`, `A8`, `A9`): the model's `rax` handler
  (`nalu_acc_exec_run`), the immediate zero-extended.
In each case `bop_spec` (stage E8) matches the model's result and flags to Kraken's `bopNext`
with the immediate `immK` as the source, and `rr_finish` closes the simulation; AF of the logical
operations is Kraken's `undefined`, instantiated with the model's draw.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Narrow KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Model.AluImm KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Narrow

/-! ## Immediate values -/

theorem ofInt64_truncate {w : Width} (hw : Narrow w) (v : Int) :
    (BitVec.ofInt 64 v).truncate w.bits = BitVec.ofInt w.bits v := by
  rcases hw with rfl | rfl <;>
  · apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt, Width.bits]; omega

/-- Kraken's immediate is the encoder's value, truncated. -/
theorem immK_eq [Host] {w : Width} (hw : Narrow w) (k : Nat) (e : ConstExpr) :
    immK k w.bits e = BitVec.ofInt w.bits
      (e.interp! ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toInt := by
  rw [immK, int64_toBitVec, ofInt64_truncate hw]

variable [SailChoice]

/-- The model's immediate at full width (`80 81`, `F6 F7`): read `wsz w` bytes, sign-extend,
truncate to the operand size. -/
theorem imm_full {w : Width} (hw : Narrow w) (v : Int) :
    (∀ σ : XState, (binary_logext (ash_left_int ((wsz w : Nat) : Int) 3)
      (BitVec.toNatInt (Sail.BitVec.truncate (Sail.BitVec.zeroExtend
        (BitVec.ofInt (8 * wsz w) v) 256) 32))).run σ =
        .ok (BitVec.ofInt (8 * wsz w) v).toInt σ) ∧
    bits_of_int (loghead_int (ash_left_int ((wsz w : Nat) : Int) 3)
      (BitVec.ofInt (8 * wsz w) v).toInt) 64 = (BitVec.ofInt w.bits v).setWidth 64 := by
  rcases hw with rfl | rfl
  · refine ⟨logext8 _, ?_⟩
    change bits_of_int (loghead_int (ash_left_int 1 3) (BitVec.ofInt 8 v).toInt) 64 = _
    rw [bits_loghead8, BitVec.ofInt_toInt]
  · refine ⟨logext16 _, ?_⟩
    change bits_of_int (loghead_int (ash_left_int 2 3) (BitVec.ofInt 16 v).toInt) 64 = _
    rw [bits_loghead16, BitVec.ofInt_toInt]

omit [SailChoice] in
/-- The model's immediate of `66 83 /d ib`: the byte sign-extended to 16 bits is the encoder's
value modulo `2^16`, for the values the encoder admits. -/
theorem imm_short (v : Int)
    (hv : (Enc.inS 8 v || (2 ^ 16 - 128 ≤ v && v < 2 ^ 16)) = true) :
    bits_of_int (loghead_int (ash_left_int ((2 : Nat) : Int) 3)
      (BitVec.ofInt (8 * 1) v).toInt) 64 = (BitVec.ofInt 16 v).setWidth 64 := by
  rw [show ((2 : Nat) : Int) = 2 from rfl, bits_loghead16]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [Enc.inS, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
  simp only [BitVec.toNat_ofInt, BitVec.toInt_ofInt]
  rw [Int.bmod_def]
  simp only [show (2 : Int) ^ (8 - 1) = 128 from rfl,
    show ((2 ^ (8 * 1) : Nat) : Int) = 256 from rfl, show ((2 ^ 16 : Nat) : Int) = 65536 from rfl,
    show (2 : Int) ^ 16 = 65536 from rfl] at hv ⊢
  split <;> omega

omit [SailChoice] in
/-- The accumulator handler's immediate: `sz` bytes, zero-extended. -/
theorem imm_acc {w : Width} (hw : Narrow w) (v : Int) :
    Sail.BitVec.zeroExtend (Sail.BitVec.truncate (Sail.BitVec.zeroExtend
      (BitVec.ofInt (8 * wsz w) v) 256) 32) 64 = (BitVec.ofInt w.bits v).setWidth 64 := by
  rcases hw with rfl | rfl <;>
  · apply BitVec.eq_of_toNat_eq
    simp [Sail.BitVec.zeroExtend, Sail.BitVec.truncate, wsz, Width.bits] <;> omega

/-! ## Decode -/

/-- Fetch and decode of `pre REX opc ModRM(3, k, d) T` (`T` the immediate bytes): the model
reaches `one_byte_opcode_execute` after `pre REX opc ModRM`, and its `r/m` register number names
`d`. -/
theorem ri_decode {σ : XState} (hm : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {w : Width} (hw : Narrow w) (d : Reg w) {opc : UInt8}
    (hfa : OpFacts opc) {rx bs T : List UInt8} (hrex : rexOf d = some rx) (k : Nat) (_hk : k < 8)
    (hbs : bs = (Enc.opsz w).1 ++ rx ++ [opc, Enc.modrm 3 k (Enc.regCode d).num] ++ T)
    (hT : T.length ≤ 2)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) :
    ∃ pf, (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 ((Enc.opsz w).1.length + rx.length + 2)).setWidth 48) pf (rxv rx)
        opc.toBitVec (Enc.modrm 3 k (Enc.regCode d).num).toBitVec 0#8).run σ ∧
      _get_prefixes_lck pf = 0 ∧ _get_prefixes_adr pf = 0 ∧ _get_prefixes_seg pf = 0 ∧
      _get_prefixes_opr pf = (if (Enc.opsz w).1 = [] then 0#8 else 0x66#8) ∧
      logbitp_bits 3 (rxv rx) = false ∧
      _get_modr_m_mod (Enc.modrm 3 k (Enc.regCode d).num).toBitVec = 3#2 ∧
      _get_modr_m_reg (Enc.modrm 3 k (Enc.regCode d).num).toBitVec = BitVec.ofNat 3 k ∧
      NCorr w d (reg_index (_get_modr_m_r_m
        (Enc.modrm 3 k (Enc.regCode d).num).toBitVec) (rxv rx) 0#2) (rxv rx) ∧
      bs.length = (Enc.opsz w).1.length + rx.length + 2 + T.length ∧
      (Enc.opsz w).1.length + rx.length + 2 + T.length ≤ 15 := by
  simp only [rexOf] at hrex
  obtain ⟨hW, -, -, hB, hnd, hrx⟩ := rex_rxv hrex
  obtain ⟨hmod, hreg, hrm⟩ := modrm_fields_any 3 k (Enc.regCode d).num (by decide)
  have hpre : (Enc.opsz w).1 = [] ∨ (Enc.opsz w).1 = [0x66] := by
    rcases hw with rfl | rfl <;> simp [Enc.opsz]
  have hpl : (Enc.opsz w).1.length ≤ 1 := by rcases hpre with h | h <;> simp [h]
  have hrxl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  have hl : bs.length = (Enc.opsz w).1.length + rx.length + 2 + T.length := by
    subst hbs; simp; omega
  have hns : x86_decode_sib_p (Enc.modrm 3 k (Enc.regCode d).num).toBitVec false = false := by
    simp [x86_decode_sib_p, hmod]
  have hmb := bytes_getD hbytes ((Enc.opsz w).1 ++ rx ++ [opc]).length (by simp; omega)
  have e : bs = (Enc.opsz w).1 ++ rx ++ opc :: (Enc.modrm 3 k (Enc.regCode d).num :: T) := by
    rw [hbs]; simp
  rw [e] at hmb
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr⟩ := decode_one hm hrip (pre := (Enc.opsz w).1) hpre hrx
    ⟨_, e⟩ hbytes 0 (by simp; omega) (fun j hj => hcan j (by simp at hj; omega)) hfa.code
    hfa.nrex hfa.vex hfa.evex hfa.mp (by simpa [List.getElem?_append_right] using hmb)
    (.inl ⟨rfl, hns, rfl⟩) ((Enc.opsz w).1.length + rx.length + 2) (by simp; omega)
  refine ⟨pf, hfde, hlck, hadr, hseg, hopr, hW, hmod, hreg, ?_, hl, by omega⟩
  rw [hrm]
  exact ncorr_enc hw d (by rw [show BitVec.toNatInt (0#2) = 0 from rfl]; exact hB)
    (fun h => hnd h) (fun h => rex_noforbid hrex h)

/-- Fetch and decode of `pre opc T` (`opc` without ModRM, no REX byte). -/
theorem acc_decode {σ : XState} (hm : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {pre : List UInt8} (hpre : pre = [] ∨ pre = [0x66])
    {opc : UInt8} {bs T : List UInt8} (hbs : bs = pre ++ [opc] ++ T)
    (hcode : get_one_byte_prefix_array_code opc.toBitVec = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt opc.toBitVec) (-4)) 4 == 4#4) = false)
    (hvex : (opc.toBitVec == 0xC5#8 || opc.toBitVec == 0xC4#8) = false)
    (hevex : (opc.toBitVec == 0x62#8) = false)
    (hmp : one_byte_opcode_modr_m_p .Mode_64bit opc.toBitVec = false)
    (hT : T.length ≤ 2)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) :
    ∃ pf, (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 (pre.length + 1)).setWidth 48) pf 0#8 opc.toBitVec 0#8 0#8).run σ ∧
      _get_prefixes_lck pf = 0 ∧ _get_prefixes_opr pf = (if pre = [] then 0#8 else 0x66#8) := by
  have hpl : pre.length ≤ 1 := by rcases hpre with rfl | rfl <;> simp
  have hl : bs.length = pre.length + 1 + T.length := by subst hbs; simp; omega
  obtain ⟨pf, hpf, hnum, hnxt, hlck, hadr, -, hopr⟩ := pre_scan hm hrip hpre (rx := [])
    (op := opc) (.inl rfl)
    (fun j hj => by
      have hj' : j < pre.length + 1 := by simp at hj; omega
      rw [hbytes j (by omega)]
      subst hbs
      simp only [List.append_nil]
      rw [List.getElem_append_left (by simp; omega)])
    (fun j hj => hcan j (by simp at hj; omega)) hcode hnrex
  refine ⟨pf, ?_, hlck, hopr⟩
  simp only [List.append_nil] at hnum
  exact fde_pre_plain_run hm hrip pre.length (by omega) (fun j hj => hcan j (by omega)) hpf hnum
    hnxt hadr hvex hevex hmp

/-! ## Reading the immediate and the accumulator -/

omit [SailChoice] in
theorem wsz_pos {w : Width} (hw : Narrow w) : 1 ≤ wsz w ∧ wsz w ≤ 2 := by
  rcases hw with rfl | rfl <;> decide

/-- The model's read of the `n`-byte immediate that ends the instruction. -/
theorem imm_read {σ : XState} (hm : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {P bs : List UInt8} {v : Int} {n : Nat}
    (hn : n = 1 ∨ n = 2) (hbs : bs = P ++ Enc.leBytes v n)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) :
    (rme_size .Mode_64bit n (pc + BitVec.ofNat 64 P.length) 1 ":X" false
      { mem_ptr? := false }).run σ =
      .ok (Sail.BitVec.zeroExtend (BitVec.ofInt (8 * n) v) 256) σ := by
  have hl : bs.length = P.length + n := by subst hbs; simp
  have hm' : ∀ j < n, σ.mem[memKey (pc + BitVec.ofNat 64 P.length + BitVec.ofNat 64 j)]? =
      some (((Enc.leBytes v n)[j]?.getD 0).toBitVec) := by
    intro j hj
    rw [add_ofNat_add_ofNat]
    subst hbs
    exact bytes_after hbytes j (by simp; omega)
  rcases hn with rfl | rfl
  · have h0 := hm' 0 (by omega)
    rw [BitVec.add_zero] at h0
    rw [rme_size1_run hm hrip (hcan _ (by omega)) (fun j => ((Enc.leBytes v 1)[j]?.getD 0).toBitVec)
      h0 1 (by decide), rbAcc_leBytes]
  · rw [rme_size2_run hm hrip (fun j hj => by rw [add_ofNat_add_ofNat]; exact hcan _ (by omega))
      _ hm' 1 (by decide), rbAcc_leBytes]

theorem ncorr_acc {w : Width} (hw : Narrow w) (d : Reg w) (h : Enc.isAcc d = true) :
    NCorr w d 0x0#4 0#8 := by
  rcases hw with rfl | rfl <;>
  · cases d with
    | low b w' =>
      cases b <;> simp [Enc.isAcc] at h
      exact ncorr_enc (by simp [Narrow]) _ (k := 0#2) (by decide)
        (by simp [Enc.regCode, Enc.regNum]) (fun _ => rfl)
    | _ => simp [Enc.isAcc] at h

omit [SailChoice] in
theorem acc_facts (o : BOp) {w : Width} (hw : Narrow w) :
    get_one_byte_prefix_array_code (accOpc o w).toBitVec = 0 ∧
    (bits_of_int (ash_int (BitVec.toNatInt (accOpc o w).toBitVec) (-4)) 4 == 4#4) = false ∧
    ((accOpc o w).toBitVec == 0xC5#8 || (accOpc o w).toBitVec == 0xC4#8) = false ∧
    ((accOpc o w).toBitVec == 0x62#8) = false ∧
    one_byte_opcode_modr_m_p .Mode_64bit (accOpc o w).toBitVec = false ∧
    IsAccN (accOpc o w).toBitVec ∧ accNumN (accOpc o w).toBitVec = o.n := by
  rcases hw with rfl | rfl <;> cases o <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by unfold IsAccN; decide,
      by decide⟩

theorem acc_size (o : BOp) {w : Width} (hw : Narrow w) {pf : BitVec 52}
    (hopr : _get_prefixes_opr pf = if (Enc.opsz w).1 = [] then 0#8 else 0x66#8) (σ : XState) :
    (select_operand_size .Mode_64bit (0x00#8 == (0x01#8 &&& (accOpc o w).toBitVec)) 0#8 true pf
      false false false).run σ = .ok ((wsz w : Nat) : Int) σ := by
  rcases hw with rfl | rfl <;> cases o <;>
    simp [select_operand_size, in_64bit_mode, hopr, accOpc, BOp.digit, Enc.opsz, wsz] <;> rfl

/-! ## The simulation -/

omit [SailChoice] in
theorem instrSim_ri (o : BOp) {w : Width} (hw : Narrow w) : InstrSimFor Enc.enc (NarrowRI o w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  rw [bop_imm_instrEffect] at hstep
  obtain ⟨y, hyv⟩ : ∃ y, y = immK k w.bits e := ⟨_, rfl⟩
  rw [← hyv] at hstep
  have hy : y = BitVec.ofInt w.bits (immV inferInstance (Host.addrOf k) bs e) := by
    rw [hyv, immK_eq hw, immV, hlen]
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hlog := hm.log_register_writes
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  have hcanL : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)) := by
    rw [← hlen]; exact hcan _ (Nat.le_refl _)
  obtain ⟨hs1, hs2⟩ := wsz_pos hw
  obtain ⟨out, undef, hspec, hflags⟩ := bop_spec o hw (s.data.regs.get d) y f
  refine rr_finish hR o hw k d y hf hflags ?_ hcanL hpc hstep
  obtain ⟨σW, hσW⟩ : ∃ σW : XState, σW = if o.writes then
      { σ with regs := gprSet σ.regs d.base (nmerge s.data.regs d (o.res (s.data.regs.get d) y)) }
      else σ := ⟨_, rfl⟩
  rw [← hσW]
  have hwr : ∀ {idx : BitVec 4} {rex : BitVec 8}, NCorr w d idx rex →
      if (o.n == 8 || o.n == 7) = true then σW = σ else
        (write_rgfi_size (bits_of_int ((wsz w : Nat) : Int) 4) idx
          ((o.res (s.data.regs.get d) y).setWidth 64) rex).run σ = .ok () σW := by
    intro idx rex hc
    rw [writes_eg, hσW]
    cases hwo : o.writes
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hc.write σ s.data.regs _ hlog (hA _), setWidth_res hw]
  rcases enc_bop_ri o hw hbs with
    ⟨hacc, hbsq, -⟩ | ⟨rx, hrex, hbsq, -⟩ | ⟨rfl, ht, rx, hrex, hbsq, hv⟩
  · -- accumulator: `04+8k` / `05+8k` / `A8` / `A9`, no REX, no ModRM
    obtain ⟨hcode, hnrex, hvex, hevex, hmp, hisacc, hnum⟩ := acc_facts o hw
    have hpre : (Enc.opsz w).1 = [] ∨ (Enc.opsz w).1 = [0x66] := by
      rcases hw with rfl | rfl <;> simp [Enc.opsz]
    have hpl : (Enc.opsz w).1.length ≤ 1 := by rcases hpre with h | h <;> simp [h]
    have hl : bs.length = (Enc.opsz w).1.length + 1 + wsz w := by
      have := congrArg List.length hbsq; simp at this; omega
    obtain ⟨pf, hfde, hlck, hopr⟩ := acc_decode hm hrip hpre hbsq hcode hnrex hvex hevex hmp
      (by simp; omega) hbytes hcan
    rw [hfde, ← hlen, hl]
    have hc := ncorr_acc hw d hacc
    have hW0 : logbitp_bits 3 (0#8) = false := by decide
    have hrd := imm_read hm hrip (P := (Enc.opsz w).1 ++ [accOpc o w])
        (by rcases hw with rfl | rfl <;> simp [wsz]) hbsq hbytes hcan
    simp only [List.length_append, List.length_singleton] at hrd
    have hdsp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf 0#8 (accOpc o w).toBitVec 0#8
        0#8 = x86_add_adc_sub_sbb_or_and_xor_cmp_test_rax_i o.n .Mode_64bit sr tr pf 0#8
          (accOpc o w).toBitVec 0#8 0#8 := fun sr tr => by
      rw [dispatch_accN _ _ _ _ _ _ _ hisacc hlck, hnum]
    have hsp : ∀ σ', (gpr_arith_logic_spec (wsz w) o.n ((s.data.regs.get d).setWidth 64)
        (Sail.BitVec.zeroExtend (Sail.BitVec.truncate (Sail.BitVec.zeroExtend
          (BitVec.ofInt (8 * wsz w) (immV inferInstance (Host.addrOf k) bs e)) 256) 32) 64)
          f).run σ' = .ok ((o.res (s.data.regs.get d) y).setWidth 64, out, undef) σ' := by
      intro σ'
      rw [imm_acc hw, ← hy]
      exact hspec σ'
    exact nalu_acc_exec_run hm _ (wsz w) hs1 hs2 (by omega) (fun j hj => hcan j (by omega)) hW0
      (acc_size o hw hopr) o.n hdsp hrd hf (hc.read σ s.data.regs (hA _)) hsp (hwr hc)
  · -- general: `[66] [REX] 80/81/F6/F7 ModRM(3, /d, d) imm`
    have hfa := giOpc_facts o hw
    obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, hW, hmod, hreg, hce, hl, hL⟩ :=
      ri_decode hm hrip hw d hfa hrex o.digit (digit_lt o) hbsq (by simp; omega) hbytes hcan
    simp only [leBytes_length] at hl hL
    rw [hfde, ← hlen, hl]
    obtain ⟨hz, hb⟩ := imm_full hw (immV inferInstance (Host.addrOf k) bs e)
    have hrd := imm_read hm hrip
      (P := (Enc.opsz w).1 ++ rx ++ [giOpc o w, Enc.modrm 3 o.digit (Enc.regCode d).num])
      (by rcases hw with rfl | rfl <;> simp [wsz]) hbsq hbytes hcan
    simp only [List.length_append, List.length_cons, List.length_nil] at hrd
    have hdsp := fun sr tr => gi_dispatch o hw pf (rxv rx) _ hlck (by rw [hreg]) sr tr
    have hsp : ∀ σ', (gpr_arith_logic_spec (wsz w) o.n ((s.data.regs.get d).setWidth 64)
        ((BitVec.ofInt w.bits (immV inferInstance (Host.addrOf k) bs e)).setWidth 64)
          f).run σ' = .ok ((o.res (s.data.regs.get d) y).setWidth 64, out, undef) σ' := by
      intro σ'
      rw [← hy]
      exact hspec σ'
    exact nalu_ei_exec_run hm _ (wsz w) (by omega) hs1 (by omega) (fun j hj => hcan j (by omega))
      hseg hadr (wsz w) (fun σ' => (ei_size o hw hW hopr σ').1)
      (fun σ' => (ei_size o hw hW hopr σ').2) hmod o.n hdsp hrd hz hb
      hf (hce.read σ s.data.regs (hA _)) hsp (hwr hce)
  · -- short: `66 [REX] 83 ModRM(3, /d, d) ib`, width 16
    obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, hW, hmod, hreg, hce, hl, hL⟩ :=
      ri_decode hm hrip (.inr rfl) d op83_facts hrex o.digit (digit_lt o) hbsq (by simp) hbytes
        hcan
    have hopr' : _get_prefixes_opr pf = 0x66#8 := by simpa [Enc.opsz] using hopr
    simp only [leBytes_length] at hl hL
    rw [hfde, ← hlen, hl]
    have hb := imm_short _ hv
    have hrd := imm_read hm hrip
      (P := [0x66] ++ rx ++ [0x83, Enc.modrm 3 o.digit (Enc.regCode d).num]) (.inl rfl) hbsq
      hbytes hcan
    simp only [List.length_append, List.length_cons, List.length_nil] at hrd
    have hdsp := fun sr tr => dispatch83 o pf (rxv rx) _ hlck (by rw [hreg]) ht sr tr
    have hsp : ∀ σ', (gpr_arith_logic_spec 2 o.n ((s.data.regs.get d).setWidth 64)
        ((BitVec.ofInt 16 (immV inferInstance (Host.addrOf k) bs e)).setWidth 64)
          f).run σ' = .ok ((o.res (s.data.regs.get d) y).setWidth 64, out, undef) σ' := by
      intro σ'
      rw [← hy]
      exact hspec σ'
    exact nalu_ei_exec_run hm _ 1 (by omega) (by omega) (by simpa [Enc.opsz] using hL)
      (fun j hj => hcan j (by simp [Enc.opsz] at hl ⊢; omega))
      hseg hadr 2 (fun σ' => (ei_size83 hW hopr' σ').1) (fun σ' => (ei_size83 hW hopr' σ').2)
      hmod o.n hdsp hrd (logext8 _) hb hf (hce.read σ s.data.regs (hA _)) hsp (hwr hce)

end KrakenRefinement.Sim.Narrow
