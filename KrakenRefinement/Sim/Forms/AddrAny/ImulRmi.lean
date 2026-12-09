import KrakenRefinement.Sim.Forms.MemSrc.ImulRmi
import KrakenRefinement.Sim.Lib.AddrAnyImm
import KrakenRefinement.Model.Lib.AddrAnyImm

/-!
# Stage S7: `imul r64, m, imm` and `imul r32, m, imm` with any address-size-64 operand

`ImulRMI64Any`, `ImulRMI32Any`: the proofs of `ImulRMI64`/`ImulRMI32`
(`Sim/Forms/MemSrc/ImulRmi.lean`) with the generic encoder lemma `enc_gshape_imm`
(`Sim/Lib/AddrAnyImm.lean`), the operand lemma `operand_any` (`Sim/Lib/AddrAny.lean`) and the
operand read at the immediate length (`operand_mem_run_k`, `Model/Lib/AddrAnyImm.lean`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.MemSrc KrakenRefinement.Model.Reg32
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Reg32
open KrakenRefinement.Sim.MemSrc KrakenRefinement.Sim.NarrowMem
open KrakenRefinement.Model.AddrAny

namespace KrakenRefinement.Sim.AddrAny


/-! ## Encoder side -/




/-- `imul r64, qword [m], imm`. -/
def ImulRMI64Any (i : Instr) : Prop :=
  ∃ d mA c, i = .regular .W64 .W64 (.imul (some (.reg (.low d .W64))) ((.mem mA)) (.imm c))

/-- `imul r32, dword [m], imm`. -/
def ImulRMI32Any (i : Instr) : Prop :=
  ∃ d mA c, i = .regular .W64 .W32 (.imul (some (.reg (.low d .W32))) ((.mem mA)) (.imm c))

theorem enc_imulRMI64Any {L : Labels} {a : Int64} {h : Enc.Hint} {d : Reg64} {mA : AddrExpr} {c : ConstExpr} :
    Enc.encodeAt L a h
        (.regular .W64 .W64 (.imul (some (.reg (.low d .W64))) ((.mem mA)) (.imm c))) =
      (Enc.memMod .W64 h.disp mA >>= fun m => do
        let s ← Enc.withModRM [] true (Enc.regCode (.low d .W64)) m [0x6b] [[Enc.immS8 .W64 c]]
        let l ← Enc.withModRM [] true (Enc.regCode (.low d .W64)) m [0x69] [[Enc.immFull .W64 c]]
        Enc.immChoice h.imm (some s) (some l)) >>= Enc.firstFit L a := by
  simp only [Enc.encodeAt, Enc.operationForms, Enc.imulOp, Enc.rmMod, Enc.opsz]
  rfl

theorem enc_imulRMI32Any {L : Labels} {a : Int64} {h : Enc.Hint} {d : Reg64} {mA : AddrExpr} {c : ConstExpr} :
    Enc.encodeAt L a h
        (.regular .W64 .W32 (.imul (some (.reg (.low d .W32))) ((.mem mA)) (.imm c))) =
      (Enc.memMod .W64 h.disp mA >>= fun m => do
        let s ← Enc.withModRM [] false (Enc.regCode (.low d .W32)) m [0x6b] [[Enc.immS8 .W32 c]]
        let l ← Enc.withModRM [] false (Enc.regCode (.low d .W32)) m [0x69]
          [[Enc.immFull .W32 c]]
        Enc.immChoice h.imm (some s) (some l)) >>= Enc.firstFit L a := by
  simp only [Enc.encodeAt, Enc.operationForms, Enc.imulOp, Enc.rmMod, Enc.opsz]
  rfl

section Kraken
variable [Host] (k : Nat) (d : Reg64) (mA : AddrExpr) (c : ConstExpr)
  (dat : MachineData) (P : MachineState → Prop)

theorem imulRMI64Any_instrEffect :
    (instrEffect k (.regular .W64 .W64 (.imul (some (.reg (.low d .W64))) ((.mem mA))
        (.imm c))) dat).All P ↔
    (dat.load (addrMA k mA dat) .W64 (fun v d' =>
      undefined fun sf => undefined fun zf => undefined fun af => undefined fun pf =>
      .done ⟨{ d' with
        regs := d'.regs.set64 d (v * immK k c)
        status := { cf := (v * immK k c).signed != v.signed * (immK k c).signed,
                    pf := pf, af := af, zf := zf, sf := sf,
                    of := (v * immK k c).signed != v.signed * (immK k c).signed } },
       nextPc k⟩)).All P :=
  Iff.rfl

theorem imulRMI32Any_instrEffect :
    (instrEffect k (.regular .W64 .W32 (.imul (some (.reg (.low d .W32))) ((.mem mA))
        (.imm c))) dat).All P ↔
    (dat.load (addrMA k mA dat) .W32 (fun v d' =>
      undefined fun sf => undefined fun zf => undefined fun af => undefined fun pf =>
      .done ⟨{ d' with
        regs := d'.regs.set64 d ((v * immK32 k c).zeroExtend 64)
        status := { cf := (v * immK32 k c).signed != v.signed * (immK32 k c).signed,
                    pf := pf, af := af, zf := zf, sf := sf,
                    of := (v * immK32 k c).signed != v.signed * (immK32 k c).signed } },
       nextPc k⟩)).All P :=
  Iff.rfl

end Kraken

/-! ## Simulation -/

theorem instrSim_imulRMI64Any : InstrSimFor Enc.enc ImulRMI64Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, mA, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hsh2⟩ := enc_gshape_imm enc_imulRMI64Any hbs
  generalize hvv : (@ConstExpr.interp! _ c ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = xv at hsh2
  have hK : immK k c = BitVec.ofInt 64 xv.toInt := by
    unfold immK
    rw [← hvv, ← hlen, BitVec.truncate_eq_setWidth, BitVec.setWidth_eq, Int64.toInt,
      BitVec.ofInt_toInt]
    rfl
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [imulRMI64Any_instrEffect, hK] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load64_all hstep
  simp only [addrMA, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  have hrd := (regIdx_bit (k := 2#2) d hRb).1
  have post : ∀ (o : UInt8) (isz : Nat), (o = 0x69 ∨ o = 0x6B) →
      (if (o.toBitVec == 0x6B#8) = true then (1 : Int) else if ((8 : Int) == 2) = true then 2
        else 4) = (isz : Int) → isz ≤ 4 → 1 ≤ isz → T.length = isz →
      GShape inferInstance (ctxAt Enc.enc hints k).addr ([] ++ rx ++ [o]) (Enc.regNum d) mA T bs →
      (∀ x : BitVec 64, (∀ j < isz, σ.mem[memKey (x + BitVec.ofNat 64 j)]? =
          some ((T[j]?.getD 0).toBitVec)) → (∀ j < isz, Canonical (x + BitVec.ofNat 64 j)) →
        ∃ (imm : BitVec 256) (z : Int),
          (rme_size .Mode_64bit isz x 1 ":X" false { mem_ptr? := false }).run σ = .ok imm σ ∧
          (∀ σ', (binary_logext (8 *i (isz : Int))
            (BitVec.toNatInt (Sail.BitVec.truncate imm 32))).run σ' = .ok z σ') ∧
          bits_of_int (loghead_int (8 *i 8) z) 64 = BitVec.ofInt 64 xv.toInt) →
      ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧
        SameDom s s' := by
    intro o isz hop hisz hi4 hi1 hTl hsh himm
    have hcd : get_one_byte_prefix_array_code o.toBitVec = 0 ∧
        (bits_of_int (ash_int (BitVec.toNatInt o.toBitVec) (-4)) 4 == 4#4) = false ∧
        (o.toBitVec == 0xC5#8 || o.toBitVec == 0xC4#8) = false ∧
        (o.toBitVec == 0x62#8) = false ∧
        one_byte_opcode_modr_m_p .Mode_64bit o.toBitVec = true ∧
        (o.toBitVec = 0x69#8 ∨ o.toBitVec = 0x6B#8) := by
      rcases hop with rfl | rfl <;> decide
    obtain ⟨hcode, hnrex, hvex, hevex, hmp, hop'⟩ := hcd
    obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
      operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
    obtain ⟨⟨t, ht⟩, X, hXT⟩ := gshape_split hsh
    have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
    obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 + sN := ⟨_, rfl⟩
    have hXl : X.length = M + n := by
      have := congrArg List.length hXT; simp at this hl; omega
    have hl' : bs.length = M + n + isz := by simp at hl; omega
    obtain ⟨pf, hfde, hlck, hadr, hseg, -⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
      hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
      (fun j hj => hcan j (by simp at hj; omega)) hcode hnrex hvex hevex hmp hmbm hsib M
      (by simp; omega)
    obtain ⟨imm, z, hread, hz, hb⟩ := himm (s.pc.toBitVec + BitVec.ofNat 64 (M + n))
      (fun j hj => by
        have := bytes_tail hXT hbytes j (by omega); rw [hXl] at this; exact this)
      (fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcan _ (by omega))
    obtain ⟨p, a, zz, sg, cs, hexec⟩ := imul_rmi64_exec_run' hm M n isz hn hi4 hi1 (by omega)
      (fun j hj => hcan j (by omega)) hlck hadr hseg hW hop' hisz
      (fun seg hs => operand_mem_run_k hm 8 seg true _ hmod3 _ (hea M (BitVec.ofNat 3 isz)
        (by simp; omega) (by simp; omega))
        (rme_size8_run hm hrip (fun j hj => hcw j (by omega))
          (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _)) (zx_mem64_self _) hread hz hb hf
    rw [hreg, hrd, rbAcc8_ofBytes] at hexec
    have hrun := hfde.trans hexec
    rw [← hl'] at hrun
    generalize BitVec.ofInt 64 (Int.ofBytes bs1) = A at hstep hrun
    rw [← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a,
      ← bool_to_bits_getLsbD zz, ← bool_to_bits_getLsbD sg] at hrun
    obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (zz.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
    exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
      (by simp [hlen, ← hpc]) hC.1
  rcases hsh2 with ⟨hT, hsh⟩ | ⟨hT, hsh⟩
  · simp only [Enc.immS8] at hT
    obtain ⟨hTe, hin⟩ := tail_num hT
    rw [hvv] at hTe hin
    change GShape _ _ ([] ++ rx ++ [0x6b]) (Enc.regNum d) mA T bs at hsh
    refine post 0x6B 1 (.inr rfl) rfl (by decide) (by decide) (by rw [hTe]; simp [Enc.leBytes])
      hsh fun x hx hcx => ⟨_, _, rme_size1_run hm hrip (by simpa using hcx 0 (by decide))
        (fun j => ((T[j]?.getD 0).toBitVec)) (by simpa using hx 0 (by decide)) 1 (by decide)
        _ _ _, fun σ' => by
          rw [show (8 *i ((1 : Nat) : Int)) = ash_left_int ((1 : Nat) : Int) 3 from rfl]
          exact logext8 _ σ', ?_⟩
    rw [show (8 *i (8 : Int)) = ash_left_int 8 3 from rfl, bits_loghead64, hTe, rbAcc_leBytes]
    exact signExtend_ofInt8 _ (by simpa [show (Width.W64 != Width.W64) = false from rfl] using hin)
  · simp only [Enc.immFull] at hT
    obtain ⟨hTe, hin⟩ := tail_num hT
    rw [hvv] at hTe hin
    change GShape _ _ ([] ++ rx ++ [0x69]) (Enc.regNum d) mA T bs at hsh
    refine post 0x69 4 (.inl rfl) rfl (by decide) (by decide) (by rw [hTe]; simp [Enc.leBytes])
      hsh fun x hx hcx => ⟨_, _, rme_size4_run hm hrip (fun j hj => hcx j (by omega))
        (fun j => ((T[j]?.getD 0).toBitVec)) hx 1 (by decide) _, fun σ' => by
          rw [show (8 *i ((4 : Nat) : Int)) = ash_left_int ((4 : Nat) : Int) 3 from rfl]
          exact logext32 _ σ', ?_⟩
    rw [show (8 *i (8 : Int)) = ash_left_int 8 3 from rfl, bits_loghead64, hTe, rbAcc_leBytes]
    exact signExtend_ofInt32 _ hin

theorem instrSim_imulRMI32Any : InstrSimFor Enc.enc ImulRMI32Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, mA, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hsh2⟩ := enc_gshape_imm enc_imulRMI32Any hbs
  generalize hvv : (@ConstExpr.interp! _ c ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = xv at hsh2
  have hK : immK32 k c = BitVec.ofInt 32 xv.toInt := by
    unfold immK32
    rw [← hvv, ← hlen, BitVec.truncate_eq_setWidth, Int64.toInt, ofInt32_toInt]
    rfl
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [imulRMI32Any_instrEffect, hK] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load32_all hstep
  simp only [addrMA, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  have hrd := (regIdx_bit (k := 2#2) d hRb).1
  have post : ∀ (o : UInt8) (isz : Nat), (o = 0x69 ∨ o = 0x6B) →
      (if (o.toBitVec == 0x6B#8) = true then (1 : Int) else if ((4 : Int) == 2) = true then 2
        else 4) = (isz : Int) → isz ≤ 4 → 1 ≤ isz → T.length = isz →
      GShape inferInstance (ctxAt Enc.enc hints k).addr ([] ++ rx ++ [o]) (Enc.regNum d) mA T bs →
      (∀ x : BitVec 64, (∀ j < isz, σ.mem[memKey (x + BitVec.ofNat 64 j)]? =
          some ((T[j]?.getD 0).toBitVec)) → (∀ j < isz, Canonical (x + BitVec.ofNat 64 j)) →
        ∃ (imm : BitVec 256) (z : Int),
          (rme_size .Mode_64bit isz x 1 ":X" false { mem_ptr? := false }).run σ = .ok imm σ ∧
          (∀ σ', (binary_logext (8 *i (isz : Int))
            (BitVec.toNatInt (Sail.BitVec.truncate imm 32))).run σ' = .ok z σ') ∧
          bits_of_int (loghead_int (8 *i 4) z) 64 = (BitVec.ofInt 32 xv.toInt).setWidth 64) →
      ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧
        SameDom s s' := by
    intro o isz hop hisz hi4 hi1 hTl hsh himm
    have hcd : get_one_byte_prefix_array_code o.toBitVec = 0 ∧
        (bits_of_int (ash_int (BitVec.toNatInt o.toBitVec) (-4)) 4 == 4#4) = false ∧
        (o.toBitVec == 0xC5#8 || o.toBitVec == 0xC4#8) = false ∧
        (o.toBitVec == 0x62#8) = false ∧
        one_byte_opcode_modr_m_p .Mode_64bit o.toBitVec = true ∧
        (o.toBitVec = 0x69#8 ∨ o.toBitVec = 0x6B#8) := by
      rcases hop with rfl | rfl <;> decide
    obtain ⟨hcode, hnrex, hvex, hevex, hmp, hop'⟩ := hcd
    obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
      operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
    obtain ⟨⟨t, ht⟩, X, hXT⟩ := gshape_split hsh
    have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
    obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 + sN := ⟨_, rfl⟩
    have hXl : X.length = M + n := by
      have := congrArg List.length hXT; simp at this hl; omega
    have hl' : bs.length = M + n + isz := by simp at hl; omega
    obtain ⟨pf, hfde, hlck, hadr, hseg, hopr⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
      hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
      (fun j hj => hcan j (by simp at hj; omega)) hcode hnrex hvex hevex hmp hmbm hsib M
      (by simp; omega)
    obtain ⟨imm, z, hread, hz, hb⟩ := himm (s.pc.toBitVec + BitVec.ofNat 64 (M + n))
      (fun j hj => by
        have := bytes_tail hXT hbytes j (by omega); rw [hXl] at this; exact this)
      (fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcan _ (by omega))
    obtain ⟨p, a, zz, sg, cs, hexec⟩ := imul_rmi32_exec_run' hm M n isz hn hi4 hi1 (by omega)
      (fun j hj => hcan j (by omega)) hlck hadr hseg (by simpa using hopr) hW hop' hisz
      (fun seg hs => operand_mem_run_k hm 4 seg true _ hmod3 _ (hea M (BitVec.ofNat 3 isz)
        (by simp; omega) (by simp; omega))
        (rme_size4_run hm hrip (fun j hj => hcw j (by omega))
          (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _)) (zx_mem64 (by decide) _) hread hz
      hb hf
    rw [hreg, hrd, sw32_zx64, rbAccN_ofBytes] at hexec
    have hrun := hfde.trans hexec
    rw [← hl'] at hrun
    generalize BitVec.ofInt (8 * 4) (Int.ofBytes bs1) = A at hstep hrun
    rw [← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a,
      ← bool_to_bits_getLsbD zz, ← bool_to_bits_getLsbD sg] at hrun
    obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (zz.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
    exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
      (by simp [hlen, ← hpc]) hC.1
  rcases hsh2 with ⟨hT, hsh⟩ | ⟨hT, hsh⟩
  · simp only [Enc.immS8] at hT
    obtain ⟨hTe, hin⟩ := tail_num hT
    rw [hvv] at hTe hin
    change GShape _ _ ([] ++ rx ++ [0x6b]) (Enc.regNum d) mA T bs at hsh
    refine post 0x6B 1 (.inr rfl) rfl (by decide) (by decide) (by rw [hTe]; simp [Enc.leBytes])
      hsh fun x hx hcx => ⟨_, _, rme_size1_run hm hrip (by simpa using hcx 0 (by decide))
        (fun j => ((T[j]?.getD 0).toBitVec)) (by simpa using hx 0 (by decide)) 1 (by decide)
        _ _ _, fun σ' => by
          rw [show (8 *i ((1 : Nat) : Int)) = ash_left_int ((1 : Nat) : Int) 3 from rfl]
          exact logext8 _ σ', ?_⟩
    rw [show (8 *i (4 : Int)) = ash_left_int 4 3 from rfl, bits_loghead32, hTe, rbAcc_leBytes,
      imm8_32 _ (by simpa [show (Width.W32 != Width.W64) = true from rfl] using hin)]
  · simp only [Enc.immFull] at hT
    obtain ⟨hTe, hin⟩ := tail_num hT
    rw [hvv] at hTe hin
    change GShape _ _ ([] ++ rx ++ [0x69]) (Enc.regNum d) mA T bs at hsh
    refine post 0x69 4 (.inl rfl) rfl (by decide) (by decide) (by rw [hTe]; simp [Enc.leBytes])
      hsh fun x hx hcx => ⟨_, _, rme_size4_run hm hrip (fun j hj => hcx j (by omega))
        (fun j => ((T[j]?.getD 0).toBitVec)) hx 1 (by decide) _, fun σ' => by
          rw [show (8 *i ((4 : Nat) : Int)) = ash_left_int ((4 : Nat) : Int) 3 from rfl]
          exact logext32 _ σ', ?_⟩
    rw [show (8 *i (4 : Int)) = ash_left_int 4 3 from rfl, bits_loghead32, hTe, rbAcc_leBytes,
      BitVec.ofInt_toInt]

end KrakenRefinement.Sim.AddrAny
