import KrakenRefinement.Sim.Forms.T4.MulM
import KrakenRefinement.Sim.Forms.MemSrc.ImulRmi
import KrakenRefinement.Sim.Forms.BitCount.MemDecode
import KrakenRefinement.Sim.Forms.NarrowImul.Sim
import KrakenRefinement.Model.Forms.T4.ImulM

/-!
# Stage T4 (round 3): `imul r16, word [m]` and `imul r16, word [m], imm`

* `ImulRM16`: `imul d, word [b + ix + e]` (`66 [REX] 0F AF /r`), address size 64.
* `ImulRMI16`: `imul d, word [b + ix + e], imm` (`66 [REX] 6B /r ib`, `66 [REX] 69 /r iw`),
  address size 64, every immediate hint.

Kraken (`Sem`, `.imul`) loads the word, multiplies, writes the low 16 bits of the destination
(the rest of the register kept), CF = OF = signed overflow, SF ZF AF PF undefined. The model's
`x86_imul_op_en_rm` / `x86_imul_op_en_rmi` at operand size 2 (`nimul_rm16m_exec_run`,
`nimul_rmi16m_exec_run`) the same. The proofs join S5's memory-source recipe with S6's narrow
register write (`ncorr_16`, `set_narrow`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Narrow KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.NarrowMul KrakenRefinement.Model.T4
open KrakenRefinement.Model.MemSrc KrakenRefinement.Model.AluReg
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMul KrakenRefinement.Sim.MemSrc
open KrakenRefinement.Sim.BitCount KrakenRefinement.Sim.NarrowImul

namespace KrakenRefinement.Sim.T4

/-- `imul r16, word [b + ix + e]`, address size 64. -/
def ImulRM16 (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W64 .W16 (.imul none (.reg (.low d .W16)) (.regOrMem (memR b ix e)))

/-- `imul r16, word [b + ix + e], imm`, address size 64. -/
def ImulRMI16 (i : Instr) : Prop :=
  ∃ d b ix e c, i = .regular .W64 .W16 (.imul (some (.reg (.low d .W16))) (memR b ix e) (.imm c))

section Kraken
variable [Host] (k : Nat) (d b : Reg64) (ix : Option AddrIndex) (e c : ConstExpr)
  (dat : MachineData) (P : MachineState → Prop)

theorem imulRM16_instrEffect :
    (instrEffect k (.regular .W64 .W16 (.imul none (.reg (.low d .W16))
        (.regOrMem (memR b ix e)))) dat).All P ↔
    (dat.load (addrM k b ix e dat) .W16 (fun v d' =>
      undefined fun sf => undefined fun zf => undefined fun af => undefined fun pf =>
      .done ⟨{ d' with
        regs := d'.regs.set (.low d .W16) (dat.regs.get (.low d .W16) * v)
        status := { cf := (dat.regs.get (.low d .W16) * v).signed !=
                      (dat.regs.get (.low d .W16)).signed * v.signed,
                    pf := pf, af := af, zf := zf, sf := sf,
                    of := (dat.regs.get (.low d .W16) * v).signed !=
                      (dat.regs.get (.low d .W16)).signed * v.signed } },
       nextPc k⟩)).All P :=
  Iff.rfl

theorem imulRMI16_instrEffect :
    (instrEffect k (.regular .W64 .W16 (.imul (some (.reg (.low d .W16))) (memR b ix e)
        (.imm c))) dat).All P ↔
    (dat.load (addrM k b ix e dat) .W16 (fun v d' =>
      undefined fun sf => undefined fun zf => undefined fun af => undefined fun pf =>
      .done ⟨{ d' with
        regs := d'.regs.set (.low d .W16) (v * immK k 16 c)
        status := { cf := (v * immK k 16 c).signed != v.signed * (immK k 16 c).signed,
                    pf := pf, af := af, zf := zf, sf := sf,
                    of := (v * immK k 16 c).signed != v.signed * (immK k 16 c).signed } },
       nextPc k⟩)).All P :=
  Iff.rfl

end Kraken

theorem imulAF_66_mem (n : BitVec 4) :
    compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit (0xAF : UInt8).toBitVec
        (pfAll [0x66] n) = 0#8 ∧
      two_byte_opcode_modr_m_p .Mode_64bit 0#8 (0xAF : UInt8).toBitVec = true := by
  revert n; decide

theorem instrSim_imulRM16 : InstrSimFor Enc.enc ImulRM16 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix (pre := [0x66]) (W := false)
    (opc := [0x0f, 0xaf]) (rc := Enc.regCode (.low d .W16)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.imulOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change AShape _ _ ([0x66] ++ rx ++ [0x0f, 0xaf]) (Enc.regNum d) b ix e T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [imulRM16_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load16_all hstep
  simp only [addrM, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hlog := hm.log_register_writes
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 4 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_mem hm hrip (pre := [0x66]) (Or.inr (Or.inr (Or.inl rfl))) hrx
    ⟨t, ht⟩ hbytes sN (by simp; omega) (fun j hj => hcan j (by simp at hj; omega)) 0#8
    imulAF_66_mem (by decide) hmbm hsib M (by simp; omega)
  obtain ⟨hs0, ha0, hl0, -, -, ho0⟩ := pfAll_fields (Or.inr (Or.inr (Or.inl rfl))) pn
  simp only [List.mem_singleton, ite_true] at ho0
  have hcd := ncorr_16 d (idx := reg_index (_get_modr_m_reg
    (Enc.modrm md (Enc.regNum d) (rmB b ix)).toBitVec) (rxv rx) 2#2) (rex := rxv rx)
    (by rw [hreg]; exact (regIdx_bit (k := 2#2) d hRb).1)
  generalize hy : BitVec.ofInt 16 (Int.ofBytes bs1) = y at hstep
  have hwr := hcd.write σ s.data.regs ((y * s.data.regs.get (.low d .W16)).setWidth 64) hlog
    (hA _)
  obtain ⟨p, a, z, sg, cs, hexec⟩ := nimul_rm16m_exec_run M n hn (by omega)
    (fun j hj => hcan j (by omega)) hl0 hs0 ha0 (size16 hW ho0)
    (fun seg hs => operand_mem_run hm 2 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size2_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _))
    (by rw [zx_mem_n (by decide), rbAccN_ofBytes, ← hy]) (hcd.read σ s.data.regs (hA _)) hwr
    (by rw [rflags_gprSet]; exact hf)
    (by rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hlog)
  have hrun := hfde.trans hexec
  rw [← hl', BitVec.mul_comm y, Int.mul_comm y.toInt,
    ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a, ← bool_to_bits_getLsbD z,
    ← bool_to_bits_getLsbD sg] at hrun
  obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (z.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ cs hrun hQ
    (by simp only; rw [set_narrow (w := .W16) (.inr rfl), setWidth_res (w := .W16) (.inr rfl)]; rfl)
    rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_imulRMI16 : InstrSimFor Enc.enc ImulRMI16 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, ix, e, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hsh2⟩ := enc_ashape_imm (pre := [0x66]) (W := false)
    (rc := Enc.regCode (.low d .W16)) (o1 := 0x6b) (o2 := 0x69) (t1 := Enc.immS8 .W16 c)
    (t2 := Enc.immFull .W16 c)
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.imulOp, Enc.rmMod, Enc.opsz]; rfl) hbs
  generalize hvv : (@ConstExpr.interp! _ c ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = xv at hsh2
  have hK : immK k 16 c = BitVec.ofInt 16 xv.toInt := by
    rw [immK_eq (w := .W16) (.inr rfl), ← hvv, ← hlen]
    rfl
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [imulRMI16_instrEffect, hK] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load16_all hstep
  simp only [addrM, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hlog := hm.log_register_writes
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  generalize hy : BitVec.ofInt 16 (Int.ofBytes bs1) = y at hstep
  have post : ∀ (o : UInt8) (isz : Nat), (o = 0x69 ∨ o = 0x6B) →
      (if (o.toBitVec == 0x6B#8) = true then (1 : Int) else
        if (((2 : Nat) : Int) == 2) = true then 2 else 4) = (isz : Int) → isz ≤ 4 → 1 ≤ isz →
      T.length = isz →
      AShape inferInstance (ctxAt Enc.enc hints k).addr ([0x66] ++ rx ++ [o]) (Enc.regNum d) b
        ix e T bs →
      (∀ x : BitVec 64, (∀ j < isz, σ.mem[memKey (x + BitVec.ofNat 64 j)]? =
          some ((T[j]?.getD 0).toBitVec)) → (∀ j < isz, Canonical (x + BitVec.ofNat 64 j)) →
        ∃ (imm : BitVec 256) (z : Int),
          (rme_size .Mode_64bit isz x 1 ":X" false { mem_ptr? := false }).run σ = .ok imm σ ∧
          (∀ σ', (binary_logext (8 *i (isz : Int))
            (BitVec.toNatInt (Sail.BitVec.truncate imm 32))).run σ' = .ok z σ') ∧
          bits_of_int (loghead_int (8 *i ((2 : Nat) : Int)) z) 64 =
            (BitVec.ofInt 16 xv.toInt).setWidth 64) →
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
    obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
      operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
    obtain ⟨⟨t, ht⟩, X, hXT⟩ := cshape_split hsh
    have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
    obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
    have hXl : X.length = M + n := by
      have := congrArg List.length hXT; simp at this hl; omega
    have hl' : bs.length = M + n + isz := by simp at hl; omega
    obtain ⟨pf, hfde, hlck, hadr, hseg, hopr⟩ := decode_one hm hrip (pre := [0x66]) (Or.inr rfl)
      hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
      (fun j hj => hcan j (by simp at hj; omega)) hcode hnrex hvex hevex hmp hmbm hsib M
      (by simp; omega)
    obtain ⟨imm, z, hread, hz, hb⟩ := himm (s.pc.toBitVec + BitVec.ofNat 64 (M + n))
      (fun j hj => by
        have := bytes_tail hXT hbytes j (by omega); rw [hXl] at this; exact this)
      (fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcan _ (by omega))
    have hcd := ncorr_16 d (idx := reg_index (_get_modr_m_reg
      (Enc.modrm md (Enc.regNum d) (rmB b ix)).toBitVec) (rxv rx) 2#2) (rex := rxv rx)
      (by rw [hreg]; exact (regIdx_bit (k := 2#2) d hRb).1)
    have hwr := hcd.write σ s.data.regs ((y * BitVec.ofInt 16 xv.toInt).setWidth 64) hlog (hA _)
    obtain ⟨p, a, zz, sg, cs, hexec⟩ := nimul_rmi16m_exec_run M n isz hn hi4 (by omega)
      (fun j hj => hcan j (by omega)) hlck hseg hadr hop' (size16 hW (by simpa using hopr)) hisz
      (fun seg hs => operand_mem_run_nib hm 2 seg true _ hmod3 hnr _ (hea M (by simp; omega))
        (rme_size2_run hm hrip (fun j hj => hcw j (by omega))
          (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _))
      (by rw [zx_mem_n (by decide), rbAccN_ofBytes, ← hy]) hread hz hb hwr
      (by rw [rflags_gprSet]; exact hf)
      (by rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hlog)
    have hrun := hfde.trans hexec
    rw [← hl', ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a,
      ← bool_to_bits_getLsbD zz, ← bool_to_bits_getLsbD sg] at hrun
    obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (zz.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
    exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ cs hrun hQ
      (by simp only; rw [set_narrow (w := .W16) (.inr rfl), setWidth_res (w := .W16) (.inr rfl)]; rfl)
      rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1
  rcases hsh2 with ⟨hT, hsh⟩ | ⟨hT, hsh⟩
  · simp only [Enc.immS8] at hT
    obtain ⟨hTe, hin⟩ := tail_num hT
    rw [hvv] at hTe hin
    change AShape _ _ ([0x66] ++ rx ++ [0x6b]) (Enc.regNum d) b ix e T bs at hsh
    refine post 0x6B 1 (.inr rfl) rfl (by decide) (by decide) (by rw [hTe]; simp [Enc.leBytes])
      hsh fun x hx hcx => ⟨_, _, rme_size1_run hm hrip (by simpa using hcx 0 (by decide))
        (fun j => ((T[j]?.getD 0).toBitVec)) (by simpa using hx 0 (by decide)) 1 (by decide)
        _ _ _, fun σ' => by
          rw [show (8 *i ((1 : Nat) : Int)) = ash_left_int ((1 : Nat) : Int) 3 from rfl]
          exact logext8 _ σ', ?_⟩
    rw [show (8 *i ((2 : Nat) : Int)) = ash_left_int ((2 : Nat) : Int) 3 from rfl, hTe,
      rbAcc_leBytes]
    exact imm_short _ (by simpa [show (Width.W16 != Width.W64) = true from rfl] using hin)
  · simp only [Enc.immFull] at hT
    obtain ⟨hTe, hin⟩ := tail_num hT
    rw [hvv] at hTe hin
    change AShape _ _ ([0x66] ++ rx ++ [0x69]) (Enc.regNum d) b ix e T bs at hsh
    refine post 0x69 2 (.inl rfl) rfl (by decide) (by decide) (by rw [hTe]; simp [Enc.leBytes])
      hsh fun x hx hcx => ⟨_, _, rme_size2_run hm hrip (fun j hj => hcx j (by omega))
        (fun j => ((T[j]?.getD 0).toBitVec)) hx 1 (by decide) _ _, fun σ' => by
          rw [show (8 *i ((2 : Nat) : Int)) = ash_left_int ((2 : Nat) : Int) 3 from rfl]
          exact logext16 _ σ', ?_⟩
    rw [show (8 *i ((2 : Nat) : Int)) = ash_left_int ((2 : Nat) : Int) 3 from rfl, hTe,
      rbAcc_leBytes]
    exact (imm_full (w := .W16) (.inr rfl) xv.toInt).2

end KrakenRefinement.Sim.T4
