import KrakenRefinement.Sim.Forms.Addr32.Decode
import KrakenRefinement.Sim.Forms.NarrowMem.Movzx
import KrakenRefinement.Model.Forms.Addr32.Movzx

/-!
# Address size 32: `movzx r32, m8/m16` (`67 [REX] 0F B6/B7 /r`)

* `decode_two32`: fetch and decode of `67 ++ rx ++ [0F, op] ++ ModRM (++ SIB)`, a two-byte opcode
  with ModRM after `67`, ending in `two_byte_opcode_execute` with the prefix vector `pfA 0F pn`;
* `Movzx8MA`, `Movzx16MA`: Kraken loads 1 (2) bytes at its address-size-32 address `krAddrIx32`
  and writes them zero-extended; the model reads them at the effective address at `p4 = true`,
  the same address (`krAddrIx32_eq`). For every destination, base, index, displacement and hint.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Addr32
open KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Addr32

section Decode
variable [SailChoice]

theorem decode_two32 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {rx : List UInt8} {op : UInt8} {bs : List UInt8}
    (hrx : rx = [] ∨ ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F)
    (hbs : ∃ t, bs = [0x67] ++ rx ++ [0x0F, op] ++ t)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (s : Nat) (hp : ([0x67] ++ rx ++ [0x0F, op]).length + 1 + s ≤ 15)
    (hc : ∀ j ≤ ([0x67] ++ rx ++ [(0x0F : UInt8), op]).length + 1 + s,
      Canonical (pc + BitVec.ofNat 64 j))
    (hmp : ∀ pn, two_byte_opcode_modr_m_p .Mode_64bit
      (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op.toBitVec (pfA 0x0F#8 pn))
      op.toBitVec = true)
    (hcr : (op.toBitVec == 32#8 || (op.toBitVec == 33#8 || (op.toBitVec == 34#8 ||
      op.toBitVec == 35#8))) = false) {modrm sb : BitVec 8}
    (hm : σ.mem[memKey (pc + BitVec.ofNat 64 ([0x67] ++ rx ++ [(0x0F : UInt8), op]).length)]? =
      some modrm)
    (hs : (s = 0 ∧ x86_decode_sib_p modrm false = false ∧ sb = 0#8) ∨
      (s = 1 ∧ x86_decode_sib_p modrm false = true ∧
        σ.mem[memKey (pc + BitVec.ofNat 64 (([0x67] ++ rx ++ [(0x0F : UInt8), op]).length + 1))]? =
          some sb))
    (M : Nat) (hM : M = ([0x67] ++ rx ++ [(0x0F : UInt8), op]).length + 1 + s) :
    ∃ pn, (x86_fetch_decode_execute ()).run σ =
      (two_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 M).setWidth 48)
        (pfA 0x0F#8 pn) (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op.toBitVec
          (pfA 0x0F#8 pn)) (rxv rx) op.toBitVec modrm sb).run σ := by
  subst hM
  obtain ⟨t, rfl⟩ := hbs
  have hl : ([0x67] ++ rx ++ [(0x0F : UInt8), op]).length = rx.length + 3 := by simp
  rw [hl] at hm hs hc hp ⊢
  have hb' : ∀ j (hj : j < rx.length + 3), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? =
      some (([0x67] ++ rx ++ [(0x0F : UInt8), op])[j]'(by simp; omega)).toBitVec := fun j hj => by
    rw [hb j (by simp; omega)]
    congr 2
    rw [List.getElem_append_left (by simp; omega)]
  rcases hrx with rfl | ⟨y, rfl, hy1, hy2⟩
  · have hpre := pre67_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (by simpa using hb' 0 (by simp)) (by simpa using hb' 1 (by simp)) (by decide) (by decide)
    have hf := fde_pre67_plain_run h hrip 1 (by omega) (fun k hk => hc k (by simp at hk ⊢; omega))
      hpre (pfA_num _ _) (pfA_nxt _ _) (pfA_adr _ _) (by decide) (by decide) (by decide)
    refine ⟨1#4, ?_⟩
    rw [hf, dispatch_0F]
    have h2 := hb' 2 (by simp)
    simp only [List.length_nil] at hm hs hc hp ⊢
    rcases hs with ⟨rfl, hns, rfl⟩ | ⟨rfl, hys, hsb⟩
    · exact twobyte67_modrm_run h hrip 2 (fun k hk => hc k (by omega)) (pfA_adr _ _)
        (by simpa using h2) hm (hmp _) hcr hns _
    · exact twobyte67_modrm_sib_run h hrip 2 (fun k hk => hc k (by omega)) (pfA_adr _ _)
        (by simpa using h2) hm hsb (hmp _) hcr hys _
  · have hpre := pre67_rex_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (by simpa using hb' 0 (by simp)) (by simpa using hb' 1 (by simp))
      (by simpa using hb' 2 (by simp)) hy1 hy2 (by decide) (by decide)
    have hf := fde_pre67_plain_run h hrip 2 (by omega) (fun k hk => hc k (by simp at hk ⊢; omega))
      hpre (pfA_num _ _) (pfA_nxt _ _) (pfA_adr _ _) (by decide) (by decide) (by decide)
    refine ⟨2#4, ?_⟩
    rw [hf, dispatch_0F]
    have h3 := hb' 3 (by simp)
    simp only [List.length_singleton] at hm hs hc hp ⊢
    rcases hs with ⟨rfl, hns, rfl⟩ | ⟨rfl, hys, hsb⟩
    · exact twobyte67_modrm_run h hrip 3 (fun k hk => hc k (by omega)) (pfA_adr _ _)
        (by simpa using h3) hm (hmp _) hcr hns _
    · exact twobyte67_modrm_sib_run h hrip 3 (fun k hk => hc k (by omega)) (pfA_adr _ _)
        (by simpa using h3) hm hsb (hmp _) hcr hys _

theorem dispatch_movzx67 {pm sr tr pn mp rex modrm sib} (op : BitVec 8)
    (hop : op = 0xB6#8 ∨ op = 0xB7#8) (σ : XState) :
    (two_byte_opcode_execute pm sr tr (pfA 0x0F#8 pn) mp rex op modrm sib).run σ =
      (x86_movzx pm sr tr (pfA 0x0F#8 pn) rex op modrm sib).run σ := by
  rcases hop with rfl | rfl
  · rw [dispatch_B6, pfA_lck]; simp
  · rw [dispatch_B7, pfA_lck]; simp

end Decode

def Movzx8MA (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W32 .W32 (.movzx (.reg (.low d .W32))
    (.mem ⟨some (.reg b), ix, e⟩ : RegOrMem .W8))

theorem movzx8MA_instrEffect [Host] (k : Nat) (d : Reg64) (dat : MachineData)
    (P : MachineState → Prop) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr) :
    (instrEffect k (.regular .W32 .W32 (.movzx (.reg (.low d .W32))
        (.mem ⟨some (.reg b), ix, e⟩ : RegOrMem .W8))) dat).All P ↔
    (dat.load (krAddrIx32 dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W8
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d ((v.zeroExtend 32).zeroExtend 64) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movzx8MA : InstrSimFor Enc.enc Movzx8MA := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix32 rfl hbs
  change AShape _ _ ([0x67] ++ [] ++ rx ++ [0x0f, 0xb6]) (Enc.regNum d) b ix _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movzx8MA_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load8_all hstep
  rw [← hlen] at hl1 hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    opAt_p4 (operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1)
  rw [← krAddrIx32_eq] at hea
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 4 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_two32 hm hrip (op := 0xb6) hrx ⟨t, by simp [ht]⟩ hbytes sN
    (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (fun pn => by revert pn; decide) (by decide)
    (by simpa using hmbm) (by simpa using hsib) M (by simp; omega)
  have hm0 := hmb 0 (by decide)
  simp only [BitVec.add_zero] at hm0
  have hrun := movzx67_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega))
    (pfA_adr 0x0F#8 pn) (pfA_seg 0x0F#8 pn) (pfA_opr 0x0F#8 pn) hW 0xB6#8 1 rfl
    (fun seg hs => operand_mem67_run hm 1 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size1_run hm hrip
        (by have := hcw 0 (by decide); simp only [BitVec.add_zero] at this
            exact this)
        (fun j => (bs1[j]?.getD 0).toBitVec) hm0 seg hs _ _ _))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, movzx_val (m := 8 * 1) (by decide),
    rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans ((dispatch_movzx67 _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

def Movzx16MA (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W32 .W32 (.movzx (.reg (.low d .W32))
    (.mem ⟨some (.reg b), ix, e⟩ : RegOrMem .W16))

theorem movzx16MA_instrEffect [Host] (k : Nat) (d : Reg64) (dat : MachineData)
    (P : MachineState → Prop) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr) :
    (instrEffect k (.regular .W32 .W32 (.movzx (.reg (.low d .W32))
        (.mem ⟨some (.reg b), ix, e⟩ : RegOrMem .W16))) dat).All P ↔
    (dat.load (krAddrIx32 dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W16
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d ((v.zeroExtend 32).zeroExtend 64) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movzx16MA : InstrSimFor Enc.enc Movzx16MA := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix32 rfl hbs
  change AShape _ _ ([0x67] ++ [] ++ rx ++ [0x0f, 0xb7]) (Enc.regNum d) b ix _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movzx16MA_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load16_all hstep
  rw [← hlen] at hl1 hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    opAt_p4 (operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1)
  rw [← krAddrIx32_eq] at hea
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 4 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_two32 hm hrip (op := 0xb7) hrx ⟨t, by simp [ht]⟩ hbytes sN
    (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (fun pn => by revert pn; decide) (by decide)
    (by simpa using hmbm) (by simpa using hsib) M (by simp; omega)
  have hrun := movzx67_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega))
    (pfA_adr 0x0F#8 pn) (pfA_seg 0x0F#8 pn) (pfA_opr 0x0F#8 pn) hW 0xB7#8 2 rfl
    (fun seg hs => operand_mem67_run hm 2 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size2_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, movzx_val (m := 8 * 2) (by decide),
    rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans ((dispatch_movzx67 _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.Addr32
