import KrakenRefinement.Sim.Forms.AddrAny.Mem64
import KrakenRefinement.Sim.Forms.Addr32.Xor

/-!
# Stage S7 pass 3 (address size 32): `adc`/`sbb r64, [b + ix + e]` (`67 REX.W 13/1B /r`)

`AdcRM64A`, `SbbRM64A`: the address-size-32 variants of `AdcRM64BD`/`AdcRM64BI`,
`SbbRM64BD`/`SbbRM64BI` (`Sim/Forms/AluCarry/RM64.lean`), base register with an optional index.
Kraken reads 8 bytes at `krAddrIx32` (the 64-bit address truncated to 32 bits, zero-extended);
the proofs are those of `AdcRM64Any`/`SbbRM64Any` (`Sim/Forms/AddrAny/Mem64.lean`) with the E5
bridge (`enc_ashape_ix32`, `opAt_p4`, `krAddrIx32_eq`, `decode_one32`) and E5's model run
`alu67_ge_mem_run` (`Model/Forms/Addr32/Xor.lean`, which `XorRM64A` uses) in place of
`enc_gshape`, `operand_any`, `decode_one` and `alu_ge_mem_pf_run`.

The predicates of this file are not disjuncts of `S_addrAny`: each is contained in the `…AAny`
predicate of its cell (base `some b`), which is; their proofs and lemmas are used by the
`…AAny` files.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.MemAlu
open KrakenRefinement.Model.Addr32 KrakenRefinement.Model.MemIx KrakenRefinement.Model.AddrAny
open KrakenRefinement.Model.AluCarry
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.MemAlu KrakenRefinement.Sim.AluCarry
open KrakenRefinement.Sim.MemIx KrakenRefinement.Sim.Addr32

namespace KrakenRefinement.Sim.AddrAny

/-- `adc r64, qword [b + ix + e]` at address size 32. -/
def AdcRM64A (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W32 .W64 (.adc (.reg (.low d .W64))
    (.regOrMem (.mem ⟨some (.reg b), ix, e⟩)))

/-- `sbb r64, qword [b + ix + e]` at address size 32. -/
def SbbRM64A (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W32 .W64 (.sbb (.reg (.low d .W64))
    (.regOrMem (.mem ⟨some (.reg b), ix, e⟩)))

theorem adcRM64A_instrEffect [Host] (k : Nat) (d : Reg64) (b : Reg64)
    (ix : Option AddrIndex) (e : ConstExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W64 (.adc (.reg (.low d .W64)) (.regOrMem (.mem ⟨some (.reg b),
        ix, e⟩)))) dat).All
        P ↔
    (dat.load (krAddrIx32 dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)
      .W64
      (fun v d' => .done ⟨{ d' with
            status := .from_result (v + d'.regs.get (.low d .W64) +
                BitVec.ofNat 64 d'.status.cf.toNat) {
              cf := (v + d'.regs.get (.low d .W64) + BitVec.ofNat 64 d'.status.cf.toNat).unsigned !=
                v.unsigned + (d'.regs.get (.low d .W64)).unsigned + (d'.status.cf.toNat : Int)
              af := ((v + d'.regs.get (.low d .W64) +
                  BitVec.ofNat 64 d'.status.cf.toNat).take 4).unsigned !=
                (v.take 4).unsigned + ((d'.regs.get (.low d .W64)).take 4).unsigned +
                  (d'.status.cf.toNat : Int),
              of := (v + d'.regs.get (.low d .W64) + BitVec.ofNat 64 d'.status.cf.toNat).signed !=
                v.signed + (d'.regs.get (.low d .W64)).signed + (d'.status.cf.toNat : Int) }
            regs := d'.regs.set (.low d .W64)
              (v + d'.regs.get (.low d .W64) + BitVec.ofNat 64 d'.status.cf.toNat) },
          Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem sbbRM64A_instrEffect [Host] (k : Nat) (d : Reg64) (b : Reg64)
    (ix : Option AddrIndex) (e : ConstExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W64 (.sbb (.reg (.low d .W64)) (.regOrMem (.mem ⟨some (.reg b),
        ix, e⟩)))) dat).All
        P ↔
    (dat.load (krAddrIx32 dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)
      .W64
      (fun v d' => .done ⟨{ d' with
            status := .from_result (d'.regs.get (.low d .W64) - v -
                BitVec.ofNat 64 d'.status.cf.toNat) {
              cf := (d'.regs.get (.low d .W64) - v - BitVec.ofNat 64 d'.status.cf.toNat).unsigned !=
                (d'.regs.get (.low d .W64)).unsigned - v.unsigned - (d'.status.cf.toNat : Int)
              af := ((d'.regs.get (.low d .W64) - v -
                  BitVec.ofNat 64 d'.status.cf.toNat).take 4).unsigned !=
                ((d'.regs.get (.low d .W64)).take 4).unsigned - (v.take 4).unsigned -
                  (d'.status.cf.toNat : Int),
              of := (d'.regs.get (.low d .W64) - v - BitVec.ofNat 64 d'.status.cf.toNat).signed !=
                (d'.regs.get (.low d .W64)).signed - v.signed - (d'.status.cf.toNat : Int) }
            regs := d'.regs.set (.low d .W64)
              (d'.regs.get (.low d .W64) - v - BitVec.ofNat 64 d'.status.cf.toNat) },
          Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_adcRM64A : InstrSimFor Enc.enc AdcRM64A := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix32 rfl hbs
  change AShape _ _ ([0x67] ++ [] ++ rx ++ [0x13]) (Enc.regNum d) b ix _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [adcRM64A_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  rw [get_low64] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, h0, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hmb hstep
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    opAt_p4 (operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1)
  rw [← krAddrIx32_eq] at hea
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, -, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  have hri := regIdx_bit (k := 2#2) d hRb
  have hv : rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8 =
      BitVec.ofInt 64 (Int.ofBytes bs8) := rbAcc8_ofBytes bs8
  generalize BitVec.ofInt 64 (Int.ofBytes bs8) = B at hv hstep
  have hA := hR.regs.1 d
  generalize s.data.regs.get64 d = A at hstep hA
  have hspec : ∀ σ', (gpr_arith_logic_spec 8 2 A
      (rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8) f).run σ' =
      .ok (adcRes A B (cfIn f), adcFlags A B (cfIn f) f, 0#32) σ' := fun σ' => by
    rw [hv]; exact gpr_adc_spec_8_run' A B f σ'
  have hrun := alu67_ge_mem_run hm hrip (by omega) hn (fun j hj => hcan j (by omega)) hadr hseg
    hW hmod3 (by decide) 2 (dispatch_13_lck hlck · · _ _ _) (hea M (by simp; omega))
    (fun j hj => hcw j (by omega)) _ (fun j hj => hmb j hj) hf
    (by rw [hreg, hri.1]; exact hA) hspec
  rw [hreg, hri.1] at hrun
  have hpre := hfde.trans hrun
  rw [hl'.symm] at hpre
  unfold aluWriteGE at hpre
  simp only [show (2 == 8) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hpre
  rw [adcFlags, cfIn_eq h0] at hpre
  obtain ⟨hQ, hC⟩ := hstep
  exact carry64_post hR hf d _ (hcan _ (Nat.le_refl _)) _ _ _ _ _ _ hpre hQ
    (by rw [adc_res_comm]; rfl) rfl (adc_status64 A B _) rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_sbbRM64A : InstrSimFor Enc.enc SbbRM64A := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix32 rfl hbs
  change AShape _ _ ([0x67] ++ [] ++ rx ++ [0x1b]) (Enc.regNum d) b ix _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [sbbRM64A_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  rw [get_low64] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, h0, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hmb hstep
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    opAt_p4 (operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1)
  rw [← krAddrIx32_eq] at hea
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, -, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  have hri := regIdx_bit (k := 2#2) d hRb
  have hv : rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8 =
      BitVec.ofInt 64 (Int.ofBytes bs8) := rbAcc8_ofBytes bs8
  generalize BitVec.ofInt 64 (Int.ofBytes bs8) = B at hv hstep
  have hA := hR.regs.1 d
  generalize s.data.regs.get64 d = A at hstep hA
  have hspec : ∀ σ', (gpr_arith_logic_spec 8 6 A
      (rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8) f).run σ' =
      .ok (sbbRes A B (cfIn f), sbbFlags A B (cfIn f) f, 0#32) σ' := fun σ' => by
    rw [hv]; exact gpr_sbb_spec_8_run' A B f σ'
  have hrun := alu67_ge_mem_run hm hrip (by omega) hn (fun j hj => hcan j (by omega)) hadr hseg
    hW hmod3 (by decide) 6 (dispatch_1B_lck hlck · · _ _ _) (hea M (by simp; omega))
    (fun j hj => hcw j (by omega)) _ (fun j hj => hmb j hj) hf
    (by rw [hreg, hri.1]; exact hA) hspec
  rw [hreg, hri.1] at hrun
  have hpre := hfde.trans hrun
  rw [hl'.symm] at hpre
  unfold aluWriteGE at hpre
  simp only [show (6 == 8) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hpre
  rw [sbbFlags, cfIn_eq h0] at hpre
  obtain ⟨hQ, hC⟩ := hstep
  exact carry64_post hR hf d _ (hcan _ (Nat.le_refl _)) _ _ _ _ _ _ hpre hQ rfl rfl
    (sbb_status64 A B _) rfl rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.AddrAny
