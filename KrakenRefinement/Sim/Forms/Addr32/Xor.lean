import KrakenRefinement.Sim.Forms.Addr32.Decode
import KrakenRefinement.Sim.Forms.NarrowMem.MovMI
import KrakenRefinement.Sim.Forms.NarrowMem.MemN
import KrakenRefinement.Sim.Forms.MemAlu.XorRM
import KrakenRefinement.Model.Forms.Addr32.Xor

/-!
# Address size 32: `xor r64, [b + ix + e]` and `xor [b + ix + e], r64` (`67 REX.W 33/31 /r`)

`XorRM64A` and `XorMR64A`, for every register, base, index (none, or any index register and
scale), displacement and hint: the address-64 `XorRM64BD`/`XorRM64BI` and `XorMR64`
(`Sim/Forms/MemAlu/`) at Kraken's address-size-32 address `krAddrIx32`, which is the model's
effective address at `p4 = true` (`krAddrIx32_eq`). Kraken's outcome with the model's AF draw is
the one simulated, as in the address-64 forms. `XorMR64` at address size 64 takes no index
register; `XorMR64A` does.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.MemAlu
open KrakenRefinement.Model.Addr32
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.MemAlu

namespace KrakenRefinement.Sim.Addr32

def XorRM64A (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W32 .W64 (.xor (.reg (.low d .W64))
    (.regOrMem (.mem ⟨some (.reg b), ix, e⟩)))

def XorMR64A (i : Instr) : Prop :=
  ∃ r b ix e, i = .regular .W32 .W64 (.xor (.mem ⟨some (.reg b), ix, e⟩)
    (.regOrMem (.reg (.low r .W64))))

theorem xorRM64A_instrEffect [Host] (k : Nat) (d b : Reg64) (ix : Option AddrIndex)
    (e : ConstExpr) (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W64 (.xor (.reg (.low d .W64))
        (.regOrMem (.mem ⟨some (.reg b), ix, e⟩)))) dat).All P ↔
    (dat.load (krAddrIx32 dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W64
      (fun v d' => undefined fun af : Bool =>
        .done ⟨{ d' with
            status := .from_result (dat.regs.get (.low d .W64) ^^^ v)
              { cf := false, of := false, af }
            regs := d'.regs.set (.low d .W64) (dat.regs.get (.low d .W64) ^^^ v) },
          Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem xorMR64A_instrEffect [Host] (k : Nat) (r b : Reg64) (ix : Option AddrIndex)
    (e : ConstExpr) (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W64 (.xor (.mem ⟨some (.reg b), ix, e⟩)
        (.regOrMem (.reg (.low r .W64))))) dat).All P ↔
    (dat.load (krAddrIx32 dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W64
      (fun a d' => undefined fun af : Bool =>
        ({ d' with
            status := .from_result (a ^^^ d'.regs.get (.low r .W64))
              { cf := false, of := false, af } }.store
          (krAddrIx32 d'.regs b ix e
            ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)
          (w := .W64) (a ^^^ d'.regs.get (.low r .W64))
          (fun d'' =>
            .done ⟨d'', Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)))).All P :=
  Iff.rfl

theorem instrSim_xorRM64A : InstrSimFor Enc.enc XorRM64A := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix32 rfl hbs
  change AShape _ _ ([0x67] ++ [] ++ rx ++ [0x33]) (Enc.regNum d) b ix _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [xorRM64A_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  rw [get_low64] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hmb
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
  have hspec : ∀ σ', (gpr_arith_logic_spec 8 5 A
      (rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8) f).run σ' =
      .ok (A ^^^ B, logicFlags (A ^^^ B) f, afMask) σ' := fun σ' => by
    rw [hv]; simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_8, gpr_xor_spec_8_run]
  have hrun := alu67_ge_mem_run hm hrip (by omega) hn (fun j hj => hcan j (by omega)) hadr hseg
    hW hmod3 (by decide) 5 (dispatch_33_lck hlck · · _ _ _) (hea M (by simp; omega))
    (fun j hj => hcw j (by omega)) _ (fun j hj => hmb j hj) hf
    (by rw [hreg, hri.1]; exact hA) hspec
  have hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (logicFlags (A ^^^ B) f) afMask
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
        { σ with regs := gprSet σ.regs d (A ^^^ B) } := by
    rw [hfde.trans hrun, hreg, hri.1, hl']
    rfl
  exact logic_gpr_finish hR d hf (hcan _ (Nat.le_refl _)) hpre _ hstep (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => by simp [hlen, ← hpc])

theorem instrSim_xorMR64A : InstrSimFor Enc.enc XorMR64A := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨r, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix32 rfl hbs
  change AShape _ _ ([0x67] ++ [] ++ rx ++ [0x31]) (Enc.regNum r) b ix _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [xorMR64A_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  rw [get_low64] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl8
  have hwin := mem_of_loadBytesN hl8
  rw [← hlen] at hcw hmb hwin hstep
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
  have hri := regIdx_bit (k := 2#2) r hRb
  have hv : rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8 =
      BitVec.ofInt 64 (Int.ofBytes bs8) := rbAcc8_ofBytes bs8
  generalize BitVec.ofInt 64 (Int.ofBytes bs8) = A at hv hstep
  have hB := hR.regs.1 r
  generalize s.data.regs.get64 r = B at hstep hB
  have hspec : ∀ σ', (gpr_arith_logic_spec 8 5 (rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8)
      B f).run σ' = .ok (A ^^^ B, logicFlags (A ^^^ B) f, afMask) σ' := fun σ' => by
    rw [hv]; simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_8, gpr_xor_spec_8_run]
  have hrun := alu67_eg_mem_run hm hrip (by omega) hn (fun j hj => hcan j (by omega)) hadr hseg
    hW hmod3 (by decide) 5 rfl rfl (dispatch_31_lck hlck · · _ _ _) (hea M (by simp; omega))
    (fun j hj => hcw j (by omega)) _ (fun j hj => hmb j hj) hf
    (by rw [hreg, hri.1]; exact hB) hspec
  generalize hadE : @krAddrIx32 _ s.data.regs b ix e _ = ad at hrun
  have hadE' : krAddrIx32 s.data.regs b ix e
      ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ = ad := hadE
  rw [hadE'] at hwin hstep
  have hlog : ({ σ with mem := wr64 σ.mem ad (A ^^^ B) } : XState).regs.get?
      .log_register_writes = some false := hm.log_register_writes
  have hrun2 : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (σ.regs.insert .rflags (rflagsMergeAF f (logicFlags (A ^^^ B) f)
          (undefBit σ))).insert .rip (s.pc.toBitVec + BitVec.ofNat 64 bs.length)
        mem := wr64 σ.mem ad (A ^^^ B)
        choiceState := undefNext σ } := by
    rw [hfde.trans hrun, run_bind, write_user_rflags_af_run _
      (σ := { σ with mem := wr64 σ.mem ad (A ^^^ B) }) hf, hl']
    exact write_iptr_run (hcan _ (by omega)) (by rw [get?_insert_ne (by decide)]; exact hlog)
  rw [rflagsMergeAF_logicFlags] at hrun2
  obtain ⟨⟨bs8', -⟩, hQ, hC⟩ := store64_all (hstep ((undefBit σ).getLsbD 0))
  rw [← bool_to_bits_getLsbD (undefBit σ)] at hrun2
  exact sim_store_flags_rip hR he hf false _ _ _ _ false _ hwin hrun2 hQ rfl rfl rfl
    (status_from_result _ _) rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.Addr32
