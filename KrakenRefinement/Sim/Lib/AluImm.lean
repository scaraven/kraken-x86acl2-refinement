import KrakenRefinement.Sim.Lib.AluRR
import KrakenRefinement.Sim.Bridge.Mov
import KrakenRefinement.Model.Lib.AluImm

/-!
# Layer (b), Stage C1 library use: ALU with a sign-extended immediate (`cmp r64, imm`)

* `enc_alu_ri`: the encoder's bytes for any ALU operation `aluOp k` on a 64-bit register other
  than `rax` and an immediate: `REX.W(B) 83 /k ib` when the value fits in a signed byte (under
  `imm := auto` or `short`), else `REX.W(B) 81 /k id` (under `auto` or `long`). For `rax` the
  encoder may also pick the accumulator form `REX.W 05+8k id` (not covered here).
* `signExtend_ofInt`: the model's sign extension of the `n`-byte little-endian field is
  Kraken's 64-bit immediate (`imm8`: `n = 1`, `imm32`: `n = 4`).
* `CmpRImm`: `cmp r64, imm` with `r ≠ rax`, through `alu83_r_run` / `alu81_r_run`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

/-- The encoder's bytes for `aluOp k` on a register other than `rax` and an immediate. -/
theorem enc_alu_ri {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {i : Instr} (k : Nat) (hk : k < 8) {r : Reg64} {e : ConstExpr} {bs : List UInt8}
    (hop : Enc.encodeAt L a h i =
      Enc.aluOp k aw h (.reg (.low r .W64)) (.imm e) >>= Enc.firstFit L a)
    (hr : r ≠ .rax)
    (he : Enc.encode L a n h i = some bs) :
    let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
    (bs = [rexRB .rax r, 0x83, Enc.modrm 3 k (Enc.regNum r)] ++ Enc.leBytes v 1 ∧ Enc.inS 8 v) ∨
    (bs = [rexRB .rax r, 0x81, Enc.modrm 3 k (Enc.regNum r)] ++ Enc.leBytes v 4 ∧
      Enc.inS 32 v) := by
  have hk8 : ¬ 8 ≤ k := by omega
  have hacc : Enc.isAcc (Reg.low r .W64) = false := by cases r <;> first | exact absurd rfl hr | rfl
  simp only [Enc.encode, hop] at he
  rcases hc : h.imm <;>
    by_cases c4 : Enc.inS 8 (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt <;>
    by_cases c7 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 7⟩).toInt <;>
    simp [Enc.aluOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod, Enc.opsz,
      Enc.lits, hk8, hacc, Enc.rex, hc, c4, c7, Enc.immChoice, Enc.immS8, Enc.immFull,
      Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.leBytes,
      show (Width.W64 != Width.W64) = false from rfl] at he ⊢
  all_goals
    obtain ⟨-, rfl⟩ := he
    by_cases h8 : 8 ≤ Enc.regNum r <;> simp [rexB, show Enc.regNum .rax = 0 from rfl, h8, c4, c7]

/-- The sign extension of an 8-bit field holding `v` is `v` at 64 bits, when `v` fits. -/
theorem signExtend_ofInt8 (v : Int) (h : Enc.inS 8 v = true) :
    (BitVec.ofInt 8 v).signExtend 64 = BitVec.ofInt 64 v := by
  simp only [Enc.inS, Bool.and_eq_true, decide_eq_true_eq] at h
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  push_cast at h ⊢
  rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]

/-- The sign extension of a 32-bit field holding `v` is `v` at 64 bits, when `v` fits. -/
theorem signExtend_ofInt32 (v : Int) (h : Enc.inS 32 v = true) :
    (BitVec.ofInt 32 v).signExtend 64 = BitVec.ofInt 64 v := by
  simp only [Enc.inS, Bool.and_eq_true, decide_eq_true_eq] at h
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  push_cast at h ⊢
  rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]

/-- `cmp r64, imm` on a register other than `rax`. -/
def CmpRImm (i : Instr) : Prop :=
  ∃ aw r e, r ≠ .rax ∧ i = .regular aw .W64 (.cmp (.reg (.low r .W64)) (.imm e))

theorem cmpImm_instrEffect [Host] (k : Nat) (aw : Width) (r : Reg64) (e : ConstExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W64 (.cmp (.reg (.low r .W64)) (.imm e))) dat).All P ↔
    let b := (e.interp! ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 64
    P ⟨{ dat with
          status := .from_result (dat.regs.get64 r - b) {
            cf := (dat.regs.get64 r - b).unsigned != (dat.regs.get64 r).unsigned - b.unsigned
            af := ((dat.regs.get64 r - b).take 4).unsigned !=
              ((dat.regs.get64 r).take 4).unsigned - (b.take 4).unsigned,
            of := (dat.regs.get64 r - b).signed != (dat.regs.get64 r).signed - b.signed } },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64]
  exact Iff.rfl

theorem cmpImm_decode (r : Reg64) :
    0x48 ≤ (rexRB .rax r).toBitVec.toNat ∧ (rexRB .rax r).toBitVec.toNat ≤ 0x4F ∧
    _get_modr_m_mod (Enc.modrm 3 7 (Enc.regNum r)).toBitVec = 3#2 ∧
    regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 7 (Enc.regNum r)).toBitVec)
      (rexRB .rax r).toBitVec 0#2) = r ∧
    grp1Num (_get_modr_m_reg (Enc.modrm 3 7 (Enc.regNum r)).toBitVec) = 8 := by
  cases r <;> decide

theorem instrSim_cmpRImm : InstrSimFor Enc.enc CmpRImm := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, r, e, hr, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hshape := enc_alu_ri (h := hints k) (aw := aw) 7 (by decide) rfl hr hbs
  rw [cmpImm_instrEffect] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hlog := hm.log_register_writes
  have hb' := bytes_getD hbytes
  obtain ⟨hr1, hr2, hmod, hrm, hn8⟩ := cmpImm_decode r
  simp only at hshape
  generalize hvv : (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = x at hshape
  have hB : (e.interp! ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 64 =
      BitVec.ofInt 64 x.toInt := by
    rw [← hvv, ← hlen, BitVec.truncate_eq_setWidth, BitVec.setWidth_eq, Int64.toInt,
      BitVec.ofInt_toInt]
    rfl
  rw [hB] at hC hQ
  have hA := hR.regs.1 r
  generalize s.data.regs.get64 r = A at hQ hC hA
  generalize hBdef : BitVec.ofInt 64 x.toInt = B at hQ hC
  have hsub : ∀ σ', (gpr_arith_logic_spec 8 8 A B f).run σ' =
      .ok (A - B, subFlags A B f, 0#32) σ' := fun σ' => by
    simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_8, gpr_sub_spec_8_run]
  have hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (subFlags A B f) 0#32
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run σ := by
    rcases hshape with ⟨hsh, hin⟩ | ⟨hsh, hin⟩
    · have hl : bs.length = 4 := by rw [hsh]; simp [Enc.leBytes]
      have h0 := hb' 0 (by omega)
      have h1 := hb' 1 (by omega)
      have h2 := hb' 2 (by omega)
      have h3 := hb' 3 (by omega)
      rw [hsh] at h0 h1 h2 h3
      have hb83 : (rbAcc 1 (fun j => ((Enc.leBytes x.toInt 1)[j]?.getD 0).toBitVec) 1).signExtend 64
          = B := by
        rw [rbAcc_leBytes, ← hBdef]; exact signExtend_ofInt8 _ hin
      have := alu83_r_run hm hrip (fun j hj => hcan j (by omega)) (by simpa using h0)
        (by simpa using h1) (by simpa using h2)
        (fun j => ((Enc.leBytes x.toInt 1)[j]?.getD 0).toBitVec) (by simpa [Enc.leBytes] using h3) hr1 hr2 hmod hf
        (by rw [hrm]; exact hA) (fun σ' => by rw [hn8, hb83]; exact hsub σ')
      rw [hn8] at this
      rw [hl]
      simpa [aluWrite] using this
    · have hl : bs.length = 7 := by rw [hsh]; simp [Enc.leBytes]
      have h0 := hb' 0 (by omega)
      have h1 := hb' 1 (by omega)
      have h2 := hb' 2 (by omega)
      rw [hsh] at h0 h1 h2
      have himm : ∀ j < 4, σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 3 + BitVec.ofNat 64 j)]? =
          some (((Enc.leBytes x.toInt 4)[j]?.getD 0).toBitVec) := fun j hj => by
        have := hb' (3 + j) (by rw [hl]; omega)
        rw [← add_ofNat_add_ofNat, show 3 + j = j + 3 by omega, hsh] at this
        simpa [List.getElem?_append_right] using this
      have hb81 : (rbAcc 4 (fun j => ((Enc.leBytes x.toInt 4)[j]?.getD 0).toBitVec) 4).signExtend 64
          = B := by
        rw [rbAcc_leBytes, ← hBdef]; exact signExtend_ofInt32 _ hin
      have := alu81_r_run hm hrip (fun j hj => hcan j (by omega)) (by simpa using h0)
        (by simpa using h1) (by simpa using h2) _ himm hr1 hr2 hmod hf
        (by rw [hrm]; exact hA) (fun σ' => by rw [hn8, hb81]; exact hsub σ')
      rw [hn8] at this
      rw [hl]
      simpa [aluWrite] using this
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (σ.regs.insert .rflags (subFlags A B f)).insert .rip
          (s.pc.toBitVec + BitVec.ofNat 64 bs.length)
        choiceState := σ.choiceState } := by
    rw [hpre, run_bind, write_user_rflags_run _ hf, subFlags_eq, rflagsMerge_updFlags]
    exact write_iptr_run (hcan _ (Nat.le_refl _))
      (by rw [get?_insert_ne (by decide)]; exact hlog)
  rw [subFlags_eq] at hrun
  exact sim_flags_rip hR hf _ _ _ _ _ _ _ hrun hQ rfl rfl (cmp_status A B) rfl rfl
    (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim
