import KrakenRefinement.Sim.Forms.AluCarry.RiStart
import KrakenRefinement.Sim.Forms.AluReg.Alu32
import KrakenRefinement.Model.Forms.AluImm.Unary

/-!
# Batch `Reg32` (EXTEND-ABC A-16): `test r64, imm` and `test r32, imm`

The encoder (`testOp`) emits `[REX.W] F7 /0 id` and, for rax/eax without the `noAcc` hint, the
accumulator form `[REX.W] A9 id` first (`enc_test_ri64`, `enc_test_ri32`). The model runs are the
group-3 `test` digit through `alu_ei_r_run`/`alu_ei_r32_exec_run` (`dispatch_F7_raw`,
`grp3_test`, operation 7) and the accumulator runs `alu_rax_i64_runG`/`alu_eax_i32_runG`, whose
opcode list `IsAccG` includes `A9` (`Model/Forms/AluCarry/Acc.lean`). Nothing is written but the
flags; the proofs close with `logic_core` like `instrSim_testRR32` (AF undefined on both sides).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.AluReg
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.AluReg

namespace KrakenRefinement.Sim.Reg32

/-- The encoder's bytes for `test r64, imm`. -/
theorem enc_test_ri64 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {r : Reg64} {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw .W64 (.test (.reg (.low r .W64)) (.imm e))) = some bs) :
    let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
    (bs = [rexRB .rax r, 0xF7, Enc.modrm 3 0 (Enc.regNum r)] ++ Enc.leBytes v 4 ∧
      Enc.inS 32 v) ∨
    (r = .rax ∧ bs = [0x48, 0xA9] ++ Enc.leBytes v 4 ∧ Enc.inS 32 v) := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms] at he
  by_cases hr : r = .rax
  · subst hr
    rcases hn : h.noAcc <;>
      by_cases c6 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 6⟩).toInt <;>
      by_cases c7 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 7⟩).toInt <;>
      simp [Enc.testOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod, Enc.opsz,
        Enc.lits, Enc.isAcc, Enc.rex, hn, c6, c7, Enc.immFull, Enc.firstFit, Enc.resolve,
        Enc.Piece.len, Enc.leBytes, Enc.byteOr, show Enc.regNum .rax = 0 from rfl] at he ⊢
    all_goals
      obtain ⟨-, rfl⟩ := he
      simp [rexB, show Enc.regNum .rax = 0 from rfl, c6, c7]
  · by_cases c7 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 7⟩).toInt <;>
    cases r <;> first | exact absurd rfl hr |
      simp [Enc.testOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod, Enc.opsz,
        Enc.lits, Enc.isAcc, Enc.rex, c7, Enc.immFull, Enc.firstFit, Enc.resolve,
        Enc.Piece.len, Enc.leBytes, Enc.byteOr, Enc.regNum] at he ⊢
    all_goals
      obtain ⟨-, rfl⟩ := he
      simp [rexB, Enc.regNum, c7]

/-- The encoder's bytes for `test r32, imm`. -/
theorem enc_test_ri32 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {r : Reg64} {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw .W32 (.test (.reg (.low r .W32)) (.imm e))) = some bs) :
    let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
    (bs = rex32 .rax r ++ [0xF7, Enc.modrm 3 0 (Enc.regNum r)] ++ Enc.leBytes v 4 ∧
      Enc.inSU 32 v) ∨
    (r = .rax ∧ bs = [0xA9] ++ Enc.leBytes v 4 ∧ Enc.inSU 32 v) := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms] at he
  by_cases hr : r = .rax
  · subst hr
    rcases hn : h.noAcc <;>
      by_cases c5 : Enc.inSU 32 (@ConstExpr.interp! L e ⟨a, a + 5⟩).toInt <;>
      by_cases c6 : Enc.inSU 32 (@ConstExpr.interp! L e ⟨a, a + 6⟩).toInt <;>
      simp [Enc.testOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod, Enc.opsz,
        Enc.lits, Enc.isAcc, Enc.rex, hn, c5, c6, Enc.immFull, Enc.firstFit, Enc.resolve,
        Enc.Piece.len, Enc.leBytes, Enc.byteOr, show Enc.regNum .rax = 0 from rfl, rexOpt] at he ⊢
    all_goals
      obtain ⟨-, rfl⟩ := he
      simp [c5, c6]
  · by_cases c6 : Enc.inSU 32 (@ConstExpr.interp! L e ⟨a, a + 6⟩).toInt <;>
    by_cases c7 : Enc.inSU 32 (@ConstExpr.interp! L e ⟨a, a + 7⟩).toInt <;>
    cases r <;> first | exact absurd rfl hr |
      simp [Enc.testOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod, Enc.opsz,
        Enc.lits, Enc.isAcc, Enc.rex, c6, c7, Enc.immFull, Enc.firstFit, Enc.resolve,
        Enc.Piece.len, Enc.leBytes, Enc.byteOr, Enc.regNum, rexOpt] at he ⊢
    all_goals
      obtain ⟨-, rfl⟩ := he
      simp [rexB, c6, c7]


section Pre
variable [SailChoice]

/-- The model step of `test r64, imm` from the encoder's bytes, up to its last two actions. -/
theorem test_ri64_pre {σ : XState} (hm : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {bs : List UInt8}
    (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? =
      some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j))
    {r : Reg64} {v : Int}
    (hshape : (bs = [rexRB .rax r, 0xF7, Enc.modrm 3 0 (Enc.regNum r)] ++ Enc.leBytes v 4 ∧
        Enc.inS 32 v) ∨
      (r = .rax ∧ bs = [0x48, 0xA9] ++ Enc.leBytes v 4 ∧ Enc.inS 32 v))
    {A : BitVec 64} (hA : gprGet? σ.regs r = some A) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec 8 7 A (BitVec.ofInt 64 v) f).run σ' =
      .ok (res, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 bs.length).setWidth 48)).run σ := by
  obtain ⟨hr1, hr2, hmod, hrm, -, -, -⟩ := ri64_decodeG 0 (by decide) r
  have hreg : _get_modr_m_reg (Enc.modrm 3 0 (Enc.regNum r)).toBitVec = 0#3 := by
    cases r <;> decide
  have hb' := bytes_getD hb
  rcases hshape with ⟨hsh, hin⟩ | ⟨rfl, hsh, hin⟩
  · have hl : bs.length = 7 := by rw [hsh]; simp [Enc.leBytes]
    have h0 := hb' 0 (by omega)
    have h1 := hb' 1 (by omega)
    have h2 := hb' 2 (by omega)
    rw [hsh] at h0 h1 h2
    have himm : ∀ j < 4, σ.mem[memKey (pc + BitVec.ofNat 64 3 + BitVec.ofNat 64 j)]? =
        some (((Enc.leBytes v 4)[j]?.getD 0).toBitVec) := fun j hj => by
      have := hb' (3 + j) (by rw [hl]; omega)
      rw [← add_ofNat_add_ofNat, show 3 + j = j + 3 by omega, hsh] at this
      simpa [List.getElem?_append_right] using this
    have hbF7 : (rbAcc 4 (fun j => ((Enc.leBytes v 4)[j]?.getD 0).toBitVec) 4).signExtend 64
        = BitVec.ofInt 64 v := by
      rw [rbAcc_leBytes]; exact signExtend_ofInt32 _ hin
    have hci : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 3 + BitVec.ofNat 64 k) := fun k hk => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc (3 + k) (by omega)
    have := alu_ei_r_run hm hrip 4 (by decide) (by decide) (fun j hj => hc j (by omega))
      (op := 0xF7#8) (by simpa using h0) (by simpa using h1) (by simpa using h2) hr1 hr2 hmod
      (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
      (fun σ' => by simp [select_operand_size, in_64bit_mode, rexw_facts _ hr1 hr2]) 7
      (fun sr tr => by rw [dispatch_F7_raw, grp3_test _ _ _ _ _ _ _ _ (pfOf_lck _ _) hreg])
      (rme_size4_run hm hrip hci _ himm 1 (by decide) _) (logext32 _)
      (bits_loghead64 _) hf (by rw [hrm]; exact hA) (fun σ' => by
        rw [show BitVec.ofInt 64 _ = BitVec.ofInt 64 v from hbF7]; exact hspec σ')
    rw [hl]
    simpa [aluWrite] using this
  · have hl : bs.length = 6 := by rw [hsh]; simp [Enc.leBytes]
    have h0 := hb' 0 (by omega)
    have h1 := hb' 1 (by omega)
    rw [hsh] at h0 h1
    have himm : ∀ j < 4, σ.mem[memKey (pc + BitVec.ofNat 64 2 + BitVec.ofNat 64 j)]? =
        some (((Enc.leBytes v 4)[j]?.getD 0).toBitVec) := fun j hj => by
      have := hb' (2 + j) (by rw [hl]; omega)
      rw [← add_ofNat_add_ofNat, show 2 + j = j + 2 by omega, hsh] at this
      simpa [List.getElem?_append_right] using this
    have hbacc : (rbAcc 4 (fun j => ((Enc.leBytes v 4)[j]?.getD 0).toBitVec) 4).signExtend 64
        = BitVec.ofInt 64 v := by
      rw [rbAcc_leBytes]; exact signExtend_ofInt32 _ hin
    have := alu_rax_i64_runG hm hrip (fun j hj => hc j (by omega)) (op := 0xA9#8)
      (by simpa using h0) (by simpa using h1) (by decide) (by decide) (by unfold IsAccG; decide)
      (by decide) _ himm hA hf (fun σ' => by
        rw [hbacc, show accNumG 0xA9#8 = 7 by simp [accNumG]]; exact hspec σ')
    rw [hl]
    simpa [aluWrite, accNumG] using this

/-- The model step of `test r32, imm` from the encoder's bytes, up to its last two actions. -/
theorem test_ri32_pre {σ : XState} (hm : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {bs : List UInt8}
    (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? =
      some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j))
    {r : Reg64} {v : Int}
    (hshape : (bs = rex32 .rax r ++ [0xF7, Enc.modrm 3 0 (Enc.regNum r)] ++ Enc.leBytes v 4 ∧
        Enc.inSU 32 v) ∨
      (r = .rax ∧ bs = [0xA9] ++ Enc.leBytes v 4 ∧ Enc.inSU 32 v))
    {A : BitVec 64} (hA : gprGet? σ.regs r = some A) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec 4 7 ((A.setWidth 32).setWidth 64)
      ((BitVec.ofInt 32 v).setWidth 64) f).run σ' = .ok (res, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 bs.length).setWidth 48)).run σ := by
  rcases hshape with ⟨hsh, hin⟩ | ⟨rfl, hsh, hin⟩
  · obtain ⟨L, rx, pn, hl, hL, hw, hy, htl, hrun⟩ :=
      ri32_fetch hm hrip (k := 0) (by omega) hsh hb hc (by decide)
        (by decide) (by decide) (by decide) (by decide)
    have hl4 : bs.length = L + 4 := by rw [hl]; simp [Enc.leBytes]
    obtain ⟨hmod, hreg, -, -⟩ := rm32_decode 0 (by omega) r
    rw [hrun, hl4]
    have hci : ∀ j ≤ 3, Canonical (pc + BitVec.ofNat 64 L + BitVec.ofNat 64 j) :=
      fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc (L + j) (by omega)
    have := alu_ei_r32_exec_run (op := 0xF7#8) hm L 4 (by decide) (by decide) (by omega)
      (fun j hj => hc j (by omega)) pn hw hmod (by decide)
      (fun σ' => by simp [select_operand_size, in_64bit_mode, hw, pfOf_opr]) 7
      (fun sr tr => by rw [dispatch_F7_raw, grp3_test _ _ _ _ _ _ _ _ (pfOf_lck _ _) hreg])
      (rme_size4_run hm hrip hci
        (fun j => ((Enc.leBytes v 4)[j]?.getD 0).toBitVec)
        (fun j hj => htl j (by simp [Enc.leBytes]; omega)) 1
        (by decide) _) (logext32 _)
      (bits_loghead32 _) hf (by rw [hy]; exact hA)
      (fun σ' => by rw [rbAcc_leBytes, BitVec.ofInt_toInt]; exact hspec σ')
    simpa [aluWrite32] using this
  · have hb' := bytes_getD hb
    have hl : bs.length = 5 := by rw [hsh]; simp [Enc.leBytes]
    have h0 := hb' 0 (by omega)
    rw [hsh] at h0
    have himm : ∀ j < 4, σ.mem[memKey (pc + BitVec.ofNat 64 1 + BitVec.ofNat 64 j)]? =
        some (((Enc.leBytes v 4)[j]?.getD 0).toBitVec) := fun j hj => by
      have := hb' (1 + j) (by rw [hl]; omega)
      rw [← add_ofNat_add_ofNat, show 1 + j = j + 1 by omega, hsh] at this
      simpa [List.getElem?_append_right] using this
    have := alu_eax_i32_runG hm hrip (fun j hj => hc j (by omega)) (op := 0xA9#8)
      (by simpa using h0) (by unfold IsAccG; decide) (by decide) _ himm hA hf (fun σ' => by
        rw [rbAcc_leBytes, show accNumG 0xA9#8 = 7 by simp [accNumG]]; exact hspec σ')
    rw [hl]
    simpa [aluWrite32, accNumG] using this

end Pre

/-- `test r64, imm`. -/
def TestRI64 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W64 (.test (.reg (.low d .W64)) (.imm e))

/-- `test r32, imm`. -/
def TestRI32 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W32 (.test (.reg (.low d .W32)) (.imm e))

section Kraken
variable [Host] (k : Nat) (aw : Width) (d : Reg64) (e : ConstExpr) (dat : MachineData)
  (P : MachineState → Prop)

theorem testImm64_instrEffect :
    (instrEffect k (.regular aw .W64 (.test (.reg (.low d .W64)) (.imm e))) dat).All P ↔
    ∀ af : Bool, P ⟨{ dat with
          status := .from_result (dat.regs.get64 d &&& immK k e) { cf := false, af, of := false } },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64]
  exact Iff.rfl

theorem testImm32_instrEffect :
    (instrEffect k (.regular aw .W32 (.test (.reg (.low d .W32)) (.imm e))) dat).All P ↔
    ∀ af : Bool, P ⟨{ dat with
          status := .from_result (dat.regs.get (.low d .W32) &&& immK32 k e)
            { cf := false, af, of := false } },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

end Kraken

/-- `test r64, imm` simulates. -/
theorem instrSim_testRI64 : InstrSimFor Enc.enc TestRI64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hshape := enc_test_ri64 hbs
  simp only at hshape
  generalize hvv : (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = x at hshape
  have hB : immK k e = BitVec.ofInt 64 x.toInt := by
    unfold immK
    rw [← hvv, ← hlen, BitVec.truncate_eq_setWidth, BitVec.setWidth_eq, Int64.toInt,
      BitVec.ofInt_toInt]
    rfl
  rw [testImm64_instrEffect, hB] at hstep
  have hm := hR.mode
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA := hR.regs.1 d
  generalize s.data.regs.get64 d = A at hstep hA
  have hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (logicFlags (A &&& BitVec.ofInt 64 x.toInt) f) afMask
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
        { σ with regs := optSet σ.regs none } :=
    test_ri64_pre hm hR.pc.1 hbytes hcan hshape hA hf (res := A &&& BitVec.ofInt 64 x.toInt)
      (fun σ' => by simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_8, gpr_and_spec_8_run])
  exact logic_core hR hf none _ _ _ _ (rflagsMergeAF_logicFlags _ _)
    (hcan bs.length (Nat.le_refl _)) hpre _ hstep (fun _ => rfl) (fun _ => rfl)
    (fun _ => status_from_result _ _) (fun _ => rfl) (fun _ => rfl)
    (fun _ => by simp [hlen, ← hpc])

/-- `test r32, imm` simulates. -/
theorem instrSim_testRI32 : InstrSimFor Enc.enc TestRI32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hshape := enc_test_ri32 hbs
  simp only at hshape
  generalize hvv : (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = x at hshape
  have hB : immK32 k e = BitVec.ofInt 32 x.toInt := by
    unfold immK32
    rw [← hvv, ← hlen, BitVec.truncate_eq_setWidth, Int64.toInt, ofInt32_toInt]
    rfl
  rw [testImm32_instrEffect, get_low32, hB] at hstep
  have hm := hR.mode
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA := hR.regs.1 d
  generalize s.data.regs.get64 d = A at hstep hA
  have hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (logicFlags32 (A.setWidth 32 &&& BitVec.ofInt 32 x.toInt) f) afMask
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
        { σ with regs := optSet σ.regs none } :=
    test_ri32_pre hm hR.pc.1 hbytes hcan hshape hA hf
      (res := (A.setWidth 32 &&& BitVec.ofInt 32 x.toInt).setWidth 64)
      (fun σ' => by rw [gpr_and_spec_4_run (Or.inr rfl), setWidth_setWidth_32,
        setWidth_setWidth_32])
  exact logic_core hR hf none _ _ _ _ (rflagsMergeAF_logicFlags32 _ _)
    (hcan bs.length (Nat.le_refl _)) hpre _ hstep (fun _ => rfl) (fun _ => rfl)
    (fun _ => status_from_result32 _ _) (fun _ => rfl) (fun _ => rfl)
    (fun _ => by simp [hlen, ← hpc])

end KrakenRefinement.Sim.Reg32
