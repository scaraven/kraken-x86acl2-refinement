import KrakenRefinement.Sim.Forms.AluImm.AluRI64
import KrakenRefinement.Sim.Forms.AluImm.AluRI32
import KrakenRefinement.Model.Forms.AluCarry.Acc

/-!
# Batches `AluCarry`/`Reg32`: the ALU group on a register and an immediate, every digit

`Sim/Forms/AluImm` proves the common start of `op r64, imm` (`alu_ri64_start`) for the digits
add/and/sub/cmp and of `op r32, imm` (`alu_ri32_start`) for or/cmp; the restriction is only in
the decode facts and in the accumulator opcodes their runs accept. Here the same lemmas
(`…G`, copies with those two parts widened) for every digit `k < 8`, with the accumulator
opcodes `05+8k` of `Model/Forms/AluCarry/Acc.lean` (`accNumG`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Sim.AluImm

/-- Decode facts of the group-1 bytes on a 64-bit register, for the four digits this batch uses
(add 0, and 4, sub 5, cmp 7), and of the accumulator opcode `05+8k`. -/
theorem ri64_decodeG (k : Nat) (hk : k < 8) (r : Reg64) :
    0x48 ≤ (rexRB .rax r).toBitVec.toNat ∧ (rexRB .rax r).toBitVec.toNat ≤ 0x4F ∧
    _get_modr_m_mod (Enc.modrm 3 k (Enc.regNum r)).toBitVec = 3#2 ∧
    regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 k (Enc.regNum r)).toBitVec)
      (rexRB .rax r).toBitVec 0#2) = r ∧
    grp1Num (_get_modr_m_reg (Enc.modrm 3 k (Enc.regNum r)).toBitVec) =
      accNumG (UInt8.ofNat (k * 8 + 5)).toBitVec ∧
    IsAccG (UInt8.ofNat (k * 8 + 5)).toBitVec ∧
    (0x00#8 == (0x01#8 &&& (UInt8.ofNat (k * 8 + 5)).toBitVec)) = false := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7)
    with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases r <;>
    refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, by decide⟩ <;>
    simp [IsAccG]

section Pre
variable [SailChoice]

/-- The model step of `aluOp k` on a 64-bit register and an immediate, from the encoder's bytes,
up to the operation's last two actions. -/
theorem alu_ri64_preG {σ : XState} (hm : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {bs : List UInt8}
    (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? =
      some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j))
    (k : Nat) (hk : k < 8) {r : Reg64} {v : Int}
    (hshape : (bs = [rexRB .rax r, 0x83, Enc.modrm 3 k (Enc.regNum r)] ++ Enc.leBytes v 1 ∧
        Enc.inS 8 v) ∨
      (bs = [rexRB .rax r, 0x81, Enc.modrm 3 k (Enc.regNum r)] ++ Enc.leBytes v 4 ∧
        Enc.inS 32 v) ∨
      (r = .rax ∧ bs = [0x48, UInt8.ofNat (k * 8 + 5)] ++ Enc.leBytes v 4 ∧ Enc.inS 32 v))
    {A : BitVec 64} (hA : gprGet? σ.regs r = some A) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec 8 (accNumG (UInt8.ofNat (k * 8 + 5)).toBitVec) A
      (BitVec.ofInt 64 v) f).run σ' = .ok (res, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 bs.length).setWidth 48)).run
        { σ with
          regs := aluWrite (accNumG (UInt8.ofNat (k * 8 + 5)).toBitVec) σ.regs r res } := by
  obtain ⟨hr1, hr2, hmod, hrm, hn, hacc, hbyte⟩ := ri64_decodeG k hk r
  have hb' := bytes_getD hb
  rcases hshape with ⟨hsh, hin⟩ | ⟨hsh, hin⟩ | ⟨rfl, hsh, hin⟩
  · have hl : bs.length = 4 := by rw [hsh]; simp [Enc.leBytes]
    have h0 := hb' 0 (by omega)
    have h1 := hb' 1 (by omega)
    have h2 := hb' 2 (by omega)
    have h3 := hb' 3 (by omega)
    rw [hsh] at h0 h1 h2 h3
    have hb83 : (rbAcc 1 (fun j => ((Enc.leBytes v 1)[j]?.getD 0).toBitVec) 1).signExtend 64
        = BitVec.ofInt 64 v := by
      rw [rbAcc_leBytes]; exact signExtend_ofInt8 _ hin
    have := alu83_r_run hm hrip (fun j hj => hc j (by omega)) (by simpa using h0)
      (by simpa using h1) (by simpa using h2)
      (fun j => ((Enc.leBytes v 1)[j]?.getD 0).toBitVec) (by simpa [Enc.leBytes] using h3) hr1
      hr2 hmod hf (by rw [hrm]; exact hA) (fun σ' => by rw [hn, hb83]; exact hspec σ')
    rw [hn, hrm] at this
    rw [hl]
    exact this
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
    have hb81 : (rbAcc 4 (fun j => ((Enc.leBytes v 4)[j]?.getD 0).toBitVec) 4).signExtend 64
        = BitVec.ofInt 64 v := by
      rw [rbAcc_leBytes]; exact signExtend_ofInt32 _ hin
    have := alu81_r_run hm hrip (fun j hj => hc j (by omega)) (by simpa using h0)
      (by simpa using h1) (by simpa using h2) _ himm hr1 hr2 hmod hf
      (by rw [hrm]; exact hA) (fun σ' => by rw [hn, hb81]; exact hspec σ')
    rw [hn, hrm] at this
    rw [hl]
    exact this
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
    rw [hl]
    exact alu_rax_i64_runG hm hrip (fun j hj => hc j (by omega)) (by simpa using h0)
      (by simpa using h1) (by decide) (by decide) hacc hbyte _ himm hA hf
      (fun σ' => by rw [hbacc]; exact hspec σ')

end Pre

/-- From the fetched bytes of `aluOp k` on `r` and `e` (`k` one of add/and/sub/cmp): the
immediate as Kraken reads it, and the model step up to the last two actions, for a spec result
the caller supplies. -/
theorem alu_ri64_startG [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width}
    {r : Reg64} {e : ConstExpr} {op : Operation .W64} (kd : Nat)
    (hkd : kd < 8)
    (hop : ∀ L a h, Enc.encodeAt L a h (.regular aw .W64 op) =
      Enc.aluOp kd aw h (.reg (.low r .W64)) (.imm e) >>= Enc.firstFit L a)
    {s : MachineState} {σ : XState} {bs : List UInt8}
    (hbs : Enc.enc.encode inferInstance (ctxAt Enc.enc hints k) (.regular aw .W64 op) = some bs)
    (hlen : bs.length = Host.layout.instrSize k)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j))
    (hm : UserMode64 σ) (hrip : σ.regs.get? .rip = some s.pc.toBitVec)
    {A : BitVec 64} (hA : gprGet? σ.regs r = some A) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) :
    ∃ B, immK k e = B ∧ ∀ {res : BitVec 64} {out undef : BitVec 32},
      (∀ σ',
        (gpr_arith_logic_spec 8 (accNumG (UInt8.ofNat (kd * 8 + 5)).toBitVec) A B f).run σ' =
        .ok (res, out, undef) σ') →
      (x86_fetch_decode_execute ()).run σ =
        (do write_user_rflags out undef
            write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
          { σ with
            regs := aluWrite (accNumG (UInt8.ofNat (kd * 8 + 5)).toBitVec) σ.regs r res } := by
  have hkd8 : kd < 8 := hkd
  have hshape := enc_alu_ri64 (h := hints k) (aw := aw) kd hkd8 (hop _ _ _) hbs
  simp only at hshape
  generalize hvv : (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = x at hshape
  refine ⟨BitVec.ofInt 64 x.toInt, ?_, fun hspec => alu_ri64_preG hm hrip hbytes hcan kd hkd
    hshape hA hf hspec⟩
  unfold immK
  rw [← hvv, ← hlen, BitVec.truncate_eq_setWidth, BitVec.setWidth_eq, Int64.toInt,
    BitVec.ofInt_toInt]
  rfl

section Fetch32
variable [SailChoice] {σ : XState}

end Fetch32

theorem ri32_decodeG (k : Nat) (hk : k < 8) (y : Reg64) :
    _get_modr_m_mod (Enc.modrm 3 k (Enc.regNum y)).toBitVec = 3#2 ∧
    grp1Num (_get_modr_m_reg (Enc.modrm 3 k (Enc.regNum y)).toBitVec) =
      accNumG (UInt8.ofNat (k * 8 + 5)).toBitVec ∧
    IsAccG (UInt8.ofNat (k * 8 + 5)).toBitVec ∧
    (0x00#8 == (0x01#8 &&& (UInt8.ofNat (k * 8 + 5)).toBitVec)) = false ∧
    (rex32 .rax y = [] →
      regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 k (Enc.regNum y)).toBitVec) 0#8 0#2) =
        y) ∧
    (rex32 .rax y = [rex32b .rax y] →
      0x40 ≤ (rex32b .rax y).toBitVec.toNat ∧ (rex32b .rax y).toBitVec.toNat ≤ 0x4F ∧
      logbitp_bits 3 (rex32b .rax y).toBitVec = false ∧
      regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 k (Enc.regNum y)).toBitVec)
        (rex32b .rax y).toBitVec 0#2) = y) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7)
    with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases y <;>
    refine ⟨by decide, by decide, ?_, by decide, by decide, by decide⟩ <;> simp [IsAccG]

/-- From the fetched bytes of `aluOp k` on `r32` and `e` (`k` = or/cmp): the model step up to
the last two actions, for a spec result the caller supplies on Kraken's 32-bit immediate. -/
theorem alu_ri32_startG [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width}
    {r : Reg64} {e : ConstExpr} {op : Operation .W32} (kd : Nat) (hkd : kd < 8)
    (hop : ∀ L a h, Enc.encodeAt L a h (.regular aw .W32 op) =
      Enc.aluOp kd aw h (.reg (.low r .W32)) (.imm e) >>= Enc.firstFit L a)
    {s : MachineState} {σ : XState} {bs : List UInt8}
    (hbs : Enc.enc.encode inferInstance (ctxAt Enc.enc hints k) (.regular aw .W32 op) = some bs)
    (hlen : bs.length = Host.layout.instrSize k)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j))
    (hm : UserMode64 σ) (hrip : σ.regs.get? .rip = some s.pc.toBitVec)
    {A : BitVec 64} (hA : gprGet? σ.regs r = some A) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec 4 (accNumG (UInt8.ofNat (kd * 8 + 5)).toBitVec)
      ((A.setWidth 32).setWidth 64) ((immK32 k e).setWidth 64) f).run σ' =
        .ok (res, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
        { σ with
          regs := aluWrite32 (accNumG (UInt8.ofNat (kd * 8 + 5)).toBitVec) σ.regs r res } := by
  have hshape := enc_alu_ri32 (h := hints k) (aw := aw) kd (by omega) (hop _ _ _) hbs
  simp only at hshape
  generalize hvv : (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = x at hshape
  have hB : immK32 k e = BitVec.ofInt 32 x.toInt := by
    unfold immK32
    rw [← hvv, ← hlen, BitVec.truncate_eq_setWidth, Int64.toInt, ofInt32_toInt]
    rfl
  rw [hB] at hspec
  obtain ⟨-, hn, hacc, hbyte, -, -⟩ := ri32_decodeG kd hkd r
  rcases hshape with ⟨hsh, hin⟩ | ⟨hsh, hin⟩ | ⟨rfl, hsh, hin⟩
  · obtain ⟨L, rx, pn, hl, hL, hw, hy, htl, hrun⟩ :=
      ri32_fetch hm hrip (by omega) hsh hbytes hcan
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hl1 : bs.length = L + 1 := by rw [hl]; simp [Enc.leBytes]
    have hmod := (ri32_decodeG kd hkd r).1
    rw [hrun, hl1]
    have h0 := htl 0 (by simp [Enc.leBytes])
    rw [show BitVec.ofNat 64 0 = 0 from rfl,
      show s.pc.toBitVec + BitVec.ofNat 64 L + 0 = s.pc.toBitVec + BitVec.ofNat 64 L from
        BitVec.add_zero _] at h0
    have := alu_ei_r32_exec_run (op := 0x83#8) hm L 1 (by decide) (by decide) (by omega)
      (fun j hj => hcan j (by omega)) pn hw hmod (by decide)
      (fun σ' => by simp [select_operand_size]) (grp1Num (_get_modr_m_reg
        (Enc.modrm 3 kd (Enc.regNum r)).toBitVec))
      (fun sr tr => by rw [dispatch_83_raw, grp1Chain_eq _ _ _ _ _ _ _ _ (pfOf_lck _ _)])
      (rme_size1_run hm hrip (hcan L (by omega))
        (fun j => ((Enc.leBytes x.toInt 1)[j]?.getD 0).toBitVec) h0 1 (by decide) _ _ _) (logext8 _)
      (bits_loghead32 _) hf (by rw [hy]; exact hA)
      (fun σ' => by rw [hn, rbAcc_leBytes, imm8_32 _ hin]; exact hspec σ')
    rw [hn, hy] at this
    exact this
  · obtain ⟨L, rx, pn, hl, hL, hw, hy, htl, hrun⟩ :=
      ri32_fetch hm hrip (by omega) hsh hbytes hcan
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hl4 : bs.length = L + 4 := by rw [hl]; simp [Enc.leBytes]
    have hmod := (ri32_decodeG kd hkd r).1
    rw [hrun, hl4]
    have hci : ∀ j ≤ 3, Canonical (s.pc.toBitVec + BitVec.ofNat 64 L + BitVec.ofNat 64 j) :=
      fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcan (L + j) (by omega)
    have := alu_ei_r32_exec_run (op := 0x81#8) hm L 4 (by decide) (by decide) (by omega)
      (fun j hj => hcan j (by omega)) pn hw hmod (by decide)
      (fun σ' => by simp [select_operand_size, in_64bit_mode, hw, pfOf_opr])
      (grp1Num (_get_modr_m_reg (Enc.modrm 3 kd (Enc.regNum r)).toBitVec))
      (fun sr tr => by rw [dispatch_81_raw, grp1Chain_eq _ _ _ _ _ _ _ _ (pfOf_lck _ _)])
      (rme_size4_run hm hrip hci
        (fun j => ((Enc.leBytes x.toInt 4)[j]?.getD 0).toBitVec)
        (fun j hj => htl j (by simp [Enc.leBytes]; omega)) 1
        (by decide) _) (logext32 _)
      (bits_loghead32 _) hf (by rw [hy]; exact hA)
      (fun σ' => by rw [hn, rbAcc_leBytes, BitVec.ofInt_toInt]; exact hspec σ')
    rw [hn, hy] at this
    exact this
  · have hb' := bytes_getD hbytes
    have hl : bs.length = 5 := by rw [hsh]; simp [Enc.leBytes]
    have h0 := hb' 0 (by omega)
    rw [hsh] at h0
    have himm : ∀ j < 4, σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 1 + BitVec.ofNat 64 j)]? =
        some (((Enc.leBytes x.toInt 4)[j]?.getD 0).toBitVec) := fun j hj => by
      have := hb' (1 + j) (by rw [hl]; omega)
      rw [← add_ofNat_add_ofNat, show 1 + j = j + 1 by omega, hsh] at this
      simpa [List.getElem?_append_right] using this
    rw [hl]
    exact alu_eax_i32_runG hm hrip (fun j hj => hcan j (by omega)) (by simpa using h0) hacc hbyte
      _ himm hA hf (fun σ' => by rw [rbAcc_leBytes]; exact hspec σ')

end KrakenRefinement.Sim.AluImm
