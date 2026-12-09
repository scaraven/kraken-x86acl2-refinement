import KrakenRefinement.Sim.Lib.Setcc
import KrakenRefinement.Sim.Lib.AluImm
import KrakenRefinement.Model.Forms.AluImm.AluRI8

/-!
# Stage C2 (B2 `AluImm`): `test`/`and r8, imm8` (`AluRI8` of the plan)

* `TestRI8`, `AndRI8`: `op r8, imm8` for every low-byte register (al..dil with REX `40` for
  spl..dil, r8b..r15b with REX `41`; ah..bh are not `.low` registers). Encodings: `[REX] F6 /0 ib`
  and `A8 ib` (al), `[REX] 80 /4 ib` and `24 ib` (al) (`enc_test_ri8`, `enc_and_ri8`).
* The imm8 holds a value in `[-128, 256)`; both sides use its low byte (`ofInt8_toInt`).
* Kraken reads the low byte (`get_low8`) and, for `and`, replaces it (`replaceLow`); the model
  merges the byte into the register (`mergeLow8`, `mergeLow8_eq`). CF = OF = 0 and AF is
  undefined on both sides.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Sim.AluImm

/-- `test r8, imm8`. -/
def TestRI8 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W8 (.test (.reg (.low d .W8)) (.imm e))

/-- `and r8, imm8`. -/
def AndRI8 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W8 (.and (.reg (.low d .W8)) (.imm e))

/-! ## Encoder side -/

/-- The encoder's bytes for `and r8, imm8`. -/
theorem enc_and_ri8 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {r : Reg64} {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw .W8 (.and (.reg (.low r .W8)) (.imm e))) = some bs) :
    let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
    (bs = setccRex r ++ [0x80, Enc.modrm 3 4 (Enc.regNum r)] ++ Enc.leBytes v 1 ∧ Enc.inSU 8 v) ∨
    (r = .rax ∧ bs = [0x24] ++ Enc.leBytes v 1 ∧ Enc.inSU 8 v) := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms] at he
  by_cases hr : r = .rax
  · subst hr
    rcases hn : h.noAcc <;>
      by_cases c2 : Enc.inSU 8 (@ConstExpr.interp! L e ⟨a, a + 2⟩).toInt <;>
      by_cases c3 : Enc.inSU 8 (@ConstExpr.interp! L e ⟨a, a + 3⟩).toInt <;>
      simp [Enc.aluOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod, Enc.opsz,
        Enc.lits, Enc.isAcc, Enc.rex, hn, c2, c3, Enc.immFull, Enc.firstFit, Enc.resolve,
        Enc.Piece.len, Enc.leBytes, Enc.byteOr, show Enc.regNum .rax = 0 from rfl] at he ⊢
    all_goals
      obtain ⟨-, rfl⟩ := he
      simp [setccRex, show Enc.regNum .rax = 0 from rfl, c2, c3]
  · have hacc : Enc.isAcc (Reg.low r .W8) = false := by
      cases r <;> first | exact absurd rfl hr | rfl
    by_cases h3 : Enc.regNum r < 4
    · by_cases c3 : Enc.inSU 8 (@ConstExpr.interp! L e ⟨a, a + 3⟩).toInt <;>
      simp [Enc.aluOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod, Enc.opsz,
        Enc.lits, hacc, Enc.rex, c3, Enc.immFull, Enc.firstFit, Enc.resolve,
        Enc.Piece.len, Enc.leBytes, show ¬ 8 ≤ Enc.regNum r by omega,
        show ¬ 4 ≤ Enc.regNum r by omega] at he ⊢
      all_goals
        obtain ⟨-, rfl⟩ := he
        simp [setccRex, c3, hr, show ¬ 8 ≤ Enc.regNum r by omega, show ¬ 4 ≤ Enc.regNum r by omega]
    · by_cases h8 : 8 ≤ Enc.regNum r
      · by_cases c4 : Enc.inSU 8 (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt <;>
        simp [Enc.aluOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod, Enc.opsz,
          Enc.lits, hacc, Enc.rex, c4, h8, Enc.immFull, Enc.firstFit, Enc.resolve,
          Enc.Piece.len, Enc.leBytes, show ¬ Enc.regNum r < 8 by omega] at he ⊢
        all_goals
          obtain ⟨-, rfl⟩ := he
          simp [setccRex, c4, hr, h8]
      · by_cases c4 : Enc.inSU 8 (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt <;>
        simp [Enc.aluOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod, Enc.opsz,
          Enc.lits, hacc, Enc.rex, c4, h8, Enc.immFull, Enc.firstFit, Enc.resolve,
          Enc.Piece.len, Enc.leBytes, show 4 ≤ Enc.regNum r by omega,
          show Enc.regNum r < 8 by omega] at he ⊢
        all_goals
          obtain ⟨-, rfl⟩ := he
          simp [setccRex, c4, hr, h8, show 4 ≤ Enc.regNum r by omega]
/-- The encoder's bytes for `test r8, imm8`. -/
theorem enc_test_ri8 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {r : Reg64} {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw .W8 (.test (.reg (.low r .W8)) (.imm e))) = some bs) :
    let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
    (bs = setccRex r ++ [0xF6, Enc.modrm 3 0 (Enc.regNum r)] ++ Enc.leBytes v 1 ∧ Enc.inSU 8 v) ∨
    (r = .rax ∧ bs = [0xA8] ++ Enc.leBytes v 1 ∧ Enc.inSU 8 v) := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms] at he
  by_cases hr : r = .rax
  · subst hr
    rcases hn : h.noAcc <;>
      by_cases c2 : Enc.inSU 8 (@ConstExpr.interp! L e ⟨a, a + 2⟩).toInt <;>
      by_cases c3 : Enc.inSU 8 (@ConstExpr.interp! L e ⟨a, a + 3⟩).toInt <;>
      simp [Enc.testOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod, Enc.opsz,
        Enc.lits, Enc.isAcc, Enc.rex, hn, c2, c3, Enc.immFull, Enc.firstFit, Enc.resolve,
        Enc.Piece.len, Enc.leBytes, Enc.byteOr, show Enc.regNum .rax = 0 from rfl] at he ⊢
    all_goals
      obtain ⟨-, rfl⟩ := he
      simp [setccRex, show Enc.regNum .rax = 0 from rfl, c2, c3]
  · have hacc : Enc.isAcc (Reg.low r .W8) = false := by
      cases r <;> first | exact absurd rfl hr | rfl
    by_cases h3 : Enc.regNum r < 4
    · by_cases c3 : Enc.inSU 8 (@ConstExpr.interp! L e ⟨a, a + 3⟩).toInt <;>
      simp [Enc.testOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod, Enc.opsz,
        Enc.lits, hacc, Enc.rex, c3, Enc.immFull, Enc.firstFit, Enc.resolve,
        Enc.Piece.len, Enc.leBytes, Enc.byteOr, show ¬ 8 ≤ Enc.regNum r by omega,
        show ¬ 4 ≤ Enc.regNum r by omega] at he ⊢
      all_goals
        obtain ⟨-, rfl⟩ := he
        simp [setccRex, c3, hr, show ¬ 8 ≤ Enc.regNum r by omega, show ¬ 4 ≤ Enc.regNum r by omega]
    · by_cases h8 : 8 ≤ Enc.regNum r
      · by_cases c4 : Enc.inSU 8 (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt <;>
        simp [Enc.testOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod, Enc.opsz,
          Enc.lits, hacc, Enc.rex, c4, h8, Enc.immFull, Enc.firstFit, Enc.resolve,
          Enc.Piece.len, Enc.leBytes, Enc.byteOr, show ¬ Enc.regNum r < 8 by omega] at he ⊢
        all_goals
          obtain ⟨-, rfl⟩ := he
          simp [setccRex, c4, hr, h8]
      · by_cases c4 : Enc.inSU 8 (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt <;>
        simp [Enc.testOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod, Enc.opsz,
          Enc.lits, hacc, Enc.rex, c4, h8, Enc.immFull, Enc.firstFit, Enc.resolve,
          Enc.Piece.len, Enc.leBytes, Enc.byteOr, show 4 ≤ Enc.regNum r by omega,
          show Enc.regNum r < 8 by omega] at he ⊢
        all_goals
          obtain ⟨-, rfl⟩ := he
          simp [setccRex, c4, hr, h8, show 4 ≤ Enc.regNum r by omega]

/-- Decode facts of the ModRM byte `3 k d` on a low-byte register for `k` = 0 (`test`, `F6 /0`),
4 (`and`, `80 /4`; `shl`, `C0 /4`) and 5 (`shr`, `C0 /5`), for every register: the REX value
the decode yields (0, `40`, `41`), the low-byte case of
`rr08`, and the register. -/
theorem ri8_decode (k : Nat) (hk : k = 0 ∨ k = 4 ∨ k = 5) (d : Reg64) :
    _get_modr_m_mod (Enc.modrm 3 k (Enc.regNum d)).toBitVec = 3#2 ∧
    _get_modr_m_reg (Enc.modrm 3 k (Enc.regNum d)).toBitVec = BitVec.ofNat 3 k ∧
    (Enc.regNum d < 4 →
      (reg_index (_get_modr_m_r_m (Enc.modrm 3 k (Enc.regNum d)).toBitVec) 0#8 0#2).toNat < 4 ∧
      regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 k (Enc.regNum d)).toBitVec) 0#8 0#2) =
        d) ∧
    (4 ≤ Enc.regNum d → Enc.regNum d < 8 →
      regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 k (Enc.regNum d)).toBitVec) 0x40#8 0#2) =
        d) ∧
    (8 ≤ Enc.regNum d →
      regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 k (Enc.regNum d)).toBitVec) 0x41#8 0#2) =
        d) := by
  rcases hk with rfl | rfl | rfl <;> cases d <;> decide

section Fetch
variable [SailChoice] {σ : XState}

/-- The decode of `[REX] op ModRM tail` on a low-byte register (`setccRex`): the step reaches
`one_byte_opcode_execute` after `L` bytes, with a REX value `rx` for which `rr08` reads the low
byte of `d`; the `tail` bytes follow at `pc + L`. -/
theorem ri8_fetch (hm : UserMode64 σ) {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc)
    {k : Nat} (hk : k = 0 ∨ k = 4 ∨ k = 5) {d : Reg64} {opb : UInt8} {tl bs : List UInt8}
    (hbs : bs = setccRex d ++ [opb, Enc.modrm 3 k (Enc.regNum d)] ++ tl)
    (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? =
      some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j))
    (hcode : get_one_byte_prefix_array_code opb.toBitVec = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt opb.toBitVec) (-4)) 4 == 4#4) = false)
    (hvex : (opb.toBitVec == 0xC5#8 || opb.toBitVec == 0xC4#8) = false)
    (hevex : (opb.toBitVec == 0x62#8) = false)
    (hmp : one_byte_opcode_modr_m_p .Mode_64bit opb.toBitVec = true) :
    ∃ (L : Nat) (rx : BitVec 8) (pn : BitVec 4), bs.length = L + tl.length ∧ L ≤ 3 ∧
      (rx ≠ 0#8 ∨
        (reg_index (_get_modr_m_r_m (Enc.modrm 3 k (Enc.regNum d)).toBitVec) rx 0#2).toNat < 4) ∧
      regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 k (Enc.regNum d)).toBitVec) rx 0#2) = d ∧
      (∀ j < tl.length, σ.mem[memKey (pc + BitVec.ofNat 64 L + BitVec.ofNat 64 j)]? =
        some ((tl[j]?.getD 0).toBitVec)) ∧
      (x86_fetch_decode_execute ()).run σ =
        (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 L).setWidth 48) (pfOf opb.toBitVec pn) rx opb.toBitVec
          (Enc.modrm 3 k (Enc.regNum d)).toBitVec 0#8).run σ := by
  obtain ⟨hmod, -, hlow, hmid, hhigh⟩ := ri8_decode k hk d
  have hns : x86_decode_sib_p (Enc.modrm 3 k (Enc.regNum d)).toBitVec false = false := by
    simp [x86_decode_sib_p, hmod]
  have hb' := bytes_getD hb
  have hrex : ∀ rx : BitVec 8, 0x40 ≤ rx.toNat → rx.toNat ≤ 0x4F →
      setccRex d = [UInt8.ofBitVec rx] →
      regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 k (Enc.regNum d)).toBitVec) rx 0#2) = d →
      ∃ (L : Nat) (rx : BitVec 8) (pn : BitVec 4), bs.length = L + tl.length ∧ L ≤ 3 ∧
      (rx ≠ 0#8 ∨
        (reg_index (_get_modr_m_r_m (Enc.modrm 3 k (Enc.regNum d)).toBitVec) rx 0#2).toNat < 4) ∧
      regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 k (Enc.regNum d)).toBitVec) rx 0#2) = d ∧
      (∀ j < tl.length, σ.mem[memKey (pc + BitVec.ofNat 64 L + BitVec.ofNat 64 j)]? =
        some ((tl[j]?.getD 0).toBitVec)) ∧
      (x86_fetch_decode_execute ()).run σ =
        (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 L).setWidth 48) (pfOf opb.toBitVec pn) rx opb.toBitVec
          (Enc.modrm 3 k (Enc.regNum d)).toBitVec 0#8).run σ := by
    intro rx h1 h2 hx hy
    rw [hx] at hbs
    subst hbs
    refine ⟨3, rx, 1#4, by simp; omega, by omega, .inl (fun h => by subst h; simp at h1), hy,
      fun j hj => ?_, ?_⟩
    · have := hb' (3 + j) (by simp; omega)
      rw [← add_ofNat_add_ofNat, show 3 + j = j + 3 by omega] at this
      simpa [List.getElem?_append_right] using this
    · exact fde_rex_modrm_run hm hrip (fun j hj => hc j (by simp; omega))
        (by simpa using hb 0 (by simp)) (by simpa using hb 1 (by simp))
        (by simpa using hb 2 (by simp)) h1 h2 hcode hnrex hvex hevex hmp hns
  by_cases h8 : 8 ≤ Enc.regNum d
  · exact hrex 0x41#8 (by decide) (by decide) (by simp [setccRex, h8]) (hhigh h8)
  · by_cases h4 : 4 ≤ Enc.regNum d
    · exact hrex 0x40#8 (by decide) (by decide) (by simp [setccRex, h8, h4])
        (hmid h4 (by omega))
    · obtain ⟨hi, hy⟩ := hlow (by omega)
      simp only [setccRex, h8, h4, ↓reduceIte, List.nil_append] at hbs
      subst hbs
      refine ⟨2, 0#8, 0#4, by simp; omega, by omega, .inr hi, hy, fun j hj => ?_, ?_⟩
      · have := hb' (2 + j) (by simp; omega)
        rw [← add_ofNat_add_ofNat, show 2 + j = j + 2 by omega] at this
        simpa [List.getElem?_append_right] using this
      · exact fde_modrm_run hm hrip (fun j hj => hc j (by simp; omega))
          (by simpa using hb 0 (by simp)) (by simpa using hb 1 (by simp)) hcode hnrex hvex hevex
          hmp hns

end Fetch

theorem ofInt8_toInt (x : BitVec 64) : BitVec.ofInt 8 x.toInt = x.setWidth 8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  split <;> omega

/-! ## Kraken side -/

theorem get_low8 (m : Reg64s) (r : Reg64) : m.get (.low r .W8) = (m.get64 r).setWidth 8 := by
  apply BitVec.eq_of_toNat_eq
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop]

/-- Kraken's `from_result` on an 8-bit value, PF in the model's `bitCount` form. -/
theorem status_from_result8 (v : BitVec 8) (r : StatusFlags.from_result.Remaining) :
    StatusFlags.from_result v r =
      ⟨r.cf, bitCount (v.toNat % 256) % 2 == 0, r.af, v == 0, v.msb, r.of⟩ := by
  have e : (v.take 8) = ((v.setWidth 64).take 8) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.take, BitVec.extractLsb'_toNat]
    omega
  have hp : ((v.take 8).cpop % 2 == BitVec.zero _) = (bitCount (v.toNat % 256) % 2 == 0) := by
    rw [e, pf_eq]
    simp [Nat.mod_eq_of_lt v.isLt]
  simp only [StatusFlags.from_result, hp]
  rfl

section Kraken
variable [Host] (k : Nat) (aw : Width) (d : Reg64) (e : ConstExpr) (dat : MachineData)
  (P : MachineState → Prop)

/-- Kraken's immediate operand of instruction `k` at 8 bits. -/
abbrev immK8 (e : ConstExpr) : BitVec 8 :=
  (e.interp! ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 8

theorem testImm8_instrEffect :
    (instrEffect k (.regular aw .W8 (.test (.reg (.low d .W8)) (.imm e))) dat).All P ↔
    ∀ af : Bool, P ⟨{ dat with
          status := .from_result (dat.regs.get (.low d .W8) &&& immK8 k e)
            { cf := false, af, of := false } },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

theorem andImm8_instrEffect :
    (instrEffect k (.regular aw .W8 (.and (.reg (.low d .W8)) (.imm e))) dat).All P ↔
    ∀ af : Bool, P ⟨{ dat with
          status := .from_result (dat.regs.get (.low d .W8) &&& immK8 k e)
            { cf := false, of := false, af }
          regs := dat.regs.set64 d
            ((dat.regs.get64 d).replaceLow (dat.regs.get (.low d .W8) &&& immK8 k e)) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

end Kraken

theorem immK8_eq [Host] {hints : Nat → Enc.enc.Hint} {k : Nat} {e : ConstExpr} {bs : List UInt8}
    (hlen : bs.length = Host.layout.instrSize k) :
    immK8 k e = BitVec.ofInt 8 (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
      (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩).toInt := by
  unfold immK8
  rw [← hlen, BitVec.truncate_eq_setWidth, Int64.toInt, ofInt8_toInt]
  rfl

/-! ## The common start of the two proofs -/

/-- From the encoder's bytes of `test`/`and r8, imm8` (ModRM opcode `opc` with digit `kd`, or the
accumulator opcode `accop` on al): the model step up to the last two actions, for a spec result
the caller supplies. -/
theorem alu_ri8_start [SailChoice] {σ : XState} (hm : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {bs : List UInt8}
    (hbytes : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? =
      some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j))
    (kd : Nat) (hkd : kd = 0 ∨ kd = 4) (opc accop : UInt8) (n : Nat)
    (hopc : opc = 0x80 ∨ opc = 0xF6) (hacc : IsAcc accop.toBitVec)
    (hbyte : (0x00#8 == (0x01#8 &&& accop.toBitVec)) = true) (haccn : accNum accop.toBitVec = n)
    {r : Reg64}
    (hdisp : ∀ sr tr pn rx, one_byte_opcode_execute .Mode_64bit sr tr (pfOf opc.toBitVec pn) rx
      opc.toBitVec (Enc.modrm 3 kd (Enc.regNum r)).toBitVec 0#8 =
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i n .Mode_64bit sr tr (pfOf opc.toBitVec pn) rx
        opc.toBitVec (Enc.modrm 3 kd (Enc.regNum r)).toBitVec 0#8)
    {v : Int}
    (hshape : (bs = setccRex r ++ [opc, Enc.modrm 3 kd (Enc.regNum r)] ++ Enc.leBytes v 1 ∧
        Enc.inSU 8 v) ∨ (r = .rax ∧ bs = [accop] ++ Enc.leBytes v 1 ∧ Enc.inSU 8 v))
    {A : BitVec 64} (hA : gprGet? σ.regs r = some A) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec 1 n ((A.setWidth 8).setWidth 64)
      ((BitVec.ofInt 8 v).setWidth 64) f).run σ' = .ok (res, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 bs.length).setWidth 48)).run
        { σ with regs := aluWrite8 n σ.regs r A res } := by
  rcases hshape with ⟨hsh, hin⟩ | ⟨rfl, hsh, hin⟩
  · have hf1 : get_one_byte_prefix_array_code opc.toBitVec = 0 ∧
        (bits_of_int (ash_int (BitVec.toNatInt opc.toBitVec) (-4)) 4 == 4#4) = false ∧
        (opc.toBitVec == 0xC5#8 || opc.toBitVec == 0xC4#8) = false ∧
        (opc.toBitVec == 0x62#8) = false ∧
        one_byte_opcode_modr_m_p .Mode_64bit opc.toBitVec = true ∧
        ((opc.toBitVec == 0x80#8) || ((opc.toBitVec == 0x82#8) || (opc.toBitVec == 0xF6#8))) =
          true ∧
        ((opc.toBitVec == 0x80#8) || ((opc.toBitVec == 0x82#8) || ((opc.toBitVec == 0x83#8) ||
          (opc.toBitVec == 0xF6#8)))) = true := by
      rcases hopc with rfl | rfl <;> decide
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hf1
    obtain ⟨L, rx, pn, hl, hL, hi, hy, htl, hrun⟩ :=
      ri8_fetch hm hrip (hkd.imp_right .inl) hsh hbytes hcan
      c1 c2 c3 c4 c5
    have hl1 : bs.length = L + 1 := by rw [hl]; simp [Enc.leBytes]
    have hmod := (ri8_decode kd (hkd.imp_right .inl) r).1
    rw [hrun, hl1]
    have h0 := htl 0 (by simp [Enc.leBytes])
    rw [show BitVec.ofNat 64 0 = 0 from rfl,
      show pc + BitVec.ofNat 64 L + 0 = pc + BitVec.ofNat 64 L from BitVec.add_zero _] at h0
    have := alu_ei_r8_exec_run hm hrip L (by omega) (fun j hj => hcan j (by omega)) pn hmod c6 c7
      n (fun sr tr => hdisp sr tr pn rx)
      (fun j => ((Enc.leBytes v 1)[j]?.getD 0).toBitVec) h0 hf hi (by rw [hy]; exact hA)
      (fun σ' => by rw [rbAcc_leBytes, BitVec.ofInt_toInt]; exact hspec σ')
    rw [hy] at this
    exact this
  · have hb' := bytes_getD hbytes
    have hl : bs.length = 2 := by rw [hsh]; simp [Enc.leBytes]
    have h0 := hb' 0 (by omega)
    have h1 := hb' 1 (by omega)
    rw [hsh] at h0 h1
    rw [hl, ← haccn]
    exact alu_al_i8_run hm hrip (fun j hj => hcan j (by omega)) (by simpa using h0) hacc hbyte
      (fun j => ((Enc.leBytes v 1)[j]?.getD 0).toBitVec) (by simpa [Enc.leBytes] using h1) hA hf
      (fun σ' => by rw [rbAcc_leBytes, haccn]; exact hspec σ')

/-! ## The two forms -/

theorem setWidth_setWidth_8 (x : BitVec 8) : (x.setWidth 64).setWidth 8 = x := by
  apply BitVec.eq_of_toNat_eq; simp

theorem instrSim_testRI8 : InstrSimFor Enc.enc TestRI8 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hshape := enc_test_ri8 hbs
  simp only at hshape
  rw [testImm8_instrEffect, get_low8, immK8_eq (hints := hints) hlen] at hstep
  have hm := hR.mode
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA := hR.regs.1 d
  generalize s.data.regs.get64 d = A at hstep hA
  generalize (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩).toInt = v at hstep hshape
  have hpre := alu_ri8_start hm hR.pc.1 hbytes hcan 0 (by decide) 0xF6 0xA8 7 (by decide)
    (by simp [IsAcc]) (by decide) (by simp [accNum])
    (fun sr tr pn rx => by
      rw [show (0xF6 : UInt8).toBitVec = 0xF6#8 from rfl, dispatch_F6_raw,
        grp3_test _ _ _ _ _ _ _ _ (pfOf_lck _ _) (ri8_decode 0 (by decide) d).2.1])
    hshape hA hf (res := ((A.setWidth 8 &&& BitVec.ofInt 8 v).setWidth 64))
    (out := logicFlags8 (A.setWidth 8 &&& BitVec.ofInt 8 v) f) (undef := afMask) (fun σ' => by
      rw [gpr_and_spec_size1_run 7 (by decide), setWidth_setWidth_8, setWidth_setWidth_8])
  have hlog := hm.log_register_writes
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (σ.regs.insert .rflags
          (rflagsMergeAF f (logicFlags8 (A.setWidth 8 &&& BitVec.ofInt 8 v) f) (undefBit σ))).insert
          .rip (s.pc.toBitVec + BitVec.ofNat 64 bs.length)
        choiceState := undefNext σ } := by
    rw [hpre, run_bind]
    simp only [aluWrite8, show (7 == 8 || 7 == 7) = true from rfl, ↓reduceIte]
    rw [write_user_rflags_af_run _ hf]
    exact write_iptr_run (hcan _ (Nat.le_refl _)) (by rw [get?_insert_ne (by decide)]; exact hlog)
  rw [rflagsMergeAF_logicFlags8] at hrun
  obtain ⟨hQ, hC⟩ := hstep ((undefBit σ).getLsbD 0)
  rw [← bool_to_bits_getLsbD (undefBit σ)] at hrun
  exact sim_flags_rip hR hf false _ _ _ _ false _ hrun hQ rfl rfl
    (status_from_result8 _ _) rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_andRI8 : InstrSimFor Enc.enc AndRI8 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hshape := enc_and_ri8 hbs
  simp only at hshape
  rw [andImm8_instrEffect, get_low8, immK8_eq (hints := hints) hlen] at hstep
  have hm := hR.mode
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA := hR.regs.1 d
  generalize s.data.regs.get64 d = A at hstep hA
  generalize (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩).toInt = v at hstep hshape
  have hpre := alu_ri8_start hm hR.pc.1 hbytes hcan 4 (by decide) 0x80 0x24 3 (by decide)
    (by simp [IsAcc]) (by decide) (by simp [accNum])
    (fun sr tr pn rx => by
      rw [show (0x80 : UInt8).toBitVec = 0x80#8 from rfl, dispatch_80_raw,
        grp1Chain_eq _ _ _ _ _ _ _ _ (pfOf_lck _ _), (ri8_decode 4 (by decide) d).2.1]
      rfl)
    hshape hA hf (res := ((A.setWidth 8 &&& BitVec.ofInt 8 v).setWidth 64))
    (out := logicFlags8 (A.setWidth 8 &&& BitVec.ofInt 8 v) f) (undef := afMask) (fun σ' => by
      rw [gpr_and_spec_size1_run 3 (by decide), setWidth_setWidth_8, setWidth_setWidth_8])
  have hlog := hm.log_register_writes
  have hv : mergeLow8 A (((A.setWidth 8 &&& BitVec.ofInt 8 v).setWidth 64).setWidth 8) =
      A.replaceLow (A.setWidth 8 &&& BitVec.ofInt 8 v) := by
    rw [setWidth_setWidth_8, mergeLow8_eq]
  have hfl : (gprSet σ.regs d (A.replaceLow (A.setWidth 8 &&& BitVec.ofInt 8 v))).get? .rflags =
      some f := by rw [rflags_gprSet]; exact hf
  have hlog1 : (gprSet σ.regs d (A.replaceLow (A.setWidth 8 &&& BitVec.ofInt 8 v))).get?
      .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d (A.replaceLow (A.setWidth 8 &&& BitVec.ofInt 8 v))).insert
          .rflags (rflagsMergeAF f (logicFlags8 (A.setWidth 8 &&& BitVec.ofInt 8 v) f)
            (undefBit σ))).insert .rip (s.pc.toBitVec + BitVec.ofNat 64 bs.length)
        choiceState := undefNext σ } := by
    rw [hpre, run_bind]
    simp only [aluWrite8, show (3 == 8 || 3 == 7) = false from rfl, Bool.false_eq_true,
      ↓reduceIte, hv]
    rw [write_user_rflags_af_run _ hfl]
    exact write_iptr_run (hcan _ (Nat.le_refl _)) (by rw [get?_insert_ne (by decide)]; exact hlog1)
  rw [rflagsMergeAF_logicFlags8] at hrun
  obtain ⟨hQ, hC⟩ := hstep ((undefBit σ).getLsbD 0)
  rw [← bool_to_bits_getLsbD (undefBit σ)] at hrun
  exact sim_gpr_flags_rip hR d hf false _ _ _ _ false _ hrun hQ rfl rfl
    (status_from_result8 _ _) rfl rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.AluImm
