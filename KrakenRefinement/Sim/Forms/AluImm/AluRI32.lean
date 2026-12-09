import KrakenRefinement.Sim.Lib.AluRR32
import KrakenRefinement.Sim.Lib.AluImm
import KrakenRefinement.Model.Forms.AluImm.AluRI32
import KrakenRefinement.Model.Forms.AluImm.AluSpec32

/-!
# Stage C2 (B2 `AluImm`): `cmp`/`or r32, imm` (`AluRI32` of the plan)

* `CmpRI32`, `OrRI32`: `op r32, imm` for every register, with the encodings `[REX.B] 83 /k ib`,
  `[REX.B] 81 /k id` and, for eax, `05+8k id` (`enc_alu_ri32`).
* The imm8 of `83` may hold a value in `[2^32 - 128, 2^32)` (the encoder's `immS8` at 32 bits);
  the model sign-extends the byte to 32 bits, which is the value modulo `2^32` (`imm8_32`).
  The imm32 of `81` and of the accumulator form may hold any value in `[-2^31, 2^32)`; both sides
  use its low 32 bits.
* Kraken truncates the immediate to 32 bits (`immK32`), reads the low half of the register and,
  for `or`, writes the zero-extended result.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Sim.AluImm

/-- `cmp r32, imm`. -/
def CmpRI32 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W32 (.cmp (.reg (.low d .W32)) (.imm e))

/-- `or r32, imm`. -/
def OrRI32 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W32 (.or (.reg (.low d .W32)) (.imm e))

/-! ## Encoder side -/

/-- The encoder's bytes for `aluOp k` on a 32-bit register and an immediate. -/
theorem enc_alu_ri32 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {i : Instr} (k : Nat) (hk : k < 8) {r : Reg64} {e : ConstExpr} {bs : List UInt8}
    (hop : Enc.encodeAt L a h i =
      Enc.aluOp k aw h (.reg (.low r .W32)) (.imm e) >>= Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
    (bs = rex32 .rax r ++ [0x83, Enc.modrm 3 k (Enc.regNum r)] ++ Enc.leBytes v 1 ∧
      (Enc.inS 8 v = true ∨ 4294967168 ≤ v ∧ v < 4294967296)) ∨
    (bs = rex32 .rax r ++ [0x81, Enc.modrm 3 k (Enc.regNum r)] ++ Enc.leBytes v 4 ∧
      Enc.inSU 32 v) ∨
    (r = .rax ∧ bs = [UInt8.ofNat (k * 8 + 5)] ++ Enc.leBytes v 4 ∧ Enc.inSU 32 v) := by
  have hk8 : ¬ 8 ≤ k := by omega
  simp only [Enc.encode, hop] at he
  by_cases hr : r = .rax
  · subst hr
    rcases hc : h.imm <;> rcases hn : h.noAcc <;>
      by_cases c3 : (Enc.inS 8 (@ConstExpr.interp! L e ⟨a, a + 3⟩).toInt = true ∨
        (4294967168 ≤ (@ConstExpr.interp! L e ⟨a, a + 3⟩).toInt ∧
          (@ConstExpr.interp! L e ⟨a, a + 3⟩).toInt < 4294967296)) <;>
      by_cases c5 : Enc.inSU 32 (@ConstExpr.interp! L e ⟨a, a + 5⟩).toInt <;>
      by_cases c6 : Enc.inSU 32 (@ConstExpr.interp! L e ⟨a, a + 6⟩).toInt <;>
      simp [Enc.aluOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod, Enc.opsz,
        Enc.lits, hk8, Enc.isAcc, Enc.rex, hc, hn, c3, c5, c6, Enc.immChoice, Enc.immS8,
        Enc.immFull, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.leBytes, Enc.byteOr,
        show Enc.regNum .rax = 0 from rfl, rexOpt,
        show (Width.W32 != Width.W64) = true from rfl] at he ⊢
    all_goals
      obtain ⟨-, rfl⟩ := he
      simp [c3, c5, c6]
  · have hacc : Enc.isAcc (Reg.low r .W32) = false := by
      cases r <;> first | exact absurd rfl hr | rfl
    by_cases h8 : 8 ≤ Enc.regNum r
    · rcases hc : h.imm <;>
        by_cases c4 : (Enc.inS 8 (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt = true ∨
          (4294967168 ≤ (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt ∧
            (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt < 4294967296)) <;>
        by_cases c7 : Enc.inSU 32 (@ConstExpr.interp! L e ⟨a, a + 7⟩).toInt <;>
        simp [Enc.aluOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod, Enc.opsz,
          Enc.lits, hk8, hacc, Enc.rex, hc, h8, c4, c7, Enc.immChoice, Enc.immS8,
          Enc.immFull, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.leBytes,
          rexOpt, show (Width.W32 != Width.W64) = true from rfl] at he ⊢
      all_goals
        obtain ⟨-, rfl⟩ := he
        simp [rexB, show Enc.regNum .rax = 0 from rfl, c4, c7, hr]
    · rcases hc : h.imm <;>
        by_cases c3 : (Enc.inS 8 (@ConstExpr.interp! L e ⟨a, a + 3⟩).toInt = true ∨
          (4294967168 ≤ (@ConstExpr.interp! L e ⟨a, a + 3⟩).toInt ∧
            (@ConstExpr.interp! L e ⟨a, a + 3⟩).toInt < 4294967296)) <;>
        by_cases c6 : Enc.inSU 32 (@ConstExpr.interp! L e ⟨a, a + 6⟩).toInt <;>
        simp [Enc.aluOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod, Enc.opsz,
          Enc.lits, hk8, hacc, Enc.rex, hc, h8, c3, c6, Enc.immChoice, Enc.immS8,
          Enc.immFull, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.leBytes,
          rexOpt, show (Width.W32 != Width.W64) = true from rfl] at he ⊢
      all_goals
        obtain ⟨-, rfl⟩ := he
        simp [show Enc.regNum .rax = 0 from rfl, c3, c6, hr]

/-- Decode facts of the group-1 bytes on a 32-bit register for `or` (1) and `cmp` (7). -/
theorem ri32_decode (k : Nat) (hk : k = 1 ∨ k = 7) (y : Reg64) :
    _get_modr_m_mod (Enc.modrm 3 k (Enc.regNum y)).toBitVec = 3#2 ∧
    grp1Num (_get_modr_m_reg (Enc.modrm 3 k (Enc.regNum y)).toBitVec) =
      accNum (UInt8.ofNat (k * 8 + 5)).toBitVec ∧
    IsAcc (UInt8.ofNat (k * 8 + 5)).toBitVec ∧
    (0x00#8 == (0x01#8 &&& (UInt8.ofNat (k * 8 + 5)).toBitVec)) = false ∧
    (rex32 .rax y = [] →
      regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 k (Enc.regNum y)).toBitVec) 0#8 0#2) =
        y) ∧
    (rex32 .rax y = [rex32b .rax y] →
      0x40 ≤ (rex32b .rax y).toBitVec.toNat ∧ (rex32b .rax y).toBitVec.toNat ≤ 0x4F ∧
      logbitp_bits 3 (rex32b .rax y).toBitVec = false ∧
      regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 k (Enc.regNum y)).toBitVec)
        (rex32b .rax y).toBitVec 0#2) = y) := by
  rcases hk with rfl | rfl <;> cases y <;>
    refine ⟨by decide, by decide, ?_, by decide, by decide, by decide⟩ <;> simp [IsAcc]

/-- Decode facts of the ModRM byte `3 k y` (any digit `k`) on a 32-bit register: mod, reg and,
with or without the optional REX of `rex32`, the register. -/
theorem rm32_decode (k : Nat) (hk : k < 8) (y : Reg64) :
    _get_modr_m_mod (Enc.modrm 3 k (Enc.regNum y)).toBitVec = 3#2 ∧
    _get_modr_m_reg (Enc.modrm 3 k (Enc.regNum y)).toBitVec = BitVec.ofNat 3 k ∧
    (rex32 .rax y = [] →
      regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 k (Enc.regNum y)).toBitVec) 0#8 0#2) =
        y) ∧
    (rex32 .rax y = [rex32b .rax y] →
      0x40 ≤ (rex32b .rax y).toBitVec.toNat ∧ (rex32b .rax y).toBitVec.toNat ≤ 0x4F ∧
      logbitp_bits 3 (rex32b .rax y).toBitVec = false ∧
      regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 k (Enc.regNum y)).toBitVec)
        (rex32b .rax y).toBitVec 0#2) = y) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases y <;> decide

section Fetch
variable [SailChoice] {σ : XState}

/-- The decode of `[REX] op ModRM tail` (no REX.W, ModRM `3 k y`, any digit `k`): the step reaches
`one_byte_opcode_execute` after `L` bytes with some REX value `rx` and prefix count `pn`; the
`tail` bytes follow at `pc + L`. -/
theorem ri32_fetch (hm : UserMode64 σ) {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc)
    {k : Nat} (hk : k < 8) {y : Reg64} {opb : UInt8} {tl bs : List UInt8}
    (hbs : bs = rex32 .rax y ++ [opb, Enc.modrm 3 k (Enc.regNum y)] ++ tl)
    (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? =
      some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j))
    (hcode : get_one_byte_prefix_array_code opb.toBitVec = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt opb.toBitVec) (-4)) 4 == 4#4) = false)
    (hvex : (opb.toBitVec == 0xC5#8 || opb.toBitVec == 0xC4#8) = false)
    (hevex : (opb.toBitVec == 0x62#8) = false)
    (hmp : one_byte_opcode_modr_m_p .Mode_64bit opb.toBitVec = true) :
    ∃ (L : Nat) (rx : BitVec 8) (pn : BitVec 4), bs.length = L + tl.length ∧ L ≤ 3 ∧
      logbitp_bits 3 rx = false ∧
      regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 k (Enc.regNum y)).toBitVec) rx 0#2) = y ∧
      (∀ j < tl.length, σ.mem[memKey (pc + BitVec.ofNat 64 L + BitVec.ofNat 64 j)]? =
        some ((tl[j]?.getD 0).toBitVec)) ∧
      (x86_fetch_decode_execute ()).run σ =
        (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 L).setWidth 48) (pfOf opb.toBitVec pn) rx opb.toBitVec
          (Enc.modrm 3 k (Enc.regNum y)).toBitVec 0#8).run σ := by
  obtain ⟨hmod, -, hno, hyes⟩ := rm32_decode k hk y
  have hns : x86_decode_sib_p (Enc.modrm 3 k (Enc.regNum y)).toBitVec false = false := by
    simp [x86_decode_sib_p, hmod]
  have hb' := bytes_getD hb
  rcases rex32_cases .rax y with hx | hx
  · have hy := hno hx
    rw [hx, List.nil_append] at hbs
    subst hbs
    refine ⟨2, 0#8, 0#4, by simp; omega, by omega, by decide, hy, fun j hj => ?_, ?_⟩
    · have := hb' (2 + j) (by simp; omega)
      rw [← add_ofNat_add_ofNat, show 2 + j = j + 2 by omega] at this
      simpa [List.getElem?_append_right] using this
    · exact fde_modrm_run hm hrip (fun j hj => hc j (by simp; omega))
        (by simpa using hb 0 (by simp)) (by simpa using hb 1 (by simp)) hcode hnrex hvex hevex
        hmp hns
  · obtain ⟨h1, h2, hw, hy⟩ := hyes hx
    rw [hx] at hbs
    subst hbs
    refine ⟨3, _, 1#4, by simp; omega, by omega, hw, hy, fun j hj => ?_, ?_⟩
    · have := hb' (3 + j) (by simp; omega)
      rw [← add_ofNat_add_ofNat, show 3 + j = j + 3 by omega] at this
      simpa [List.getElem?_append_right] using this
    · exact fde_rex_modrm_run hm hrip (fun j hj => hc j (by simp; omega))
        (by simpa using hb 0 (by simp)) (by simpa using hb 1 (by simp))
        (by simpa using hb 2 (by simp)) h1 h2 hcode hnrex hvex hevex hmp hns

end Fetch

/-! ## Immediate values -/

/-- The model's 32-bit truncation of the sign-extended immediate, zero-extended to 64 bits. -/
theorem bits_loghead32 (z : Int) :
    bits_of_int (loghead_int (ash_left_int 4 3) z) 64 = (BitVec.ofInt 32 z).setWidth 64 := by
  rw [show ash_left_int 4 3 = 32 from rfl, bits_of_int_eq]
  simp only [loghead_int, BitVec.toNatInt, Sail.get_slice_int]
  apply BitVec.eq_of_toNat_eq
  simp
  omega

/-- The sign extension of the imm8 of `83` to 32 bits is the value modulo `2^32`. -/
theorem imm8_32 (v : Int) (h : Enc.inS 8 v = true ∨ 4294967168 ≤ v ∧ v < 4294967296) :
    BitVec.ofInt 32 (BitVec.ofInt 8 v).toInt = BitVec.ofInt 32 v := by
  simp only [Enc.inS, Bool.and_eq_true, decide_eq_true_eq] at h
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  push_cast at h ⊢
  simp only [Int.bmod] at *
  split <;> split <;> split <;> omega

theorem ofInt32_toInt (x : BitVec 64) : BitVec.ofInt 32 x.toInt = x.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  split <;> omega

/-! ## Kraken side -/

section Kraken
variable [Host] (k : Nat) (aw : Width) (d : Reg64) (e : ConstExpr) (dat : MachineData)
  (P : MachineState → Prop)

/-- Kraken's immediate operand of instruction `k` at 32 bits. -/
abbrev immK32 (e : ConstExpr) : BitVec 32 :=
  (e.interp! ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 32

theorem cmpImm32_instrEffect :
    (instrEffect k (.regular aw .W32 (.cmp (.reg (.low d .W32)) (.imm e))) dat).All P ↔
    P ⟨{ dat with
          status := .from_result (dat.regs.get (.low d .W32) - immK32 k e) {
            cf := (dat.regs.get (.low d .W32) - immK32 k e).unsigned !=
              (dat.regs.get (.low d .W32)).unsigned - (immK32 k e).unsigned
            af := ((dat.regs.get (.low d .W32) - immK32 k e).take 4).unsigned !=
              ((dat.regs.get (.low d .W32)).take 4).unsigned - ((immK32 k e).take 4).unsigned,
            of := (dat.regs.get (.low d .W32) - immK32 k e).signed !=
              (dat.regs.get (.low d .W32)).signed - (immK32 k e).signed } },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

theorem orImm32_instrEffect :
    (instrEffect k (.regular aw .W32 (.or (.reg (.low d .W32)) (.imm e))) dat).All P ↔
    ∀ af : Bool, P ⟨{ dat with
          status := .from_result (dat.regs.get (.low d .W32) ||| immK32 k e)
            { cf := false, of := false, af }
          regs := dat.regs.set64 d ((dat.regs.get (.low d .W32) ||| immK32 k e).zeroExtend 64) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

end Kraken

/-- Kraken's 32-bit `cmp` status, in the Boolean form of `subFlags32`. -/
theorem cmp_status32 (a b : BitVec 32) :
    StatusFlags.from_result (a - b) {
      cf := (a - b).unsigned != a.unsigned - b.unsigned
      af := ((a - b).take 4).unsigned != (a.take 4).unsigned - (b.take 4).unsigned,
      of := (a - b).signed != a.signed - b.signed } =
    ⟨((a - b).toNat : Int) != (a.toNat : Int) - b.toNat, bitCount ((a - b).toNat % 256) % 2 == 0,
      (((a - b).toNat % 16 : Nat) : Int) != ((a.toNat % 16 : Nat) : Int) -
        ((b.toNat % 16 : Nat) : Int),
      a - b == 0, (a - b).msb, (a - b).toInt != a.toInt - b.toInt⟩ := by
  rw [status_from_result32]
  simp only [BitVec.unsigned, BitVec.signed, BitVec.take, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero]

/-! ## The common start of the two proofs -/

/-- From the fetched bytes of `aluOp k` on `r32` and `e` (`k` = or/cmp): the model step up to
the last two actions, for a spec result the caller supplies on Kraken's 32-bit immediate. -/
theorem alu_ri32_start [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width}
    {r : Reg64} {e : ConstExpr} {op : Operation .W32} (kd : Nat) (hkd : kd = 1 ∨ kd = 7)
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
    (hspec : ∀ σ', (gpr_arith_logic_spec 4 (accNum (UInt8.ofNat (kd * 8 + 5)).toBitVec)
      ((A.setWidth 32).setWidth 64) ((immK32 k e).setWidth 64) f).run σ' =
        .ok (res, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
        { σ with
          regs := aluWrite32 (accNum (UInt8.ofNat (kd * 8 + 5)).toBitVec) σ.regs r res } := by
  have hshape := enc_alu_ri32 (h := hints k) (aw := aw) kd (by omega) (hop _ _ _) hbs
  simp only at hshape
  generalize hvv : (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = x at hshape
  have hB : immK32 k e = BitVec.ofInt 32 x.toInt := by
    unfold immK32
    rw [← hvv, ← hlen, BitVec.truncate_eq_setWidth, Int64.toInt, ofInt32_toInt]
    rfl
  rw [hB] at hspec
  obtain ⟨-, hn, hacc, hbyte, -, -⟩ := ri32_decode kd hkd r
  rcases hshape with ⟨hsh, hin⟩ | ⟨hsh, hin⟩ | ⟨rfl, hsh, hin⟩
  · obtain ⟨L, rx, pn, hl, hL, hw, hy, htl, hrun⟩ := ri32_fetch hm hrip (by omega) hsh hbytes hcan
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hl1 : bs.length = L + 1 := by rw [hl]; simp [Enc.leBytes]
    have hmod := (ri32_decode kd hkd r).1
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
  · obtain ⟨L, rx, pn, hl, hL, hw, hy, htl, hrun⟩ := ri32_fetch hm hrip (by omega) hsh hbytes hcan
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hl4 : bs.length = L + 4 := by rw [hl]; simp [Enc.leBytes]
    have hmod := (ri32_decode kd hkd r).1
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
    exact alu_eax_i32_run hm hrip (fun j hj => hcan j (by omega)) (by simpa using h0) hacc hbyte
      _ himm hA hf (fun σ' => by rw [rbAcc_leBytes]; exact hspec σ')

/-! ## The two forms -/

theorem accNum_or32 : accNum (UInt8.ofNat (1 * 8 + 5)).toBitVec = 1 := by
  simp [accNum]
theorem accNum_cmp32 : accNum (UInt8.ofNat (7 * 8 + 5)).toBitVec = 8 := by
  simp [accNum]

theorem instrSim_cmpRI32 : InstrSimFor Enc.enc CmpRI32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  rw [cmpImm32_instrEffect, get_low32] at hstep
  have hm := hR.mode
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA := hR.regs.1 d
  obtain ⟨hQ, hC⟩ := hstep
  generalize s.data.regs.get64 d = A at hQ hC hA
  have hpre := alu_ri32_start (aw := aw) (r := d) (e := e) 7 (by decide)
    (fun _ _ _ => rfl) hbs hlen hbytes hcan hm hR.pc.1 hA hf
    (res := ((A.setWidth 32 - (immK32 k e)).setWidth 64))
    (out := subFlags32 (A.setWidth 32) (immK32 k e) f) (undef := 0#32) (fun σ' => by
      rw [accNum_cmp32, gpr_sub_spec_size4_run 8 (by decide), setWidth_setWidth_32,
        setWidth_setWidth_32])
  have hlog := hm.log_register_writes
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (σ.regs.insert .rflags (subFlags32 (A.setWidth 32) (immK32 k e) f)).insert .rip
          (s.pc.toBitVec + BitVec.ofNat 64 bs.length)
        choiceState := σ.choiceState } := by
    rw [hpre, accNum_cmp32, run_bind]
    simp only [aluWrite32, show (8 == 8 || 8 == 7) = true from rfl, ↓reduceIte]
    rw [write_user_rflags_run _ hf, subFlags32_eq, rflagsMerge_updFlags]
    exact write_iptr_run (hcan _ (Nat.le_refl _)) (by rw [get?_insert_ne (by decide)]; exact hlog)
  rw [subFlags32_eq] at hrun
  exact sim_flags_rip hR hf _ _ _ _ _ _ _ hrun hQ rfl rfl (cmp_status32 _ _) rfl rfl
    (by simp [hlen, ← hpc]) hC.1

theorem instrSim_orRI32 : InstrSimFor Enc.enc OrRI32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  rw [orImm32_instrEffect, get_low32] at hstep
  have hm := hR.mode
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA := hR.regs.1 d
  generalize s.data.regs.get64 d = A at hstep hA
  have hpre := alu_ri32_start (aw := aw) (r := d) (e := e) 1 (by decide)
    (fun _ _ _ => rfl) hbs hlen hbytes hcan hm hR.pc.1 hA hf
    (res := ((A.setWidth 32 ||| immK32 k e).setWidth 64))
    (out := logicFlags32 (A.setWidth 32 ||| immK32 k e) f) (undef := afMask) (fun σ' => by
      rw [accNum_or32, gpr_or_spec_size4_run, setWidth_setWidth_32, setWidth_setWidth_32])
  have hlog := hm.log_register_writes
  have hw' : (((A.setWidth 32 ||| immK32 k e).setWidth 64).setWidth 32).setWidth 64 =
      (A.setWidth 32 ||| immK32 k e).setWidth 64 := by rw [setWidth_setWidth_32]
  have hfl : (gprSet σ.regs d ((A.setWidth 32 ||| immK32 k e).setWidth 64)).get? .rflags =
      some f := by rw [rflags_gprSet]; exact hf
  have hlog1 : (gprSet σ.regs d ((A.setWidth 32 ||| immK32 k e).setWidth 64)).get?
      .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d ((A.setWidth 32 ||| immK32 k e).setWidth 64)).insert .rflags
          (rflagsMergeAF f (logicFlags32 (A.setWidth 32 ||| immK32 k e) f) (undefBit σ))).insert
          .rip (s.pc.toBitVec + BitVec.ofNat 64 bs.length)
        choiceState := undefNext σ } := by
    rw [hpre, accNum_or32, run_bind]
    simp only [aluWrite32, show (1 == 8 || 1 == 7) = false from rfl, Bool.false_eq_true,
      ↓reduceIte, hw']
    rw [write_user_rflags_af_run _ hfl]
    exact write_iptr_run (hcan _ (Nat.le_refl _)) (by rw [get?_insert_ne (by decide)]; exact hlog1)
  rw [rflagsMergeAF_logicFlags32] at hrun
  obtain ⟨hQ, hC⟩ := hstep ((undefBit σ).getLsbD 0)
  rw [← bool_to_bits_getLsbD (undefBit σ)] at hrun
  exact sim_gpr_flags_rip hR d hf false _ _ _ _ false _ hrun hQ rfl rfl
    (status_from_result32 _ _) rfl rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.AluImm
