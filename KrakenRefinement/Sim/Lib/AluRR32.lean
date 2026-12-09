import KrakenRefinement.Sim.Lib.AluRR
import KrakenRefinement.Model.Lib.AluRR32
import KrakenRefinement.Model.Lib.AluSpec32

/-!
# Layer (b), Stage C1 library use: ALU on two 32-bit registers (`xor r32, r32`)

Representative form for the ModRM decode without REX (`fde_modrm_run`), operand size 4
(`alu_eg_rr32_exec_run`, `alu_ge_rr32_exec_run`), 32-bit register reads and the zero-extending
32-bit write, and the 32-bit flags (`logicFlags32`, `status_from_result32`):
* `XorRR32`: `xor r32, r32`. The encoder emits `31 /r` (`33 /r` under `swap`), with a REX byte
  `40 | R | B` (no REX.W) only when one of the registers is r8d..r15d. Kraken reads the low halves
  (`Reg64s.get (.low r .W32)`), xors them, and zero-extends the result into `d`; its AF is
  demonic, and the simulated outcome takes the model's undefined AF bit, as for `XorRR`.
`enc_alu_rr32` covers the encoder for every ALU operation on two 32-bit registers.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

/-! ## Encoder side -/

/-- The REX prefix of a form without REX.W: none, or `40 | R | B`. -/
def rexOpt (a b : Bool) : List UInt8 :=
  if (a || b) = true then [rexB false a false b] else []

theorem rexOpt_eq (a b : Bool) : Enc.rex false a false b false false = some (rexOpt a b) := by
  cases a <;> cases b <;> rfl

/-- The REX prefix of a 32-bit register-register form with `x` in `reg` and `y` in `rm`. -/
abbrev rex32 (x y : Reg64) : List UInt8 :=
  rexOpt (decide (8 ≤ Enc.regNum x)) (decide (8 ≤ Enc.regNum y))

/-- The REX byte, when there is one. -/
abbrev rex32b (x y : Reg64) : UInt8 :=
  rexB false (decide (8 ≤ Enc.regNum x)) false (decide (8 ≤ Enc.regNum y))

theorem rex32_cases (x y : Reg64) : rex32 x y = [] ∨ rex32 x y = [rex32b x y] := by
  unfold rex32 rexOpt
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem enc_alu_rr32 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {i : Instr} (k : Nat) {d r : Reg64} {bs : List UInt8}
    (hop : Enc.encodeAt L a h i =
      Enc.aluOp k aw h (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32))) >>= Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    bs = (if h.swap then rex32 d r ++ [UInt8.ofNat (k * 8 + 3), Enc.modrm 3 (Enc.regNum d)
        (Enc.regNum r)]
      else rex32 r d ++ [UInt8.ofNat (k * 8 + 1), Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)]) := by
  simp only [Enc.encode, hop, Enc.aluOp, Enc.withModRM,
    Enc.regCode, Enc.regMod, Enc.opsz, Enc.lits, Enc.byteOr, Bool.or_false, rexOpt_eq] at he
  have e1 : ∀ x : Reg64, @decide (8 ≤ Enc.regNum x) (Nat.decLe 8 (Enc.regCode (Reg.low x .W32)).num)
      = decide (8 ≤ Enc.regNum x) := fun _ => rfl
  simp only [e1] at he
  cases hs : h.swap
  · rcases rex32_cases r d with hx | hx <;>
    · simp only [rex32] at hx
      simp only [hs, hx, Bool.false_eq_true, ↓reduceIte] at he ⊢
      simp [Enc.firstFit, Enc.resolve] at he ⊢
      exact he.2.symm
  · rcases rex32_cases d r with hx | hx <;>
    · simp only [rex32] at hx
      simp only [hs, hx, ↓reduceIte] at he ⊢
      simp [Enc.firstFit, Enc.resolve] at he ⊢
      exact he.2.symm

/-- Decode facts of the 32-bit register-register bytes, for every pair of registers. -/
theorem alu32_decode (x y : Reg64) :
    _get_modr_m_mod (Enc.modrm 3 (Enc.regNum x) (Enc.regNum y)).toBitVec = 3#2 ∧
    (rex32 x y = [] →
      regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 (Enc.regNum x) (Enc.regNum y)).toBitVec)
        0#8 0#2) = y ∧
      regOfIdx (reg_index (_get_modr_m_reg (Enc.modrm 3 (Enc.regNum x) (Enc.regNum y)).toBitVec)
        0#8 2#2) = x) ∧
    (rex32 x y = [rex32b x y] →
      0x40 ≤ (rex32b x y).toBitVec.toNat ∧ (rex32b x y).toBitVec.toNat ≤ 0x4F ∧
      logbitp_bits 3 (rex32b x y).toBitVec = false ∧
      regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 (Enc.regNum x) (Enc.regNum y)).toBitVec)
        (rex32b x y).toBitVec 0#2) = y ∧
      regOfIdx (reg_index (_get_modr_m_reg (Enc.modrm 3 (Enc.regNum x) (Enc.regNum y)).toBitVec)
        (rex32b x y).toBitVec 2#2) = x) := by
  cases x <;> cases y <;> decide

/-! ## Kraken side -/

theorem get_low32 (m : Reg64s) (r : Reg64) : m.get (.low r .W32) = (m.get64 r).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop]

/-- `xor r32, r32`. -/
def XorRR32 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W32 (.xor (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32))))

theorem xor32_instrEffect [Host] (k : Nat) (aw : Width) (d r : Reg64) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W32 (.xor (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32)))))
        dat).All P ↔
    ∀ af : Bool, P ⟨{ dat with
          status := .from_result (dat.regs.get (.low d .W32) ^^^ dat.regs.get (.low r .W32))
            { cf := false, of := false, af }
          regs := dat.regs.set64 d
            ((dat.regs.get (.low d .W32) ^^^ dat.regs.get (.low r .W32)).zeroExtend 64) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

theorem pf32_eq' (v : BitVec 32) :
    ((v.take 8).cpop % 2 == BitVec.zero _) = (bitCount (v.toNat % 256) % 2 == 0) := by
  have e : (v.take 8) = ((v.setWidth 64).take 8) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.take, BitVec.extractLsb'_toNat]
  rw [e, pf_eq]
  simp

/-- Kraken's `from_result` on a 32-bit value, PF in the model's `bitCount` form. -/
theorem status_from_result32 (v : BitVec 32) (r : StatusFlags.from_result.Remaining) :
    StatusFlags.from_result v r =
      ⟨r.cf, bitCount (v.toNat % 256) % 2 == 0, r.af, v == 0, v.msb, r.of⟩ := by
  simp only [StatusFlags.from_result, pf32_eq']
  rfl

/-! ## Decode of a 32-bit register-register form, with or without REX -/

section Common
variable [SailChoice] {σ : XState}

/-- The decode of `[REX] op ModRM` (no REX.W), for registers `x` (`reg`) and `y` (`rm`): the
fetch-decode step reaches `one_byte_opcode_execute` with some REX value `rx` (0 or the REX byte)
and prefix count `pn`, from which the ModRM fields decode to `y` and `x`. -/
theorem alu32_fetch (hm : UserMode64 σ) {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc)
    {x y : Reg64} {opb : UInt8} {bs : List UInt8}
    (hbs : bs = rex32 x y ++ [opb, Enc.modrm 3 (Enc.regNum x) (Enc.regNum y)])
    (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? =
      some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j))
    (hcode : get_one_byte_prefix_array_code opb.toBitVec = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt opb.toBitVec) (-4)) 4 == 4#4) = false)
    (hvex : (opb.toBitVec == 0xC5#8 || opb.toBitVec == 0xC4#8) = false)
    (hevex : (opb.toBitVec == 0x62#8) = false)
    (hmp : one_byte_opcode_modr_m_p .Mode_64bit opb.toBitVec = true) :
    bs.length ≤ 15 ∧ _get_modr_m_mod (Enc.modrm 3 (Enc.regNum x) (Enc.regNum y)).toBitVec = 3#2 ∧
    ∃ (rx : BitVec 8) (pn : BitVec 4), logbitp_bits 3 rx = false ∧
      regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 (Enc.regNum x) (Enc.regNum y)).toBitVec)
        rx 0#2) = y ∧
      regOfIdx (reg_index (_get_modr_m_reg (Enc.modrm 3 (Enc.regNum x) (Enc.regNum y)).toBitVec)
        rx 2#2) = x ∧
      (x86_fetch_decode_execute ()).run σ =
        (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 bs.length).setWidth 48) (pfOf opb.toBitVec pn) rx opb.toBitVec
          (Enc.modrm 3 (Enc.regNum x) (Enc.regNum y)).toBitVec 0#8).run σ := by
  obtain ⟨hmod, hno, hyes⟩ := alu32_decode x y
  have hns : x86_decode_sib_p (Enc.modrm 3 (Enc.regNum x) (Enc.regNum y)).toBitVec false = false :=
    by simp [x86_decode_sib_p, hmod]
  rcases rex32_cases x y with hx | hx
  · obtain ⟨hy, hx'⟩ := hno hx
    rw [hx, List.nil_append] at hbs
    subst hbs
    refine ⟨by simp, hmod, 0#8, 0#4, by decide, hy, hx', ?_⟩
    exact fde_modrm_run hm hrip (fun j hj => hc j (by simpa using hj))
      (by simpa using hb 0 (by simp)) (by simpa using hb 1 (by simp)) hcode hnrex hvex hevex hmp hns
  · obtain ⟨h1, h2, hw, hy, hx'⟩ := hyes hx
    rw [hx] at hbs
    subst hbs
    refine ⟨by simp, hmod, _, 1#4, hw, hy, hx', ?_⟩
    exact fde_rex_modrm_run hm hrip (fun j hj => hc j (by simpa using hj))
      (by simpa using hb 0 (by simp)) (by simpa using hb 1 (by simp))
      (by simpa using hb 2 (by simp)) h1 h2 hcode hnrex hvex hevex hmp hns

end Common

/-! ## `xor r32, r32` -/

theorem setWidth_setWidth_32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq; simp

theorem instrSim_xorRR32 : InstrSimFor Enc.enc XorRR32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_alu_rr32 (h := hints k) (aw := aw) 6 rfl hbs
  rw [xor32_instrEffect, get_low32, get_low32] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hlog := hm.log_register_writes
  have hA := hR.regs.1 d
  have hB := hR.regs.1 r
  generalize s.data.regs.get64 d = A at hstep hA
  generalize s.data.regs.get64 r = B at hstep hB
  have hspec : ∀ σ', (gpr_arith_logic_spec 4 5 ((A.setWidth 32).setWidth 64)
      ((B.setWidth 32).setWidth 64) f).run σ' =
      .ok ((A.setWidth 32 ^^^ B.setWidth 32).setWidth 64,
        logicFlags32 (A.setWidth 32 ^^^ B.setWidth 32) f, afMask) σ' := fun σ' => by
    rw [gpr_xor_spec_size4_run, setWidth_setWidth_32, setWidth_setWidth_32]
  have hw' : ((((A.setWidth 32 ^^^ B.setWidth 32).setWidth 64).setWidth 32).setWidth 64) =
      (A.setWidth 32 ^^^ B.setWidth 32).setWidth 64 := by rw [setWidth_setWidth_32]
  have hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (logicFlags32 (A.setWidth 32 ^^^ B.setWidth 32) f) afMask
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
        { σ with regs := gprSet σ.regs d ((A.setWidth 32 ^^^ B.setWidth 32).setWidth 64) } := by
    cases hsw : (hints k).swap
    · simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hbs'
      obtain ⟨hL, hmod, rx, pn, hw, hy, hx, hrun⟩ := alu32_fetch hm hrip hbs' hbytes hcan
        (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [hrun, alu_eg_rr32_exec_run hm bs.length hL hcan pn hw hmod (by decide) 5 (by decide)
        (fun sr tr => by
          show one_byte_opcode_execute _ sr tr (pfOf 0x31#8 pn) rx 0x31#8 _ 0#8 = _
          rw [dispatch_31_raw]; simp [pfOf_lck]) hf
        (by rw [hy]; exact hA) (by rw [hx]; exact hB) hspec, hy]
      simp only [aluWrite32, hw']
      rfl
    · simp only [hsw, ↓reduceIte] at hbs'
      obtain ⟨hL, hmod, rx, pn, hw, hy, hx, hrun⟩ := alu32_fetch hm hrip hbs' hbytes hcan
        (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [hrun, alu_ge_rr32_exec_run hm bs.length hL hcan pn hw hmod (by decide) 5
        (fun sr tr => by
          show one_byte_opcode_execute _ sr tr (pfOf 0x33#8 pn) rx 0x33#8 _ 0#8 = _
          rw [dispatch_33_raw]; simp [pfOf_lck]) hf
        (by rw [hx]; exact hA) (by rw [hy]; exact hB) hspec, hx]
      simp only [aluWriteGE32, hw']
      rfl
  have hfl : (gprSet σ.regs d ((A.setWidth 32 ^^^ B.setWidth 32).setWidth 64)).get? .rflags =
      some f := by rw [rflags_gprSet]; exact hf
  have hlog1 : (gprSet σ.regs d ((A.setWidth 32 ^^^ B.setWidth 32).setWidth 64)).get?
      .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d ((A.setWidth 32 ^^^ B.setWidth 32).setWidth 64)).insert .rflags
          (rflagsMergeAF f (logicFlags32 (A.setWidth 32 ^^^ B.setWidth 32) f) (undefBit σ))).insert
          .rip (s.pc.toBitVec + BitVec.ofNat 64 bs.length)
        choiceState := undefNext σ } := by
    rw [hpre, run_bind, write_user_rflags_af_run _ hfl]
    exact write_iptr_run (hcan bs.length (Nat.le_refl _))
      (by rw [get?_insert_ne (by decide)]; exact hlog1)
  rw [rflagsMergeAF_logicFlags32] at hrun
  obtain ⟨hQ, hC⟩ := hstep ((undefBit σ).getLsbD 0)
  rw [← bool_to_bits_getLsbD (undefBit σ)] at hrun
  exact sim_gpr_flags_rip hR d hf false _ _ _ _ false _ hrun hQ rfl rfl
    (status_from_result32 _ _) rfl rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim
