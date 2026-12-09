import KrakenRefinement.Sim.Forms.AluReg.LogicCore
import KrakenRefinement.Model.Forms.AluReg.Spec32

/-!
# Batch B1 (`AluReg`): `or`, `add`, `test` on two 32-bit registers (`AluRR32`)

The encoder emits `09 /r`, `01 /r` (`0B /r`, `03 /r` under `swap`) and `85 /r` (under every hint,
`swap` exchanging the registers), with mod = 11 and a REX byte `40 | R | B` (no REX.W) only when
a register is r8d..r15d (`rex32`). Kraken reads the low halves, computes in `BitVec 32` and, for
`or`/`add`, zero-extends the result into the destination.
* `or`, `test`: the logic-op core (`logic_core`), flags `logicFlags32`, AF undefined;
* `add`: all six flags defined (`addFlags32`), closed with `sim_gpr_flags_rip`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluReg

namespace KrakenRefinement.Sim.AluReg

/-- `or r32, r32`. -/
def OrRR32 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W32 (.or (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32))))

/-- `add r32, r32`. -/
def AddRR32 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W32 (.add (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32))))

/-- `test r32, r32` (first operand as `RegOrMem`). -/
def TestRR32 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W32 (.test (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32))))

/-- The plan's `AluRR32 op` for op ∈ {or, add, test}. -/
def AluRR32 (i : Instr) : Prop := OrRR32 i ∨ AddRR32 i ∨ TestRR32 i

/-! ## Encoder side -/

/-- `Enc.testOp` on two 32-bit registers: `[REX] 85 /r`, the operands in either order. -/
theorem enc_test_rr32 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {d r : Reg64} {bs : List UInt8}
    (he : Enc.encode L a n h
      (.regular aw .W32 (.test (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32))))) = some bs) :
    bs = (if h.swap then rex32 d r ++ [0x85, Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)]
      else rex32 r d ++ [0x85, Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)]) := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.testOp, Enc.withModRM,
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

/-! ## Kraken side -/

theorem or32_instrEffect [Host] (k : Nat) (aw : Width) (d r : Reg64) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W32 (.or (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32)))))
        dat).All P ↔
    ∀ af : Bool, P ⟨{ dat with
          status := .from_result (dat.regs.get (.low d .W32) ||| dat.regs.get (.low r .W32))
            { cf := false, of := false, af }
          regs := dat.regs.set64 d
            ((dat.regs.get (.low d .W32) ||| dat.regs.get (.low r .W32)).zeroExtend 64) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

theorem add32_instrEffect [Host] (k : Nat) (aw : Width) (d r : Reg64) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W32 (.add (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32)))))
        dat).All P ↔
    P ⟨{ dat with
          status := .from_result (dat.regs.get (.low r .W32) + dat.regs.get (.low d .W32)) {
            cf := (dat.regs.get (.low r .W32) + dat.regs.get (.low d .W32)).unsigned !=
              (dat.regs.get (.low r .W32)).unsigned + (dat.regs.get (.low d .W32)).unsigned
            af := ((dat.regs.get (.low r .W32) + dat.regs.get (.low d .W32)).take 4).unsigned !=
              ((dat.regs.get (.low r .W32)).take 4).unsigned +
                ((dat.regs.get (.low d .W32)).take 4).unsigned,
            of := (dat.regs.get (.low r .W32) + dat.regs.get (.low d .W32)).signed !=
              (dat.regs.get (.low r .W32)).signed + (dat.regs.get (.low d .W32)).signed }
          regs := dat.regs.set64 d
            ((dat.regs.get (.low r .W32) + dat.regs.get (.low d .W32)).zeroExtend 64) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

theorem test32_instrEffect [Host] (k : Nat) (aw : Width) (d r : Reg64) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W32 (.test (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32)))))
        dat).All P ↔
    ∀ af : Bool, P ⟨{ dat with
          status := .from_result (dat.regs.get (.low d .W32) &&& dat.regs.get (.low r .W32))
            { cf := false, af, of := false } },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

/-- Kraken's status after the 32-bit `add` of source `y` into destination `x`, in the Boolean
form of `addFlags32 x y`. -/
theorem add32_status (x y : BitVec 32) :
    StatusFlags.from_result (y + x) {
      cf := (y + x).unsigned != y.unsigned + x.unsigned
      af := ((y + x).take 4).unsigned != (y.take 4).unsigned + (x.take 4).unsigned,
      of := (y + x).signed != y.signed + x.signed } =
    ⟨(x + y).toNat != x.toNat + y.toNat, bitCount ((x + y).toNat % 256) % 2 == 0,
      (x + y).toNat % 16 != x.toNat % 16 + y.toNat % 16, x + y == 0, (x + y).msb,
      (x + y).toInt != x.toInt + y.toInt⟩ := by
  rw [status_from_result32, BitVec.add_comm y x]
  simp only [BitVec.unsigned, BitVec.signed, BitVec.take, BitVec.extractLsb'_toNat,
    StatusFlags.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩
  · rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]; omega
  · rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]; omega
  · rw [Int.add_comm y.toInt]

/-! ## Model side: the two 32-bit ALU directions, reduced to their tail -/

section Steps
variable [SailChoice] {σ : XState}

/-- `[REX] op ModRM` in the E-G direction (`x` in `reg`, `y` in `rm`), operation `n`: the step
reduced to `write_user_rflags; write_iptr` on the register file `aluWrite32 n … y`. -/
theorem step32_eg (hm : UserMode64 σ) {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc)
    {x y : Reg64} {opb : UInt8} {bs : List UInt8}
    (hbs : bs = rex32 x y ++ [opb, Enc.modrm 3 (Enc.regNum x) (Enc.regNum y)])
    (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? =
      some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j))
    (hcode : get_one_byte_prefix_array_code opb.toBitVec = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt opb.toBitVec) (-4)) 4 == 4#4) = false)
    (hvex : (opb.toBitVec == 0xC5#8 || opb.toBitVec == 0xC4#8) = false)
    (hevex : (opb.toBitVec == 0x62#8) = false)
    (hmp : one_byte_opcode_modr_m_p .Mode_64bit opb.toBitVec = true)
    (hbyte : (0#1 == Sail.BitVec.truncate (1#8 &&& opb.toBitVec) 1) = false)
    (n : Nat) (hn : (n == 38) = false)
    (hdisp : ∀ pn rx modrm sr tr, one_byte_opcode_execute .Mode_64bit sr tr
      (pfOf opb.toBitVec pn) rx opb.toBitVec modrm 0#8 =
      x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g n .Mode_64bit sr tr
        (pfOf opb.toBitVec pn) rx opb.toBitVec modrm 0#8)
    {X Y : BitVec 64} {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (hX : gprGet? σ.regs x = some X) (hY : gprGet? σ.regs y = some Y)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec 4 n ((Y.setWidth 32).setWidth 64)
      ((X.setWidth 32).setWidth 64) f).run σ' = .ok (res, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 bs.length).setWidth 48)).run
        { σ with regs := aluWrite32 n σ.regs y res } := by
  obtain ⟨hL, hmod, rx, pn, hw, hy, hx, hrun⟩ := alu32_fetch hm hrip hbs hb hc hcode hnrex hvex
    hevex hmp
  rw [hrun, alu_eg_rr32_exec_run hm bs.length hL hc pn hw hmod hbyte n hn (hdisp pn rx _) hf
    (by rw [hy]; exact hY) (by rw [hx]; exact hX) hspec, hy]

/-- The G-E direction (`x` in `reg` is the destination, `y` in `rm`). -/
theorem step32_ge (hm : UserMode64 σ) {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc)
    {x y : Reg64} {opb : UInt8} {bs : List UInt8}
    (hbs : bs = rex32 x y ++ [opb, Enc.modrm 3 (Enc.regNum x) (Enc.regNum y)])
    (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? =
      some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j))
    (hcode : get_one_byte_prefix_array_code opb.toBitVec = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt opb.toBitVec) (-4)) 4 == 4#4) = false)
    (hvex : (opb.toBitVec == 0xC5#8 || opb.toBitVec == 0xC4#8) = false)
    (hevex : (opb.toBitVec == 0x62#8) = false)
    (hmp : one_byte_opcode_modr_m_p .Mode_64bit opb.toBitVec = true)
    (hbyte : (0#1 == Sail.BitVec.truncate (1#8 &&& opb.toBitVec) 1) = false)
    (n : Nat)
    (hdisp : ∀ pn rx modrm sr tr, one_byte_opcode_execute .Mode_64bit sr tr
      (pfOf opb.toBitVec pn) rx opb.toBitVec modrm 0#8 =
      x86_add_adc_sub_sbb_or_and_xor_cmp_g_e n .Mode_64bit sr tr
        (pfOf opb.toBitVec pn) rx opb.toBitVec modrm 0#8)
    {X Y : BitVec 64} {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (hX : gprGet? σ.regs x = some X) (hY : gprGet? σ.regs y = some Y)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec 4 n ((X.setWidth 32).setWidth 64)
      ((Y.setWidth 32).setWidth 64) f).run σ' = .ok (res, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 bs.length).setWidth 48)).run
        { σ with regs := aluWriteGE32 n σ.regs x res } := by
  obtain ⟨hL, hmod, rx, pn, hw, hy, hx, hrun⟩ := alu32_fetch hm hrip hbs hb hc hcode hnrex hvex
    hevex hmp
  rw [hrun, alu_ge_rr32_exec_run hm bs.length hL hc pn hw hmod hbyte n (hdisp pn rx _) hf
    (by rw [hx]; exact hX) (by rw [hy]; exact hY) hspec, hx]

end Steps

/-! ## `or r32, r32` -/

theorem instrSim_orRR32 : InstrSimFor Enc.enc OrRR32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_alu_rr32 (h := hints k) (aw := aw) 1 rfl hbs
  rw [or32_instrEffect, get_low32, get_low32] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA := hR.regs.1 d
  have hB := hR.regs.1 r
  generalize s.data.regs.get64 d = A at hstep hA
  generalize s.data.regs.get64 r = B at hstep hB
  have hspec : ∀ σ', (gpr_arith_logic_spec 4 1 ((A.setWidth 32).setWidth 64)
      ((B.setWidth 32).setWidth 64) f).run σ' =
      .ok ((A.setWidth 32 ||| B.setWidth 32).setWidth 64,
        logicFlags32 (A.setWidth 32 ||| B.setWidth 32) f, afMask) σ' := fun σ' => by
    rw [gpr_or_spec_4_run, setWidth_setWidth_32, setWidth_setWidth_32]
  have hw' : ((((A.setWidth 32 ||| B.setWidth 32).setWidth 64).setWidth 32).setWidth 64) =
      (A.setWidth 32 ||| B.setWidth 32).setWidth 64 := by rw [setWidth_setWidth_32]
  have hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (logicFlags32 (A.setWidth 32 ||| B.setWidth 32) f) afMask
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
        { σ with
          regs := optSet σ.regs (some (d, (A.setWidth 32 ||| B.setWidth 32).setWidth 64)) } := by
    cases hsw : (hints k).swap
    · simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hbs'
      rw [step32_eg hm hrip hbs' hbytes hcan (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) 1 (by decide)
        (fun pn rx m sr tr => by
          show one_byte_opcode_execute _ sr tr (pfOf 0x09#8 pn) rx 0x09#8 m 0#8 = _
          rw [dispatch_09_raw]; simp [pfOf_lck]) hf hB hA hspec]
      simp only [aluWrite32, hw']
      rfl
    · simp only [hsw, ↓reduceIte] at hbs'
      rw [step32_ge hm hrip hbs' hbytes hcan (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) 1
        (fun pn rx m sr tr => by
          show one_byte_opcode_execute _ sr tr (pfOf 0x0B#8 pn) rx 0x0B#8 m 0#8 = _
          rw [dispatch_0B_raw]; simp [pfOf_lck]) hf hA hB hspec]
      simp only [aluWriteGE32, hw']
      rfl
  exact logic_core hR hf _ _ _ _ _ (rflagsMergeAF_logicFlags32 _ _)
    (hcan bs.length (Nat.le_refl _)) hpre _ hstep (fun _ => rfl) (fun _ => rfl)
    (fun _ => status_from_result32 _ _) (fun _ => rfl) (fun _ => rfl)
    (fun _ => by simp [hlen, ← hpc])

/-! ## `test r32, r32` -/

theorem instrSim_testRR32 : InstrSimFor Enc.enc TestRR32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_test_rr32 (h := hints k) hbs
  rw [test32_instrEffect, get_low32, get_low32] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA := hR.regs.1 d
  have hB := hR.regs.1 r
  generalize s.data.regs.get64 d = A at hstep hA
  generalize s.data.regs.get64 r = B at hstep hB
  -- `x` in `reg`, `y` in `rm`: the step computes `y &&& x` and writes nothing
  have step : ∀ x y : Reg64, ∀ X Y : BitVec 64,
      bs = rex32 x y ++ [0x85, Enc.modrm 3 (Enc.regNum x) (Enc.regNum y)] →
      gprGet? σ.regs x = some X → gprGet? σ.regs y = some Y →
      (x86_fetch_decode_execute ()).run σ =
        (do write_user_rflags (logicFlags32 (Y.setWidth 32 &&& X.setWidth 32) f) afMask
            write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
          { σ with regs := optSet σ.regs none } := by
    intro x y X Y hb hX hY
    rw [step32_eg hm hrip hb hbytes hcan (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) 7 (by decide)
      (fun pn rx m sr tr => by
          show one_byte_opcode_execute _ sr tr (pfOf 0x85#8 pn) rx 0x85#8 m 0#8 = _
          rw [dispatch_85_raw]; simp [pfOf_lck]) hf hX hY
      (res := (Y.setWidth 32 &&& X.setWidth 32).setWidth 64)
      (fun σ' => by rw [gpr_and_spec_4_run (Or.inr rfl), setWidth_setWidth_32,
        setWidth_setWidth_32])]
    rfl
  have hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (logicFlags32 (A.setWidth 32 &&& B.setWidth 32) f) afMask
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
        { σ with regs := optSet σ.regs none } := by
    cases hsw : (hints k).swap
    · simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hbs'
      exact step r d B A hbs' hB hA
    · simp only [hsw, ↓reduceIte] at hbs'
      rw [BitVec.and_comm]
      exact step d r A B hbs' hA hB
  exact logic_core hR hf none _ _ _ _ (rflagsMergeAF_logicFlags32 _ _)
    (hcan bs.length (Nat.le_refl _)) hpre _ hstep (fun _ => rfl) (fun _ => rfl)
    (fun _ => status_from_result32 _ _) (fun _ => rfl) (fun _ => rfl)
    (fun _ => by simp [hlen, ← hpc])

/-! ## `add r32, r32` -/

theorem instrSim_addRR32 : InstrSimFor Enc.enc AddRR32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_alu_rr32 (h := hints k) (aw := aw) 0 rfl hbs
  rw [add32_instrEffect, get_low32, get_low32] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hlog := hm.log_register_writes
  have hA := hR.regs.1 d
  have hB := hR.regs.1 r
  generalize s.data.regs.get64 d = A at hstep hA
  generalize s.data.regs.get64 r = B at hstep hB
  have hspec : ∀ σ', (gpr_arith_logic_spec 4 0 ((A.setWidth 32).setWidth 64)
      ((B.setWidth 32).setWidth 64) f).run σ' =
      .ok ((A.setWidth 32 + B.setWidth 32).setWidth 64,
        addFlags32 (A.setWidth 32) (B.setWidth 32) f, 0#32) σ' := fun σ' => by
    rw [gpr_add_spec_4_run, setWidth_setWidth_32, setWidth_setWidth_32]
  have hw' : ((((A.setWidth 32 + B.setWidth 32).setWidth 64).setWidth 32).setWidth 64) =
      (A.setWidth 32 + B.setWidth 32).setWidth 64 := by rw [setWidth_setWidth_32]
  have hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (addFlags32 (A.setWidth 32) (B.setWidth 32) f) 0#32
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
        { σ with regs := gprSet σ.regs d ((A.setWidth 32 + B.setWidth 32).setWidth 64) } := by
    cases hsw : (hints k).swap
    · simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hbs'
      rw [step32_eg hm hrip hbs' hbytes hcan (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) 0 (by decide)
        (fun pn rx m sr tr => by
          show one_byte_opcode_execute _ sr tr (pfOf 0x01#8 pn) rx 0x01#8 m 0#8 = _
          rw [dispatch_01]; simp [pfOf_lck]) hf hB hA hspec]
      simp only [aluWrite32, hw']
      rfl
    · simp only [hsw, ↓reduceIte] at hbs'
      rw [step32_ge hm hrip hbs' hbytes hcan (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) 0
        (fun pn rx m sr tr => by
          show one_byte_opcode_execute _ sr tr (pfOf 0x03#8 pn) rx 0x03#8 m 0#8 = _
          rw [dispatch_03]; simp [pfOf_lck]) hf hA hB hspec]
      simp only [aluWriteGE32, hw']
      rfl
  have hfl : (gprSet σ.regs d ((A.setWidth 32 + B.setWidth 32).setWidth 64)).get? .rflags =
      some f := by rw [rflags_gprSet]; exact hf
  have hlog1 : (gprSet σ.regs d ((A.setWidth 32 + B.setWidth 32).setWidth 64)).get?
      .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d ((A.setWidth 32 + B.setWidth 32).setWidth 64)).insert .rflags
          (addFlags32 (A.setWidth 32) (B.setWidth 32) f)).insert
          .rip (s.pc.toBitVec + BitVec.ofNat 64 bs.length) } := by
    rw [hpre, run_bind, write_user_rflags_run _ hfl, addFlags32, rflagsMerge_updFlags]
    exact write_iptr_run (hcan bs.length (Nat.le_refl _))
      (by rw [get?_insert_ne (by decide)]; exact hlog1)
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ σ.choiceState hrun hQ
    (by rw [BitVec.add_comm]) rfl (add32_status _ _) rfl rfl
    (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.AluReg
