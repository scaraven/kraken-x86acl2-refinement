import KrakenRefinement.Sim.Forms.AluReg.Imul
import KrakenRefinement.Sim.Forms.AluImm.AluRI64
import KrakenRefinement.Sim.Forms.AluImm.AluRI32
import KrakenRefinement.Model.Forms.Reg32.Imul

/-!
# Batch `Reg32` (EXTEND-ABC A-16): `imul r32, r32`, `imul r64, r64, imm`, `imul r32, r32, imm`

* `Imul32`: `[REX] 0F AF /r`, the 32-bit twin of `Imul64` (`Sim/Forms/AluReg/Imul.lean`).
* `ImulRI64`, `ImulRI32`: `[REX] 6B /r ib` and `[REX] 69 /r id` (`imulOp`: hint `imm` chooses),
  for both spellings the encoder accepts, `imul dst, src, imm` and `imul src, imm` (`dst = none`,
  the destination is the source). Kraken multiplies the source by the immediate (`immK`,
  `immK32`), writes the destination and sets CF = OF to "the signed product does not fit"; SF ZF
  AF PF are undefined (demonic) and take the model's four draws.
* `rr32_tail_fetch`: the decode of `[REX] op ModRM tail` with registers in both ModRM fields (the
  tail is the immediate), `alu32_fetch` with a tail.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluReg KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.Reg32 KrakenRefinement.Sim.AluReg KrakenRefinement.Sim.AluImm

namespace KrakenRefinement.Sim.Reg32

/-- Two-operand `imul r32, r32`. -/
def Imul32 (i : Instr) : Prop :=
  ∃ aw d r,
    i = .regular aw .W32 (.imul none (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32))))

/-- The encoder's bytes for `imul r32, r32`. -/
theorem enc_imul32 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width} {d r : Reg64}
    {bs : List UInt8}
    (he : Enc.encode L a n h
      (.regular aw .W32 (.imul none (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32))))) =
        some bs) :
    bs = rex32 d r ++ [0x0F, 0xAF, Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)] := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.imulOp, Enc.rmMod, Enc.withModRM,
    Enc.regCode, Enc.regMod, Enc.opsz, Enc.lits] at he
  have e1 : ∀ x : Reg64,
      @decide (8 ≤ Enc.regNum x) (Nat.decLe 8 (Enc.regCode (Reg.low x .W32)).num) =
        decide (8 ≤ Enc.regNum x) := fun _ => rfl
  simp only [Option.bind_eq_bind, Option.bind_some, Bool.false_or, e1, rexOpt_eq] at he
  rcases rex32_cases d r with hx | hx <;> rw [hx] <;> simp only [rex32] at hx <;> rw [hx] at he <;>
    simp [Enc.firstFit, Enc.resolve] at he <;> exact he.2.symm

theorem imul32_instrEffect [Host] (k : Nat) (aw : Width) (d r : Reg64) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k
        (.regular aw .W32 (.imul none (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32)))))
        dat).All P ↔
    ∀ sf zf af pf : Bool, P ⟨{ dat with
          regs := dat.regs.set64 d
            ((dat.regs.get (.low d .W32) * dat.regs.get (.low r .W32)).zeroExtend 64)
          status :=
            { cf := (dat.regs.get (.low d .W32) * dat.regs.get (.low r .W32)).signed !=
                      (dat.regs.get (.low d .W32)).signed * (dat.regs.get (.low r .W32)).signed
              pf := pf, af := af, zf := zf, sf := sf
              of := (dat.regs.get (.low d .W32) * dat.regs.get (.low r .W32)).signed !=
                      (dat.regs.get (.low d .W32)).signed * (dat.regs.get (.low r .W32)).signed } },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

/-- `imul r32, r32` simulates. -/
theorem instrSim_imul32 : InstrSimFor Enc.enc Imul32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_imul32 (L := inferInstance) (a := (ctxAt Enc.enc hints k).addr)
    (n := (ctxAt Enc.enc hints k).size) (h := hints k) (aw := aw) (d := d) (r := r) hbs
  rw [imul32_instrEffect, get_low32, get_low32] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA := hR.regs.1 d
  have hB := hR.regs.1 r
  generalize s.data.regs.get64 d = A at hstep hA
  generalize s.data.regs.get64 r = B at hstep hB
  have hnext : s.pc.toBitVec + BitVec.ofNat 64 bs.length =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [toBitVec_add_ofNat, hpc, ← hlen]
  obtain ⟨hmod, hno, hyes⟩ := alu32_decode d r
  -- the run after decode, for the REX value `rx`, prefix count `pn` and `L` bytes up to `0F`
  have post : ∀ (L : Nat) (rx : BitVec 8) (pn : BitVec 4), L ≤ 2 → bs.length = L + 2 →
      logbitp_bits 3 rx = false →
      regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)).toBitVec)
        rx 0#2) = r →
      regOfIdx (reg_index (_get_modr_m_reg (Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)).toBitVec)
        rx 2#2) = d →
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 L)]? = some 0xAF#8 →
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 (L + 1))]? =
        some (Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)).toBitVec →
      (x86_fetch_decode_execute ()).run σ =
        (one_byte_opcode_execute .Mode_64bit (s.pc.toBitVec.setWidth 48)
          ((s.pc.toBitVec + BitVec.ofNat 64 L).setWidth 48) (pfOf 0x0F#8 pn) rx 0x0F#8 0#8
          0#8).run σ →
      ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧
        SameDom s s' := by
    intro L rx pn hL2 hl hw hy hx h2 h3 hfde
    obtain ⟨p, a, z, sg, cs, hexec⟩ := imul32_exec_run hm hrip L (by omega)
      (fun j hj => hcan j (by omega)) pn h2 h3 hmod hw (by rw [hy]; exact hB)
      (by rw [hx]; exact hA) hf
    rw [hx, ← hl, hnext, BitVec.mul_comm (B.setWidth 32) (A.setWidth 32)] at hexec
    have hrun := hfde.trans
      ((congrArg (EStateM.run · σ) (dispatch_0F _ _ _ _ _ _ _)).trans hexec)
    have hcf : ((A.setWidth 32 * B.setWidth 32).toInt !=
        (B.setWidth 32).toInt * (A.setWidth 32).toInt) =
        ((A.setWidth 32 * B.setWidth 32).signed !=
          (A.setWidth 32).signed * (B.setWidth 32).signed) := by
      rw [Int.mul_comm]; rfl
    rw [hcf, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a, ← bool_to_bits_getLsbD z,
      ← bool_to_bits_getLsbD sg] at hrun
    obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (z.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
    exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl rfl hC.1
  have hb' := bytes_getD hbytes
  rcases rex32_cases d r with hx | hx
  · obtain ⟨hy, hx'⟩ := hno hx
    rw [hx, List.nil_append] at hbs'
    have hl : bs.length = 3 := by rw [hbs']; rfl
    have h0 := hb' 0 (by omega); have h1 := hb' 1 (by omega); have h2 := hb' 2 (by omega)
    rw [hbs'] at h0 h1 h2
    exact post 1 0#8 0#4 (by omega) hl (by decide) hy hx' (by simpa using h1) (by simpa using h2)
      (fde_plain_run hm hrip (fun j hj => hcan j (by omega)) (by simpa using h0) (by decide)
        (by decide) (by decide) (by decide) (by decide))
  · obtain ⟨h1', h2', hw, hy, hx'⟩ := hyes hx
    rw [hx] at hbs'
    have hl : bs.length = 4 := by rw [hbs']; rfl
    have h0 := hb' 0 (by omega); have h1 := hb' 1 (by omega)
    have h2 := hb' 2 (by omega); have h3 := hb' 3 (by omega)
    rw [hbs'] at h0 h1 h2 h3
    exact post 2 _ 1#4 (by omega) hl hw hy hx' (by simpa using h2) (by simpa using h3)
      (fde_rex_plain_run hm hrip (fun j hj => hcan j (by omega)) (by simpa using h0)
        (by simpa using h1) h1' h2' (by decide) (by decide) (by decide) (by decide) (by decide))

/-- The encoder's bytes for `imul r64, r64, imm`. -/
theorem enc_imul_rmi64 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {od : Option (RegOrMem .W64)} {d r : Reg64} {e : ConstExpr} {bs : List UInt8}
    (hd : od = some (.reg (.low d .W64)) ∨ (od = none ∧ d = r))
    (he : Enc.encode L a n h (.regular aw .W64 (.imul od (.reg (.low r .W64)) (.imm e))) =
      some bs) :
    let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
    (bs = [rexRB d r, 0x6B, Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)] ++ Enc.leBytes v 1 ∧
      Enc.inS 8 v) ∨
    (bs = [rexRB d r, 0x69, Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)] ++ Enc.leBytes v 4 ∧
      Enc.inS 32 v) := by
  have e1 : ∀ x : Reg64,
      @decide (8 ≤ Enc.regNum x) (Nat.decLe 8 (Enc.regCode (Reg.low x .W64)).num) =
        decide (8 ≤ Enc.regNum x) := fun _ => rfl
  have hshape : ∀ L a h, Enc.encodeAt L a h (.regular aw .W64 (.imul od (.reg (.low r .W64))
      (.imm e))) = Enc.imulOp aw h (some (.reg (.low d .W64))) (.reg (.low r .W64)) (.imm e) >>=
        Enc.firstFit L a := by
    intro L a h
    rcases hd with rfl | ⟨rfl, rfl⟩ <;> rfl
  simp only [Enc.encode, hshape] at he
  rcases hc : h.imm <;>
    by_cases c4 : Enc.inS 8 (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt <;>
    by_cases c7 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 7⟩).toInt <;>
    simp [Enc.imulOp, Enc.withModRM, Enc.rmMod, Enc.regCode, Enc.regMod, Enc.opsz,
      Enc.lits, e1, rex_eq, hc, c4, c7, Enc.immChoice, Enc.immS8, Enc.immFull,
      Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.leBytes,
      show (Width.W64 != Width.W64) = false from rfl] at he ⊢
  all_goals
    obtain ⟨-, rfl⟩ := he
    try simp [c4, c7]


/-- `imul r64, r64, imm` (and its two-operand spelling `imul r64, imm`, `dst = none`). -/
def ImulRI64 (i : Instr) : Prop :=
  ∃ aw od d r e, (od = some (.reg (.low d .W64)) ∨ (od = none ∧ d = r)) ∧
    i = .regular aw .W64 (.imul od (.reg (.low r .W64)) (.imm e))

theorem imulImm64_instrEffect [Host] (k : Nat) (aw : Width) (od : Option (RegOrMem .W64))
    (d r : Reg64) (e : ConstExpr) (hd : od = some (.reg (.low d .W64)) ∨ (od = none ∧ d = r))
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W64 (.imul od (.reg (.low r .W64)) (.imm e))) dat).All P ↔
    ∀ sf zf af pf : Bool, P ⟨{ dat with
          regs := dat.regs.set64 d (dat.regs.get64 r * immK k e)
          status :=
            { cf := (dat.regs.get64 r * immK k e).signed !=
                      (dat.regs.get64 r).signed * (immK k e).signed
              pf := pf, af := af, zf := zf, sf := sf
              of := (dat.regs.get64 r * immK k e).signed !=
                      (dat.regs.get64 r).signed * (immK k e).signed } },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rcases hd with rfl | ⟨rfl, rfl⟩ <;> rw [← get_low64] <;> exact Iff.rfl

/-- `imul r64, r64, imm` simulates. -/
theorem instrSim_imulRI64 : InstrSimFor Enc.enc ImulRI64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, od, d, r, e, hd, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hshape := enc_imul_rmi64 hd hbs
  simp only at hshape
  generalize hvv : (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = x at hshape
  have hB : immK k e = BitVec.ofInt 64 x.toInt := by
    unfold immK
    rw [← hvv, ← hlen, BitVec.truncate_eq_setWidth, BitVec.setWidth_eq, Int64.toInt,
      BitVec.ofInt_toInt]
    rfl
  rw [imulImm64_instrEffect k aw od d r e hd, hB] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA := hR.regs.1 r
  generalize s.data.regs.get64 r = A at hstep hA
  obtain ⟨hr1, hr2, hmod, hrm, hdg⟩ := add_decode d r
  have hns : x86_decode_sib_p (Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)).toBitVec false =
      false := by simp [x86_decode_sib_p, hmod]
  have hb' := bytes_getD hbytes
  have hnext : s.pc.toBitVec + BitVec.ofNat 64 bs.length =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [toBitVec_add_ofNat, hpc, ← hlen]
  -- the model run up to the product, for either immediate size
  have post : ∀ (op : BitVec 8) (isz : Nat), (op = 0x69#8 ∨ op = 0x6B#8) → isz ≤ 4 →
      1 ≤ isz → bs.length = 3 + isz →
      σ.mem[memKey s.pc.toBitVec]? = some (rexRB d r).toBitVec →
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 1)]? = some op →
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 2)]? =
        some (Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)).toBitVec →
      (if (op == 0x6B#8) = true then (1 : Int) else if ((8 : Int) == 2) = true then 2
        else 4) = (isz : Int) →
      ∀ {imm : BitVec 256}, (rme_size .Mode_64bit isz (s.pc.toBitVec + BitVec.ofNat 64 3) 1 ":X"
        false { mem_ptr? := false }).run σ = .ok imm σ →
      ∀ {z : Int}, (∀ σ', (binary_logext (8 *i (isz : Int))
        (BitVec.toNatInt (Sail.BitVec.truncate imm 32))).run σ' = .ok z σ') →
      BitVec.ofInt 64 z = BitVec.ofInt 64 x.toInt →
      ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧
        SameDom s s' := by
    intro op isz hop hi4 hi1 hl h0 h1 h2 hisz imm hread z hz hzv
    have hcd : get_one_byte_prefix_array_code op = 0 ∧
        (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false ∧
        (op == 0xC5#8 || op == 0xC4#8) = false ∧ (op == 0x62#8) = false ∧
        one_byte_opcode_modr_m_p .Mode_64bit op = true := by
      rcases hop with rfl | rfl <;> decide
    obtain ⟨hcode, hnrex, hvex, hevex, hmp⟩ := hcd
    obtain ⟨p, a, zz, sg, cs, hexec⟩ := imul_rmi64_exec_run hm 3 isz hi4 hi1 (by omega)
      (fun j hj => hcan j (by omega)) 1#4 (rexw_facts _ hr1 hr2) hop hisz hmod hread hz
      (b := BitVec.ofInt 64 x.toInt)
      (by rw [show (8 *i (8 : Int)) = ash_left_int 8 3 from rfl, bits_loghead64, hzv]) hf
      (by rw [hrm]; exact hA)
    rw [hdg, ← hl, hnext] at hexec
    have hrun := (fde_rex_modrm_run hm hrip (fun j hj => hcan j (by omega)) h0 h1 h2
      (by omega) hr2 hcode hnrex hvex hevex hmp hns).trans hexec
    rw [← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a, ← bool_to_bits_getLsbD zz,
      ← bool_to_bits_getLsbD sg] at hrun
    obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (zz.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
    exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl rfl hC.1
  rcases hshape with ⟨hsh, hin⟩ | ⟨hsh, hin⟩
  · have hl : bs.length = 4 := by rw [hsh]; simp [Enc.leBytes]
    have h0 := hb' 0 (by omega); have h1 := hb' 1 (by omega)
    have h2 := hb' 2 (by omega); have h3 := hb' 3 (by omega)
    rw [hsh] at h0 h1 h2 h3
    exact post 0x6B#8 1 (.inr rfl) (by decide) (by decide) hl (by simpa using h0)
      (by simpa using h1) (by simpa using h2) rfl
      (rme_size1_run hm hrip (hcan 3 (by omega))
        (fun j => ((Enc.leBytes x.toInt 1)[j]?.getD 0).toBitVec) (by simpa [Enc.leBytes] using h3)
        1 (by decide) _ _ _)
      (fun σ' => by rw [show (8 *i ((1 : Nat) : Int)) = ash_left_int ((1 : Nat) : Int) 3 from rfl];
                    exact logext8 _ σ')
      (by rw [rbAcc_leBytes]; exact signExtend_ofInt8 _ hin)
  · have hl : bs.length = 7 := by rw [hsh]; simp [Enc.leBytes]
    have h0 := hb' 0 (by omega); have h1 := hb' 1 (by omega); have h2 := hb' 2 (by omega)
    rw [hsh] at h0 h1 h2
    have himm : ∀ j < 4, σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 3 + BitVec.ofNat 64 j)]? =
        some (((Enc.leBytes x.toInt 4)[j]?.getD 0).toBitVec) := fun j hj => by
      have := hb' (3 + j) (by rw [hl]; omega)
      rw [← add_ofNat_add_ofNat, show 3 + j = j + 3 by omega, hsh] at this
      simpa [List.getElem?_append_right] using this
    have hci : ∀ j ≤ 3, Canonical (s.pc.toBitVec + BitVec.ofNat 64 3 + BitVec.ofNat 64 j) :=
      fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcan (3 + j) (by omega)
    exact post 0x69#8 4 (.inl rfl) (by decide) (by decide) hl (by simpa using h0)
      (by simpa using h1) (by simpa using h2) rfl
      (rme_size4_run hm hrip hci _ himm 1 (by decide) _)
      (fun σ' => by rw [show (8 *i ((4 : Nat) : Int)) = ash_left_int ((4 : Nat) : Int) 3 from rfl];
                    exact logext32 _ σ')
      (by rw [rbAcc_leBytes]; exact signExtend_ofInt32 _ hin)

/-- The encoder's bytes for `imul r32, r32, imm`. -/
theorem enc_imul_rmi32 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {od : Option (RegOrMem .W32)} {d r : Reg64} {e : ConstExpr} {bs : List UInt8}
    (hd : od = some (.reg (.low d .W32)) ∨ (od = none ∧ d = r))
    (he : Enc.encode L a n h (.regular aw .W32 (.imul od (.reg (.low r .W32)) (.imm e))) =
      some bs) :
    let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
    (bs = rex32 d r ++ [0x6B, Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)] ++ Enc.leBytes v 1 ∧
      (Enc.inS 8 v = true ∨ 4294967168 ≤ v ∧ v < 4294967296)) ∨
    (bs = rex32 d r ++ [0x69, Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)] ++ Enc.leBytes v 4 ∧
      Enc.inSU 32 v) := by
  have e1 : ∀ x : Reg64,
      @decide (8 ≤ Enc.regNum x) (Nat.decLe 8 (Enc.regCode (Reg.low x .W32)).num) =
        decide (8 ≤ Enc.regNum x) := fun _ => rfl
  have hshape : ∀ L a h, Enc.encodeAt L a h (.regular aw .W32 (.imul od (.reg (.low r .W32))
      (.imm e))) = Enc.imulOp aw h (some (.reg (.low d .W32))) (.reg (.low r .W32)) (.imm e) >>=
        Enc.firstFit L a := by
    intro L a h
    rcases hd with rfl | ⟨rfl, rfl⟩ <;> rfl
  simp only [Enc.encode, hshape] at he
  rcases rex32_cases d r with hx | hx <;> rw [hx] <;> simp only [rex32] at hx <;>
  rcases hc : h.imm <;>
    by_cases c3 : (Enc.inS 8 (@ConstExpr.interp! L e ⟨a, a + 3⟩).toInt = true ∨
      (4294967168 ≤ (@ConstExpr.interp! L e ⟨a, a + 3⟩).toInt ∧
        (@ConstExpr.interp! L e ⟨a, a + 3⟩).toInt < 4294967296)) <;>
    by_cases c4 : (Enc.inS 8 (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt = true ∨
      (4294967168 ≤ (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt ∧
        (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt < 4294967296)) <;>
    by_cases c6 : Enc.inSU 32 (@ConstExpr.interp! L e ⟨a, a + 6⟩).toInt <;>
    by_cases c7 : Enc.inSU 32 (@ConstExpr.interp! L e ⟨a, a + 7⟩).toInt <;>
    simp [Enc.imulOp, Enc.withModRM, Enc.rmMod, Enc.regCode, Enc.regMod, Enc.opsz,
      Enc.lits, e1, rexOpt_eq, hx, hc, c3, c4, c6, c7, Enc.immChoice, Enc.immS8, Enc.immFull,
      Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.leBytes,
      show (Width.W32 != Width.W64) = true from rfl] at he ⊢
  all_goals
    obtain ⟨-, rfl⟩ := he
    try simp [c3, c4, c6, c7]

section Fetch
variable [SailChoice] {σ : XState}

/-- The decode of `[REX] op ModRM tail` (no REX.W, ModRM `3 x y`): `alu32_fetch` with the
immediate bytes `tl` after the ModRM byte, which follow at `pc + L`. -/
theorem rr32_tail_fetch (hm : UserMode64 σ) {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc)
    {x y : Reg64} {opb : UInt8} {tl bs : List UInt8}
    (hbs : bs = rex32 x y ++ [opb, Enc.modrm 3 (Enc.regNum x) (Enc.regNum y)] ++ tl)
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
      regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 (Enc.regNum x) (Enc.regNum y)).toBitVec)
        rx 0#2) = y ∧
      regOfIdx (reg_index (_get_modr_m_reg (Enc.modrm 3 (Enc.regNum x) (Enc.regNum y)).toBitVec)
        rx 2#2) = x ∧
      (∀ j < tl.length, σ.mem[memKey (pc + BitVec.ofNat 64 L + BitVec.ofNat 64 j)]? =
        some ((tl[j]?.getD 0).toBitVec)) ∧
      (x86_fetch_decode_execute ()).run σ =
        (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 L).setWidth 48) (pfOf opb.toBitVec pn) rx opb.toBitVec
          (Enc.modrm 3 (Enc.regNum x) (Enc.regNum y)).toBitVec 0#8).run σ := by
  obtain ⟨hmod, hno, hyes⟩ := alu32_decode x y
  have hns : x86_decode_sib_p (Enc.modrm 3 (Enc.regNum x) (Enc.regNum y)).toBitVec false =
      false := by simp [x86_decode_sib_p, hmod]
  have hb' := bytes_getD hb
  rcases rex32_cases x y with hx | hx
  · obtain ⟨hy, hx'⟩ := hno hx
    rw [hx, List.nil_append] at hbs
    subst hbs
    refine ⟨2, 0#8, 0#4, by simp; omega, by omega, by decide, hy, hx', fun j hj => ?_, ?_⟩
    · have := hb' (2 + j) (by simp; omega)
      rw [← add_ofNat_add_ofNat, show 2 + j = j + 2 by omega] at this
      simpa [List.getElem?_append_right] using this
    · exact fde_modrm_run hm hrip (fun j hj => hc j (by simp; omega))
        (by simpa using hb 0 (by simp)) (by simpa using hb 1 (by simp)) hcode hnrex hvex hevex
        hmp hns
  · obtain ⟨h1, h2, hw, hy, hx'⟩ := hyes hx
    rw [hx] at hbs
    subst hbs
    refine ⟨3, _, 1#4, by simp; omega, by omega, hw, hy, hx', fun j hj => ?_, ?_⟩
    · have := hb' (3 + j) (by simp; omega)
      rw [← add_ofNat_add_ofNat, show 3 + j = j + 3 by omega] at this
      simpa [List.getElem?_append_right] using this
    · exact fde_rex_modrm_run hm hrip (fun j hj => hc j (by simp; omega))
        (by simpa using hb 0 (by simp)) (by simpa using hb 1 (by simp))
        (by simpa using hb 2 (by simp)) h1 h2 hcode hnrex hvex hevex hmp hns

end Fetch

/-- `imul r32, r32, imm` (and its two-operand spelling `imul r32, imm`, `dst = none`). -/
def ImulRI32 (i : Instr) : Prop :=
  ∃ aw od d r e, (od = some (.reg (.low d .W32)) ∨ (od = none ∧ d = r)) ∧
    i = .regular aw .W32 (.imul od (.reg (.low r .W32)) (.imm e))

theorem imulImm32_instrEffect [Host] (k : Nat) (aw : Width) (od : Option (RegOrMem .W32))
    (d r : Reg64) (e : ConstExpr) (hd : od = some (.reg (.low d .W32)) ∨ (od = none ∧ d = r))
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W32 (.imul od (.reg (.low r .W32)) (.imm e))) dat).All P ↔
    ∀ sf zf af pf : Bool, P ⟨{ dat with
          regs := dat.regs.set64 d ((dat.regs.get (.low r .W32) * immK32 k e).zeroExtend 64)
          status :=
            { cf := (dat.regs.get (.low r .W32) * immK32 k e).signed !=
                      (dat.regs.get (.low r .W32)).signed * (immK32 k e).signed
              pf := pf, af := af, zf := zf, sf := sf
              of := (dat.regs.get (.low r .W32) * immK32 k e).signed !=
                      (dat.regs.get (.low r .W32)).signed * (immK32 k e).signed } },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rcases hd with rfl | ⟨rfl, rfl⟩ <;> exact Iff.rfl

/-- `imul r32, r32, imm` simulates. -/
theorem instrSim_imulRI32 : InstrSimFor Enc.enc ImulRI32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, od, d, r, e, hd, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hshape := enc_imul_rmi32 hd hbs
  simp only at hshape
  generalize hvv : (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = x at hshape
  have hB : immK32 k e = BitVec.ofInt 32 x.toInt := by
    unfold immK32
    rw [← hvv, ← hlen, BitVec.truncate_eq_setWidth, Int64.toInt, ofInt32_toInt]
    rfl
  rw [imulImm32_instrEffect k aw od d r e hd, hB, get_low32] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA := hR.regs.1 r
  generalize s.data.regs.get64 r = A at hstep hA
  have hnext : s.pc.toBitVec + BitVec.ofNat 64 bs.length =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [toBitVec_add_ofNat, hpc, ← hlen]
  have post : ∀ (L isz : Nat) (rx : BitVec 8) (pn : BitVec 4) (op : BitVec 8),
      (op = 0x69#8 ∨ op = 0x6B#8) → isz ≤ 4 → 1 ≤ isz → L ≤ 3 →
      bs.length = L + isz →
      logbitp_bits 3 rx = false →
      regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)).toBitVec)
        rx 0#2) = r →
      regOfIdx (reg_index (_get_modr_m_reg (Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)).toBitVec)
        rx 2#2) = d →
      (if (op == 0x6B#8) = true then (1 : Int) else if ((4 : Int) == 2) = true then 2
        else 4) = (isz : Int) →
      ∀ {imm : BitVec 256}, (rme_size .Mode_64bit isz (s.pc.toBitVec + BitVec.ofNat 64 L) 1 ":X"
        false { mem_ptr? := false }).run σ = .ok imm σ →
      ∀ {z : Int}, (∀ σ', (binary_logext (8 *i (isz : Int))
        (BitVec.toNatInt (Sail.BitVec.truncate imm 32))).run σ' = .ok z σ') →
      BitVec.ofInt 32 z = BitVec.ofInt 32 x.toInt →
      (x86_fetch_decode_execute ()).run σ =
        (one_byte_opcode_execute .Mode_64bit (s.pc.toBitVec.setWidth 48)
          ((s.pc.toBitVec + BitVec.ofNat 64 L).setWidth 48) (pfOf op pn) rx op
          (Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)).toBitVec 0#8).run σ →
      ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧
        SameDom s s' := by
    intro L isz rx pn op hop hi4 hi1 hL3 hl hw hy hx hisz imm hread z hz hzv hfde
    obtain ⟨hmod, -, -⟩ := alu32_decode d r
    obtain ⟨p, a, zz, sg, cs, hexec⟩ := imul_rmi32_exec_run hm L isz hi4 hi1 (by omega)
      (fun j hj => hcan j (by omega)) pn hw hop hisz hmod hread hz
      (b := BitVec.ofInt 32 x.toInt)
      (by rw [show (8 *i (4 : Int)) = ash_left_int 4 3 from rfl, bits_loghead32, hzv]) hf
      (by rw [hy]; exact hA)
    rw [hx, ← hl, hnext] at hexec
    have hrun := hfde.trans hexec
    rw [← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a, ← bool_to_bits_getLsbD zz,
      ← bool_to_bits_getLsbD sg] at hrun
    obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (zz.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
    exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl rfl hC.1
  rcases hshape with ⟨hsh, hin⟩ | ⟨hsh, hin⟩
  · obtain ⟨L, rx, pn, hl, hL, hw, hy, hx, htl, hrun⟩ :=
      rr32_tail_fetch hm hrip hsh hbytes hcan (by decide)
        (by decide) (by decide) (by decide) (by decide)
    have hl1 : bs.length = L + 1 := by rw [hl]; simp [Enc.leBytes]
    have h0 := htl 0 (by simp [Enc.leBytes])
    rw [show BitVec.ofNat 64 0 = 0 from rfl,
      show s.pc.toBitVec + BitVec.ofNat 64 L + 0 = s.pc.toBitVec + BitVec.ofNat 64 L from
        BitVec.add_zero _] at h0
    exact post L 1 rx pn 0x6B#8 (.inr rfl) (by decide) (by decide) hL hl1 hw hy hx rfl
      (rme_size1_run hm hrip (hcan L (by omega))
        (fun j => ((Enc.leBytes x.toInt 1)[j]?.getD 0).toBitVec) h0 1 (by decide) _ _ _)
      (fun σ' => by rw [show (8 *i ((1 : Nat) : Int)) = ash_left_int ((1 : Nat) : Int) 3 from rfl];
                    exact logext8 _ σ')
      (by rw [rbAcc_leBytes, imm8_32 _ hin]) hrun
  · obtain ⟨L, rx, pn, hl, hL, hw, hy, hx, htl, hrun⟩ :=
      rr32_tail_fetch hm hrip hsh hbytes hcan (by decide)
        (by decide) (by decide) (by decide) (by decide)
    have hl4 : bs.length = L + 4 := by rw [hl]; simp [Enc.leBytes]
    have hci : ∀ j ≤ 3, Canonical (s.pc.toBitVec + BitVec.ofNat 64 L + BitVec.ofNat 64 j) :=
      fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcan (L + j) (by omega)
    exact post L 4 rx pn 0x69#8 (.inl rfl) (by decide) (by decide) hL hl4 hw hy hx rfl
      (rme_size4_run hm hrip hci (fun j => ((Enc.leBytes x.toInt 4)[j]?.getD 0).toBitVec)
        (fun j hj => htl j (by simp [Enc.leBytes]; omega)) 1 (by decide) _)
      (fun σ' => by rw [show (8 *i ((4 : Nat) : Int)) = ash_left_int ((4 : Nat) : Int) 3 from rfl];
                    exact logext32 _ σ')
      (by rw [rbAcc_leBytes, BitVec.ofInt_toInt]) hrun

end KrakenRefinement.Sim.Reg32
