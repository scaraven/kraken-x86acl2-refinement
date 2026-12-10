import KrakenRefinement.Sim.Forms.T4.Shxd16
import KrakenRefinement.Sim.Forms.Shift2.Start
import KrakenRefinement.Sim.Forms.NarrowImul.Decode

/-!
# Stage T4 (round 3): the encoder's bytes and the model's start of `shld`/`shrd r16, r16`

* `enc_shxd16_imm`, `enc_shxd16_cl`: `66 [REX] 0F A4|AC /r ib` and `66 [REX] 0F A5|AD /r`, the
  source in ModRM `reg` (`rex32`: the REX byte the 32-bit forms use, as `opsz .W16` adds only the
  `66` prefix);
* `shxd16_decode`: fetch and decode to `two_byte_opcode_execute` (`NarrowImul.decode_66_0f`) with
  the register numbers named;
* `shxd16_imm_start`, `shxd16_cl_start`: from the bytes to the model's run for every spec result
  (`Model.T4.shxd16_ib_exec_run`, `shxd16_cl_exec_run`), with the count `c6` equal to Kraken's
  masked count.
-/

open Kraken (Labels)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Model.Rot816 KrakenRefinement.Model.T4 KrakenRefinement.Model.NopAlign
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.Shift2 KrakenRefinement.Sim.NarrowMem
open KrakenRefinement.Sim.NarrowImul

namespace KrakenRefinement.Sim.T4

theorem enc_shxd16_cl {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    (l : Bool) {d r : Reg64} {bs : List UInt8}
    (he : Enc.encode L a n h
      (.regular aw .W16 (shxdOperation l (.reg (.low d .W16)) (.low r .W16) .cl)) = some bs) :
    bs = [0x66] ++ rex32 r d ++ [0x0F, shxdImm l + 1, Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)] := by
  have e1 : ∀ x : Reg64, @decide (8 ≤ Enc.regNum x) (Nat.decLe 8 (Enc.regCode (Reg.low x .W16)).num)
      = decide (8 ≤ Enc.regNum x) := fun _ => rfl
  cases l <;>
  · simp only [shxdOperation, Bool.false_eq_true, ↓reduceIte, Enc.encode, Enc.encodeAt,
      Enc.operationForms, Enc.shxdOp, Enc.withModRM, Enc.regCode, Enc.regMod, Enc.rmMod,
      Enc.opsz, Enc.lits] at he
    simp only [reduceCtorEq, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Bool.false_or,
      rexOpt_eq, e1] at he
    rcases rex32_cases r d with hx | hx <;>
    · simp only [rex32] at hx
      simp only [hx] at he ⊢
      simp [Enc.firstFit, Enc.resolve, Enc.Piece.len] at he
      rw [← he.2]; rfl

theorem enc_shxd16_imm {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    (l : Bool) {d r : Reg64} {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h
      (.regular aw .W16 (shxdOperation l (.reg (.low d .W16)) (.low r .W16) (.imm8 e))) =
        some bs) :
    bs = [0x66] ++ rex32 r d ++ [0x0F, shxdImm l, Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)] ++
      Enc.leBytes (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt 1 := by
  have e1 : ∀ x : Reg64, @decide (8 ≤ Enc.regNum x) (Nat.decLe 8 (Enc.regCode (Reg.low x .W16)).num)
      = decide (8 ≤ Enc.regNum x) := fun _ => rfl
  cases l <;>
  · simp only [shxdOperation, Bool.false_eq_true, ↓reduceIte, Enc.encode, Enc.encodeAt,
      Enc.operationForms, Enc.shxdOp, Enc.withModRM, Enc.regCode, Enc.regMod, Enc.rmMod,
      Enc.opsz, Enc.lits] at he
    simp only [reduceCtorEq, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Bool.false_or,
      rexOpt_eq, e1] at he
    rcases rex32_cases r d with hx | hx <;>
    · simp only [rex32] at hx
      simp only [hx] at he ⊢
      simp [Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.imm8] at he
      by_cases c5 : Enc.inSU 8 (@ConstExpr.interp! L e ⟨a, a + 5⟩).toInt <;>
      by_cases c6 : Enc.inSU 8 (@ConstExpr.interp! L e ⟨a, a + 6⟩).toInt <;>
      simp [c5, c6] at he <;>
      obtain ⟨-, rfl⟩ := he <;>
      simp [Enc.leBytes, shxdImm, show Int64.ofNat 5 = 5 from rfl,
        show Int64.ofNat 6 = 6 from rfl]

/-- The opcode byte of `shld` (`l`) / `shrd` with an imm8 (`imm`) or `cl` count. -/
def shxdByte (l imm : Bool) : UInt8 := if imm then shxdImm l else shxdImm l + 1

theorem shxdByte_bv (l imm : Bool) : (shxdByte l imm).toBitVec = shxdOpc l imm := by
  cases l <;> cases imm <;> rfl

theorem shxd_66_facts (l imm : Bool) (n : BitVec 4) :
    two_byte_opcode_modr_m_p .Mode_64bit
      (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit (shxdByte l imm).toBitVec
        (pf66 0x0F#8 n)) (shxdByte l imm).toBitVec = true := by
  revert n; cases l <;> cases imm <;> decide

section Start
variable [SailChoice]

/-- Fetch and decode of `66 [REX] 0F op ModRM(3, r, d) T`, up to `two_byte_opcode_execute`. -/
theorem shxd16_decode {σ : XState} (hm : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (l imm : Bool) (d r : Reg64) {T bs : List UInt8}
    (hbs : bs = [0x66] ++ rex32 r d ++
      [0x0F, shxdByte l imm, Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)] ++ T)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) :
    ∃ (pf : BitVec 52) (mp rex : BitVec 8), _get_prefixes_lck pf = 0 ∧ _get_prefixes_adr pf = 0 ∧
      _get_prefixes_seg pf = 0 ∧ _get_prefixes_opr pf = 0x66#8 ∧ logbitp_bits 3 rex = false ∧
      _get_modr_m_mod (Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)).toBitVec = 3#2 ∧
      regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)).toBitVec)
        rex 0#2) = d ∧
      regOfIdx (reg_index (_get_modr_m_reg (Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)).toBitVec)
        rex 2#2) = r ∧
      (x86_fetch_decode_execute ()).run σ =
        (two_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 ((rex32 r d).length + 4)).setWidth 48) pf mp rex
          (shxdOpc l imm) (Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)).toBitVec 0#8).run σ := by
  obtain ⟨hmod, hno, hyes⟩ := alu32_decode r d
  have hpre : ∀ j (hj : j < ([0x66] ++ rex32 r d ++
      [0x0F, shxdByte l imm, Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)]).length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (([0x66] ++ rex32 r d ++
        [0x0F, shxdByte l imm, Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)])[j]).toBitVec := by
    intro j hj
    have hj' : j < bs.length := by subst hbs; simp only [List.length_append] at hj ⊢; omega
    rw [hbytes j hj']
    congr 2
    subst hbs
    exact List.getElem_append_left hj
  have hcpre : ∀ j ≤ ([0x66] ++ rex32 r d ++
      [0x0F, shxdByte l imm, Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)]).length,
      Canonical (pc + BitVec.ofNat 64 j) := by
    intro j hj
    exact hcan j (by subst hbs; simp only [List.length_append] at hj ⊢; omega)
  have hlen : ([0x66] ++ rex32 r d ++
      [0x0F, shxdByte l imm, Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)]).length =
      (rex32 r d).length + 4 := by simp
  rcases rex32_cases r d with hrx | hrx
  · obtain ⟨hy, hx'⟩ := hno hrx
    obtain ⟨pf, mp, hlck, hadr, hseg, hopr, hfde⟩ := decode_66_0f hm hrip (.inl hrx) rfl hpre
      hcpre hmod (shxd_66_facts l imm) (by cases l <;> cases imm <;> decide)
    rw [hlen, shxdByte_bv, hrx] at hfde
    exact ⟨pf, mp, 0#8, hlck, hadr, hseg, hopr, by decide, hmod, hy, hx', by rw [hrx]; exact hfde⟩
  · obtain ⟨hr1, hr2, hw, hy, hx'⟩ := hyes hrx
    obtain ⟨pf, mp, hlck, hadr, hseg, hopr, hfde⟩ := decode_66_0f hm hrip
      (.inr ⟨_, hrx, hr1, hr2⟩) rfl hpre hcpre hmod (shxd_66_facts l imm)
      (by cases l <;> cases imm <;> decide)
    rw [hlen, shxdByte_bv, hrx] at hfde
    exact ⟨pf, mp, _, hlck, hadr, hseg, hopr, hw, hmod, hy, hx', by rw [hrx]; exact hfde⟩

end Start

section Start2
variable [Host] [SailChoice]

theorem shxd16_imm_start (l : Bool) {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width}
    {d r : Reg64} {e : ConstExpr} {s : MachineState} {σ : XState} {bs : List UInt8}
    (hbs : Enc.enc.encode inferInstance (ctxAt Enc.enc hints k)
      (.regular aw .W16 (shxdOperation l (.reg (.low d .W16)) (.low r .W16) (.imm8 e))) = some bs)
    (hlen : bs.length = Host.layout.instrSize k)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j))
    (hm : UserMode64 σ) (hrip : σ.regs.get? .rip = some s.pc.toBitVec)
    {A B : BitVec 64} (hA : gprGet? σ.regs d = some A) (hB : gprGet? σ.regs r = some B)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) :
    ∃ c6 : BitVec 6, c6.toNat = (ShiftCountExpr.imm8 e).interpMasked s.data
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W16 ∧
      ∃ (idx : BitVec 4) (rex : BitVec 8), regOfIdx idx = d ∧
      ∀ {res : BitVec 64} {u : Bool} {out undef : BitVec 32},
        (∀ σ', (shxdSpec l 2 ((A.setWidth 16).setWidth 64) ((B.setWidth 16).setWidth 64) c6
          f).run σ' = .ok (res, u, out, undef) σ') →
        ∃ (cs0 : SailChoice.src.α) (v : BitVec 64), (u = false → v = res ∧ cs0 = σ.choiceState) ∧
        (x86_fetch_decode_execute ()).run σ =
          (do write_user_rflags out undef
              write_rgfi_size (bits_of_int 8 4) idx (mergeLow16 A (v.setWidth 16)) rex
              write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
            { σ with choiceState := cs0 } := by
  have hb := enc_shxd16_imm (L := inferInstance) (a := (ctxAt Enc.enc hints k).addr)
    (h := hints k) (aw := aw) l hbs
  generalize hvv : (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = x at hb
  have hx : (ShiftCountExpr.imm8 e).interpMasked s.data
      ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W16 =
      (x.toBitVec.setWidth 8).toNat &&& 31 := by
    rw [← hvv, ← hlen]
    rfl
  have hc6 : (((x.toBitVec.setWidth 8).setWidth 5).setWidth 6).toNat =
      (ShiftCountExpr.imm8 e).interpMasked s.data
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W16 := by
    rw [hx, count_and31]
  subst hb
  have hib : ((Enc.leBytes x.toInt 1)[0]?.getD 0).toBitVec = x.toBitVec.setWidth 8 := by
    rw [leBytes_one, Int64.toInt, ofInt8_toInt]
  obtain ⟨pf, mp, rex, hlck, hadr, hseg, hopr, hw, hmod, hy, hx', hfde⟩ :=
    shxd16_decode hm hrip l true d r (T := Enc.leBytes x.toInt 1) rfl hbytes hcan
  have hl : ([0x66] ++ rex32 r d ++ [0x0F, shxdImm l, Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)] ++
      Enc.leBytes x.toInt 1).length = (rex32 r d).length + 4 + 1 := by
    simp [Enc.leBytes]
  have h3 : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 ((rex32 r d).length + 4))]? =
      some (x.toBitVec.setWidth 8) := by
    rw [bytes_getD hbytes _ (by rw [hl]; omega), ← hib]
    congr 3
    rw [List.getElem?_append_right (by simp)]
    simp
  refine ⟨_, hc6, _, rex, hy, fun hspec => ?_⟩
  obtain ⟨cs0, v, hv, hrun⟩ := shxd16_ib_exec_run l hm hrip ((rex32 r d).length + 4)
    (by rcases rex32_cases r d with h | h <;> simp [h]) (fun j hj => hcan j (by rw [hl]; omega))
    hlck hadr hseg hopr hw h3 hmod hf (by rw [hy]; exact hA) (by rw [hx']; exact hB) hspec
  refine ⟨cs0, v, hv, ?_⟩
  rw [hfde, hrun, hl]

theorem shxd16_cl_start (l : Bool) {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width}
    {d r : Reg64} {s : MachineState} {σ : XState} {bs : List UInt8}
    (hbs : Enc.enc.encode inferInstance (ctxAt Enc.enc hints k)
      (.regular aw .W16 (shxdOperation l (.reg (.low d .W16)) (.low r .W16) .cl)) = some bs)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j))
    (hm : UserMode64 σ) (hrip : σ.regs.get? .rip = some s.pc.toBitVec)
    {A B : BitVec 64} (hA : gprGet? σ.regs d = some A) (hB : gprGet? σ.regs r = some B)
    (hcx : gprGet? σ.regs .rcx = some (s.data.regs.get64 .rcx)) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) :
    ∃ c6 : BitVec 6, c6.toNat = ShiftCountExpr.cl.interpMasked s.data
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W16 ∧
      ∃ (idx : BitVec 4) (rex : BitVec 8), regOfIdx idx = d ∧
      ∀ {res : BitVec 64} {u : Bool} {out undef : BitVec 32},
        (∀ σ', (shxdSpec l 2 ((A.setWidth 16).setWidth 64) ((B.setWidth 16).setWidth 64) c6
          f).run σ' = .ok (res, u, out, undef) σ') →
        ∃ (cs0 : SailChoice.src.α) (v : BitVec 64), (u = false → v = res ∧ cs0 = σ.choiceState) ∧
        (x86_fetch_decode_execute ()).run σ =
          (do write_user_rflags out undef
              write_rgfi_size (bits_of_int 8 4) idx (mergeLow16 A (v.setWidth 16)) rex
              write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
            { σ with choiceState := cs0 } := by
  have hb := enc_shxd16_cl (L := inferInstance) (a := (ctxAt Enc.enc hints k).addr)
    (h := hints k) (aw := aw) l hbs
  subst hb
  have hc6 : (((s.data.regs.get64 .rcx).setWidth 5).setWidth 6).toNat =
      ShiftCountExpr.cl.interpMasked s.data
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W16 := by
    rw [count_cl31]
    rfl
  obtain ⟨pf, mp, rex, hlck, hadr, hseg, hopr, hw, hmod, hy, hx', hfde⟩ :=
    shxd16_decode hm hrip l false d r (T := []) (by simp [shxdByte]) hbytes hcan
  have hl : ([0x66] ++ rex32 r d ++
      [0x0F, shxdImm l + 1, Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)]).length =
      (rex32 r d).length + 4 := by simp
  refine ⟨_, hc6, _, rex, hy, fun hspec => ?_⟩
  obtain ⟨cs0, v, hv, hrun⟩ := shxd16_cl_exec_run l hm ((rex32 r d).length + 4)
    (by rcases rex32_cases r d with h | h <;> simp [h]) (fun j hj => hcan j (by rw [hl]; omega))
    hlck hadr hseg hopr hw hmod hf (by rw [hy]; exact hA) (by rw [hx']; exact hB) hcx hspec
  refine ⟨cs0, v, hv, ?_⟩
  rw [hfde, hrun, hl]

end Start2

end KrakenRefinement.Sim.T4
