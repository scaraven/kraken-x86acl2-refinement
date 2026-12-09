import KrakenRefinement.Sim.Forms.Rot816.Kraken
import KrakenRefinement.Sim.Forms.Shift2.Start
import KrakenRefinement.Model.Forms.Rot816.Spec

/-!
# Stage E7 (`S_rot816`): the encoder's bytes and the model's start (fetch, decode, count)

* `rot8_decode`, `rot8_fetch`: `ri8_decode`/`ri8_fetch` of stage C2 for every ModRM digit `k < 8`
  (those admit only 0, 4, 5): `[REX] op ModRM tail` on a low-byte register;
* `enc_shift16_imm`: the encoder's bytes for group 2 `/k` on a 16-bit register with an
  immediate count: `66 [REX] D1 /k` (count value 1) or `66 [REX] C1 /k ib`;
* `rot16_fetch`: the decode of `66 [REX] op ModRM tail` (prefix vector `pf66`);
* `rot8_imm_start`, `rot16_imm_start`: from the bytes at `pc` to the model's step, for a given
  spec outcome of `shiftSpecX kd 1` or `shiftSpecX kd 2`, with the count `c6` equal to Kraken's
  masked count. The register write is the size-8 write of the merged register.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Model.Rot816 KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.NopAlign
open KrakenRefinement.Sim.AluImm

namespace KrakenRefinement.Sim.Rot816

/-! ## 8 bits -/

/-- `ri8_decode` for every digit. -/
theorem rot8_decode (k : Nat) (hk : k < 8) (d : Reg64) :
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
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases d <;> decide

section Fetch
variable [SailChoice] {σ : XState}

/-- `ri8_fetch` for every digit. -/
theorem rot8_fetch (hm : UserMode64 σ) {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc)
    {k : Nat} (hk : k < 8) {d : Reg64} {opb : UInt8} {tl bs : List UInt8}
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
  obtain ⟨hmod, -, hlow, hmid, hhigh⟩ := rot8_decode k hk d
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

/-- The decode of `66 [REX] op ModRM tail` (no REX.W, ModRM `3 k y`): the step reaches
`one_byte_opcode_execute` after `L` bytes with prefix vector `pf66 op n` and REX value `rx`; the
`tail` bytes follow at `pc + L`. -/
theorem rot16_fetch (hm : UserMode64 σ) {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc)
    {k : Nat} (hk : k < 8) {y : Reg64} {opb : UInt8} {tl bs : List UInt8}
    (hbs : bs = 0x66 :: (rex32 .rax y ++ [opb, Enc.modrm 3 k (Enc.regNum y)] ++ tl))
    (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? =
      some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j))
    (hcode : get_one_byte_prefix_array_code opb.toBitVec = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt opb.toBitVec) (-4)) 4 == 4#4) = false)
    (hvex : (opb.toBitVec == 0xC5#8 || opb.toBitVec == 0xC4#8) = false)
    (hevex : (opb.toBitVec == 0x62#8) = false)
    (hmp : one_byte_opcode_modr_m_p .Mode_64bit opb.toBitVec = true) :
    ∃ (L : Nat) (rx : BitVec 8) (n : BitVec 4), bs.length = L + tl.length ∧ L ≤ 4 ∧
      logbitp_bits 3 rx = false ∧
      regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 k (Enc.regNum y)).toBitVec) rx 0#2) = y ∧
      (∀ j < tl.length, σ.mem[memKey (pc + BitVec.ofNat 64 L + BitVec.ofNat 64 j)]? =
        some ((tl[j]?.getD 0).toBitVec)) ∧
      (x86_fetch_decode_execute ()).run σ =
        (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 L).setWidth 48) (pf66 opb.toBitVec n) rx opb.toBitVec
          (Enc.modrm 3 k (Enc.regNum y)).toBitVec 0#8).run σ := by
  obtain ⟨hmod, -, hno, hyes⟩ := rm32_decode k hk y
  have hns : x86_decode_sib_p (Enc.modrm 3 k (Enc.regNum y)).toBitVec false = false := by
    simp [x86_decode_sib_p, hmod]
  have hb' := bytes_getD hb
  rcases rex32_cases .rax y with hx | hx
  · have hy := hno hx
    rw [hx, List.nil_append] at hbs
    subst hbs
    refine ⟨3, 0#8, 1#4, by simp; omega, by omega, by decide, hy, fun j hj => ?_, ?_⟩
    · have := hb' (3 + j) (by simp; omega)
      rw [← add_ofNat_add_ofNat, show 3 + j = j + 3 by omega] at this
      simpa [List.getElem?_append_right] using this
    · have hpre := NopAlign.pre1_run hm hrip (fun j hj => hc j (by simp; omega))
        (by simpa using hb 0 (by simp)) (by simpa using hb 1 (by simp)) hcode hnrex
      exact fde_pre_modrm_run hm hrip 1 (by omega) (fun j hj => hc j (by simp; omega)) hpre
        (pf66_num _ _) (pf66_nxt _ _) (pf66_adr _ _) hvex hevex hmp
        (by simpa using hb 2 (by simp)) hns
  · obtain ⟨h1, h2, hw, hy⟩ := hyes hx
    rw [hx] at hbs
    subst hbs
    refine ⟨4, _, 2#4, by simp; omega, by omega, hw, hy, fun j hj => ?_, ?_⟩
    · have := hb' (4 + j) (by simp; omega)
      rw [← add_ofNat_add_ofNat, show 4 + j = j + 4 by omega] at this
      simpa [List.getElem?_append_right] using this
    · have hpre := pre_66_rex_run hm hrip (fun j hj => hc j (by simp; omega))
        (by simpa using hb 0 (by simp)) (by simpa using hb 1 (by simp))
        (by simpa using hb 2 (by simp)) h1 h2 hcode hnrex
      exact fde_pre_modrm_run hm hrip 2 (by omega) (fun j hj => hc j (by simp; omega)) hpre
        (pf66_num _ _) (pf66_nxt _ _) (pf66_adr _ _) hvex hevex hmp
        (by simpa using hb 3 (by simp)) hns

end Fetch

/-! ## 16 bits: the encoder -/

/-- The encoder's bytes for `shiftOp k` on a 16-bit register with an immediate count:
`66 [REX] D1 /k` when the count's value is 1 (under `imm := auto` or `short`), otherwise
`66 [REX] C1 /k ib`, the value in `[-128, 256)`. -/
theorem enc_shift16_imm {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {i : Instr} (k : Nat) (hk : k < 8) {d : Reg64} {e : ConstExpr} {bs : List UInt8}
    (hop : Enc.encodeAt L a h i =
      Enc.shiftOp k aw h (.reg (.low d .W16)) (.imm8 e) >>= Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
    (bs = 0x66 :: (rex32 .rax d ++ [0xD1, Enc.modrm 3 k (Enc.regNum d)]) ∧ v = 1) ∨
    (bs = 0x66 :: (rex32 .rax d ++ [0xC1, Enc.modrm 3 k (Enc.regNum d)] ++ Enc.leBytes v 1) ∧
      Enc.inSU 8 v) := by
  have hk8 : ¬ 8 ≤ k := by omega
  simp only [Enc.encode, hop] at he
  by_cases h8 : 8 ≤ Enc.regNum d
  · rcases hc : h.imm <;>
      by_cases c3 : (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt = 1 <;>
      by_cases c4 : Enc.inSU 8 (@ConstExpr.interp! L e ⟨a, a + 5⟩).toInt <;>
      simp [Enc.shiftOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod, Enc.opsz,
        Enc.lits, Enc.byteOr, hk8, Enc.rex, hc, h8, c3, c4, Enc.immChoice, Enc.imm8,
        Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.leBytes, rexOpt] at he ⊢
    all_goals
      obtain ⟨-, rfl⟩ := he
      simp [rexB, show Enc.regNum .rax = 0 from rfl, c3, c4]
  · rcases hc : h.imm <;>
      by_cases c2 : (@ConstExpr.interp! L e ⟨a, a + 3⟩).toInt = 1 <;>
      by_cases c3 : Enc.inSU 8 (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt <;>
      simp [Enc.shiftOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod, Enc.opsz,
        Enc.lits, Enc.byteOr, hk8, Enc.rex, hc, h8, c2, c3, Enc.immChoice, Enc.imm8,
        Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.leBytes, rexOpt] at he ⊢
    all_goals
      obtain ⟨-, rfl⟩ := he
      simp [show Enc.regNum .rax = 0 from rfl, c2, c3]

/-! ## The starts -/

section Start
variable [Host] [SailChoice]

theorem rot8_imm_start {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width} {d : Reg64}
    {e : ConstExpr} {op : Operation .W8} (kd : Nat) (hkd : Digit kd)
    (hop : ∀ L a h, Enc.encodeAt L a h (.regular aw .W8 op) =
      Enc.shiftOp kd aw h (.reg (.low d .W8)) (.imm8 e) >>= Enc.firstFit L a)
    {s : MachineState} {σ : XState} {bs : List UInt8}
    (hbs : Enc.enc.encode inferInstance (ctxAt Enc.enc hints k) (.regular aw .W8 op) = some bs)
    (hlen : bs.length = Host.layout.instrSize k)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j))
    (hm : UserMode64 σ) (hrip : σ.regs.get? .rip = some s.pc.toBitVec)
    {A : BitVec 64} (hA : gprGet? σ.regs d = some A) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) :
    ∃ c6 : BitVec 6, c6.toNat = (ShiftCountExpr.imm8 e).interpMasked s.data
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W8 ∧
      ∃ (idx : BitVec 4) (rex : BitVec 8), regOfIdx idx = d ∧
      ∀ {res : BitVec 64} {out undef : BitVec 32},
        (∀ σ', (shiftSpecX kd 1 ((A.setWidth 8).setWidth 64) c6 f).run σ' =
          .ok (res, out, undef) σ') →
        (x86_fetch_decode_execute ()).run σ =
          (do write_user_rflags out undef
              write_rgfi_size (bits_of_int 8 4) idx (mergeLow8 A (res.setWidth 8)) rex
              write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
            σ := by
  have hkd8 : kd < 8 := by rcases hkd with h | h | h | h | h | h | h <;> omega
  have hshape := enc_shift8_imm (h := hints k) (aw := aw) kd hkd8 (hop _ _ _) hbs
  simp only at hshape
  generalize hvv : (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = x at hshape
  have hx : (ShiftCountExpr.imm8 e).interpMasked s.data
      ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W8 =
      (x.toBitVec.setWidth 8).toNat &&& 31 := by
    rw [← hvv, ← hlen]
    rfl
  obtain ⟨hmod, hreg, -⟩ := rot8_decode kd hkd8 d
  rcases hshape with ⟨hsh, hv⟩ | ⟨hsh, hv⟩
  · obtain ⟨L, rx, pn, hl, hL, hi, hy, -, hrun⟩ := rot8_fetch (tl := []) hm hrip hkd8
      (by simpa using hsh) hbytes hcan (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨1#6, ?_, _, rx, hy, fun hspec => ?_⟩
    · rw [hx]
      have : x.toBitVec = 1#64 := by
        have h1 := BitVec.ofInt_toInt (x := x.toBitVec)
        rw [show x.toBitVec.toInt = 1 from hv] at h1
        exact h1.symm
      rw [this]; rfl
    · simp only [List.length_nil, Nat.add_zero] at hl
      rw [hrun, hl]
      exact rot8_one_exec_run hm L (by omega) (fun j hj => hcan j (by omega)) pn hmod
        kd hkd hreg hf hi (by rw [hy]; exact hA) hspec
  · obtain ⟨L, rx, pn, hl, hL, hi, hy, htl, hrun⟩ := rot8_fetch hm hrip hkd8 hsh hbytes hcan
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hl1 : bs.length = L + 1 := by rw [hl]; simp [Enc.leBytes]
    have hib : ((Enc.leBytes x.toInt 1)[0]?.getD 0).toBitVec = x.toBitVec.setWidth 8 := by
      rw [leBytes_one, Int64.toInt, ofInt8_toInt]
    have h0 := htl 0 (by simp [Enc.leBytes])
    rw [hib] at h0
    have h0' : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 L)]? =
        some (x.toBitVec.setWidth 8) := by
      simpa using h0
    refine ⟨(x.toBitVec.setWidth 8 |>.setWidth 5).setWidth 6, ?_, _, rx, hy, fun hspec => ?_⟩
    · rw [hx, count_and31]
    · rw [hrun, hl1]
      exact rot8_ib_exec_run hm hrip L (by omega) (fun j hj => hcan j (by omega)) pn hmod
        kd hkd hreg h0' hf hi (by rw [hy]; exact hA) hspec

theorem rot16_imm_start {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width} {d : Reg64}
    {e : ConstExpr} {op : Operation .W16} (kd : Nat) (hkd : Digit kd)
    (hop : ∀ L a h, Enc.encodeAt L a h (.regular aw .W16 op) =
      Enc.shiftOp kd aw h (.reg (.low d .W16)) (.imm8 e) >>= Enc.firstFit L a)
    {s : MachineState} {σ : XState} {bs : List UInt8}
    (hbs : Enc.enc.encode inferInstance (ctxAt Enc.enc hints k) (.regular aw .W16 op) = some bs)
    (hlen : bs.length = Host.layout.instrSize k)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j))
    (hm : UserMode64 σ) (hrip : σ.regs.get? .rip = some s.pc.toBitVec)
    {A : BitVec 64} (hA : gprGet? σ.regs d = some A) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) :
    ∃ c6 : BitVec 6, c6.toNat = (ShiftCountExpr.imm8 e).interpMasked s.data
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W16 ∧
      ∃ (idx : BitVec 4) (rex : BitVec 8), regOfIdx idx = d ∧
      ∀ {res : BitVec 64} {out undef : BitVec 32},
        (∀ σ', (shiftSpecX kd 2 ((A.setWidth 16).setWidth 64) c6 f).run σ' =
          .ok (res, out, undef) σ') →
        (x86_fetch_decode_execute ()).run σ =
          (do write_user_rflags out undef
              write_rgfi_size (bits_of_int 8 4) idx (mergeLow16 A (res.setWidth 16)) rex
              write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
            σ := by
  have hkd8 : kd < 8 := by rcases hkd with h | h | h | h | h | h | h <;> omega
  have hshape := enc_shift16_imm (h := hints k) (aw := aw) kd hkd8 (hop _ _ _) hbs
  simp only at hshape
  generalize hvv : (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = x at hshape
  have hx : (ShiftCountExpr.imm8 e).interpMasked s.data
      ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W16 =
      (x.toBitVec.setWidth 8).toNat &&& 31 := by
    rw [← hvv, ← hlen]
    rfl
  obtain ⟨hmod, hreg, -, -⟩ := rm32_decode kd hkd8 d
  rcases hshape with ⟨hsh, hv⟩ | ⟨hsh, hv⟩
  · obtain ⟨L, rx, n, hl, hL, hw, hy, -, hrun⟩ := rot16_fetch (tl := []) hm hrip hkd8
      (by simpa using hsh) hbytes hcan (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨1#6, ?_, _, rx, hy, fun hspec => ?_⟩
    · rw [hx]
      have : x.toBitVec = 1#64 := by
        have h1 := BitVec.ofInt_toInt (x := x.toBitVec)
        rw [show x.toBitVec.toInt = 1 from hv] at h1
        exact h1.symm
      rw [this]; rfl
    · simp only [List.length_nil, Nat.add_zero] at hl
      rw [hrun, hl]
      exact rot16_one_exec_run hm L (by omega) (fun j hj => hcan j (by omega)) (pf66_lck _ _)
        (pf66_adr _ _) (pf66_seg _ _) (pf66_opr _ _) hw hmod kd hkd hreg hf
        (by rw [hy]; exact hA) hspec
  · obtain ⟨L, rx, n, hl, hL, hw, hy, htl, hrun⟩ := rot16_fetch hm hrip hkd8 hsh hbytes hcan
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hl1 : bs.length = L + 1 := by rw [hl]; simp [Enc.leBytes]
    have hib : ((Enc.leBytes x.toInt 1)[0]?.getD 0).toBitVec = x.toBitVec.setWidth 8 := by
      rw [leBytes_one, Int64.toInt, ofInt8_toInt]
    have h0 := htl 0 (by simp [Enc.leBytes])
    rw [hib] at h0
    have h0' : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 L)]? =
        some (x.toBitVec.setWidth 8) := by
      simpa using h0
    refine ⟨(x.toBitVec.setWidth 8 |>.setWidth 5).setWidth 6, ?_, _, rx, hy, fun hspec => ?_⟩
    · rw [hx, count_and31]
    · rw [hrun, hl1]
      exact rot16_ib_exec_run hm hrip L (by omega) (fun j hj => hcan j (by omega))
        (pf66_lck _ _) (pf66_adr _ _) (pf66_seg _ _) (pf66_opr _ _) hw hmod kd hkd hreg h0' hf
        (by rw [hy]; exact hA) hspec

end Start

end KrakenRefinement.Sim.Rot816
