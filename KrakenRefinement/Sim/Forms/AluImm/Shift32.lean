import KrakenRefinement.Sim.Forms.AluImm.Shift64
import KrakenRefinement.Sim.Forms.AluImm.AluRI32
import KrakenRefinement.Model.Forms.AluImm.Shift32

/-!
# Stage C2 (B2 `AluImm`): `rol`/`shl`/`shr r32, imm8` (`ShiftI 32` of the plan)

* `RolI32`, `ShlI32`, `ShrI32`: `op r32, imm8`, any register, any count expression; encodings
  `[REX.B] D1 /k` (count 1) and `[REX.B] C1 /k ib` (`enc_shift32_imm`).
* Kraken masks the count byte to 5 bits (`interpMasked` at `.W32`); so does the model without
  REX.W (`count_mask31`). Per count (0, 1, 2..31) the model's spec result (`ShiftSpec32`) and
  Kraken's successor agree; both write the zero-extended 32-bit result, also for count 0.
  Flags Kraken leaves undefined are the model's draws (`sim_wur_gpr`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Sim.AluImm

/-- `rol r32, imm8`. -/
def RolI32 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W32 (.rol (.reg (.low d .W32)) (.imm8 e))

/-- `shl r32, imm8`. -/
def ShlI32 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W32 (.shl (.reg (.low d .W32)) (.imm8 e))

/-- `shr r32, imm8`. -/
def ShrI32 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W32 (.shr (.reg (.low d .W32)) (.imm8 e))

/-! ## Encoder side -/

/-- The encoder's bytes for `shiftOp k` on a 32-bit register with an immediate count:
`[REX.B] D1 /k` when the count's value is 1 (under `imm := auto` or `short`), otherwise
`[REX.B] C1 /k ib`, the value in `[-128, 256)`. -/
theorem enc_shift32_imm {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {i : Instr} (k : Nat) (hk : k < 8) {d : Reg64} {e : ConstExpr} {bs : List UInt8}
    (hop : Enc.encodeAt L a h i =
      Enc.shiftOp k aw h (.reg (.low d .W32)) (.imm8 e) >>= Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    let v := (@ConstExpr.interp L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
    (bs = rex32 .rax d ++ [0xD1, Enc.modrm 3 k (Enc.regNum d)] ∧ v = 1) ∨
    (bs = rex32 .rax d ++ [0xC1, Enc.modrm 3 k (Enc.regNum d)] ++ Enc.leBytes v 1 ∧
      Enc.inSU 8 v) := by
  have hk8 : ¬ 8 ≤ k := by omega
  simp only [Enc.encode, hop] at he
  by_cases h8 : 8 ≤ Enc.regNum d
  · rcases hc : h.imm <;>
      by_cases c3 : (@ConstExpr.interp L e ⟨a, a + 3⟩).toInt = 1 <;>
      by_cases c4 : Enc.inSU 8 (@ConstExpr.interp L e ⟨a, a + 4⟩).toInt <;>
      simp [Enc.shiftOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod, Enc.opsz,
        Enc.lits, Enc.byteOr, hk8, Enc.rex, hc, h8, c3, c4, Enc.immChoice, Enc.imm8,
        Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.leBytes, rexOpt] at he ⊢
    all_goals
      obtain ⟨-, rfl⟩ := he
      simp [rexB, show Enc.regNum .rax = 0 from rfl, c3, c4]
  · rcases hc : h.imm <;>
      by_cases c2 : (@ConstExpr.interp L e ⟨a, a + 2⟩).toInt = 1 <;>
      by_cases c3 : Enc.inSU 8 (@ConstExpr.interp L e ⟨a, a + 3⟩).toInt <;>
      simp [Enc.shiftOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod, Enc.opsz,
        Enc.lits, Enc.byteOr, hk8, Enc.rex, hc, h8, c2, c3, Enc.immChoice, Enc.imm8,
        Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.leBytes, rexOpt] at he ⊢
    all_goals
      obtain ⟨-, rfl⟩ := he
      simp [show Enc.regNum .rax = 0 from rfl, c2, c3]

/-- Decode facts of the group-2 bytes on a 32-bit register for `rol` (0), `shl` (4) and
`shr` (5). -/
theorem sh32_decode (k : Nat) (hk : k = 0 ∨ k = 4 ∨ k = 5) (y : Reg64) :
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
  rcases hk with rfl | rfl | rfl <;> cases y <;> decide

section Fetch
variable [SailChoice] {σ : XState}

/-- The decode of `[REX] op ModRM tail` (no REX.W, ModRM `3 k y`, `k` = shl/shr): the step
reaches `one_byte_opcode_execute` after `L` bytes with some REX value `rx` and prefix count `pn`;
the `tail` bytes follow at `pc + L`. The group-2 twin of `ri32_fetch`. -/
theorem sh32_fetch (hm : UserMode64 σ) {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc)
    {k : Nat} (hk : k = 0 ∨ k = 4 ∨ k = 5) {y : Reg64} {opb : UInt8} {tl bs : List UInt8}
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
  obtain ⟨hmod, -, hno, hyes⟩ := sh32_decode k hk y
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

theorem count_and31 (y : BitVec 8) : ((y.setWidth 5).setWidth 6).toNat = y.toNat &&& 31 := by
  rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp; omega

/-! ## The common start: bytes, decode, count -/

theorem shift32_imm_start [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width}
    {d : Reg64} {e : ConstExpr} {op : Operation .W32} (kd : Nat) (hkd : kd = 0 ∨ kd = 4 ∨ kd = 5)
    (hop : ∀ L a h, Enc.encodeAt L a h (.regular aw .W32 op) =
      Enc.shiftOp kd aw h (.reg (.low d .W32)) (.imm8 e) >>= Enc.firstFit L a)
    {s : MachineState} {σ : XState} {bs : List UInt8}
    (hbs : Enc.enc.encode inferInstance (ctxAt Enc.enc hints k) (.regular aw .W32 op) = some bs)
    (hlen : bs.length = Host.layout.instrSize k)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j))
    (hm : UserMode64 σ) (hrip : σ.regs.get? .rip = some s.pc.toBitVec)
    {A : BitVec 64} (hA : gprGet? σ.regs d = some A) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) :
    ∃ c6 : BitVec 6, c6.toNat = (ShiftCountExpr.imm8 e).interpMasked s.data
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W32 ∧
      ∃ (idx : BitVec 4) (rex : BitVec 8), regOfIdx idx = d ∧
      ∀ {res : BitVec 64} {out undef : BitVec 32},
        (∀ σ', (shiftSpec kd 4 ((A.setWidth 32).setWidth 64) c6 f).run σ' =
          .ok (res, out, undef) σ') →
        (x86_fetch_decode_execute ()).run σ =
          (do write_user_rflags out undef
              write_rgfi_size (bits_of_int 8 4) idx ((res.setWidth 32).setWidth 64) rex
              write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
            σ := by
  have hshape := enc_shift32_imm (h := hints k) (aw := aw) kd (by omega) (hop _ _ _) hbs
  simp only at hshape
  generalize hvv : (@ConstExpr.interp _ e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = x at hshape
  have hx : (ShiftCountExpr.imm8 e).interpMasked s.data
      ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W32 =
      (x.toBitVec.setWidth 8).toNat &&& 31 := by
    rw [← hvv, ← hlen]
    rfl
  obtain ⟨hmod, hreg, -, -⟩ := sh32_decode kd hkd d
  rcases hshape with ⟨hsh, hv⟩ | ⟨hsh, hv⟩
  · obtain ⟨L, rx, pn, hl, hL, hw, hy, -, hrun⟩ := sh32_fetch (tl := []) hm hrip hkd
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
      exact shift32_one_exec_run L (by omega) (fun j hj => hcan j (by omega)) pn hw hmod kd hkd
        hreg hf (by rw [hy]; exact hA) hspec
  · obtain ⟨L, rx, pn, hl, hL, hw, hy, htl, hrun⟩ := sh32_fetch hm hrip hkd hsh hbytes hcan
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hl1 : bs.length = L + 1 := by rw [hl]; simp [Enc.leBytes]
    have hib : ((Enc.leBytes x.toInt 1)[0]?.getD 0).toBitVec = x.toBitVec.setWidth 8 := by
      rw [leBytes_one, Int64.toInt, ofInt8_toInt]
    have h0 := htl 0 (by simp [Enc.leBytes])
    rw [hib] at h0
    have h0' : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 L)]? = some (x.toBitVec.setWidth 8) := by
      simpa using h0
    refine ⟨(x.toBitVec.setWidth 8 |>.setWidth 5).setWidth 6, ?_, _, rx, hy, fun hspec => ?_⟩
    · rw [hx, count_and31]
    · rw [hrun, hl1]
      exact shift32_ib_exec_run hm hrip L (by omega) (fun j hj => hcan j (by omega)) pn hw hmod
        kd hkd hreg h0' hf (by rw [hy]; exact hA) hspec

/-! ## Kraken's effect at 32 bits, per count class -/

section Kraken
variable [Host] (k : Nat) (aw : Width) (d : Reg64) (c : ShiftCountExpr) (dat : MachineData)
  (P : MachineState → Prop) {n : Nat}
  (hn : c.interpMasked dat ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W32 = n)

/-- Kraken's successor of instruction `k` writing the 32-bit `v` (zero-extended) to `d` with
status `st`. -/
abbrev succK32 (st : StatusFlags) (v : BitVec 32) : MachineState :=
  ⟨{ dat with status := st, regs := dat.regs.set64 d (v.zeroExtend 64) },
    Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩

/-- The common unfolding of the 32-bit shift effects. -/
scoped macro "shift_eff32" : tactic => `(tactic| (
  set_option maxRecDepth 20000 in
  simp only [instrEffect, Instr.interp, Operation.interp, RegOrMem.interp, MachineData.set,
    apply_ite (Effects.All _), Effects.All]))

include hn in
theorem rol32_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W32 (.rol (.reg (.low d .W32)) c)) dat).All P ↔
    P (succK32 k d dat dat.status (dat.regs.get (.low d .W32))) := by
  subst h0
  shift_eff32
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rol32_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W32 (.rol (.reg (.low d .W32)) c)) dat).All P ↔
    P (succK32 k d dat ⟨((dat.regs.get (.low d .W32)).rotateLeft 1).getLsbD 0, dat.status.pf,
      dat.status.af, dat.status.zf, dat.status.sf,
      ((dat.regs.get (.low d .W32)).rotateLeft 1).msb != (dat.regs.get (.low d .W32)).msb⟩
      ((dat.regs.get (.low d .W32)).rotateLeft 1)) := by
  subst h1
  shift_eff32
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte]
  exact Iff.rfl

include hn in
theorem rol32_eff_ge2 (h2 : 2 ≤ n) :
    (instrEffect k (.regular aw .W32 (.rol (.reg (.low d .W32)) c)) dat).All P ↔
    ∀ o : Bool, P (succK32 k d dat ⟨((dat.regs.get (.low d .W32)).rotateLeft n).getLsbD 0,
      dat.status.pf, dat.status.af, dat.status.zf, dat.status.sf, o⟩
      ((dat.regs.get (.low d .W32)).rotateLeft n)) := by
  shift_eff32
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem shl32_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W32 (.shl (.reg (.low d .W32)) c)) dat).All P ↔
    P (succK32 k d dat dat.status (dat.regs.get (.low d .W32))) := by
  subst h0
  shift_eff32
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem shl32_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W32 (.shl (.reg (.low d .W32)) c)) dat).All P ↔
    ∀ af : Bool, P (succK32 k d dat (.from_result (dat.regs.get (.low d .W32) <<< 1)
      { cf := (dat.regs.get (.low d .W32)).msb, af,
        of := (dat.regs.get (.low d .W32) <<< 1).msb != (dat.regs.get (.low d .W32)).msb })
      (dat.regs.get (.low d .W32) <<< 1)) := by
  subst h1
  shift_eff32
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte, show 1 < Width.W32.bits by decide, Nat.sub_self, BitVec.shiftLeft_zero]
  exact Iff.rfl

include hn in
theorem shl32_eff_ge2 (h2 : 2 ≤ n) (h32 : n < 32) :
    (instrEffect k (.regular aw .W32 (.shl (.reg (.low d .W32)) c)) dat).All P ↔
    ∀ af o : Bool, P (succK32 k d dat (.from_result (dat.regs.get (.low d .W32) <<< n)
      { cf := (dat.regs.get (.low d .W32) <<< (n - 1)).msb, af, of := o })
      (dat.regs.get (.low d .W32) <<< n)) := by
  shift_eff32
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    show n < Width.W32.bits from h32, Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem shr32_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W32 (.shr (.reg (.low d .W32)) c)) dat).All P ↔
    P (succK32 k d dat dat.status (dat.regs.get (.low d .W32))) := by
  subst h0
  shift_eff32
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem shr32_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W32 (.shr (.reg (.low d .W32)) c)) dat).All P ↔
    ∀ af : Bool, P (succK32 k d dat (.from_result (dat.regs.get (.low d .W32) >>> 1)
      { cf := (dat.regs.get (.low d .W32)).getLsbD 0, af,
        of := (dat.regs.get (.low d .W32)).msb })
      (dat.regs.get (.low d .W32) >>> 1)) := by
  subst h1
  shift_eff32
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte, show 1 < Width.W32.bits by decide, Nat.sub_self]
  exact Iff.rfl

include hn in
theorem shr32_eff_ge2 (h2 : 2 ≤ n) (h32 : n < 32) :
    (instrEffect k (.regular aw .W32 (.shr (.reg (.low d .W32)) c)) dat).All P ↔
    ∀ af o : Bool, P (succK32 k d dat (.from_result (dat.regs.get (.low d .W32) >>> n)
      { cf := (dat.regs.get (.low d .W32)).getLsbD (n - 1), af, of := o })
      (dat.regs.get (.low d .W32) >>> n)) := by
  shift_eff32
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    show n < Width.W32.bits from h32, Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

end Kraken

/-! ## Per operation: the model's spec against Kraken's effect, per count class -/

/-- Bits of the model's `out`/`undef` values in a `WurBits` hypothesis (32-bit flags). -/
local macro "wur_simp32" " at " h:ident : tactic => `(tactic| (
  rw [wurBits_iff] at $h:ident
  simp (disch := decide) only [shiftFlags32, ofMask, afOfMask, afMask, Mk_rflagsbits,
    _update_rflagsbits_cf, _update_rflagsbits_pf, _update_rflagsbits_af, _update_rflagsbits_zf,
    _update_rflagsbits_sf, _update_rflagsbits_of, getLsbD_update_bit_ne, getLsbD_update_bit_same,
    getLsbD_bool_to_bits, BitVec.getLsbD_zero, show (1#1).getLsbD 0 = true from rfl,
    Bool.true_eq_false, false_implies, forall_const, true_and, and_true] at $h:ident))

theorem shiftLeft_pred_msb32 (a : BitVec 32) {n : Nat} (h1 : 1 ≤ n) (h32 : n < 32) :
    (a <<< (n - 1)).msb = a.getLsbD (32 - n) := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
  simp only [show 32 - 1 - (n - 1) = 32 - n by omega]
  simp; omega

section Core
variable [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width}
  {s : MachineState} {σ : XState} {Q : MachineState → Prop} {d : Reg64} {c : ShiftCountExpr}
  {c6 : BitVec 6} {f : BitVec 32} {idx : BitVec 4} {rex : BitVec 8} {pc : BitVec 64}

/-- The model run for 32-bit shift `kd` ends in `write_user_rflags`, the register write of the
zero-extended low half and `write_iptr`. -/
abbrev ShiftPre32 (kd : Nat) (s : MachineState) (σ : XState) (d : Reg64) (c6 : BitVec 6)
    (f : BitVec 32) (idx : BitVec 4) (rex : BitVec 8) (pc : BitVec 64) : Prop :=
  ∀ {res : BitVec 64} {out undef : BitVec 32},
    (∀ σ', (shiftSpec kd 4 ((s.data.regs.get (.low d .W32)).setWidth 64) c6 f).run σ' =
      .ok (res, out, undef) σ') →
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) idx ((res.setWidth 32).setWidth 64) rex
          write_iptr .Mode_64bit (pc.setWidth 48)).run σ

omit [Host] [SailChoice] in
theorem rotateLeft_one_lsb32 (a : BitVec 32) : (a.rotateLeft 1).getLsbD 0 = a.msb := by
  simp [BitVec.msb_eq_getLsbD_last]

theorem rol32_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W32 = c6.toNat) (h32 : c6.toNat < 32)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPre32 0 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W32 (.rol (.reg (.low d .W32)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain ⟨hQ, hC⟩ := (rol32_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (rol32_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
    simp only [setWidth_setWidth_32]
  · obtain ⟨hQ, hC⟩ := (rol32_eff_one k aw d c s.data _ hc6 h1).1 hstep
    obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (rol32_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [setWidth_setWidth_32]
    · simp only [hfp, hfa, hfz, hfs, rotateLeft_one_lsb32, bne_comm]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (rol32_spec_ge2 _ c6 h2 h32 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (rol32_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [setWidth_setWidth_32]
    · simp only [hfp, hfa, hfz, hfs]

theorem shl32_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W32 = c6.toNat) (h32 : c6.toNat < 32)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPre32 4 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W32 (.shl (.reg (.low d .W32)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain ⟨hQ, hC⟩ := (shl32_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shl32_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
    simp only [setWidth_setWidth_32]
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shl32_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shl32_eff_one k aw d c s.data _ hc6 h1).1 hstep af
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [setWidth_setWidth_32]
    · simp only [status_from_result32, bne_comm]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (shl32_spec_ge2 _ c6 h2 h32 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shl32_eff_ge2 k aw d c s.data _ hc6 h2 h32).1 hstep af o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [setWidth_setWidth_32]
    · simp only [status_from_result32, shiftLeft_pred_msb32 _ (by omega : 1 ≤ c6.toNat) h32]

theorem shr32_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W32 = c6.toNat) (h32 : c6.toNat < 32)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPre32 5 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W32 (.shr (.reg (.low d .W32)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain ⟨hQ, hC⟩ := (shr32_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shr32_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
    simp only [setWidth_setWidth_32]
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shr32_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shr32_eff_one k aw d c s.data _ hc6 h1).1 hstep af
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [setWidth_setWidth_32]
    · simp only [status_from_result32]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (shr32_spec_ge2 _ c6 h2 h32 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shr32_eff_ge2 k aw d c s.data _ hc6 h2 h32).1 hstep af o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [setWidth_setWidth_32]
    · simp only [status_from_result32]

end Core

/-! ## The three forms -/

theorem instrSim_rolI32 : InstrSimFor Enc.enc RolI32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shift32_imm_start (aw := aw) (d := d) (e := e) 0
    (by decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d) hf
  rw [← get_low32] at hpre
  have h32 : c6.toNat < 32 := by
    rw [hc6]; show _ &&& 31 < 32; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact rol32_sim hR hf hc6.symm h32 hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_shlI32 : InstrSimFor Enc.enc ShlI32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shift32_imm_start (aw := aw) (d := d) (e := e) 4
    (by decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d) hf
  rw [← get_low32] at hpre
  have h32 : c6.toNat < 32 := by
    rw [hc6]; show _ &&& 31 < 32; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact shl32_sim hR hf hc6.symm h32 hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_shrI32 : InstrSimFor Enc.enc ShrI32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shift32_imm_start (aw := aw) (d := d) (e := e) 5
    (by decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d) hf
  rw [← get_low32] at hpre
  have h32 : c6.toNat < 32 := by
    rw [hc6]; show _ &&& 31 < 32; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact shr32_sim hR hf hc6.symm h32 hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

end KrakenRefinement.Sim.AluImm
