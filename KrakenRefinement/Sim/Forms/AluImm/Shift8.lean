import KrakenRefinement.Sim.Forms.AluImm.Shift32
import KrakenRefinement.Sim.Forms.AluImm.AluRI8
import KrakenRefinement.Model.Forms.AluImm.Shift8

/-!
# Stage C2 (B2 `AluImm`): `shl`/`shr r8, imm8` (`ShiftI 8 shl`, `ShiftI 8 shr` of the plan)

* `ShlI8`, `ShrI8`: `shl`/`shr r8, imm8` for every low-byte register, any count expression;
  encodings `[REX] D0 /k` (count 1) and `[REX] C0 /k ib` (`enc_shift8_imm`; REX `40` for
  spl..dil, `41` for r8b..r15b, as `setccRex`).
* `rol r8, imm8` (`ShiftI 8 rol`) is not proved: for counts 9..31 the model's
  `rol_spec_8` shifts instead of rotating (FINDING in `doc/evidence/c2-aluImm.md`,
  `test/c2-aluImm/RolI8Finding.lean`).
* Both sides mask the count byte to 5 bits, so counts 8..31 occur at 8 bits. Per count class
  (0, 1, 2..7, 8..31) the model's spec result and Kraken's successor agree; for counts of at
  least 8 Kraken leaves CF, AF and OF undefined and so does the model (`cfAfOfMask`). Both replace
  the low byte of the register only.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Sim.AluImm

/-- `shl r8, imm8`. -/
def ShlI8 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W8 (.shl (.reg (.low d .W8)) (.imm8 e))

/-- `shr r8, imm8`. -/
def ShrI8 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W8 (.shr (.reg (.low d .W8)) (.imm8 e))

/-! ## Encoder side -/

/-- The encoder's bytes for `shiftOp k` on a low-byte register with an immediate count:
`[REX] D0 /k` when the count's value is 1 (under `imm := auto` or `short`), otherwise
`[REX] C0 /k ib`, the value in `[-128, 256)`. -/
theorem enc_shift8_imm {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {i : Instr} (k : Nat) (hk : k < 8) {d : Reg64} {e : ConstExpr} {bs : List UInt8}
    (hop : Enc.encodeAt L a h i =
      Enc.shiftOp k aw h (.reg (.low d .W8)) (.imm8 e) >>= Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
    (bs = setccRex d ++ [0xD0, Enc.modrm 3 k (Enc.regNum d)] ∧ v = 1) ∨
    (bs = setccRex d ++ [0xC0, Enc.modrm 3 k (Enc.regNum d)] ++ Enc.leBytes v 1 ∧
      Enc.inSU 8 v) := by
  have hk8 : ¬ 8 ≤ k := by omega
  simp only [Enc.encode, hop] at he
  by_cases h3 : Enc.regNum d < 4
  · rcases hc : h.imm <;>
      by_cases c2 : (@ConstExpr.interp! L e ⟨a, a + 2⟩).toInt = 1 <;>
      by_cases c3 : Enc.inSU 8 (@ConstExpr.interp! L e ⟨a, a + 3⟩).toInt <;>
      simp [Enc.shiftOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod, Enc.opsz,
        Enc.lits, Enc.byteOr, Enc.rex, hc, c2, c3, hk8, Enc.immChoice, Enc.imm8, Enc.firstFit,
        Enc.resolve, Enc.Piece.len, Enc.leBytes, show ¬ 8 ≤ Enc.regNum d by omega,
        show ¬ 4 ≤ Enc.regNum d by omega] at he ⊢
    all_goals
      obtain ⟨-, rfl⟩ := he
      simp [setccRex, c2, c3, show ¬ 8 ≤ Enc.regNum d by omega,
        show ¬ 4 ≤ Enc.regNum d by omega]
  · by_cases h8 : 8 ≤ Enc.regNum d
    · rcases hc : h.imm <;>
        by_cases c3 : (@ConstExpr.interp! L e ⟨a, a + 3⟩).toInt = 1 <;>
        by_cases c4 : Enc.inSU 8 (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt <;>
        simp [Enc.shiftOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod,
          Enc.opsz, Enc.lits, Enc.byteOr, Enc.rex, hc, c3, c4, h8, hk8, Enc.immChoice, Enc.imm8,
          Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.leBytes,
          show ¬ Enc.regNum d < 8 by omega] at he ⊢
      all_goals
        obtain ⟨-, rfl⟩ := he
        simp [setccRex, c3, c4, h8]
    · rcases hc : h.imm <;>
        by_cases c3 : (@ConstExpr.interp! L e ⟨a, a + 3⟩).toInt = 1 <;>
        by_cases c4 : Enc.inSU 8 (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt <;>
        simp [Enc.shiftOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod,
          Enc.opsz, Enc.lits, Enc.byteOr, Enc.rex, hc, c3, c4, h8, hk8, Enc.immChoice, Enc.imm8,
          Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.leBytes,
          show 4 ≤ Enc.regNum d by omega, show Enc.regNum d < 8 by omega] at he ⊢
      all_goals
        obtain ⟨-, rfl⟩ := he
        simp [setccRex, c3, c4, h8, show 4 ≤ Enc.regNum d by omega]

/-! ## The common start: bytes, decode, count -/

theorem shift8_imm_start [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {k : Nat}
    {aw : Width} {d : Reg64} {e : ConstExpr} {op : Operation .W8} (kd : Nat)
    (hkd : kd = 4 ∨ kd = 5)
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
        (∀ σ', (shiftSpec kd 1 ((A.setWidth 8).setWidth 64) c6 f).run σ' =
          .ok (res, out, undef) σ') →
        (x86_fetch_decode_execute ()).run σ =
          (do write_user_rflags out undef
              write_rgfi_size (bits_of_int 8 4) idx (mergeLow8 A (res.setWidth 8)) rex
              write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
            σ := by
  have hshape := enc_shift8_imm (h := hints k) (aw := aw) kd (by omega) (hop _ _ _) hbs
  simp only at hshape
  generalize hvv : (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = x at hshape
  have hx : (ShiftCountExpr.imm8 e).interpMasked s.data
      ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W8 =
      (x.toBitVec.setWidth 8).toNat &&& 31 := by
    rw [← hvv, ← hlen]
    rfl
  have hkd' : kd = 0 ∨ kd = 4 ∨ kd = 5 := .inr hkd
  obtain ⟨hmod, hreg, -⟩ := ri8_decode kd hkd' d
  rcases hshape with ⟨hsh, hv⟩ | ⟨hsh, hv⟩
  · obtain ⟨L, rx, pn, hl, hL, hi, hy, -, hrun⟩ := ri8_fetch (tl := []) hm hrip hkd'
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
      have := shift8_one_exec_run hm L (by omega) (fun j hj => hcan j (by omega)) pn hmod
        kd hkd hreg hf hi (by rw [hy]; exact hA) hspec
      exact this
  · obtain ⟨L, rx, pn, hl, hL, hi, hy, htl, hrun⟩ := ri8_fetch hm hrip hkd' hsh hbytes hcan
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
      have := shift8_ib_exec_run hm hrip L (by omega) (fun j hj => hcan j (by omega)) pn hmod
        kd hkd hreg h0' hf hi (by rw [hy]; exact hA) hspec
      exact this

/-! ## Kraken's effect at 8 bits, per count class -/

section Kraken
variable [Host] (k : Nat) (aw : Width) (d : Reg64) (c : ShiftCountExpr) (dat : MachineData)
  (P : MachineState → Prop) {n : Nat}
  (hn : c.interpMasked dat ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
    .W8 = n)

/-- Kraken's successor of instruction `k` replacing the low byte of `d` by `v`, status `st`. -/
abbrev succK8 (st : StatusFlags) (v : BitVec 8) : MachineState :=
  ⟨{ dat with status := st, regs := dat.regs.set64 d ((dat.regs.get64 d).replaceLow v) },
    Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩

include hn in
theorem shl8_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W8 (.shl (.reg (.low d .W8)) c)) dat).All P ↔
    P (succK8 k d dat dat.status (dat.regs.get (.low d .W8))) := by
  subst h0
  shift_eff32
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem shl8_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W8 (.shl (.reg (.low d .W8)) c)) dat).All P ↔
    ∀ af : Bool, P (succK8 k d dat (.from_result (dat.regs.get (.low d .W8) <<< 1)
      { cf := (dat.regs.get (.low d .W8)).msb, af,
        of := (dat.regs.get (.low d .W8) <<< 1).msb != (dat.regs.get (.low d .W8)).msb })
      (dat.regs.get (.low d .W8) <<< 1)) := by
  subst h1
  shift_eff32
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte, show 1 < Width.W8.bits by decide, Nat.sub_self, BitVec.shiftLeft_zero]
  exact Iff.rfl

include hn in
theorem shl8_eff_mid (h2 : 2 ≤ n) (h8 : n < 8) :
    (instrEffect k (.regular aw .W8 (.shl (.reg (.low d .W8)) c)) dat).All P ↔
    ∀ af o : Bool, P (succK8 k d dat (.from_result (dat.regs.get (.low d .W8) <<< n)
      { cf := (dat.regs.get (.low d .W8) <<< (n - 1)).msb, af, of := o })
      (dat.regs.get (.low d .W8) <<< n)) := by
  shift_eff32
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    show n < Width.W8.bits from h8, Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem shl8_eff_big (h8 : 8 ≤ n) :
    (instrEffect k (.regular aw .W8 (.shl (.reg (.low d .W8)) c)) dat).All P ↔
    ∀ af cf o : Bool, P (succK8 k d dat (.from_result (dat.regs.get (.low d .W8) <<< n)
      { cf, af, of := o }) (dat.regs.get (.low d .W8) <<< n)) := by
  shift_eff32
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    show ¬ n < Width.W8.bits from Nat.not_lt.2 h8, Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem shr8_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W8 (.shr (.reg (.low d .W8)) c)) dat).All P ↔
    P (succK8 k d dat dat.status (dat.regs.get (.low d .W8))) := by
  subst h0
  shift_eff32
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem shr8_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W8 (.shr (.reg (.low d .W8)) c)) dat).All P ↔
    ∀ af : Bool, P (succK8 k d dat (.from_result (dat.regs.get (.low d .W8) >>> 1)
      { cf := (dat.regs.get (.low d .W8)).getLsbD 0, af,
        of := (dat.regs.get (.low d .W8)).msb })
      (dat.regs.get (.low d .W8) >>> 1)) := by
  subst h1
  shift_eff32
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte, show 1 < Width.W8.bits by decide, Nat.sub_self]
  exact Iff.rfl

include hn in
theorem shr8_eff_mid (h2 : 2 ≤ n) (h8 : n < 8) :
    (instrEffect k (.regular aw .W8 (.shr (.reg (.low d .W8)) c)) dat).All P ↔
    ∀ af o : Bool, P (succK8 k d dat (.from_result (dat.regs.get (.low d .W8) >>> n)
      { cf := (dat.regs.get (.low d .W8)).getLsbD (n - 1), af, of := o })
      (dat.regs.get (.low d .W8) >>> n)) := by
  shift_eff32
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    show n < Width.W8.bits from h8, Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem shr8_eff_big (h8 : 8 ≤ n) :
    (instrEffect k (.regular aw .W8 (.shr (.reg (.low d .W8)) c)) dat).All P ↔
    ∀ af cf o : Bool, P (succK8 k d dat (.from_result (dat.regs.get (.low d .W8) >>> n)
      { cf, af, of := o }) (dat.regs.get (.low d .W8) >>> n)) := by
  shift_eff32
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    show ¬ n < Width.W8.bits from Nat.not_lt.2 h8, Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

end Kraken

/-! ## The simulation -/

/-- Bits of the model's `out`/`undef` values in a `WurBits` hypothesis (8-bit flags). -/
local macro "wur_simp8" " at " h:ident : tactic => `(tactic| (
  rw [wurBits_iff] at $h:ident
  simp (disch := decide) only [shiftFlags8, pzsFlags8, ofMask, afOfMask, afMask, cfAfOfMask,
    Mk_rflagsbits,
    _update_rflagsbits_cf, _update_rflagsbits_pf, _update_rflagsbits_af, _update_rflagsbits_zf,
    _update_rflagsbits_sf, _update_rflagsbits_of, getLsbD_update_bit_ne, getLsbD_update_bit_same,
    getLsbD_bool_to_bits, BitVec.getLsbD_zero, show (1#1).getLsbD 0 = true from rfl,
    Bool.true_eq_false, false_implies, forall_const, true_and, and_true] at $h:ident))

theorem shiftLeft_pred_msb8 (a : BitVec 8) {n : Nat} (h1 : 1 ≤ n) (h8 : n < 8) :
    (a <<< (n - 1)).msb = a.getLsbD (8 - n) := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
  simp only [show 8 - 1 - (n - 1) = 8 - n by omega]
  simp; omega

theorem mergeLow8_setWidth (A : BitVec 64) (x : BitVec 8) :
    mergeLow8 A ((x.setWidth 64).setWidth 8) = A.replaceLow x := by
  rw [setWidth_setWidth_8, mergeLow8_eq]

section Core
variable [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width}
  {s : MachineState} {σ : XState} {Q : MachineState → Prop} {d : Reg64} {c : ShiftCountExpr}
  {c6 : BitVec 6} {f : BitVec 32} {idx : BitVec 4} {rex : BitVec 8} {pc : BitVec 64}

/-- The model run for 8-bit shift `kd` ends in `write_user_rflags`, the register write with the
low byte replaced and `write_iptr`. -/
abbrev ShiftPre8 (kd : Nat) (s : MachineState) (σ : XState) (d : Reg64) (c6 : BitVec 6)
    (f : BitVec 32) (idx : BitVec 4) (rex : BitVec 8) (pc : BitVec 64) : Prop :=
  ∀ {res : BitVec 64} {out undef : BitVec 32},
    (∀ σ', (shiftSpec kd 1 ((s.data.regs.get (.low d .W8)).setWidth 64) c6 f).run σ' =
      .ok (res, out, undef) σ') →
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) idx (mergeLow8 (s.data.regs.get64 d) (res.setWidth 8))
            rex
          write_iptr .Mode_64bit (pc.setWidth 48)).run σ

theorem shl8_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W8 = c6.toNat)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPre8 4 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W8 (.shl (.reg (.low d .W8)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ (2 ≤ c6.toNat ∧ c6.toNat < 8) ∨
    8 ≤ c6.toNat) with h0 | h1 | ⟨h2, h8⟩ | h8
  · obtain ⟨hQ, hC⟩ := (shl8_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shl8_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp8 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
    rw [mergeLow8_setWidth]
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shl8_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp8 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shl8_eff_one k aw d c s.data _ hc6 h1).1 hstep af
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow8_setWidth]
    · simp only [status_from_result8, bne_comm]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (shl8_spec_mid _ c6 h2 h8 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp8 at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shl8_eff_mid k aw d c s.data _ hc6 h2 h8).1 hstep af o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow8_setWidth]
    · simp only [status_from_result8, shiftLeft_pred_msb8 _ (by omega : 1 ≤ c6.toNat) h8]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (shl8_spec_big _ c6 h8 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp8 at hW
    obtain ⟨rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shl8_eff_big k aw d c s.data _ hc6 h8).1 hstep af cf o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow8_setWidth]
    · simp only [status_from_result8]

theorem shr8_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W8 = c6.toNat)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPre8 5 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W8 (.shr (.reg (.low d .W8)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ (2 ≤ c6.toNat ∧ c6.toNat < 8) ∨
    8 ≤ c6.toNat) with h0 | h1 | ⟨h2, h8⟩ | h8
  · obtain ⟨hQ, hC⟩ := (shr8_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shr8_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp8 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
    rw [mergeLow8_setWidth]
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shr8_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp8 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shr8_eff_one k aw d c s.data _ hc6 h1).1 hstep af
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow8_setWidth]
    · simp only [status_from_result8]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (shr8_spec_mid _ c6 h2 h8 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp8 at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shr8_eff_mid k aw d c s.data _ hc6 h2 h8).1 hstep af o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow8_setWidth]
    · simp only [status_from_result8]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (shr8_spec_big _ c6 h8 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp8 at hW
    obtain ⟨rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shr8_eff_big k aw d c s.data _ hc6 h8).1 hstep af cf o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow8_setWidth]
    · simp only [status_from_result8]

end Core

theorem instrSim_shlI8 : InstrSimFor Enc.enc ShlI8 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shift8_imm_start (aw := aw) (d := d) (e := e) 4
    (.inl rfl) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d) hf
  rw [← get_low8] at hpre
  exact shl8_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

theorem instrSim_shrI8 : InstrSimFor Enc.enc ShrI8 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shift8_imm_start (aw := aw) (d := d) (e := e) 5
    (.inr rfl) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d) hf
  rw [← get_low8] at hpre
  exact shr8_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

end KrakenRefinement.Sim.AluImm
