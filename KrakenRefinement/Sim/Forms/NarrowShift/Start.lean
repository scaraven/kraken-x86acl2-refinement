import KrakenRefinement.Sim.Forms.Rot816.Start
import KrakenRefinement.Model.Forms.NarrowShift.Grp2

/-!
# Stage S6 (`S_narrowShift`): the encoder's bytes and the model's start for the `cl` forms

* `enc_shift8_cl`, `enc_shift16_cl`: the encoder's bytes for group 2 `/k` by `cl` on a low-byte
  register (`[REX] D2 /k`) and on a 16-bit register (`66 [REX] D3 /k`), under every hint;
* `shift8_cl_start`, `shift16_cl_start`: from the bytes at `pc` to the model's step, for a given
  spec outcome of `shiftSpecX kd 1` or `shiftSpecX kd 2`, with the count `c6` (the low 5 bits of
  `rcx`) equal to Kraken's masked count. The immediate-count starts are stage E7's
  (`rot8_imm_start`, `rot16_imm_start`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Model.Rot816 KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Model.NarrowShift
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.Shift2 KrakenRefinement.Sim.Rot816

namespace KrakenRefinement.Sim.NarrowShift

/-- The encoder's bytes for `shiftOp k` by `cl` on a low-byte register: `[REX] D2 /k`. -/
theorem enc_shift8_cl {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {i : Instr} (k : Nat) (hk : k < 8) {d : Reg64} {bs : List UInt8}
    (hop : Enc.encodeAt L a h i =
      Enc.shiftOp k aw h (.reg (.low d .W8)) .cl >>= Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    bs = setccRex d ++ [0xD2, Enc.modrm 3 k (Enc.regNum d)] := by
  have hk8 : ¬ 8 ≤ k := by omega
  simp only [Enc.encode, hop] at he
  by_cases h3 : Enc.regNum d < 4
  · simp [Enc.shiftOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod, Enc.opsz,
      Enc.lits, Enc.byteOr, Enc.rex, hk8, Enc.firstFit, Enc.resolve, Enc.Piece.len,
      show ¬ 8 ≤ Enc.regNum d by omega, show ¬ 4 ≤ Enc.regNum d by omega] at he ⊢
    obtain ⟨-, rfl⟩ := he
    simp [setccRex, show ¬ 8 ≤ Enc.regNum d by omega, show ¬ 4 ≤ Enc.regNum d by omega]
  · by_cases h8 : 8 ≤ Enc.regNum d
    · simp [Enc.shiftOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod,
        Enc.opsz, Enc.lits, Enc.byteOr, Enc.rex, h8, hk8, Enc.firstFit, Enc.resolve,
        Enc.Piece.len, show ¬ Enc.regNum d < 8 by omega] at he ⊢
      obtain ⟨-, rfl⟩ := he
      simp [setccRex, h8]
    · simp [Enc.shiftOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod,
        Enc.opsz, Enc.lits, Enc.byteOr, Enc.rex, h8, hk8, Enc.firstFit, Enc.resolve,
        Enc.Piece.len, show 4 ≤ Enc.regNum d by omega, show Enc.regNum d < 8 by omega] at he ⊢
      obtain ⟨-, rfl⟩ := he
      simp [setccRex, h8, show 4 ≤ Enc.regNum d by omega]

/-- The encoder's bytes for `shiftOp k` by `cl` on a 16-bit register: `66 [REX] D3 /k`. -/
theorem enc_shift16_cl {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {i : Instr} (k : Nat) (hk : k < 8) {d : Reg64} {bs : List UInt8}
    (hop : Enc.encodeAt L a h i =
      Enc.shiftOp k aw h (.reg (.low d .W16)) .cl >>= Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    bs = 0x66 :: (rex32 .rax d ++ [0xD3, Enc.modrm 3 k (Enc.regNum d)]) := by
  have hk8 : ¬ 8 ≤ k := by omega
  simp only [Enc.encode, hop] at he
  by_cases h8 : 8 ≤ Enc.regNum d <;>
  · simp [Enc.shiftOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode, Enc.regMod, Enc.opsz,
      Enc.lits, Enc.byteOr, hk8, Enc.rex, h8, Enc.firstFit, Enc.resolve, Enc.Piece.len,
      rexOpt] at he ⊢
    obtain ⟨-, rfl⟩ := he
    simp [rexB, show Enc.regNum .rax = 0 from rfl]

section Start
variable [Host] [SailChoice]

theorem shift8_cl_start {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width} {d : Reg64}
    {op : Operation .W8} (kd : Nat) (hkd : Digit kd)
    (hop : ∀ L a h, Enc.encodeAt L a h (.regular aw .W8 op) =
      Enc.shiftOp kd aw h (.reg (.low d .W8)) .cl >>= Enc.firstFit L a)
    {s : MachineState} {σ : XState} {bs : List UInt8}
    (hbs : Enc.enc.encode inferInstance (ctxAt Enc.enc hints k) (.regular aw .W8 op) = some bs)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j))
    (hm : UserMode64 σ) (hrip : σ.regs.get? .rip = some s.pc.toBitVec)
    {A : BitVec 64} (hA : gprGet? σ.regs d = some A)
    (hcx : gprGet? σ.regs .rcx = some (s.data.regs.get64 .rcx)) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) :
    ∃ c6 : BitVec 6, c6.toNat = ShiftCountExpr.cl.interpMasked s.data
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
  have hsh := enc_shift8_cl (h := hints k) (aw := aw) kd hkd8 (hop _ _ _) hbs
  obtain ⟨hmod, hreg, -⟩ := rot8_decode kd hkd8 d
  obtain ⟨L, rx, pn, hl, hL, hi, hy, -, hrun⟩ := rot8_fetch (tl := []) hm hrip hkd8
    (by simpa using hsh) hbytes hcan (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨((s.data.regs.get64 .rcx).setWidth 5).setWidth 6, ?_, _, rx, hy, fun hspec => ?_⟩
  · rw [count_cl31]
    rfl
  · simp only [List.length_nil, Nat.add_zero] at hl
    rw [hrun, hl]
    exact shift8_cl_exec_run hm L (by omega) (fun j hj => hcan j (by omega)) pn hmod kd hkd
      hreg hf hi (by rw [hy]; exact hA) hcx hspec

theorem shift16_cl_start {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width} {d : Reg64}
    {op : Operation .W16} (kd : Nat) (hkd : Digit kd)
    (hop : ∀ L a h, Enc.encodeAt L a h (.regular aw .W16 op) =
      Enc.shiftOp kd aw h (.reg (.low d .W16)) .cl >>= Enc.firstFit L a)
    {s : MachineState} {σ : XState} {bs : List UInt8}
    (hbs : Enc.enc.encode inferInstance (ctxAt Enc.enc hints k) (.regular aw .W16 op) = some bs)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j))
    (hm : UserMode64 σ) (hrip : σ.regs.get? .rip = some s.pc.toBitVec)
    {A : BitVec 64} (hA : gprGet? σ.regs d = some A)
    (hcx : gprGet? σ.regs .rcx = some (s.data.regs.get64 .rcx)) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) :
    ∃ c6 : BitVec 6, c6.toNat = ShiftCountExpr.cl.interpMasked s.data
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
  have hsh := enc_shift16_cl (h := hints k) (aw := aw) kd hkd8 (hop _ _ _) hbs
  obtain ⟨hmod, hreg, -, -⟩ := rm32_decode kd hkd8 d
  obtain ⟨L, rx, n, hl, hL, hw, hy, -, hrun⟩ := rot16_fetch (tl := []) hm hrip hkd8
    (by simpa using hsh) hbytes hcan (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨((s.data.regs.get64 .rcx).setWidth 5).setWidth 6, ?_, _, rx, hy, fun hspec => ?_⟩
  · rw [count_cl31]
    rfl
  · simp only [List.length_nil, Nat.add_zero] at hl
    rw [hrun, hl]
    exact shift16_cl_exec_run hm L (by omega) (fun j hj => hcan j (by omega)) (pf66_lck _ _)
      (pf66_adr _ _) (pf66_seg _ _) (pf66_opr _ _) hw hmod kd hkd hreg hf
      (by rw [hy]; exact hA) hcx hspec

end Start

end KrakenRefinement.Sim.NarrowShift
