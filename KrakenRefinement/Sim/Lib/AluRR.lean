import KrakenRefinement.Sim.Forms.Add
import KrakenRefinement.Sim.Lib.Post

/-!
# Layer (b), Stage C1 library use: ALU on two 64-bit registers (`xor`, `cmp`)

Representative forms for the generic ALU decode (`alu_eg_rr_run`, `alu_ge_rr_run`), the flag
framework (`FlagsAgree.upd`) and both `write_user_rflags` shapes:
* `XorRR`: `xor r64, r64` (`REX.W 31 /r`, `REX.W 33 /r` under `swap`); AF is undefined in the
  model (choice source) and demonic in Kraken (`undefined fun af => …`), so Kraken's outcome
  with `af :=` the model's bit is the one simulated;
* `CmpRR`: `cmp r64, r64` (`REX.W 39 /r`, `REX.W 3b /r`); no register write.
`enc_alu_rr` covers the encoder for every ALU operation on two 64-bit registers.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

/-! ## Encoder side, for every ALU operation `aluOp k` -/

theorem enc_alu_rr {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {i : Instr} (k : Nat) {d r : Reg64} {bs : List UInt8}
    (hop : Enc.encodeAt L a h i =
      Enc.aluOp k aw h (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))) >>= Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    n = 3 ∧ bs = (if h.swap then [rexRB d r, UInt8.ofNat (k * 8 + 3), Enc.modrm 3 (Enc.regNum d)
        (Enc.regNum r)]
      else [rexRB r d, UInt8.ofNat (k * 8 + 1), Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)]) := by
  simp only [Enc.encode, hop, Enc.aluOp, Enc.withModRM,
    Enc.regCode, Enc.regMod, Enc.opsz, Enc.lits, Enc.byteOr, Bool.or_false, rex_eq] at he
  cases hs : h.swap <;> simp [hs, Enc.firstFit, Enc.resolve] at he ⊢ <;>
    exact ⟨he.1.symm, he.2.symm⟩

/-! ## Forms -/

/-- `xor r64, r64`. -/
def XorRR (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W64 (.xor (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))

/-- `cmp r64, r64`. -/
def CmpRR (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W64 (.cmp (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))

/-! ## Kraken side -/

theorem xor_instrEffect [Host] (k : Nat) (aw : Width) (d r : Reg64) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W64 (.xor (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64)))))
        dat).All P ↔
    ∀ af : Bool, P ⟨{ dat with
          status := .from_result (dat.regs.get64 d ^^^ dat.regs.get64 r)
            { cf := false, of := false, af }
          regs := dat.regs.set64 d (dat.regs.get64 d ^^^ dat.regs.get64 r) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64, ← get_low64]
  exact Iff.rfl

theorem cmp_instrEffect [Host] (k : Nat) (aw : Width) (d r : Reg64) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W64 (.cmp (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64)))))
        dat).All P ↔
    P ⟨{ dat with
          status := .from_result (dat.regs.get64 d - dat.regs.get64 r) {
            cf := (dat.regs.get64 d - dat.regs.get64 r).unsigned !=
              (dat.regs.get64 d).unsigned - (dat.regs.get64 r).unsigned
            af := ((dat.regs.get64 d - dat.regs.get64 r).take 4).unsigned !=
              ((dat.regs.get64 d).take 4).unsigned - ((dat.regs.get64 r).take 4).unsigned,
            of := (dat.regs.get64 d - dat.regs.get64 r).signed !=
              (dat.regs.get64 d).signed - (dat.regs.get64 r).signed } },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64, ← get_low64]
  exact Iff.rfl

/-! ## Common steps -/

section Common
variable [SailChoice] {hints : Nat → Enc.enc.Hint} {s : MachineState} {σ : XState}

/-- The three fetched bytes of an `aluOp k` instruction on two registers, in both directions,
with the decoded register fields. -/
theorem alu_rr_bytes {k : Nat} {d r : Reg64} {bs : List UInt8} {sw : Bool}
    (hbs' : bs = (if sw then [rexRB d r, UInt8.ofNat (k * 8 + 3), Enc.modrm 3 (Enc.regNum d)
        (Enc.regNum r)]
      else [rexRB r d, UInt8.ofNat (k * 8 + 1), Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)]))
    (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? =
      some (bs[j]).toBitVec) (x y : Reg64) (hxy : if sw then x = d ∧ y = r else x = r ∧ y = d) :
    σ.mem[memKey s.pc.toBitVec]? = some (rexRB x y).toBitVec ∧
    σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 1)]? =
      some (UInt8.ofNat (k * 8 + if sw then 3 else 1)).toBitVec ∧
    σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 2)]? =
      some (Enc.modrm 3 (Enc.regNum x) (Enc.regNum y)).toBitVec := by
  cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbs' hxy <;> obtain ⟨rfl, rfl⟩ := hxy <;>
    subst hbs' <;>
    exact ⟨by simpa using hb 0 (by simp), by simpa using hb 1 (by simp), by simpa using hb 2 (by simp)⟩

end Common

/-! ## `xor r64, r64` -/

theorem instrSim_xorRR : InstrSimFor Enc.enc XorRR := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨-, hbs'⟩ := enc_alu_rr (h := hints k) (aw := aw) 6 rfl hbs
  rw [xor_instrEffect] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hsize : Host.layout.instrSize k = 3 := by
    rw [← hlen, hbs']; split <;> rfl
  have hc : ∀ j ≤ 3, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j) := fun j hj =>
    hcan j (by rw [hlen, hsize]; exact hj)
  have hlog := hm.log_register_writes
  have hA := hR.regs.1 d
  have hB := hR.regs.1 r
  generalize s.data.regs.get64 d = A at hstep hA
  generalize s.data.regs.get64 r = B at hstep hB
  have hfl : (gprSet σ.regs d (A ^^^ B)).get? .rflags = some f := by rw [rflags_gprSet]; exact hf
  have hlog1 : (gprSet σ.regs d (A ^^^ B)).get? .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  have hspec : ∀ σ', (gpr_arith_logic_spec 8 5 A B f).run σ' =
      .ok (A ^^^ B, logicFlags (A ^^^ B) f, afMask) σ' := fun σ' => by
    simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_8, gpr_xor_spec_8_run]
  -- the model step, in both encodings, reduced to the flag/rip tail
  have hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (logicFlags (A ^^^ B) f) afMask
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 3).setWidth 48)).run
        { σ with regs := gprSet σ.regs d (A ^^^ B) } := by
    cases hsw : (hints k).swap
    · obtain ⟨h0, h1, h2⟩ := alu_rr_bytes hbs' hbytes r d (by simp [hsw])
      simp only [hsw, Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨hr1, hr2, hmod, hd, hr⟩ := add_decode r d
      have := alu_eg_rr_run hm hrip hc h0 h1 h2 hr1 hr2 hmod (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) 5 (by decide) (dispatch_31 · · _ _) hf
        (by rw [hd]; exact hA) (by rw [hr]; exact hB) hspec
      rw [this, hd]; rfl
    · obtain ⟨h0, h1, h2⟩ := alu_rr_bytes hbs' hbytes d r (by simp [hsw])
      simp only [hsw, ↓reduceIte] at h1
      obtain ⟨hr1, hr2, hmod, hrm, hdg⟩ := add_decode d r
      have := alu_ge_rr_run hm hrip hc h0 h1 h2 hr1 hr2 hmod (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) 5 (dispatch_33 · · _ _) hf
        (by rw [hdg]; exact hA) (by rw [hrm]; exact hB) hspec
      rw [this, hdg]; rfl
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d (A ^^^ B)).insert .rflags
          (rflagsMergeAF f (logicFlags (A ^^^ B) f) (undefBit σ))).insert .rip
          (s.pc.toBitVec + BitVec.ofNat 64 3)
        choiceState := undefNext σ } := by
    rw [hpre, run_bind, write_user_rflags_af_run _ hfl]
    exact write_iptr_run (hc 3 (by omega)) (by rw [get?_insert_ne (by decide)]; exact hlog1)
  rw [rflagsMergeAF_logicFlags] at hrun
  obtain ⟨hQ, hC⟩ := hstep ((undefBit σ).getLsbD 0)
  rw [← bool_to_bits_getLsbD (undefBit σ)] at hrun
  exact sim_gpr_flags_rip hR d hf false _ _ _ _ false _ hrun hQ rfl rfl
    (status_from_result _ _) rfl rfl (by simp [hsize, ← hpc]) hC.1

/-! ## `cmp r64, r64` -/

/-- Kraken's `cmp` status, in the Boolean form of `subFlags`. -/
theorem cmp_status (a b : BitVec 64) :
    StatusFlags.from_result (a - b) {
      cf := (a - b).unsigned != a.unsigned - b.unsigned
      af := ((a - b).take 4).unsigned != (a.take 4).unsigned - (b.take 4).unsigned,
      of := (a - b).signed != a.signed - b.signed } =
    ⟨((a - b).toNat : Int) != (a.toNat : Int) - b.toNat, bitCount ((a - b).toNat % 256) % 2 == 0,
      (((a - b).toNat % 16 : Nat) : Int) != ((a.toNat % 16 : Nat) : Int) - ((b.toNat % 16 : Nat) : Int),
      a - b == 0, (a - b).msb, (a - b).toInt != a.toInt - b.toInt⟩ := by
  rw [status_from_result]
  simp only [BitVec.unsigned, BitVec.signed, BitVec.take, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero]

theorem instrSim_cmpRR : InstrSimFor Enc.enc CmpRR := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨-, hbs'⟩ := enc_alu_rr (h := hints k) (aw := aw) 7 rfl hbs
  rw [cmp_instrEffect] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hsize : Host.layout.instrSize k = 3 := by
    rw [← hlen, hbs']; split <;> rfl
  have hc : ∀ j ≤ 3, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j) := fun j hj =>
    hcan j (by rw [hlen, hsize]; exact hj)
  have hlog := hm.log_register_writes
  have hA := hR.regs.1 d
  have hB := hR.regs.1 r
  generalize s.data.regs.get64 d = A at hstep hA
  generalize s.data.regs.get64 r = B at hstep hB
  have hspec : ∀ σ', (gpr_arith_logic_spec 8 8 A B f).run σ' =
      .ok (A - B, subFlags A B f, 0#32) σ' := fun σ' => by
    simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_8, gpr_sub_spec_8_run]
  have hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (subFlags A B f) 0#32
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 3).setWidth 48)).run σ := by
    cases hsw : (hints k).swap
    · obtain ⟨h0, h1, h2⟩ := alu_rr_bytes hbs' hbytes r d (by simp [hsw])
      simp only [hsw, Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨hr1, hr2, hmod, hd, hr⟩ := add_decode r d
      exact alu_eg_rr_run hm hrip hc h0 h1 h2 hr1 hr2 hmod (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) 8 (by decide) (dispatch_39 · · _ _) hf
        (by rw [hd]; exact hA) (by rw [hr]; exact hB) hspec
    · obtain ⟨h0, h1, h2⟩ := alu_rr_bytes hbs' hbytes d r (by simp [hsw])
      simp only [hsw, ↓reduceIte] at h1
      obtain ⟨hr1, hr2, hmod, hrm, hdg⟩ := add_decode d r
      exact alu_ge_rr_run hm hrip hc h0 h1 h2 hr1 hr2 hmod (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) 8 (dispatch_3B · · _ _) hf
        (by rw [hdg]; exact hA) (by rw [hrm]; exact hB) hspec
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (σ.regs.insert .rflags (subFlags A B f)).insert .rip
          (s.pc.toBitVec + BitVec.ofNat 64 3)
        choiceState := σ.choiceState } := by
    rw [hpre, run_bind, write_user_rflags_run _ hf, subFlags_eq, rflagsMerge_updFlags]
    exact write_iptr_run (hc 3 (by omega)) (by rw [get?_insert_ne (by decide)]; exact hlog)
  rw [subFlags_eq] at hrun
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_flags_rip hR hf _ _ _ _ _ _ _ hrun hQ rfl rfl (cmp_status A B) rfl rfl
    (by simp [hsize, ← hpc]) hC.1

end KrakenRefinement.Sim
