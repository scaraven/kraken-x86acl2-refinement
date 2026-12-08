import KrakenRefinement.Sim.Forms.Unary2.Common
import KrakenRefinement.Model.Forms.Unary2.Neg

/-!
# Stage E2 (`Unary2`): `neg r64`, `neg r32`

* `Neg64`: `REX.W F7 /3` on any 64-bit register (the measured pilot of EXTEND-ABC §5.2);
* `Neg32`: `[REX.B] F7 /3` on any 32-bit register; Kraken and the model write the zero-extended
  32-bit result.
Kraken (`Sem:717-724`): `v := -b`, CF := `b ≠ 0`, AF := `b[3:0] ≠ 0`,
OF := `v.signed ≠ -b.signed`, PF ZF SF from the result. The model (`x86_not_neg_f6_f7`) computes
the sub flags of `0 - b` and then CF := `b ≠ 0`; `neg_status`, `neg_status32` prove the two equal.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Unary2
open KrakenRefinement.Sim.AluImm

namespace KrakenRefinement.Sim.Unary2

/-- `neg r64`. -/
def Neg64 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W64 (.neg (.reg (.low d .W64)))

/-- `neg r32`. -/
def Neg32 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W32 (.neg (.reg (.low d .W32)))

/-! ## Kraken side -/

section Kraken
variable [Host] (k : Nat) (aw : Width) (d : Reg64) (dat : MachineData) (P : MachineState → Prop)

theorem neg64_instrEffect :
    (instrEffect k (.regular aw .W64 (.neg (.reg (.low d .W64)))) dat).All P ↔
    P ⟨{ dat with
          status := .from_result (-dat.regs.get64 d) {
            cf := dat.regs.get64 d != 0
            af := (dat.regs.get64 d).take 4 != 0,
            of := (-dat.regs.get64 d).signed != - (dat.regs.get64 d).signed }
          regs := dat.regs.set64 d (-dat.regs.get64 d) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64]
  exact Iff.rfl

theorem neg32_instrEffect :
    (instrEffect k (.regular aw .W32 (.neg (.reg (.low d .W32)))) dat).All P ↔
    P ⟨{ dat with
          status := .from_result (-dat.regs.get (.low d .W32)) {
            cf := dat.regs.get (.low d .W32) != 0
            af := (dat.regs.get (.low d .W32)).take 4 != 0,
            of := (-dat.regs.get (.low d .W32)).signed != - (dat.regs.get (.low d .W32)).signed }
          regs := dat.regs.set64 d ((-dat.regs.get (.low d .W32)).zeroExtend 64) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

end Kraken

/-! ## Flags -/

/-- Kraken's 64-bit `neg` status equals the Booleans of the model's `negFlags`. -/
theorem neg_status (x : BitVec 64) :
    StatusFlags.from_result (-x) {
      cf := x != 0
      af := x.take 4 != 0,
      of := (-x).signed != - x.signed } =
    ⟨!(x == 0), bitCount ((0#64 - x).toNat % 256) % 2 == 0,
      (((0#64 - x).toNat % 16 : Nat) : Int) != (((0#64).toNat % 16 : Nat) : Int) -
        ((x.toNat % 16 : Nat) : Int),
      0#64 - x == 0, (0#64 - x).msb, (0#64 - x).toInt != (0#64).toInt - x.toInt⟩ := by
  rw [status_from_result]
  have e0 : (0#64 - x) = -x := by simp
  simp only [e0, StatusFlags.mk.injEq, BitVec.signed, BitVec.take]
  refine ⟨by simp [bne], trivial, ?_, trivial, trivial, by simp⟩
  have hx := x.isLt
  have hn : (-x).toNat = (2 ^ 64 - x.toNat) % 2 ^ 64 := BitVec.toNat_neg x
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, BitVec.toNat_eq, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    BitVec.toNat_ofNat, hn, show (0 : BitVec 4).toNat = 0 from rfl]
  omega

/-- Kraken's 32-bit `neg` status equals the Booleans of the model's `negFlags32`. -/
theorem neg_status32 (x : BitVec 32) :
    StatusFlags.from_result (-x) {
      cf := x != 0
      af := x.take 4 != 0,
      of := (-x).signed != - x.signed } =
    ⟨!(x == 0), bitCount ((0#32 - x).toNat % 256) % 2 == 0,
      (((0#32 - x).toNat % 16 : Nat) : Int) != (((0#32).toNat % 16 : Nat) : Int) -
        ((x.toNat % 16 : Nat) : Int),
      0#32 - x == 0, (0#32 - x).msb, (0#32 - x).toInt != (0#32).toInt - x.toInt⟩ := by
  rw [status_from_result32]
  have e0 : (0#32 - x) = -x := by simp
  simp only [e0, StatusFlags.mk.injEq, BitVec.signed, BitVec.take]
  refine ⟨by simp [bne], trivial, ?_, trivial, trivial, by simp⟩
  have hx := x.isLt
  have hn : (-x).toNat = (2 ^ 32 - x.toNat) % 2 ^ 32 := BitVec.toNat_neg x
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, BitVec.toNat_eq, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    BitVec.toNat_ofNat, hn, show (0 : BitVec 4).toNat = 0 from rfl]
  omega

/-- `negFlags` in the `updFlags` shape. -/
theorem negFlags_eq (A : BitVec 64) (f : BitVec 32) :
    negFlags A f = updFlags f (bool_to_bits !(A == 0))
      (bool_to_bits (bitCount ((0#64 - A).toNat % 256) % 2 == 0))
      (bool_to_bits ((((0#64 - A).toNat % 16 : Nat) : Int) != (((0#64).toNat % 16 : Nat) : Int) -
        ((A.toNat % 16 : Nat) : Int)))
      (bool_to_bits (0#64 - A == 0)) (bool_to_bits (0#64 - A).msb)
      (bool_to_bits ((0#64 - A).toInt != (0#64).toInt - A.toInt)) := by
  rw [negFlags, subFlags_eq, update_cf_updFlags]
  congr 1
  cases hb : (A == 0#64) <;> simp_all [bool_to_bits]

/-- `negFlags32` in the `updFlags` shape. -/
theorem negFlags32_eq (A : BitVec 32) (f : BitVec 32) :
    negFlags32 A f = updFlags f (bool_to_bits !(A == 0))
      (bool_to_bits (bitCount ((0#32 - A).toNat % 256) % 2 == 0))
      (bool_to_bits ((((0#32 - A).toNat % 16 : Nat) : Int) != (((0#32).toNat % 16 : Nat) : Int) -
        ((A.toNat % 16 : Nat) : Int)))
      (bool_to_bits (0#32 - A == 0)) (bool_to_bits (0#32 - A).msb)
      (bool_to_bits ((0#32 - A).toInt != (0#32).toInt - A.toInt)) := by
  rw [negFlags32, subFlags32_eq, update_cf_updFlags]
  congr 1
  cases hb : (A == 0#32) <;> simp_all [bool_to_bits]

/-! ## The two forms -/

theorem instrSim_neg64 : InstrSimFor Enc.enc Neg64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_unary64 (h := hints k) (aw := aw) (d := d) (L := inferInstance)
    (a := Host.addrOf k) (n := Host.layout.instrSize k)
    (i := .regular aw .W64 (.neg (.reg (.low d .W64)))) 0xf6 0xf7 3 (by omega)
    (fun _ _ _ => rfl) hbs
  rw [neg64_instrEffect] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  obtain ⟨f, hf, -⟩ := hR.flags
  subst hbs'
  obtain ⟨hr1, hr2, hmod, hreg, hd⟩ := unary64_decode 3 (by omega) d
  have h0 := hbytes 0 (by simp); have h1 := hbytes 1 (by simp); have h2 := hbytes 2 (by simp)
  simp only [BitVec.add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at h0 h1 h2
  have hns : x86_decode_sib_p (Enc.modrm 3 3 (Enc.regNum d)).toBitVec false = false := by
    simp [x86_decode_sib_p, hmod]
  have hrun := (fde_rex_modrm_run hm hR.pc.1 (fun j hj => hcan j (by simp; omega)) h0 h1 h2
    (by omega) hr2 (by decide) (by decide) (by decide) (by decide) (by decide) hns).trans
    (neg64_exec_run hm 3 (by omega) (fun j hj => hcan j (by simp; omega)) 1#4
      (rexw_facts _ hr1 hr2) hmod hreg hf (by rw [hd]; exact hR.regs.1 d))
  rw [hd] at hrun
  generalize s.data.regs.get64 d = A at hrun hQ hC
  rw [negFlags_eq, rflagsMerge_updFlags, show (0#64 - A) = -A by simp] at hrun
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ _ hrun hQ rfl rfl
    (by rw [neg_status]; simp) rfl rfl (by simp [← hlen, ← hpc]) hC.1

theorem instrSim_neg32 : InstrSimFor Enc.enc Neg32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_unary32 (h := hints k) (aw := aw) (d := d) (L := inferInstance)
    (a := Host.addrOf k) (n := Host.layout.instrSize k)
    (i := .regular aw .W32 (.neg (.reg (.low d .W32)))) 0xf6 0xf7 3 (by omega)
    (fun _ _ _ => rfl) hbs
  rw [neg32_instrEffect, get_low32] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨-, hreg, -, -⟩ := rm32_decode 3 (by omega) d
  have hmod := (rm32_decode 3 (by omega) d).1
  obtain ⟨rx, pn, hL, hw, hy, hfetch⟩ := unary32_fetch hm hR.pc.1 (by omega) hbs' hbytes hcan
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrun := hfetch.trans (neg32_exec_run hm bs.length (by omega) hcan pn hw hmod hreg hf
    (by rw [hy]; exact hR.regs.1 d))
  rw [hy] at hrun
  generalize s.data.regs.get64 d = A at hrun hQ hC
  rw [negFlags32_eq, rflagsMerge_updFlags, show (0#32 - A.setWidth 32) = -A.setWidth 32 by simp]
    at hrun
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ _ hrun hQ rfl rfl
    (by rw [neg_status32]; simp) rfl rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.Unary2
