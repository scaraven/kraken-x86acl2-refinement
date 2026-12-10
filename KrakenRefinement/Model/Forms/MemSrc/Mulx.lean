import KrakenRefinement.Model.Forms.Vex.Mulx
import KrakenRefinement.Model.Forms.MemSrc.Exec

/-!
# Stage S5 (`MemSrc`), model side: `mulx` with any `r/m` source

`x86_mulx` (`Out/Multiply.lean:307-349`) after the VEX decode, stated for the operand read `hrd`
(`OperandRead`, `Model/Forms/MemSrc/Exec.lean`), so for a memory source as for a register one:
`vvvv := rdx * b` (low half), then `reg := ` the high half, no flag, where `b` is the operand's
low 64 bits (of which the low 32 count at 32 bits). E13a's `mulx64_run`/`mulx32_run` are the
register case.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Unary2
open KrakenRefinement.Model.Vex

namespace KrakenRefinement.Model.MemSrc

variable [SailChoice]

/-- `mulx` at 64 bits (VEX.W = 1) with the operand read `hrd`. -/
theorem mulx64_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp) (hw : d.w = 1#1)
    {rex modrm sib : BitVec 8} {x : BitVec 64} (hrdx : gprGet? σ.regs .rdx = some x)
    {v : BitVec 512} {a : BitVec 64}
    (hrd : OperandRead σ pc L 8 (bits_of_int d.rex 8) modrm sib v n a)
    {b : BitVec 64} (hb : Sail.BitVec.truncate v 64 = b) :
    (x86_mulx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex vp
        0xF6#8 modrm sib).run σ = .ok ()
      { σ with regs := (gprSet (gprSet σ.regs (regOfIdx (vex_vvvv_reg_index .Mode_64bit d.vvvv)) (x * b))
          (regOfIdx (reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2))
          (mulHi64 x b)).insert .rip (pc + BitVec.ofNat 64 (L + n)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en : bits_of_int (n : Int) 48 = BitVec.ofNat 48 n := bits_of_int_natCast n 48
  have hlog := h.log_register_writes
  simp only [x86_mulx, run_bind, select_segment_register_pf hseg hadr, in_64bit_mode, hd.w, hw,
    rex_byte_from_vex_eq hd, hadr, BitVec.reduceBEq]
  simp +decide only [↓reduceIte, run_pure]
  simp only [hrd _ (seg_ok _), en,
    add_to_iptr_off σ pc L n hcL (by omega) hcn, check_instruction_length_ok (L + n) hLn hc0 hcn,
    is_some, Bool.false_eq_true, ↓reduceIte, run_bind, rgfi_size8_run, regOfIdx_rdx, hrdx, hb,
    hd.vvvv, run_pure, show Int.toNat 8 = 8 from rfl, mul_spec_8_eq]
  rw [write_rgfi_size8_run _ _ _ hlog]
  dsimp only
  rw [write_rgfi_size8_run _ _ _ (by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)]
  dsimp only
  exact write_iptr_run (σ := { σ with regs := gprSet (gprSet σ.regs _ _) _ _ }) hcn (by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide),
      get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)

/-- `mulx` at 32 bits (VEX.W = 0) with the operand read `hrd`: both halves zero-extended. -/
theorem mulx32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp) (hw : d.w = 0#1)
    {rex modrm sib : BitVec 8} {x : BitVec 64} (hrdx : gprGet? σ.regs .rdx = some x)
    {v : BitVec 512} {a : BitVec 64}
    (hrd : OperandRead σ pc L 4 (bits_of_int d.rex 8) modrm sib v n a)
    {b : BitVec 64} (hb : Sail.BitVec.truncate v 64 = b) :
    (x86_mulx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex vp
        0xF6#8 modrm sib).run σ = .ok ()
      { σ with regs := (gprSet (gprSet σ.regs (regOfIdx (vex_vvvv_reg_index .Mode_64bit d.vvvv))
            ((x.setWidth 32 * b.setWidth 32).setWidth 64))
          (regOfIdx (reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2))
          ((mulHi32 (x.setWidth 32) (b.setWidth 32)).setWidth 64)).insert .rip (pc +
          BitVec.ofNat 64 (L + n)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en : bits_of_int (n : Int) 48 = BitVec.ofNat 48 n := bits_of_int_natCast n 48
  have hlog := h.log_register_writes
  simp only [x86_mulx, run_bind, select_segment_register_pf hseg hadr, in_64bit_mode, hd.w, hw,
    rex_byte_from_vex_eq hd, hadr, BitVec.reduceBEq]
  simp +decide only [↓reduceIte, run_pure]
  simp only [hrd _ (seg_ok _), en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, rgfi_size4_run, regOfIdx_rdx, hrdx, hb, hd.vvvv, run_pure,
    show Int.toNat 4 = 4 from rfl, mul_spec_4_eq, setWidth_32_64_32]
  rw [write_rgfi_size4_run _ _ _ hlog]
  dsimp only
  rw [write_rgfi_size4_run _ _ _ (by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)]
  dsimp only
  rw [setWidth_64_32_64, setWidth_64_32_64]
  exact write_iptr_run (σ := { σ with regs := gprSet (gprSet σ.regs _ _) _ _ }) hcn (by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide),
      get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)

end KrakenRefinement.Model.MemSrc
