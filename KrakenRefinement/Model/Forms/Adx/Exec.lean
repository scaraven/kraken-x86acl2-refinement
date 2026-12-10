import KrakenRefinement.Model.Forms.Adx.Decode
import KrakenRefinement.Model.Forms.AluCarry.Spec
import KrakenRefinement.Model.Forms.BitCount.Exec

/-!
# Stage P5 (round 4), model side: `x86_adcx_adox` on any source operand

`x86_adcx_adox adcx` (`Out/ArithAndLogic.lean`) reads the destination GPR (ModRM `reg`, REX.R)
and the source operand at operand size 8 (REX.W) or 4, adds them and the carry-in (rflags CF for
`adcx`, OF for `adox`), writes the sum (at operand size 4 zero-extended) and the carry-out into
that one flag (`gpr_adcx_adox_spec_8`/`_4`), and reports no undefined flag. The source operand is
the hypothesis `hrd` (as for the bit counts, `Model/Forms/BitCount/Exec.lean`), so one lemma per
operand size serves register and memory sources.
* `adxIn adcx f`: the carry-in; `adxFlags`: the rflags word after the operation;
* `gpr_adcx_adox_spec_8_run`, `gpr_adcx_adox_spec_4_run`: the specs, through `adcRes` and the
  carry lemmas of `adc` (`Model/Forms/AluCarry/Spec.lean`), whose raw sum is the same term;
* `adx64_exec_run`, `adx32_exec_run`: the handler.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluCarry KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Model.BitCount

namespace KrakenRefinement.Model.Adx

/-- The carry-in of `adcx` (rflags CF) or `adox` (rflags OF), as a number. -/
def adxIn (adcx : Bool) (f : BitVec 32) : Nat :=
  (if adcx then _get_rflagsbits_cf f else _get_rflagsbits_of f).toNat

theorem adxIn_le (adcx : Bool) (f : BitVec 32) : adxIn adcx f ≤ 1 := by
  unfold adxIn
  split
  · have := (_get_rflagsbits_cf f).isLt; simp at this ⊢; omega
  · have := (_get_rflagsbits_of f).isLt; simp at this ⊢; omega

/-- The rflags word after `adcx`/`adox` of `a`, `b` with carry-in `c` from flags `f`: only CF
(`adcx`) or OF (`adox`) changes, to the carry-out. -/
def adxFlags {w : Nat} (adcx : Bool) (a b : BitVec w) (c : Nat) (f : BitVec 32) : BitVec 32 :=
  if adcx then _update_rflagsbits_cf f (bool_to_bits ((adcRes a b c).toNat != a.toNat + b.toNat + c))
  else _update_rflagsbits_of f (bool_to_bits ((adcRes a b c).toNat != a.toNat + b.toNat + c))

variable [SailChoice]

/-- The model state after `adcx`/`adox`: GPR `d` := `v`, rflags `F`, rip `pc`. -/
abbrev adxPost (σ : XState) (d : Reg64) (v : BitVec 64) (F : BitVec 32) (pc : BitVec 64) :
    XState :=
  { σ with regs := ((gprSet σ.regs d v).insert .rflags F).insert .rip pc }

theorem gpr_adcx_adox_spec_8_run (adcx : Bool) (a b : BitVec 64) (f : BitVec 32) (σ : XState) :
    (gpr_adcx_adox_spec_8 adcx a b f).run σ =
      .ok (adcRes a b (adxIn adcx f), adxFlags adcx a b (adxIn adcx f) f, 0#32) σ := by
  have hcf : BitVec.toNatInt (if adcx then _get_rflagsbits_cf f else _get_rflagsbits_of f) =
      ((adxIn adcx f : Nat) : Int) := rfl
  have hc := adxIn_le adcx f
  simp only [gpr_adcx_adox_spec_8, cf_spec64, unsigned_byte_p_int, run_bind, run_pure, hcf]
  simp only [adc64_res a b hc, adc64_cf_eq a b hc, adxFlags]
  cases adcx <;> rfl

theorem gpr_adcx_adox_spec_4_run (adcx : Bool) (a b : BitVec 32) (f : BitVec 32) (σ : XState) :
    (gpr_adcx_adox_spec_4 adcx a b f).run σ =
      .ok (adcRes a b (adxIn adcx f), adxFlags adcx a b (adxIn adcx f) f, 0#32) σ := by
  have hcf : BitVec.toNatInt (if adcx then _get_rflagsbits_cf f else _get_rflagsbits_of f) =
      ((adxIn adcx f : Nat) : Int) := rfl
  have hc := adxIn_le adcx f
  simp only [gpr_adcx_adox_spec_4, cf_spec32, unsigned_byte_p_int, run_bind, run_pure, hcf]
  simp only [adc32_res a b hc, adc32_cf_eq a b hc, adxFlags]
  cases adcx <;> rfl

/-- `adcx`/`adox` at operand size 8 (REX.W) on any source operand `hrd` (`n` displacement
bytes): GPR `reg` := `g + x + carry-in`, the one flag := the carry-out, rip := `pc + L + n`. -/
theorem adx64_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (adcx : Bool) {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {g x a : BitVec 64}
    (hg : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some g)
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 8 true false seg false
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ) :
    (x86_adcx_adox adcx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xF6#8 modrm sib).run σ = .ok ()
      (adxPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
        (adcRes g x (adxIn adcx f)) (rflagsMerge f (adxFlags adcx g x (adxIn adcx f) f))
        (pc + BitVec.ofNat 64 (L + n))) := by
  have hlog := h.log_register_writes
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL := hc L (by omega)
  have hcL' := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  simp only [x86_adcx_adox, run_bind, hw, ↓reduceIte, rgfi_size8_run, hg,
    select_segment_register_pf hseg hadr, hadr, BitVec.reduceBEq]
  simp only [show Int.toNat 8 = 8 from rfl, hrd _ (seg_ok _)]
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcL',
    check_instruction_length_ok (L + n) hLn hc0 hcL', is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, readReg_run' .rflags, hf]
  have ht : Sail.BitVec.truncate (Sail.BitVec.zeroExtend x 512) 64 = x := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [ht, gpr_adcx_adox_spec_8_run, write_rgfi_size8_run _ _ _ hlog]
  rw [write_user_rflags_run _ ((gprSet_rflags _ _ _).trans hf)]
  simp only []
  rw [write_iptr_run hcL' (by rw [get?_insert_ne (by decide), gprSet_log]; exact hlog)]

/-- `adcx`/`adox` at operand size 4 (no REX.W) on any source operand `hrd`: the 32-bit sum,
zero-extended. -/
theorem adx32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (adcx : Bool) {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {g x a : BitVec 64}
    (hg : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some g)
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 4 true false seg false
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ) :
    (x86_adcx_adox adcx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xF6#8 modrm sib).run σ = .ok ()
      (adxPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
        ((adcRes (g.setWidth 32) (x.setWidth 32) (adxIn adcx f)).setWidth 64)
        (rflagsMerge f (adxFlags adcx (g.setWidth 32) (x.setWidth 32) (adxIn adcx f) f))
        (pc + BitVec.ofNat 64 (L + n))) := by
  have hlog := h.log_register_writes
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL := hc L (by omega)
  have hcL' := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  simp only [x86_adcx_adox, run_bind, hw, Bool.false_eq_true, ↓reduceIte, rgfi_size4_run, hg,
    select_segment_register_pf hseg hadr, hadr, BitVec.reduceBEq]
  simp only [show Int.toNat 4 = 4 from rfl, hrd _ (seg_ok _)]
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcL',
    check_instruction_length_ok (L + n) hLn hc0 hcL', is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, readReg_run' .rflags, hf]
  have ht : Sail.BitVec.truncate (Sail.BitVec.zeroExtend x 512) 32 = x.setWidth 32 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  have ht' : Sail.BitVec.truncate ((g.setWidth 32).setWidth 64) 32 = g.setWidth 32 := by
    simp [Sail.BitVec.truncate]
  simp only [ht, ht', gpr_adcx_adox_spec_4_run, run_pure, write_rgfi_size4_run _ _ _ hlog]
  rw [write_user_rflags_run _ ((gprSet_rflags _ _ _).trans hf)]
  simp only []
  rw [write_iptr_run hcL' (by rw [get?_insert_ne (by decide), gprSet_log]; exact hlog)]
  have hz : ((Sail.BitVec.zeroExtend (adcRes (g.setWidth 32) (x.setWidth 32) (adxIn adcx f)) 64
      ).setWidth 32).setWidth 64 =
      (adcRes (g.setWidth 32) (x.setWidth 32) (adxIn adcx f)).setWidth 64 := by
    simp [Sail.BitVec.zeroExtend]
  rw [hz]

end KrakenRefinement.Model.Adx
