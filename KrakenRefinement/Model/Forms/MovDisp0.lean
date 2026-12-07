import KrakenRefinement.Model.Forms.MovLoad
import KrakenRefinement.Model.Forms.MovLoadSib
import KrakenRefinement.Model.Forms.MovStore
import KrakenRefinement.Model.Forms.MovStoreSib

/-!
# Model effective addresses: ModRM mod = 00 (no displacement)

`[base]` (r/m ∉ {100, 101}) and `[base + index*scale]` (r/m = 100, SIB base ≠ 101). The encoder
picks mod = 00 whenever the displacement is 0 and the base is not `rbp`/`r13`, so `mov r, [rdi]`
and `mov [rsp], r` need these. The bridge (`Sim/Bridge/Mov.lean`, `Sim/Bridge/MovIdx.lean`) feeds
them to the existing cores `mov_load_core`, `mov_load_sib_core`, `mov_store_core`,
`mov_store_sib_core` with `n = 0`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

variable [SailChoice]

/-- `[base]` (ModRM mod = 00, r/m ∉ {100, 101}). -/
theorem effaddr_disp0_run {σ : XState} (x : BitVec 64) (rex : BitVec 8) (rm : BitVec 3)
    (hrm4 : rm ≠ 4#3) (hrm5 : rm ≠ 5#3) (sib : BitVec 8) {base : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index rm rex 0#2)) = some base) :
    (x86_effective_addr .Mode_64bit false (x.setWidth 48) rex rm 0#2 sib 0#3).run σ =
      .ok (base, 0) σ := by
  have h4 : eq_bits_nat rm 4 = false := eq_bits_nat_eq_false (by decide) hrm4
  have h5 : eq_bits_nat rm 5 = false := eq_bits_nat_eq_false (by decide) hrm5
  have hrg := rgfi_run (reg_index rm rex 0#2) σ
  rw [hbase] at hrg
  simp only [x86_effective_addr, run_bind, select_address_size, in_64bit_mode, ↓reduceIte,
    run_pure, Int.reduceBEq, Bool.false_eq_true, x86_effective_addr_32_64, h4, h5]
  simp +decide only [↓reduceIte, run_pure, run_bind, hrg]
  simp only [bits_of_int_eq]
  congr
  apply BitVec.eq_of_toInt_eq
  simp

/-- `[base + index*scale]` (ModRM mod = 00, r/m = 100, SIB base ≠ 101). -/
theorem effaddr_sib_disp0_run {σ : XState} (x : BitVec 64) (rex sib : BitVec 8)
    (hb5 : _get_sib_base sib ≠ 5#3) {base idx : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_sib_base sib) rex 0#2)) = some base)
    (hidx : SibIndex σ.regs rex sib idx) :
    (x86_effective_addr .Mode_64bit false (x.setWidth 48) rex 4#3 0#2 sib 0#3).run σ =
      .ok (base + (idx <<< (_get_sib_scale sib).toNat), 0) σ := by
  have hrg := rgfi_run (reg_index (_get_sib_base sib) rex 0#2) σ
  rw [hbase] at hrg
  have hb : (_get_sib_base sib == 5#3) = false := by simpa using hb5
  simp only [x86_effective_addr, run_bind, select_address_size, in_64bit_mode, ↓reduceIte,
    run_pure, Int.reduceBEq, Bool.false_eq_true, x86_effective_addr_32_64]
  simp +decide only [↓reduceIte, run_pure, run_bind, x86_effective_addr_from_sib, hb, hrg,
    sib_index_run hidx]
  rw [bits_of_int_sib, BitVec.add_zero]

end KrakenRefinement.Model
