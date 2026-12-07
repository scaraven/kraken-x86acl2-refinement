import KrakenRefinement.Model.Forms.MovLoad
import KrakenRefinement.Model.Forms.MovLoadSib
import KrakenRefinement.Model.Forms.MovStore
import KrakenRefinement.Model.Forms.MovStoreSib

/-!
# Model steps: `mov` load/store with ModRM mod = 00 (no displacement)

`[base]` (r/m ∉ {100, 101}) and `[base + index*scale]` (r/m = 100, SIB base ≠ 101). The encoder
picks mod = 00 whenever the displacement is 0 and the base is not `rbp`/`r13`, so `mov r, [rdi]`
and `mov [rsp], r` need these. The effective-address lemmas feed the existing cores
`mov_load_core`, `mov_load_sib_core`, `mov_store_core`, `mov_store_sib_core` with `n = 0`.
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
  simp only [x86_effective_addr, run_bind, select_address_size, in_64bit_mode, ↓reduceIte, run_pure,
    Int.reduceBEq, Bool.false_eq_true, x86_effective_addr_32_64, h4, h5]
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
  simp only [x86_effective_addr, run_bind, select_address_size, in_64bit_mode, ↓reduceIte, run_pure,
    Int.reduceBEq, Bool.false_eq_true, x86_effective_addr_32_64]
  simp +decide only [↓reduceIte, run_pure, run_bind, x86_effective_addr_from_sib, hb, hrg,
    sib_index_run hidx]
  rw [bits_of_int_sib, BitVec.add_zero]

/-- `mov r64, [base]`: REX.W 8B, mod = 00, r/m ∉ {100, 101}. -/
theorem mov_load_disp0_step {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x8B#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 0#2)
    (hrm4 : _get_modr_m_r_m modrm ≠ 4#3) (hrm5 : _get_modr_m_r_m modrm ≠ 5#3) {base : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some base)
    (hcea : ∀ k ≤ 7, Canonical (base + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 8, σ.mem[memKey (base + BitVec.ofNat 64 k)]? = some (f k)) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
          (rbAcc 8 f 8)).insert .rip (pc + BitVec.ofNat 64 3) } :=
  mov_load_core h hrip (n := 0) (by omega) hc hb0 hb1 hb2 hr1 hr2 (by rw [hmod]; decide) hrm4
    (by rw [hmod]; exact effaddr_disp0_run _ rex _ hrm4 hrm5 0#8 hbase) hcea f hmem

/-- `mov r64, [base + index*scale]`: REX.W 8B, mod = 00, r/m = 100, SIB base ≠ 101. -/
theorem mov_load_sib_disp0_step {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 4, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm sib : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x8B#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 3)]? = some sib)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 0#2)
    (hrm : _get_modr_m_r_m modrm = 4#3) (hb5 : _get_sib_base sib ≠ 5#3) {base idx : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_sib_base sib) rex 0#2)) = some base)
    (hidx : SibIndex σ.regs rex sib idx)
    (hcea : ∀ k ≤ 7, Canonical (base + (idx <<< (_get_sib_scale sib).toNat) + BitVec.ofNat 64 k))
    (f : Nat → BitVec 8)
    (hmem : ∀ k < 8, σ.mem[memKey (base + (idx <<< (_get_sib_scale sib).toNat) +
      BitVec.ofNat 64 k)]? = some (f k)) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
          (rbAcc 8 f 8)).insert .rip (pc + BitVec.ofNat 64 4) } :=
  mov_load_sib_core h hrip (n := 0) (by omega) hc hb0 hb1 hb2 hb3 hr1 hr2 (by rw [hmod]; decide)
    hrm (by rw [hmod, hrm]; exact effaddr_sib_disp0_run _ rex sib hb5 hbase hidx) hcea f hmem

/-- `mov [base], r64`: REX.W 89, mod = 00, r/m ∉ {100, 101}. -/
theorem mov_store_disp0_step {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x89#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 0#2)
    (hrm4 : _get_modr_m_r_m modrm ≠ 4#3) (hrm5 : _get_modr_m_r_m modrm ≠ 5#3) {base v : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some base)
    (hcea : ∀ k ≤ 7, Canonical (base + BitVec.ofNat 64 k))
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some v) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 3),
               mem := wr64 σ.mem base v } :=
  mov_store_core h hrip (n := 0) (by omega) hc hb0 hb1 hb2 hr1 hr2 (by rw [hmod]; decide) hrm4
    (by rw [hmod]; exact effaddr_disp0_run _ rex _ hrm4 hrm5 0#8 hbase) hcea hsrc

/-- `mov [base + index*scale], r64`: REX.W 89, mod = 00, r/m = 100, SIB base ≠ 101. -/
theorem mov_store_sib_disp0_step {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 4, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm sib : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x89#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 3)]? = some sib)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 0#2)
    (hrm : _get_modr_m_r_m modrm = 4#3) (hb5 : _get_sib_base sib ≠ 5#3) {base idx v : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_sib_base sib) rex 0#2)) = some base)
    (hidx : SibIndex σ.regs rex sib idx)
    (hcea : ∀ k ≤ 7, Canonical (base + (idx <<< (_get_sib_scale sib).toNat) + BitVec.ofNat 64 k))
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some v) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 4),
               mem := wr64 σ.mem (base + (idx <<< (_get_sib_scale sib).toNat)) v } :=
  mov_store_sib_core h hrip (n := 0) (by omega) hc hb0 hb1 hb2 hb3 hr1 hr2 (by rw [hmod]; decide)
    hrm (by rw [hmod, hrm]; exact effaddr_sib_disp0_run _ rex sib hb5 hbase hidx) hcea hsrc

end KrakenRefinement.Model
