import KrakenRefinement.Model.Forms.Rmw.Shxd
import KrakenRefinement.Model.Forms.T4.Shxd16

/-!
# Stage T4 (round 3): the `shld`/`shrd` handler on a 16-bit memory operand

The operand-size-2 twins of `rmw_shxd_ib_run` / `rmw_shxd_cl_run` (`Model/Forms/Rmw/Shxd.lean`):
`x86_shld_shrd` after decode reads 2 bytes at `ea`, the source register, the count, runs the
spec, writes the flags and stores 2 bytes at `ea`. For every spec result `(res, u, out, undef)`
the run is a `WurStore` of the low word of some `v`, with `v = res` when `u = false` (counts
0..16). For `u = true` (counts 17..31) `v` is the handler's `undef_read` draw; `WurStore` leaves
the final choice state existential, so the draw's advance of the choice state is absorbed there.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.Shift2 KrakenRefinement.Model.Rmw

namespace KrakenRefinement.Model.T4

variable [SailChoice]

set_option hygiene false in
/-- The handler up to the result selection (`66 0F A4/AC /r ib`, memory operand). -/
local macro "rshxd16_ib_pre" : tactic => `(tactic| (
  simp only [run_bind, hlck, x86_shld_shrd, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    hsz, hcr, select_segment_register_pf hseg hadr, hadr]
  simp only [x86_operand_from_modr_m_and_sib_bytes, run_bind, hm3, Bool.false_eq_true, ↓reduceIte,
    Int.toNat_natCast, effaddr_imm_irrel false _ rex _ _ sib _ hnr, hea,
    alignment_checking_enabled_p_run h, Bool.and_false, run_pure,
    Rep.rme_sizeN_run h hrip 2 (by decide) hcea g hmem _ (seg_ok _)]
  simp only [en, add_to_iptr_off σ pc L d hcL (by omega) hcd, hsrc, eq_bits_nat,
    BitVec.toNatInt, BitVec.reduceToNat, Int.ofNat_eq_natCast, beq_iff_eq, Int.natCast_inj,
    Nat.reduceEqDiff,
    show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 (L + d)).setWidth 48) 64 =
      pc + BitVec.ofNat 64 (L + d) from hcd,
    rme_size1_run h hrip hcd (fun _ => ib) hib 1 (by decide), rbAcc_one,
    ↓reduceIte, run_bind, Bool.false_eq_true,
    add_to_iptr_off σ pc (L + d) 1 hcd (by decide) hcn,
    check_instruction_length_ok (L + d + 1) hL hc0 hcn, is_some,
    readReg_run hf, hcm]
  simp only [trunc_ze_rbAcc 2 (by decide), hspec]))

set_option hygiene false in
/-- The handler up to the result selection (`66 0F A5/AD /r`, memory operand). -/
local macro "rshxd16_cl_pre" : tactic => `(tactic| (
  simp only [run_bind, hlck, x86_shld_shrd, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    hsz, hcr, select_segment_register_pf hseg hadr, hadr]
  simp only [x86_operand_from_modr_m_and_sib_bytes, run_bind, hm3, Bool.false_eq_true, ↓reduceIte,
    Int.toNat_natCast, effaddr_imm_irrel false _ rex _ _ sib _ hnr, hea,
    alignment_checking_enabled_p_run h, Bool.and_false, run_pure,
    Rep.rme_sizeN_run h hrip 2 (by decide) hcea g hmem _ (seg_ok _)]
  simp only [en, add_to_iptr_off σ pc L d hcL (by omega) hcd, hsrc, eq_bits_nat,
    BitVec.toNatInt, BitVec.reduceToNat, Int.ofNat_eq_natCast, beq_iff_eq, Int.natCast_inj,
    Nat.reduceEqDiff,
    rr08_low_run 1#4 rex σ (Or.inr (by decide)), hcx', run_pure,
    ↓reduceIte, run_bind, Bool.false_eq_true,
    check_instruction_length_ok (L + d) hL hc0 hcd, is_some,
    readReg_run hf, hcm]
  simp only [trunc_ze_rbAcc 2 (by decide), hspec]))

set_option hygiene false in
/-- From the result selection to the end: flags, store at `ea`, `rip` (defined result). -/
local macro "rshxd16_intro_def" : tactic => `(tactic| (
  obtain ⟨c, p, a, z, s, o, cs, hc1, hp1, ha1, hz1, hs1, ho1, hw⟩ :=
    write_user_rflags_ex out undef hf
  refine ⟨res, fun _ => rfl, c, p, a, z, s, o, cs, hc1, hp1, ha1, hz1, hs1, ho1, ?_⟩
  have h1 : UserMode64 ({ σ with
      regs := σ.regs.insert .rflags (updFlags f c p a z s o)
      choiceState := cs } : XState) :=
    h.of_regs (fun _ hk => get?_insert_ne (Model.not_tracked_ne hk).1.symm) hf
      Std.ExtDHashMap.get?_insert_self (updFlags_mask ..).symm
  have hrip1 : ({ σ with
      regs := σ.regs.insert .rflags (updFlags f c p a z s o)
      choiceState := cs } : XState).regs.get? .rip = some pc := by
    rw [get?_insert_ne (by decide)]; exact hrip
  have hres : bits_of_int ((res.toNat : Nat) : Int) 64 = res := by simp [bits_of_int_eq]))

set_option hygiene false in
/-- The flags write, the store and `rip` (defined result). -/
local macro "rshxd16_fin_def" : tactic => `(tactic| (
  simp only [hw, x86_operand_to_reg_mem, hm3,
    alignment_checking_enabled_p_run h1, Bool.and_false, run_pure, run_bind, Bool.false_eq_true,
    ↓reduceIte, zeroExtend128_256, Rep.wme_sizeN_run h1 hrip1 2 (by decide) hcea _ (seg_ok _),
    mask_trunc_val 2 (by decide), hres]))

set_option hygiene false in
/-- From the result selection to the end, after the `undef_read` draw (result undefined). -/
local macro "rshxd16_intro_undef" : tactic => `(tactic| (
  obtain ⟨c, p, a, z, s, o, cs, hc1, hp1, ha1, hz1, hs1, ho1, hw⟩ :=
    write_user_rflags_ex (σ := { σ with choiceState := undefNext σ }) out undef hf
  refine ⟨bits_of_int ((SailChoice.src.choose Sail.Primitive.nat σ.choiceState : Nat) : Int) 64,
    fun h => absurd h (by decide), c, p, a, z, s, o, cs, hc1, hp1, ha1, hz1, hs1, ho1, ?_⟩
  have h1 : UserMode64 ({ σ with
      regs := σ.regs.insert .rflags (updFlags f c p a z s o)
      choiceState := cs } : XState) :=
    h.of_regs (fun _ hk => get?_insert_ne (Model.not_tracked_ne hk).1.symm) hf
      Std.ExtDHashMap.get?_insert_self (updFlags_mask ..).symm
  have hrip1 : ({ σ with
      regs := σ.regs.insert .rflags (updFlags f c p a z s o)
      choiceState := cs } : XState).regs.get? .rip = some pc := by
    rw [get?_insert_ne (by decide)]; exact hrip))

set_option hygiene false in
/-- The `undef_read` draw, the flags write, the store and `rip` (undefined result). -/
local macro "rshxd16_fin_undef" : tactic => `(tactic| (
  simp only [↓reduceIte, ite_true, run_bind, undef_read, undef_read_logic, undefined_nat_run,
    run_pure]
  simp only [undefNext] at hw
  simp only [hw, x86_operand_to_reg_mem, hm3,
    alignment_checking_enabled_p_run h1, Bool.and_false, run_pure, run_bind, Bool.false_eq_true,
    ↓reduceIte, zeroExtend128_256, Rep.wme_sizeN_run h1 hrip1 2 (by decide) hcea _ (seg_ok _),
    mask_trunc_val 2 (by decide)]))

/-- `66 [REX] 0F A4/AC /r ib` with a memory operand at `ea`, operand size 2, every spec
result. -/
theorem rmw_shxd16_ib_run (l : Bool) {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L d : Nat) (hd : d ≤ 4) (hL : L + d + 1 ≤ 15)
    (hc : ∀ k ≤ L + d + 1, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {mp rex modrm sib : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0) (hlck : _get_prefixes_lck pf = 0)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit false rex false pf false false false).run σ' =
      .ok ((2 : Nat) : Int) σ')
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    (hnr : _get_modr_m_mod modrm = 0#2 → _get_modr_m_r_m modrm ≠ 5#3)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (d : Int)) σ)
    (hcea : ∀ k < 2, Canonical (ea + BitVec.ofNat 64 k)) (g : Nat → BitVec 8)
    (hmem : ∀ k < 2, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (g k))
    {src : BitVec 64}
    (hsrc : (rgfi_size (bits_of_int ((2 : Nat) : Int) 4) (reg_index (_get_modr_m_reg modrm) rex 2#2)
      rex).run σ = .ok src σ)
    {ib : BitVec 8} (hib : σ.mem[memKey (pc + BitVec.ofNat 64 (L + d))]? = some ib)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    {res : BitVec 64} {u : Bool} {out undef : BitVec 32}
    (hspec : ∀ σ', (shxdSpec l 2 ((rbAcc 2 g 2).setWidth 64) src
      (Sail.BitVec.truncate (bits_of_int (cmask rex) 256 &&& Sail.BitVec.zeroExtend ib 256) 6)
      f).run σ' = .ok (res, u, out, undef) σ') :
    ∃ v : BitVec 64, (u = false → v = res) ∧
    WurStore (two_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) pf mp rex (shxdOpc l true) modrm sib) σ f out undef
      (wrN 2 σ.mem ea (v.setWidth (8 * 2))) (pc + BitVec.ofNat 64 (L + d + 1)) := by
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcd : Canonical (pc + BitVec.ofNat 64 (L + d)) := hc (L + d) (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + d + 1)) := hc (L + d + 1) (Nat.le_refl _)
  have en : bits_of_int (d : Int) 48 = BitVec.ofNat 48 d := by rw [bits_of_int_eq]; simp
  have hcm : (if logbitp_bits 3 rex = true then (63 : Int) else 31) = cmask rex := rfl
  have hcr := check_range_run 2 8 ((2 : Nat) : Int) (by omega) (by omega)
  rw [dispatch_shxd]
  cases l <;> simp only [shxdOpc, shxdSpec, Bool.false_eq_true, ↓reduceIte] at hspec ⊢ <;>
  cases u
  all_goals first
    | (rshxd16_intro_def; rshxd16_ib_pre; rshxd16_fin_def; done)
    | (rshxd16_intro_undef; rshxd16_ib_pre; rshxd16_fin_undef; done)

/-- `66 [REX] 0F A5/AD /r` (count `cl`) with a memory operand at `ea`, operand size 2, every spec
result. -/
theorem rmw_shxd16_cl_run (l : Bool) {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L d : Nat) (hd : d ≤ 4) (hL : L + d ≤ 15)
    (hc : ∀ k ≤ L + d, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {mp rex modrm sib : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0) (hlck : _get_prefixes_lck pf = 0)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit false rex false pf false false false).run σ' =
      .ok ((2 : Nat) : Int) σ')
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    (hnr : _get_modr_m_mod modrm = 0#2 → _get_modr_m_r_m modrm ≠ 5#3)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (d : Int)) σ)
    (hcea : ∀ k < 2, Canonical (ea + BitVec.ofNat 64 k)) (g : Nat → BitVec 8)
    (hmem : ∀ k < 2, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (g k))
    {src : BitVec 64}
    (hsrc : (rgfi_size (bits_of_int ((2 : Nat) : Int) 4) (reg_index (_get_modr_m_reg modrm) rex 2#2)
      rex).run σ = .ok src σ)
    {cx : BitVec 64} (hcx : gprGet? σ.regs .rcx = some cx)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    {res : BitVec 64} {u : Bool} {out undef : BitVec 32}
    (hspec : ∀ σ', (shxdSpec l 2 ((rbAcc 2 g 2).setWidth 64) src
      (Sail.BitVec.truncate (bits_of_int (cmask rex) 256 &&&
        Sail.BitVec.zeroExtend (cx.setWidth 8) 256) 6) f).run σ' = .ok (res, u, out, undef) σ') :
    ∃ v : BitVec 64, (u = false → v = res) ∧
    WurStore (two_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) pf mp rex (shxdOpc l false) modrm sib) σ f out undef
      (wrN 2 σ.mem ea (v.setWidth (8 * 2))) (pc + BitVec.ofNat 64 (L + d)) := by
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcd : Canonical (pc + BitVec.ofNat 64 (L + d)) := hc (L + d) (Nat.le_refl _)
  have hcx' : gprGet? σ.regs (regOfIdx 1#4) = some cx := hcx
  have en : bits_of_int (d : Int) 48 = BitVec.ofNat 48 d := by rw [bits_of_int_eq]; simp
  have hcm : (if logbitp_bits 3 rex = true then (63 : Int) else 31) = cmask rex := rfl
  have hcr := check_range_run 2 8 ((2 : Nat) : Int) (by omega) (by omega)
  rw [dispatch_shxd]
  cases l <;> simp only [shxdOpc, shxdSpec, Bool.false_eq_true, ↓reduceIte] at hspec ⊢ <;>
  cases u
  all_goals first
    | (rshxd16_intro_def; rshxd16_cl_pre; rshxd16_fin_def; done)
    | (rshxd16_intro_undef; rshxd16_cl_pre; rshxd16_fin_undef; done)

end KrakenRefinement.Model.T4
