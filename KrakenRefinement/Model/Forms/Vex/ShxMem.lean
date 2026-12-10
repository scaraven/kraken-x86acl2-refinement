import KrakenRefinement.Model.Forms.Vex.Rorx
import KrakenRefinement.Model.Forms.MemSrc.Mulx

/-!
# Stage T2: `shlx`, `sarx`, `shrx`, `rorx` with any `r/m` source, model side

`x86_sarx_shlx_shrx` and `x86_rorx` (`Out/RotateAndShift.lean:278-378`) after the VEX decode,
stated for an operand read (as S5's `mulx64_exec_run`), so for a memory source as for a register
one. `shx64_run`/`shx32_run`/`rorx64_run`/`rorx32_run` (stage S1) are the register case.

* `shx64_exec_run`, `shx32_exec_run`: `reg := shxRes p b (cnt mod 64 / 32)`, where `b` is the
  operand's low 64 (32) bits; the operand read is `OperandRead` (`inst_ac? = true`, no immediate);
* `vex3_decode_sib_run3`: `vex3_decode_run3` (S1) with a SIB byte;
* `rorx64_exec_run`, `rorx32_exec_run`: the operand read with one immediate byte after the
  displacement (`num_imm_bytes = 1`, which places a `rip`-relative address after the immediate),
  then the immediate byte at `pc + L + n`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Unary2
open KrakenRefinement.Model.Shift2 KrakenRefinement.Model.AluImm KrakenRefinement.Model.MemSrc

namespace KrakenRefinement.Model.Vex

variable [SailChoice]

/-- An operand read of `rms` bytes with one immediate byte after the displacement (`rorx`). -/
abbrev OperandRead1 (σ : XState) (pc : BitVec 64) (L : Nat) (rms : Nat) (rex modrm sib : BitVec 8)
    (v : BitVec 512) (n : Nat) (a : BitVec 64) : Prop :=
  ∀ seg : Nat, (seg == 4 || seg == 5) = false →
    (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 rms true false seg false
      ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
      sib 1#3).run σ = .ok (v, (n : Int), a) σ

/-- The handler at 64 bits (VEX.W = 1) with the operand read `hrd`:
`reg := shxRes p b (vvvv mod 64)`. -/
theorem shx64_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp) (hw : d.w = 1#1) {p : Nat}
    (hp : p = 1 ∨ p = 2 ∨ p = 3) (hpp : d.pp = BitVec.ofNat 2 p)
    {rex modrm sib : BitVec 8} {v : BitVec 512} {a : BitVec 64}
    (hrd : OperandRead σ pc L 8 (bits_of_int d.rex 8) modrm sib v n a)
    {b : BitVec 64} (hb : Sail.BitVec.truncate v 64 = b) {c : BitVec 64}
    (hcnt : gprGet? σ.regs (regOfIdx (vex_vvvv_reg_index .Mode_64bit d.vvvv)) = some c) :
    (x86_sarx_shlx_shrx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf
        rex vp 0xF7#8 modrm sib).run σ = .ok ()
      { σ with regs := (gprSet σ.regs
          (regOfIdx (reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2))
          (shxRes p b (c.toNat % 64))).insert .rip (pc + BitVec.ofNat 64 (L + n)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en : bits_of_int (n : Int) 48 = BitVec.ofNat 48 n := bits_of_int_natCast n 48
  have hlog := h.log_register_writes
  simp only [x86_sarx_shlx_shrx, run_bind, select_segment_register_pf hseg hadr, in_64bit_mode,
    hd.w, hw, rex_byte_from_vex_eq hd, hadr, BitVec.reduceBEq]
  simp +decide only [↓reduceIte, run_pure]
  have e4 : (Sail.BitVec.truncate (c &&& bits_of_int 63 64) 6).toNat = c.toNat % 64 := by
    simp [Sail.BitVec.truncate, bits_of_int_eq]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  simp only [show Int.toNat 8 = 8 from rfl]
  simp only [hrd _ (seg_ok _), en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, rgfi_size8_run, hcnt, hb, hd.vvvv, hd.pp, hpp, run_pure]
  rw [← e4]
  generalize Sail.BitVec.truncate (c &&& bits_of_int 63 64) 6 = k
  rcases hp with rfl | rfl | rfl <;>
  simp +decide only [↓reduceIte, run_pure, run_bind, shlx_spec,
    shlx_spec_64, shrx_spec, shrx_spec_64, sarx_spec, sarx_spec_64]
  all_goals
    try rw [sar_res64]
    simp only [shl_res, shr_res, bits_toNatInt, shxRes, write_rgfi_size8_run _ _ _ hlog]
    exact write_iptr_run (σ := { σ with regs := gprSet σ.regs _ _ }) hcn (by
      rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)

/-- The handler at 32 bits (VEX.W = 0) with the operand read `hrd` (whose low 64 bits are the
32-bit `b` zero-extended): `reg := shxRes p b (vvvv mod 32)`, zero-extended. -/
theorem shx32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp) (hw : d.w = 0#1) {p : Nat}
    (hp : p = 1 ∨ p = 2 ∨ p = 3) (hpp : d.pp = BitVec.ofNat 2 p)
    {rex modrm sib : BitVec 8} {v : BitVec 512} {a : BitVec 64}
    (hrd : OperandRead σ pc L 4 (bits_of_int d.rex 8) modrm sib v n a)
    {b : BitVec 32} (hb : Sail.BitVec.truncate v 64 = b.setWidth 64) {c : BitVec 64}
    (hcnt : gprGet? σ.regs (regOfIdx (vex_vvvv_reg_index .Mode_64bit d.vvvv)) = some c) :
    (x86_sarx_shlx_shrx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf
        rex vp 0xF7#8 modrm sib).run σ = .ok ()
      { σ with regs := (gprSet σ.regs
          (regOfIdx (reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2))
          (BitVec.setWidth 64 (shxRes p b (c.toNat % 32)))).insert .rip (pc +
            BitVec.ofNat 64 (L + n)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en : bits_of_int (n : Int) 48 = BitVec.ofNat 48 n := bits_of_int_natCast n 48
  have hlog := h.log_register_writes
  simp only [x86_sarx_shlx_shrx, run_bind, select_segment_register_pf hseg hadr, in_64bit_mode,
    hd.w, hw, rex_byte_from_vex_eq hd, hadr, BitVec.reduceBEq]
  simp +decide only [↓reduceIte, run_pure]
  have e4 : (Sail.BitVec.truncate (((c.setWidth 32).setWidth 64) &&& bits_of_int 31 64) 6).toNat =
      c.toNat % 32 := by
    simp [Sail.BitVec.truncate, bits_of_int_eq]
    rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  simp only [show Int.toNat 4 = 4 from rfl]
  simp only [hrd _ (seg_ok _), en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, rgfi_size4_run, hcnt, hb, hd.vvvv, hd.pp, hpp, run_pure]
  have ez : ∀ x : BitVec 32,
      BitVec.setWidth 64 (BitVec.setWidth 32 (Sail.BitVec.zeroExtend x 64)) = x.setWidth 64 := by
    intro x; apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.zeroExtend]
  rw [← e4]
  generalize Sail.BitVec.truncate (((c.setWidth 32).setWidth 64) &&& bits_of_int 31 64) 6 = k
  rcases hp with rfl | rfl | rfl <;>
  simp +decide only [↓reduceIte, run_pure, run_bind, shlx_spec,
    shlx_spec_32, shrx_spec, shrx_spec_32, sarx_spec, sarx_spec_32,
    trunc_setWidth32]
  all_goals
    try rw [sar_res32]
    simp only [shl_res32, shr_res32, bits_toNatInt32, shxRes, write_rgfi_size4_run _ _ _ hlog,
      ez]
    exact write_iptr_run (σ := { σ with regs := gprSet σ.regs _ _ }) hcn (by
      rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)

/-- `rorx` at 64 bits (VEX.W = 1) with the operand read `hrd` and the immediate byte `ib` at
`pc + L + n`: `reg := b.rotateRight (ib mod 64)`. -/
theorem rorx64_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n + 1 ≤ 15)
    (hc : ∀ k ≤ L + n + 1, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp) (hw : d.w = 1#1)
    {rex modrm sib ib : BitVec 8} {v : BitVec 512} {a : BitVec 64}
    (hrd : OperandRead1 σ pc L 8 (bits_of_int d.rex 8) modrm sib v n a)
    {b : BitVec 64} (hb : Sail.BitVec.truncate v 64 = b)
    (hib : σ.mem[memKey (pc + BitVec.ofNat 64 (L + n))]? = some ib) :
    (x86_rorx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf
        rex vp 0xF0#8 modrm sib).run σ = .ok ()
      { σ with regs := (gprSet σ.regs
          (regOfIdx (reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2))
          (b.rotateRight (ib.toNat % 64))).insert .rip (pc + BitVec.ofNat 64 (L + n + 1)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (by omega)
  have hcn1 : Canonical (pc + BitVec.ofNat 64 (L + n + 1)) := hc (L + n + 1) (Nat.le_refl _)
  have en : bits_of_int (n : Int) 48 = BitVec.ofNat 48 n := bits_of_int_natCast n 48
  have hlog := h.log_register_writes
  simp only [x86_rorx, run_bind, select_segment_register_pf hseg hadr, in_64bit_mode,
    hd.w, hw, rex_byte_from_vex_eq hd, hadr, BitVec.reduceBEq]
  simp +decide only [↓reduceIte, run_pure]
  simp only [show Int.toNat 8 = 8 from rfl]
  simp only [hrd _ (seg_ok _), en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    rme08_fetch_run h hrip _ hib, add_to_iptr_off σ pc (L + n) 1 hcn (by decide) hcn1,
    check_instruction_length_ok (L + n + 1) hLn hc0 hcn1, is_some, Bool.false_eq_true,
    ↓reduceIte, hb, rorx_spec_8]
  rw [run_bind, write_rgfi_size8_run _ _ _ hlog]
  exact write_iptr_run (σ := { σ with regs := gprSet σ.regs _ _ }) hcn1 (by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)

/-- `rorx` at 32 bits (VEX.W = 0) with the operand read `hrd` (whose low 64 bits are the 32-bit
`b` zero-extended) and the immediate byte `ib` at `pc + L + n`: `reg := b.rotateRight (ib mod
32)`, zero-extended. -/
theorem rorx32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n + 1 ≤ 15)
    (hc : ∀ k ≤ L + n + 1, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp) (hw : d.w = 0#1)
    {rex modrm sib ib : BitVec 8} {v : BitVec 512} {a : BitVec 64}
    (hrd : OperandRead1 σ pc L 4 (bits_of_int d.rex 8) modrm sib v n a)
    {b : BitVec 32} (hb : Sail.BitVec.truncate v 64 = b.setWidth 64)
    (hib : σ.mem[memKey (pc + BitVec.ofNat 64 (L + n))]? = some ib) :
    (x86_rorx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf
        rex vp 0xF0#8 modrm sib).run σ = .ok ()
      { σ with regs := (gprSet σ.regs
          (regOfIdx (reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2))
          (BitVec.setWidth 64 (b.rotateRight (ib.toNat % 32)))).insert .rip (pc +
            BitVec.ofNat 64 (L + n + 1)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (by omega)
  have hcn1 : Canonical (pc + BitVec.ofNat 64 (L + n + 1)) := hc (L + n + 1) (Nat.le_refl _)
  have en : bits_of_int (n : Int) 48 = BitVec.ofNat 48 n := bits_of_int_natCast n 48
  have hlog := h.log_register_writes
  simp only [x86_rorx, run_bind, select_segment_register_pf hseg hadr, in_64bit_mode,
    hd.w, hw, rex_byte_from_vex_eq hd, hadr, BitVec.reduceBEq]
  simp +decide only [↓reduceIte, run_pure]
  simp only [show Int.toNat 4 = 4 from rfl]
  simp only [hrd _ (seg_ok _), en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    rme08_fetch_run h hrip _ hib, add_to_iptr_off σ pc (L + n) 1 hcn (by decide) hcn1,
    check_instruction_length_ok (L + n + 1) hLn hc0 hcn1, is_some, Bool.false_eq_true,
    ↓reduceIte, hb]
  rw [run_bind, write_rgfi_size4_run _ _ _ hlog, rorx_spec_4]
  exact write_iptr_run (σ := { σ with regs := gprSet σ.regs _ _ }) hcn1 (by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)

/-- `vex3_decode_run3` with a SIB byte at `pc + T + 3` (map `0F3A`). -/
theorem vex3_decode_sib_run3 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (T : Nat)
    (hc : ∀ k ≤ T + 4, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hrep : _get_prefixes_rep pf = 0)
    (hopr : _get_prefixes_opr pf = 0) (hadr : _get_prefixes_adr pf = 0)
    {b1 b2 op modrm sb : BitVec 8} (hm : _get_vex3_byte1_m_mmmm b1 = 3#5)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 T)]? = some b2)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 (T + 1))]? = some op)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 (T + 2))]? = some modrm)
    (hb4 : σ.mem[memKey (pc + BitVec.ofNat 64 (T + 3))]? = some sb)
    (hmp : vex_opcode_modr_m_p (vp3 b1 b2) op = true)
    (hys : x86_decode_sib_p modrm false = true) (sr : BitVec 48) :
    (vex_decode_and_execute .Mode_64bit sr ((pc + BitVec.ofNat 64 T).setWidth 48) pf 0#8
        (vpPre 0xC4#8 b1)).run σ =
      (vex_0f3a_execute .Mode_64bit sr ((pc + BitVec.ofNat 64 (T + 4)).setWidth 48) pf 0#8
        (vp3 b1 b2) op modrm sb).run σ := by
  have hcT : Canonical (pc + BitVec.ofNat 64 T) := hc T (by omega)
  have hcT1 : Canonical (pc + BitVec.ofNat 64 (T + 1)) := hc (T + 1) (by omega)
  have hcT2 : Canonical (pc + BitVec.ofNat 64 (T + 2)) := hc (T + 2) (by omega)
  have hcT3 : Canonical (pc + BitVec.ofNat 64 (T + 3)) := hc (T + 3) (by omega)
  have hcT4 : Canonical (pc + BitVec.ofNat 64 (T + 4)) := hc (T + 4) (by omega)
  have hmp' : vex_opcode_modr_m_p (_update_vex_prefixes_byte2 (vpPre 0xC4#8 b1) b2) op = true :=
    hmp
  simp only [vex_decode_and_execute, run_bind, hlck, hrep, hopr, vpPre_byte0, vpPre_byte1,
    BitVec.reduceBEq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, run_pure,
    Bool.true_and, Mk_vex3_byte1, hm, Bool.or_true, Bool.not_true,
    rme08_fetch_run h hrip _ hb1, add_to_iptr_off σ pc T 1 hcT (by decide) hcT1,
    rme08_fetch_run h hrip _ hb2, add_to_iptr_off σ pc (T + 1) 1 hcT1 (by decide) hcT2, hmp',
    rme08_fetch_run h hrip _ hb3, add_to_iptr_off σ pc (T + 2) 1 hcT2 (by decide) hcT3,
    select_address_size, hadr, in_64bit_mode, Int.reduceBEq, Mk_modr_m, Mk_sib,
    hys, show T + 1 + 1 = T + 2 by omega, show T + 2 + 1 = T + 3 by omega,
    rme08_fetch_run h hrip _ hb4, add_to_iptr_off σ pc (T + 3) 1 hcT3 (by decide) hcT4,
    show T + 3 + 1 = T + 4 by omega]
  rw [show _update_vex_prefixes_byte2 (vpPre 0xC4#8 b1) b2 = vp3 b1 b2 from rfl]
  simp only [vex_prefixes_map_p, vp3_byte0, vp3_byte1, Mk_vex3_byte1, hm]
  rfl

end KrakenRefinement.Model.Vex
