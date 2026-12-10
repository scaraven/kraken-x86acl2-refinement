import KrakenRefinement.Model.Forms.NarrowMem.Decode
import KrakenRefinement.Model.Lib.Zmm

/-!
# The model's VEX decode path (EXTEND-ABC §4.1)

`x86_fetch_decode_execute` sends a `C5`/`C4` byte to `vex_decode_and_execute`, which reads the
rest of the prefix, the opcode, ModRM and SIB, and calls the map's executor `vex_0f_execute` or
`vex_0f38_execute`. Those are if-chains on the opcode whose conditions read the prefix through
the monadic getters `vex_get_vvvv`, `vex_get_l`, `vex_get_pp`, `vex_get_r`.

The lemmas here are stated for an abstract prefix vector `vp` together with a record of its
decoded fields (`VexDec`, `VexDec.Holds`): the getters return the record's fields. The two- and
three-byte prefix vectors the decoder builds (`vp2`, `vp3`) satisfy `Holds` for the record of
their bytes (`dec2_holds`, `dec3_holds`), so the dispatch and handler lemmas are proved once for
both encodings.

* `fde_vex_run`: fetch and prefix scan up to `vex_decode_and_execute`;
* `vex2_decode_run`, `vex3_decode_run`, `vex2_decode_plain_run`, `vex3_decode_plain_run`: the
  rest of the prefix, the opcode and ModRM (mod = 11, or no ModRM) up to the map executor;
* `VexDec`, `VexDec.Holds`, `VexDec.rex`, `rex_byte_from_vex_eq`: the decoded fields and the
  REX value the handlers compute from them.

The VEX register accessors (register types 2 and 3: the bits above the operand are cleared) are
`zmmi_size_run` and `write_zmmi_size_run` in `Model/Lib/Zmm.lean`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NopAlign KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.Vex

/-! ## Prefix vectors -/

/-- The prefix vector after the first two prefix bytes `b0 b1`. -/
def vpPre (b0 b1 : BitVec 8) : BitVec 24 :=
  _update_vex_prefixes_byte1 (_update_vex_prefixes_byte0 (Mk_vex_prefixes 0#24) b0) b1

/-- The prefix vector of a two-byte VEX prefix `C5 b1`. -/
def vp2 (b1 : BitVec 8) : BitVec 24 := vpPre 0xC5#8 b1

/-- The prefix vector of a three-byte VEX prefix `C4 b1 b2`. -/
def vp3 (b1 b2 : BitVec 8) : BitVec 24 := _update_vex_prefixes_byte2 (vpPre 0xC4#8 b1) b2

macro "vp_field" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [vpPre, vp2, vp3, Mk_vex_prefixes, _get_vex_prefixes_byte0, _get_vex_prefixes_byte1,
    _get_vex_prefixes_byte2, _update_vex_prefixes_byte0, _update_vex_prefixes_byte1,
    _update_vex_prefixes_byte2, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    Sail.BitVec.extractLsb]
  try (have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
       rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all <;> omega)))

theorem vpPre_byte0 (b0 b1 : BitVec 8) : _get_vex_prefixes_byte0 (vpPre b0 b1) = b0 := by
  vp_field
theorem vpPre_byte1 (b0 b1 : BitVec 8) : _get_vex_prefixes_byte1 (vpPre b0 b1) = b1 := by
  vp_field
theorem vp2_byte0 (b1 : BitVec 8) : _get_vex_prefixes_byte0 (vp2 b1) = 0xC5#8 := by vp_field
theorem vp2_byte1 (b1 : BitVec 8) : _get_vex_prefixes_byte1 (vp2 b1) = b1 := by vp_field
theorem vp3_byte0 (b1 b2 : BitVec 8) : _get_vex_prefixes_byte0 (vp3 b1 b2) = 0xC4#8 := by vp_field
theorem vp3_byte1 (b1 b2 : BitVec 8) : _get_vex_prefixes_byte1 (vp3 b1 b2) = b1 := by vp_field
theorem vp3_byte2 (b1 b2 : BitVec 8) : _get_vex_prefixes_byte2 (vp3 b1 b2) = b2 := by vp_field


/-! ## The decoded fields -/

theorem l_cases (l : BitVec 1) : l = 0#1 ∨ l = 1#1 := by
  have := l.isLt; rcases l with ⟨⟨_ | _ | n, h⟩⟩ <;> simp_all <;> omega

/-- The fields of a VEX prefix as the model's getters return them (`r`, `x`, `b`, `vvvv` are
stored inverted; `w` is 0 for the two-byte form). -/
structure VexDec where
  r : BitVec 1
  x : BitVec 1
  b : BitVec 1
  w : BitVec 1
  vvvv : BitVec 4
  l : BitVec 1
  pp : BitVec 2

variable [SailChoice]

/-- `vp` has the decoded fields `d`. -/
structure VexDec.Holds (d : VexDec) (vp : BitVec 24) : Prop where
  r : vex_get_r vp = pure d.r
  x : vex_get_x vp = d.x
  b : vex_get_b vp = d.b
  w : vex_get_w vp = d.w
  vvvv : vex_get_vvvv vp = pure d.vvvv
  l : vex_get_l vp = pure d.l
  pp : vex_get_pp vp = pure d.pp

/-- The fields of `C5 b1`. -/
def dec2 (b1 : BitVec 8) : VexDec :=
  { r := _get_vex2_byte1_r b1, x := 1, b := 1, w := 0, vvvv := _get_vex2_byte1_vvvv b1,
    l := _get_vex2_byte1_l b1, pp := _get_vex2_byte1_pp b1 }

/-- The fields of `C4 b1 b2`. -/
def dec3 (b1 b2 : BitVec 8) : VexDec :=
  { r := _get_vex3_byte1_r b1, x := _get_vex3_byte1_x b1, b := _get_vex3_byte1_b b1,
    w := _get_vex3_byte2_w b2, vvvv := _get_vex3_byte2_vvvv b2, l := _get_vex3_byte2_l b2,
    pp := _get_vex3_byte2_pp b2 }

theorem dec2_holds (b1 : BitVec 8) : (dec2 b1).Holds (vp2 b1) := by
  constructor <;>
  simp +decide [vex_get_r, vex_get_x, vex_get_b, vex_get_w, vex_get_vvvv, vex_get_l, vex_get_pp,
    vp2_byte0, vp2_byte1, dec2, Mk_vex2_byte1]

theorem dec3_holds (b1 b2 : BitVec 8) : (dec3 b1 b2).Holds (vp3 b1 b2) := by
  constructor <;>
  simp +decide [vex_get_r, vex_get_x, vex_get_b, vex_get_w, vex_get_vvvv, vex_get_l, vex_get_pp,
    vp3_byte0, vp3_byte1, vp3_byte2, dec3, Mk_vex3_byte1, Mk_vex3_byte2]

/-- The REX value the handlers rebuild from the prefix. -/
def VexDec.rex (d : VexDec) : Int :=
  64 + ((if d.w == 0#1 then 0 else 8) + ((if d.r == 1#1 then 0 else 4) +
    ((if d.x == 1#1 then 0 else 2) + (if d.b == 1#1 then 0 else 1))))

theorem rex_byte_from_vex_eq {d : VexDec} {vp : BitVec 24} (hd : d.Holds vp) :
    rex_byte_from_vex_prefixes .Mode_64bit vp = pure d.rex := by
  simp only [rex_byte_from_vex_prefixes, in_64bit_mode, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, hd.w, hd.r, hd.x, hd.b, pure_bind, VexDec.rex]


/-! ## Fetch and decode -/

/-- After a `p`-byte prefix scan ending at a `C5`/`C4` byte `b0` at `pc + p`, the model reads the
next byte `b1` and enters `vex_decode_and_execute` with the prefix vector of `b0 b1`. -/
theorem fde_vex_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (p : Nat) (hp : p + 2 ≤ 15)
    (hc : ∀ k ≤ p + 2, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52} {rex b0 b1 : BitVec 8}
    (hpre : (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ = .ok (pf, rex) σ)
    (hnum : _get_prefixes_num pf = BitVec.ofNat 4 p) (hnxt : _get_prefixes_nxt pf = b0)
    (hvex : (b0 == 0xC5#8 || b0 == 0xC4#8) = true)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 (p + 1))]? = some b1) :
    (x86_fetch_decode_execute ()).run σ =
      (vex_decode_and_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 (p + 2)).setWidth 48) pf rex
        (vpPre b0 b1)).run σ := by
  unfold vpPre
  have hc0 : Canonical pc := canonical_of_offsets hc
  simp only [x86_fetch_decode_execute, run_bind, ms_run h, fault_run h, readReg_run h.app_view,
    readReg_run h.inhibit, x86_operation_mode_run h, read_iptr, read_rip_run hrip, in_64bit_mode,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, run_pure, hpre, Mk_prefixes, hnum, hnxt]
  rw [show (1 + BitVec.toNatInt (BitVec.ofNat 4 p) : Int) = ((p + 1 : Nat) : Int) by
      simp [BitVec.toNatInt, Nat.mod_eq_of_lt (show p < 2 ^ 4 by omega)]; omega,
    bits_of_int_natCast, add_to_iptr_run σ (p + 1) hc0 (by omega) (hc (p + 1) (by omega))]
  simp only [run_bind, hvex, ↓reduceIte, rme08_fetch_run h hrip _ hb1, Bool.true_and,
    Bool.true_or, add_to_iptr_off σ pc (p + 1) 1 (hc (p + 1) (by omega)) (by decide)
      (hc (p + 2) (by omega)), show p + 1 + 1 = p + 2 by omega]
  cases (vex_decode_and_execute .Mode_64bit (pc.setWidth 48)
    ((pc + BitVec.ofNat 64 (p + 2)).setWidth 48) pf rex
    (_update_vex_prefixes_byte1 (_update_vex_prefixes_byte0 (Mk_vex_prefixes 0#24) b0)
      b1)).run σ <;> rfl


/-- The two-byte prefix `C5 b1`, then opcode `op` at `pc + T` and ModRM at `pc + T + 1` (no SIB):
map `0F`. -/
theorem vex2_decode_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (T : Nat)
    (hc : ∀ k ≤ T + 2, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hrep : _get_prefixes_rep pf = 0)
    (hopr : _get_prefixes_opr pf = 0) (hadr : _get_prefixes_adr pf = 0)
    {b1 op modrm : BitVec 8}
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 T)]? = some op)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 (T + 1))]? = some modrm)
    (hmp : vex_opcode_modr_m_p (vp2 b1) op = true)
    (hns : x86_decode_sib_p modrm false = false) (sr : BitVec 48) :
    (vex_decode_and_execute .Mode_64bit sr ((pc + BitVec.ofNat 64 T).setWidth 48) pf 0#8
        (vp2 b1)).run σ =
      (vex_0f_execute .Mode_64bit sr ((pc + BitVec.ofNat 64 (T + 2)).setWidth 48) pf 0#8
        (vp2 b1) op modrm 0#8).run σ := by
  have hcT : Canonical (pc + BitVec.ofNat 64 T) := hc T (by omega)
  have hcT1 : Canonical (pc + BitVec.ofNat 64 (T + 1)) := hc (T + 1) (by omega)
  have hcT2 : Canonical (pc + BitVec.ofNat 64 (T + 2)) := hc (T + 2) (by omega)
  simp only [vex_decode_and_execute, run_bind, hlck, hrep, hopr, vp2_byte0, BitVec.reduceBEq,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, run_pure, Bool.false_and,
    rme08_fetch_run h hrip _ hb1, add_to_iptr_off σ pc T 1 hcT (by decide) hcT1, hmp,
    rme08_fetch_run h hrip _ hb2, add_to_iptr_off σ pc (T + 1) 1 hcT1 (by decide) hcT2,
    Bool.true_and, select_address_size, hadr, in_64bit_mode, Int.reduceBEq, Mk_modr_m, Mk_sib,
    hns, show T + 1 + 1 = T + 2 by omega, vex_prefixes_map_p]
  rfl


/-- The three-byte prefix `C4 b1 b2` (`b2` at `pc + T`), then opcode `op` at `pc + T + 1` and
ModRM at `pc + T + 2` (no SIB), with map `m` (`0F` for `m = 1`, `0F 38` for `m = 2`). -/
theorem vex3_decode_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (T : Nat)
    (hc : ∀ k ≤ T + 3, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hrep : _get_prefixes_rep pf = 0)
    (hopr : _get_prefixes_opr pf = 0) (hadr : _get_prefixes_adr pf = 0)
    {b1 b2 op modrm : BitVec 8}
    (hm : _get_vex3_byte1_m_mmmm b1 = 1#5 ∨ _get_vex3_byte1_m_mmmm b1 = 2#5)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 T)]? = some b2)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 (T + 1))]? = some op)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 (T + 2))]? = some modrm)
    (hmp : vex_opcode_modr_m_p (vp3 b1 b2) op = true)
    (hns : x86_decode_sib_p modrm false = false) (sr : BitVec 48) :
    (vex_decode_and_execute .Mode_64bit sr ((pc + BitVec.ofNat 64 T).setWidth 48) pf 0#8
        (vpPre 0xC4#8 b1)).run σ =
      ((if _get_vex3_byte1_m_mmmm b1 = 1#5 then vex_0f_execute else vex_0f38_execute)
        .Mode_64bit sr ((pc + BitVec.ofNat 64 (T + 3)).setWidth 48) pf 0#8
        (vp3 b1 b2) op modrm 0#8).run σ := by
  have hcT : Canonical (pc + BitVec.ofNat 64 T) := hc T (by omega)
  have hcT1 : Canonical (pc + BitVec.ofNat 64 (T + 1)) := hc (T + 1) (by omega)
  have hcT2 : Canonical (pc + BitVec.ofNat 64 (T + 2)) := hc (T + 2) (by omega)
  have hcT3 : Canonical (pc + BitVec.ofNat 64 (T + 3)) := hc (T + 3) (by omega)
  have hmp' : vex_opcode_modr_m_p (_update_vex_prefixes_byte2 (vpPre 0xC4#8 b1) b2) op = true :=
    hmp
  rcases hm with hm | hm <;>
  · simp only [vex_decode_and_execute, run_bind, hlck, hrep, hopr, vpPre_byte0, vpPre_byte1,
      BitVec.reduceBEq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, run_pure,
      Bool.true_and, Mk_vex3_byte1, hm, Bool.true_or, Bool.or_true, Bool.not_true,
      rme08_fetch_run h hrip _ hb1, add_to_iptr_off σ pc T 1 hcT (by decide) hcT1,
      rme08_fetch_run h hrip _ hb2, add_to_iptr_off σ pc (T + 1) 1 hcT1 (by decide) hcT2, hmp',
      rme08_fetch_run h hrip _ hb3, add_to_iptr_off σ pc (T + 2) 1 hcT2 (by decide) hcT3,
      select_address_size, hadr, in_64bit_mode, Int.reduceBEq, Mk_modr_m, Mk_sib,
      hns, show T + 1 + 1 = T + 2 by omega, show T + 2 + 1 = T + 3 by omega]
    rw [show _update_vex_prefixes_byte2 (vpPre 0xC4#8 b1) b2 = vp3 b1 b2 from rfl]
    simp only [vex_prefixes_map_p, vp3_byte0, vp3_byte1, Mk_vex3_byte1, hm]
    rfl


/-- `C5 b1` and an opcode `op` at `pc + T` without ModRM (`vzeroupper`): map `0F`. -/
theorem vex2_decode_plain_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (T : Nat)
    (hc : ∀ k ≤ T + 1, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hrep : _get_prefixes_rep pf = 0)
    (hopr : _get_prefixes_opr pf = 0) (hadr : _get_prefixes_adr pf = 0) {b1 op : BitVec 8}
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 T)]? = some op)
    (hmp : vex_opcode_modr_m_p (vp2 b1) op = false) (sr : BitVec 48) :
    (vex_decode_and_execute .Mode_64bit sr ((pc + BitVec.ofNat 64 T).setWidth 48) pf 0#8
        (vp2 b1)).run σ =
      (vex_0f_execute .Mode_64bit sr ((pc + BitVec.ofNat 64 (T + 1)).setWidth 48) pf 0#8
        (vp2 b1) op 0#8 0#8).run σ := by
  have hcT : Canonical (pc + BitVec.ofNat 64 T) := hc T (by omega)
  have hcT1 : Canonical (pc + BitVec.ofNat 64 (T + 1)) := hc (T + 1) (by omega)
  simp only [vex_decode_and_execute, run_bind, hlck, hrep, hopr, vp2_byte0, BitVec.reduceBEq,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, run_pure, Bool.false_and,
    rme08_fetch_run h hrip _ hb1, add_to_iptr_off σ pc T 1 hcT (by decide) hcT1, hmp,
    Mk_modr_m, Mk_sib, vex_prefixes_map_p, select_address_size, hadr, in_64bit_mode,
    Int.reduceBEq]
  rfl

/-- `C4 b1 b2` with map `0F` (`b2` at `pc + T`) and an opcode `op` at `pc + T + 1` without
ModRM. -/
theorem vex3_decode_plain_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (T : Nat)
    (hc : ∀ k ≤ T + 2, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hrep : _get_prefixes_rep pf = 0)
    (hopr : _get_prefixes_opr pf = 0) (hadr : _get_prefixes_adr pf = 0) {b1 b2 op : BitVec 8}
    (hm : _get_vex3_byte1_m_mmmm b1 = 1#5)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 T)]? = some b2)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 (T + 1))]? = some op)
    (hmp : vex_opcode_modr_m_p (vp3 b1 b2) op = false) (sr : BitVec 48) :
    (vex_decode_and_execute .Mode_64bit sr ((pc + BitVec.ofNat 64 T).setWidth 48) pf 0#8
        (vpPre 0xC4#8 b1)).run σ =
      (vex_0f_execute .Mode_64bit sr ((pc + BitVec.ofNat 64 (T + 2)).setWidth 48) pf 0#8
        (vp3 b1 b2) op 0#8 0#8).run σ := by
  have hcT : Canonical (pc + BitVec.ofNat 64 T) := hc T (by omega)
  have hcT1 : Canonical (pc + BitVec.ofNat 64 (T + 1)) := hc (T + 1) (by omega)
  have hcT2 : Canonical (pc + BitVec.ofNat 64 (T + 2)) := hc (T + 2) (by omega)
  have hmp' : vex_opcode_modr_m_p (_update_vex_prefixes_byte2 (vpPre 0xC4#8 b1) b2) op = false :=
    hmp
  simp only [vex_decode_and_execute, run_bind, hlck, hrep, hopr, vpPre_byte0, vpPre_byte1,
    BitVec.reduceBEq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, run_pure,
    Bool.true_and, Mk_vex3_byte1, hm, Bool.true_or, Bool.not_true,
    rme08_fetch_run h hrip _ hb1, add_to_iptr_off σ pc T 1 hcT (by decide) hcT1,
    rme08_fetch_run h hrip _ hb2, add_to_iptr_off σ pc (T + 1) 1 hcT1 (by decide) hcT2, hmp',
    Bool.false_and, Mk_modr_m, Mk_sib, show T + 1 + 1 = T + 2 by omega, select_address_size,
    hadr, in_64bit_mode, Int.reduceBEq]
  rw [show _update_vex_prefixes_byte2 (vpPre 0xC4#8 b1) b2 = vp3 b1 b2 from rfl]
  simp only [vex_prefixes_map_p, vp3_byte0, vp3_byte1, Mk_vex3_byte1, hm]
  rfl

end KrakenRefinement.Model.Vex
