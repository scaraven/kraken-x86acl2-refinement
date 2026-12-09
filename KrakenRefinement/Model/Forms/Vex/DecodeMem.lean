import KrakenRefinement.Model.Lib.Vex

/-!
# The model's VEX decode with a SIB byte

`vex2_decode_run`/`vex3_decode_run` (`Model/Lib/Vex.lean`) cover a ModRM byte without SIB, for
every `mod`. These are their twins for a ModRM byte that has a SIB byte (`rm = 100`, `mod ≠ 11`):
the decoder reads the SIB byte after ModRM and enters the map's executor one byte later, with it.
The displacement, if any, is read by the handler (`x86_effective_addr`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NopAlign KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.Vex

variable [SailChoice]

/-- `C5 b1`, then opcode `op` at `pc + T`, ModRM at `pc + T + 1` and SIB `sb` at `pc + T + 2`:
map `0F`. -/
theorem vex2_decode_sib_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (T : Nat)
    (hc : ∀ k ≤ T + 3, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hrep : _get_prefixes_rep pf = 0)
    (hopr : _get_prefixes_opr pf = 0) (hadr : _get_prefixes_adr pf = 0)
    {b1 op modrm sb : BitVec 8}
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 T)]? = some op)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 (T + 1))]? = some modrm)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 (T + 2))]? = some sb)
    (hmp : vex_opcode_modr_m_p (vp2 b1) op = true)
    (hys : x86_decode_sib_p modrm false = true) (sr : BitVec 48) :
    (vex_decode_and_execute .Mode_64bit sr ((pc + BitVec.ofNat 64 T).setWidth 48) pf 0#8
        (vp2 b1)).run σ =
      (vex_0f_execute .Mode_64bit sr ((pc + BitVec.ofNat 64 (T + 3)).setWidth 48) pf 0#8
        (vp2 b1) op modrm sb).run σ := by
  have hcT : Canonical (pc + BitVec.ofNat 64 T) := hc T (by omega)
  have hcT1 : Canonical (pc + BitVec.ofNat 64 (T + 1)) := hc (T + 1) (by omega)
  have hcT2 : Canonical (pc + BitVec.ofNat 64 (T + 2)) := hc (T + 2) (by omega)
  have hcT3 : Canonical (pc + BitVec.ofNat 64 (T + 3)) := hc (T + 3) (by omega)
  simp only [vex_decode_and_execute, run_bind, hlck, hrep, hopr, vp2_byte0, BitVec.reduceBEq,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, run_pure, Bool.false_and,
    rme08_fetch_run h hrip _ hb1, add_to_iptr_off σ pc T 1 hcT (by decide) hcT1, hmp,
    rme08_fetch_run h hrip _ hb2, add_to_iptr_off σ pc (T + 1) 1 hcT1 (by decide) hcT2,
    Bool.true_and, select_address_size, hadr, in_64bit_mode, Int.reduceBEq, Mk_modr_m, Mk_sib,
    hys, show T + 1 + 1 = T + 2 by omega, rme08_fetch_run h hrip _ hb3,
    add_to_iptr_off σ pc (T + 2) 1 hcT2 (by decide) hcT3, show T + 2 + 1 = T + 3 by omega,
    vex_prefixes_map_p]
  rfl

/-- `C4 b1 b2` (`b2` at `pc + T`), then opcode `op` at `pc + T + 1`, ModRM at `pc + T + 2` and
SIB `sb` at `pc + T + 3`, with map `m` (`0F` for `m = 1`, `0F 38` for `m = 2`). -/
theorem vex3_decode_sib_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (T : Nat)
    (hc : ∀ k ≤ T + 4, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hrep : _get_prefixes_rep pf = 0)
    (hopr : _get_prefixes_opr pf = 0) (hadr : _get_prefixes_adr pf = 0)
    {b1 b2 op modrm sb : BitVec 8}
    (hm : _get_vex3_byte1_m_mmmm b1 = 1#5 ∨ _get_vex3_byte1_m_mmmm b1 = 2#5)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 T)]? = some b2)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 (T + 1))]? = some op)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 (T + 2))]? = some modrm)
    (hb4 : σ.mem[memKey (pc + BitVec.ofNat 64 (T + 3))]? = some sb)
    (hmp : vex_opcode_modr_m_p (vp3 b1 b2) op = true)
    (hys : x86_decode_sib_p modrm false = true) (sr : BitVec 48) :
    (vex_decode_and_execute .Mode_64bit sr ((pc + BitVec.ofNat 64 T).setWidth 48) pf 0#8
        (vpPre 0xC4#8 b1)).run σ =
      ((if _get_vex3_byte1_m_mmmm b1 = 1#5 then vex_0f_execute else vex_0f38_execute)
        .Mode_64bit sr ((pc + BitVec.ofNat 64 (T + 4)).setWidth 48) pf 0#8
        (vp3 b1 b2) op modrm sb).run σ := by
  have hcT : Canonical (pc + BitVec.ofNat 64 T) := hc T (by omega)
  have hcT1 : Canonical (pc + BitVec.ofNat 64 (T + 1)) := hc (T + 1) (by omega)
  have hcT2 : Canonical (pc + BitVec.ofNat 64 (T + 2)) := hc (T + 2) (by omega)
  have hcT3 : Canonical (pc + BitVec.ofNat 64 (T + 3)) := hc (T + 3) (by omega)
  have hcT4 : Canonical (pc + BitVec.ofNat 64 (T + 4)) := hc (T + 4) (by omega)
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
      hys, show T + 1 + 1 = T + 2 by omega, show T + 2 + 1 = T + 3 by omega,
      rme08_fetch_run h hrip _ hb4, add_to_iptr_off σ pc (T + 3) 1 hcT3 (by decide) hcT4,
      show T + 3 + 1 = T + 4 by omega]
    rw [show _update_vex_prefixes_byte2 (vpPre 0xC4#8 b1) b2 = vp3 b1 b2 from rfl]
    simp only [vex_prefixes_map_p, vp3_byte0, vp3_byte1, Mk_vex3_byte1, hm]
    rfl

end KrakenRefinement.Model.Vex
