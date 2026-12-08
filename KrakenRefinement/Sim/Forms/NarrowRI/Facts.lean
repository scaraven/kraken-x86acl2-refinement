import KrakenRefinement.Sim.Forms.NarrowRI.Enc
import KrakenRefinement.Sim.Forms.Narrow.RR
import KrakenRefinement.Model.Forms.NarrowRI.Exec

/-!
# Stage E11 (`NarrowRI`): facts about the general opcodes

* `giOpc_facts`, `op83_facts`: the general opcodes (`80 81 83 F6 F7`) decode with a ModRM byte;
* `gi_dispatch`, `dispatch83`: they reach the E-I handler with the operation number `o.n`;
* `ei_size`, `ei_size83`: the operand and immediate sizes the model selects for them.
The accumulator opcodes and the immediate values are in `RI.lean`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Narrow KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Model.AluImm KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Narrow

theorem giOpc_facts (o : BOp) {w : Width} (hw : Narrow w) : OpFacts (giOpc o w) := by
  rcases hw with rfl | rfl <;> cases o <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem op83_facts : OpFacts 0x83 := ⟨by decide, by decide, by decide, by decide, by decide⟩

variable [SailChoice]

theorem gi_dispatch (o : BOp) {w : Width} (hw : Narrow w) (pf : BitVec 52) (rex modrm : BitVec 8)
    (hlck : _get_prefixes_lck pf = 0) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 o.digit)
    (sr tr : BitVec 48) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex (giOpc o w).toBitVec modrm 0#8 =
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i o.n .Mode_64bit sr tr pf rex
        (giOpc o w).toBitVec modrm 0#8 := by
  rcases hw with rfl | rfl <;> cases o
  all_goals first
    | (rw [show (giOpc .test .W8).toBitVec = 0xF6#8 from rfl, dispatch_F6_raw,
        grp3_test _ _ _ _ _ _ _ _ hlck (by rw [hreg]; rfl)]; rfl)
    | (rw [show (giOpc .test .W16).toBitVec = 0xF7#8 from rfl, dispatch_F7_raw,
        grp3_test _ _ _ _ _ _ _ _ hlck (by rw [hreg]; rfl)]; rfl)
    | (rw [show (giOpc _ .W8).toBitVec = 0x80#8 from rfl, dispatch_80_raw,
        grp1Chain_eq _ _ _ _ _ _ _ _ hlck, hreg]; rfl)
    | (rw [show (giOpc _ .W16).toBitVec = 0x81#8 from rfl, dispatch_81_raw,
        grp1Chain_eq _ _ _ _ _ _ _ _ hlck, hreg]; rfl)

set_option maxRecDepth 4000 in
theorem dispatch83 (o : BOp) (pf : BitVec 52) (rex modrm : BitVec 8)
    (hlck : _get_prefixes_lck pf = 0) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 o.digit)
    (ht : o ≠ .test) (sr tr : BitVec 48) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex (0x83 : UInt8).toBitVec modrm 0#8 =
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i o.n .Mode_64bit sr tr pf rex
        (0x83 : UInt8).toBitVec modrm 0#8 := by
  rw [show (0x83 : UInt8).toBitVec = 0x83#8 from rfl, dispatch_83_raw,
    grp1Chain_eq _ _ _ _ _ _ _ _ hlck, hreg]
  congr 1
  cases o <;> first | rfl | exact absurd rfl ht

theorem ei_size (o : BOp) {w : Width} (hw : Narrow w) {rex : BitVec 8}
    (hW : logbitp_bits 3 rex = false) {pf : BitVec 52}
    (hopr : _get_prefixes_opr pf = if (Enc.opsz w).1 = [] then 0#8 else 0x66#8) (σ : XState) :
    (select_operand_size .Mode_64bit (((giOpc o w).toBitVec == 0x80#8) ||
      (((giOpc o w).toBitVec == 0x82#8) || ((giOpc o w).toBitVec == 0xF6#8))) rex false pf false
        false false).run σ = .ok ((wsz w : Nat) : Int) σ ∧
    (select_operand_size .Mode_64bit (((giOpc o w).toBitVec == 0x80#8) ||
      (((giOpc o w).toBitVec == 0x82#8) || (((giOpc o w).toBitVec == 0x83#8) ||
        ((giOpc o w).toBitVec == 0xF6#8)))) rex true pf false false false).run σ =
          .ok ((wsz w : Nat) : Int) σ := by
  rcases hw with rfl | rfl <;> cases o <;>
    simp [select_operand_size, in_64bit_mode, hW, hopr, giOpc, Enc.opsz, wsz] <;> rfl

theorem ei_size83 {rex : BitVec 8} (hW : logbitp_bits 3 rex = false) {pf : BitVec 52}
    (hopr : _get_prefixes_opr pf = 0x66#8) (σ : XState) :
    (select_operand_size .Mode_64bit (((0x83 : UInt8).toBitVec == 0x80#8) ||
      (((0x83 : UInt8).toBitVec == 0x82#8) || ((0x83 : UInt8).toBitVec == 0xF6#8))) rex false pf
        false false false).run σ = .ok ((2 : Nat) : Int) σ ∧
    (select_operand_size .Mode_64bit (((0x83 : UInt8).toBitVec == 0x80#8) ||
      (((0x83 : UInt8).toBitVec == 0x82#8) || (((0x83 : UInt8).toBitVec == 0x83#8) ||
        ((0x83 : UInt8).toBitVec == 0xF6#8)))) rex true pf false false false).run σ =
          .ok ((1 : Nat) : Int) σ := by
  constructor <;> simp [select_operand_size, in_64bit_mode, hW, hopr] <;> rfl

end KrakenRefinement.Sim.Narrow
