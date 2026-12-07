import KrakenRefinement.Sim.Bridge.Flags
import KrakenRefinement.Model.Lib.AluSpec

/-!
# Bridge library: status flags for every ALU operation (Stage C1)

`FlagsAgree.upd`: when the model's new rflags is `updFlags f c p a z s o` (Model/Lib/AluSpec)
with each bit `bool_to_bits` of a Boolean, and Kraken's new status has the same six Booleans,
`FlagsAgree` holds after the step (DF kept). Every flag-setting form reduces to it once the
per-operation Booleans are shown equal (`subFlags_eq`, `rflagsMergeAF_logicFlags`, `addFlags`).
`status_from_result` unfolds Kraken's `StatusFlags.from_result` with PF in the model's form.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

theorem bool_to_bits_getLsbD (c : BitVec 1) : bool_to_bits (c.getLsbD 0) = c := by
  have : c = 0#1 ∨ c = 1#1 := by bv_omega
  rcases this with rfl | rfl <;> rfl

theorem updFlags_bits (f : BitVec 32) (c p a z s o : Bool) :
    let g := updFlags f (bool_to_bits c) (bool_to_bits p) (bool_to_bits a) (bool_to_bits z)
      (bool_to_bits s) (bool_to_bits o)
    g[0] = c ∧ g[2] = p ∧ g[4] = a ∧ g[6] = z ∧ g[7] = s ∧ g[11] = o ∧ g[10] = f[10] := by
  simp only [← BitVec.getLsbD_eq_getElem, updFlags, _update_rflagsbits_cf, _update_rflagsbits_pf,
    _update_rflagsbits_af, _update_rflagsbits_zf, _update_rflagsbits_sf, _update_rflagsbits_of]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp (disch := decide) only [getLsbD_update_bit_ne, getLsbD_update_bit_same,
    getLsbD_bool_to_bits]

variable [SailChoice]

/-- The model writes `updFlags` of six Booleans, Kraken's status holds the same six. -/
theorem FlagsAgree.upd {d d' : MachineData} {σ σ' : XState} (h : FlagsAgree d σ) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) (c p a z s o : Bool)
    (hf' : σ'.regs.get? .rflags = some (updFlags f (bool_to_bits c) (bool_to_bits p)
      (bool_to_bits a) (bool_to_bits z) (bool_to_bits s) (bool_to_bits o)))
    (hs : d'.status = ⟨c, p, a, z, s, o⟩)
    (hdf : d'.df = d.df) : FlagsAgree d' σ' := by
  obtain ⟨g, hg, -, -, -, -, -, -, h10⟩ := h
  rw [hf] at hg; cases hg
  obtain ⟨b0, b2, b4, b6, b7, b11, b10⟩ := updFlags_bits f c p a z s o
  exact ⟨_, hf', by rw [hs, hdf]; exact ⟨b0, b2, b4, b6, b7, b11, b10.trans h10⟩⟩

omit [SailChoice] in
/-- Kraken's `from_result` on a 64-bit value, PF in the model's `bitCount` form. -/
theorem status_from_result (v : BitVec 64) (r : StatusFlags.from_result.Remaining) :
    StatusFlags.from_result v r =
      ⟨r.cf, bitCount (v.toNat % 256) % 2 == 0, r.af, v == 0, v.msb, r.of⟩ := by
  simp only [StatusFlags.from_result, pf_eq]
  rfl

end KrakenRefinement.Sim
