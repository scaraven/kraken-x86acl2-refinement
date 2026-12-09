import KrakenRefinement.Model.Lib.RipRelAt
import KrakenRefinement.Model.Sib
import KrakenRefinement.Model.Forms.NarrowMem.Store

/-!
# Stage S7 library (model side): the effective address of every 64-bit addressing mode

The model's `x86_effective_addr` at address size 64 (no `67` prefix), with the number of
immediate bytes after the displacement `k` (the model's `num_imm_bytes`) arbitrary:

* `effaddr_rip_k_run`: ModRM mod = 00, r/m = 101 (rip-relative). The disp32 is at `pc + L`; the
  address is `pc + (L + 4 + k) + disp`, the end of the instruction when `k` is the number of
  bytes after the displacement. This is the one mode where `k` matters.
* `effaddr_nobase_run`: ModRM mod = 00, r/m = 100 with SIB base = 101 (no base register): the
  address is `idx << scale + disp32`, with `idx = 0` when the SIB index is 100 without REX.X.
* `effaddr_k_irrel`: every other ModRM encoding ignores `k` (`effaddr_imm_irrel`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

variable [SailChoice]

/-- `[rip + disp32]` with `k` immediate bytes after the displacement (at `pc + L`): the address
is `pc + (L + 4 + k) + disp`. -/
theorem effaddr_rip_k_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) {pc : BitVec 64} (L : Nat) (k : BitVec 3)
    (hc : ∀ j ≤ L + 4 + k.toNat, Canonical (pc + BitVec.ofNat 64 j))
    (f : Nat → BitVec 8)
    (hd : ∀ j < 4, σ.mem[memKey (pc + BitVec.ofNat 64 L + BitVec.ofNat 64 j)]? = some (f j))
    (rex sib : BitVec 8) :
    (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex 5#3 0#2 sib
        k).run σ =
      .ok (pc + BitVec.ofNat 64 (L + 4 + k.toNat) + (rbAcc 4 f 4).signExtend 64, 4) σ := by
  have hx : ∀ j ≤ 3, Canonical (pc + BitVec.ofNat 64 L + BitVec.ofNat 64 j) := fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc (L + j) (by omega)
  have hx' : Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 L).setWidth 48) 64 =
      pc + BitVec.ofNat 64 L := hc L (by omega)
  have hr4 := rime_size4_run h hrip hx f hd 1 (by decide) ":X"
  have hk := k.isLt
  have h4 : bits_of_int (4 + BitVec.toNatInt k) 48 = BitVec.ofNat 48 (4 + k.toNat) := by
    simp only [bits_of_int_eq, Sail.BitVec.toNatInt]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofInt]
    omega
  simp only [x86_effective_addr, run_bind, select_address_size, in_64bit_mode, ↓reduceIte, run_pure,
    Int.reduceBEq, Bool.false_eq_true, x86_effective_addr_32_64, hx']
  simp +decide only [↓reduceIte, run_pure, run_bind, hr4, h4,
    add_to_iptr_off σ pc L (4 + k.toNat) (hc L (by omega)) (by omega)
      (hc (L + (4 + k.toNat)) (by omega))]
  rw [toInt_setWidth48_of_canonical (hc (L + (4 + k.toNat)) (by omega))]
  simp only [Sail.BitVec.signExtend, bits_of_int_toInt_add, Nat.add_assoc]

/-- No base register (ModRM mod = 00, r/m = 100, SIB base = 101): the disp32 at `x`, the address
`idx << scale + disp`, for every number `k` of immediate bytes. -/
theorem effaddr_nobase_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) {x : BitVec 64}
    (hx : ∀ j ≤ 3, Canonical (x + BitVec.ofNat 64 j))
    (f : Nat → BitVec 8) (hd : ∀ j < 4, σ.mem[memKey (x + BitVec.ofNat 64 j)]? = some (f j))
    (rex sib : BitVec 8) (hb5 : _get_sib_base sib = 5#3) (k : BitVec 3) {idx : BitVec 64}
    (hidx : SibIndex σ.regs rex sib idx) :
    (x86_effective_addr .Mode_64bit false (x.setWidth 48) rex 4#3 0#2 sib k).run σ =
      .ok ((idx <<< (_get_sib_scale sib).toNat) + (rbAcc 4 f 4).signExtend 64, 4) σ := by
  have hx0 : Canonical x := canonical_of_offsets hx
  have hx' : Sail.BitVec.signExtend (x.setWidth 48) 64 = x := hx0
  simp only [x86_effective_addr, run_bind, select_address_size, in_64bit_mode, ↓reduceIte, run_pure,
    Int.reduceBEq, Bool.false_eq_true, x86_effective_addr_32_64, hx']
  simp +decide only [↓reduceIte, run_pure, run_bind, x86_effective_addr_from_sib, hb5,
    rime_size4_run h hrip hx f hd 1 (by decide) ":X", hx', sib_index_run hidx]
  have := bits_of_int_sib 0#64 idx (Sail.BitVec.signExtend (rbAcc 4 f 4) 64) (_get_sib_scale sib)
  simp only [BitVec.toInt_zero, BitVec.zero_add] at this
  simpa [Sail.BitVec.signExtend] using this

/-- Away from rip-relative addressing the number of immediate bytes does not matter. -/
theorem effaddr_k_irrel (tr : BitVec 48) (rex : BitVec 8) (rm : BitVec 3) (md : BitVec 2)
    (sib : BitVec 8) (k : BitVec 3) (h : md = 0#2 → rm ≠ 5#3) :
    x86_effective_addr .Mode_64bit false tr rex rm md sib k =
      x86_effective_addr .Mode_64bit false tr rex rm md sib 0#3 :=
  NarrowMem.effaddr_imm_irrel false tr rex rm md sib k h

end KrakenRefinement.Model
