import KrakenRefinement.Model.EffAddr
import KrakenRefinement.Model.Lib.AluImm

/-!
# Stage C1 library: rip-relative effective address for any prefix length

`effaddr_rip_at_run`: ModRM mod = 00, r/m = 101 in 64-bit mode, the disp32 at `pc + L` (so the
ModRM byte ends at `pc + L`) and no immediate after it. The address is `pc + (L + 4) + disp`.
`L = 3` is `REX + opcode + ModRM` (`effaddr_rip_run`); `L = 2` is `opcode + ModRM` without REX,
the shape of `call [rip + GOT]` (`ff 15 disp32`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

variable [SailChoice]

theorem effaddr_rip_at_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) {pc : BitVec 64} (L : Nat)
    (hc : ∀ k ≤ L + 4, Canonical (pc + BitVec.ofNat 64 k))
    (f : Nat → BitVec 8)
    (hd : ∀ k < 4, σ.mem[memKey (pc + BitVec.ofNat 64 L + BitVec.ofNat 64 k)]? = some (f k))
    (rex sib : BitVec 8) :
    (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex 5#3 0#2 sib
        0#3).run σ =
      .ok (pc + BitVec.ofNat 64 (L + 4) + (rbAcc 4 f 4).signExtend 64, 4) σ := by
  have hx : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 L + BitVec.ofNat 64 k) := fun k hk => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc (L + k) (by omega)
  have hx' : Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 L).setWidth 48) 64 =
      pc + BitVec.ofNat 64 L := hc L (by omega)
  have hr4 := rime_size4_run h hrip hx f hd 1 (by decide) ":X"
  have h4 : bits_of_int (4 + BitVec.toNatInt (0#3)) 48 = BitVec.ofNat 48 4 := by decide
  simp only [x86_effective_addr, run_bind, select_address_size, in_64bit_mode, ↓reduceIte, run_pure,
    Int.reduceBEq, Bool.false_eq_true, x86_effective_addr_32_64, hx']
  simp +decide only [↓reduceIte, run_pure, run_bind, hr4, h4,
    add_to_iptr_off σ pc L 4 (hc L (by omega)) (by decide) (hc (L + 4) (by omega))]
  rw [toInt_setWidth48_of_canonical (hc (L + 4) (by omega))]
  simp only [Sail.BitVec.signExtend, bits_of_int_toInt_add]

end KrakenRefinement.Model
