import KrakenRefinement.Model.Forms.NopAlign.Decode

/-!
# B6 `NopAlign`, model side: the prefix scans of the encoder's NOPs

`Enc.nop1` uses four prefix strings before the opcode: none, `66`, `66 2E` and `66 66 2E`.
`pre0_run` .. `pre3_run` give the model's prefix vector for each (`pf66 op n`: `opr = 66`,
`nxt = op`, `num = n`; the second `66` of `66 66 2E` writes the same `opr` again).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model.NopAlign

/-- The prefix vector after a scan of `66` prefixes (and ignored `2E`s) ending at opcode `op`,
`n` bytes scanned. -/
def pf66 (op : BitVec 8) (n : BitVec 4) : BitVec 52 :=
  _update_prefixes_num (_update_prefixes_nxt (_update_prefixes_opr 0#52 0x66#8) op) n

variable [SailChoice]

theorem pre0_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some op)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false) :
    (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ = .ok (pfOf op 0#4, 0#8) σ := by
  rw [get_prefixes, get_prefixes_opcode_run h hrip hb0 hcode hnrex _ (by decide) _ (by decide)]
  rfl

theorem pre1_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 1, Canonical (pc + BitVec.ofNat 64 k))
    {op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some 0x66#8)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some op)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false) :
    (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ =
      .ok (pf66 op 1#4, 0#8) σ := by
  rw [get_prefixes, get_prefixes_66_run h hrip (canonical_of_offsets hc) (hc 1 (by omega)) hb0
      1024 (by decide) 15 (by decide) (by decide),
    get_prefixes_opcode_run h hrip hb1 hcode hnrex _ (by decide) _ (by decide)]
  rfl

theorem pre2_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 2, Canonical (pc + BitVec.ofNat 64 k))
    {op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some 0x66#8)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x2E#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some op)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false) :
    (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ =
      .ok (pf66 op 2#4, 0#8) σ := by
  have hc1 := hc 1 (by omega)
  have hc2 := hc 2 (by omega)
  rw [show pc + BitVec.ofNat 64 2 = pc + 1#64 + 1#64 by bv_omega] at hc2 hb2
  rw [get_prefixes, get_prefixes_66_run h hrip (canonical_of_offsets hc) hc1 hb0
      1024 (by decide) 15 (by decide) (by decide),
    get_prefixes_2E_run h hrip hc1 hc2 hb1 _ (by decide) _ (by decide) (by decide),
    get_prefixes_opcode_run h hrip hb2 hcode hnrex _ (by decide) _ (by decide)]
  rfl

theorem pre3_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 k))
    {op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some 0x66#8)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x66#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some 0x2E#8)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 3)]? = some op)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false) :
    (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ =
      .ok (pf66 op 3#4, 0#8) σ := by
  have hc1 := hc 1 (by omega)
  have hc2 := hc 2 (by omega)
  have hc3 := hc 3 (by omega)
  rw [show pc + BitVec.ofNat 64 2 = pc + 1#64 + 1#64 by bv_omega] at hc2 hb2
  rw [show pc + BitVec.ofNat 64 3 = pc + 1#64 + 1#64 + 1#64 by bv_omega] at hc3 hb3
  rw [get_prefixes, get_prefixes_66_run h hrip (canonical_of_offsets hc) hc1 hb0
      1024 (by decide) 15 (by decide) (by decide),
    get_prefixes_66_run h hrip hc1 hc2 hb1 _ (by decide) _ (by decide) (by decide),
    get_prefixes_2E_run h hrip hc2 hc3 hb2 _ (by decide) _ (by decide) (by decide),
    get_prefixes_opcode_run h hrip hb3 hcode hnrex _ (by decide) _ (by decide)]
  rfl

end KrakenRefinement.Model.NopAlign
