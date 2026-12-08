import KrakenRefinement.Sim.Forms.Addr32.Enc
import KrakenRefinement.Sim.Forms.NarrowMem.Fields
import KrakenRefinement.Model.Lib.Addr32

/-!
# Address size 32: the prefix scan and the fetch-decode of a ModRM form after `67`

* `pre_scan32`: the model's prefix scan over `67 ++ pre ++ rx ++ [op]`, `pre` empty or `66`;
* `decode_one32`: the fetch and decode of a one-byte opcode with ModRM (and SIB) after `67`,
  ending in `one_byte_opcode_execute` with `adr = 67`;
* `opAt_p4`: the operand facts of `operand_ix` at the address-size-32 effective address.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Addr32
open KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Addr32

variable [SailChoice]

theorem pre_scan32 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {pre rx : List UInt8} {op : UInt8}
    (hpre : pre = [] ∨ pre = [0x66])
    (hrx : rx = [] ∨ ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F)
    (hb : ∀ j (hj : j < ([0x67] ++ pre ++ rx ++ [op]).length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (([0x67] ++ pre ++ rx ++ [op])[j]).toBitVec)
    (hc : ∀ j ≤ ([0x67] ++ pre ++ rx ++ [op]).length, Canonical (pc + BitVec.ofNat 64 j))
    (hcode : get_one_byte_prefix_array_code op.toBitVec = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op.toBitVec) (-4)) 4 == 4#4) = false) :
    ∃ pf, (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ = .ok (pf, rxv rx) σ ∧
      _get_prefixes_num pf = BitVec.ofNat 4 ([0x67] ++ pre ++ rx).length ∧
      _get_prefixes_nxt pf = op.toBitVec ∧ _get_prefixes_lck pf = 0 ∧
      _get_prefixes_adr pf = 0x67#8 ∧ _get_prefixes_seg pf = 0 ∧
      _get_prefixes_opr pf = (if pre = [] then 0#8 else 0x66#8) ∧ _get_prefixes_rep pf = 0 := by
  rcases hpre with rfl | rfl <;> rcases hrx with rfl | ⟨y, rfl, hy1, hy2⟩
  · exact ⟨_, pre67_run h hrip (fun k hk => hc k (by simp; omega))
      (by simpa using hb 0 (by simp)) (by simpa using hb 1 (by simp)) hcode hnrex,
      pfA_num _ _, pfA_nxt _ _, pfA_lck _ _, pfA_adr _ _, pfA_seg _ _, pfA_opr _ _, pfA_rep _ _⟩
  · exact ⟨_, pre67_rex_run h hrip (fun k hk => hc k (by simp; omega))
      (by simpa using hb 0 (by simp)) (by simpa [rxv] using hb 1 (by simp))
      (by simpa using hb 2 (by simp)) hy1 hy2 hcode hnrex,
      pfA_num _ _, pfA_nxt _ _, pfA_lck _ _, pfA_adr _ _, pfA_seg _ _, pfA_opr _ _, pfA_rep _ _⟩
  · exact ⟨_, pre67_66_run h hrip (fun k hk => hc k (by simp; omega))
      (by simpa using hb 0 (by simp)) (by simpa using hb 1 (by simp))
      (by simpa using hb 2 (by simp)) hcode hnrex,
      pfA66_num _ _, pfA66_nxt _ _, pfA66_lck _ _, pfA66_adr _ _, pfA66_seg _ _, pfA66_opr _ _,
      pfA66_rep _ _⟩
  · exact ⟨_, pre67_66_rex_run h hrip (fun k hk => hc k (by simp; omega))
      (by simpa using hb 0 (by simp)) (by simpa using hb 1 (by simp))
      (by simpa [rxv] using hb 2 (by simp)) (by simpa using hb 3 (by simp)) hy1 hy2 hcode hnrex,
      pfA66_num _ _, pfA66_nxt _ _, pfA66_lck _ _, pfA66_adr _ _, pfA66_seg _ _, pfA66_opr _ _,
      pfA66_rep _ _⟩

/-- Fetch and decode of `67 ++ pre ++ rx ++ [op] ++ ModRM (++ SIB)`, `op` a one-byte opcode with
ModRM: `s` is the number of SIB bytes, `sb` the SIB value (0 without one). -/
theorem decode_one32 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {pre rx : List UInt8} {op : UInt8} {bs : List UInt8}
    (hpre : pre = [] ∨ pre = [0x66])
    (hrx : rx = [] ∨ ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F)
    (hbs : ∃ t, bs = [0x67] ++ pre ++ rx ++ op :: t)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (s : Nat) (hp : ([0x67] ++ pre ++ rx ++ [op]).length + 1 + s ≤ 15)
    (hc : ∀ j ≤ ([0x67] ++ pre ++ rx ++ [op]).length + 1 + s, Canonical (pc + BitVec.ofNat 64 j))
    (hcode : get_one_byte_prefix_array_code op.toBitVec = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op.toBitVec) (-4)) 4 == 4#4) = false)
    (hvex : (op.toBitVec == 0xC5#8 || op.toBitVec == 0xC4#8) = false)
    (hevex : (op.toBitVec == 0x62#8) = false)
    (hmp : one_byte_opcode_modr_m_p .Mode_64bit op.toBitVec = true) {modrm sb : BitVec 8}
    (hm : σ.mem[memKey (pc + BitVec.ofNat 64 ([0x67] ++ pre ++ rx ++ [op]).length)]? = some modrm)
    (hs : (s = 0 ∧ x86_decode_sib_p modrm false = false ∧ sb = 0#8) ∨
      (s = 1 ∧ x86_decode_sib_p modrm false = true ∧
        σ.mem[memKey (pc + BitVec.ofNat 64 (([0x67] ++ pre ++ rx ++ [op]).length + 1))]? = some sb))
    (L : Nat) (hL : L = ([0x67] ++ pre ++ rx ++ [op]).length + 1 + s) :
    ∃ pf, (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) pf (rxv rx)
        op.toBitVec modrm sb).run σ ∧
      _get_prefixes_lck pf = 0 ∧ _get_prefixes_adr pf = 0x67#8 ∧ _get_prefixes_seg pf = 0 ∧
      _get_prefixes_opr pf = (if pre = [] then 0#8 else 0x66#8) ∧ _get_prefixes_rep pf = 0 := by
  subst hL
  obtain ⟨t, rfl⟩ := hbs
  have hl : ([0x67] ++ pre ++ rx ++ [op]).length = ([0x67] ++ pre ++ rx).length + 1 := by
    simp; omega
  have e : [0x67] ++ pre ++ rx ++ op :: t = ([0x67] ++ pre ++ rx ++ [op]) ++ t := by simp
  simp only [e] at hb
  obtain ⟨pf, hpf, hnum, hnxt, hlck, hadr, hseg, hopr, hrep⟩ := pre_scan32 h hrip hpre hrx
    (fun j hj => by
      rw [hb j (by simp only [List.length_append] at hj ⊢; omega), List.getElem_append_left hj])
    (fun j hj => hc j (by omega)) hcode hnrex
  refine ⟨pf, ?_, hlck, hadr, hseg, hopr, hrep⟩
  rw [hl] at hm hs hc hp ⊢
  rcases hs with ⟨rfl, hns, rfl⟩ | ⟨rfl, hys, hsb⟩
  · exact fde_pre67_modrm_run h hrip _ (by omega) (fun k hk => hc k (by omega)) hpf hnum hnxt
      hadr hvex hevex hmp hm hns
  · exact fde_pre67_modrm_sib_run h hrip _ (by omega) (fun k hk => hc k (by omega)) hpf hnum hnxt
      hadr hvex hevex hmp hm hsb hys

/-- The operand facts at address size 32: as `OpAt`, with the effective address at `p4 = true`
being the 32-bit truncation (zero-extended) of the address-64 one. -/
theorem opAt_p4 {σ : XState} {pc : BitVec 64} {P : List UInt8} {rg rmv : Nat} {rx : BitVec 8}
    {T bs : List UInt8} {ea : BitVec 64} (h : OpAt σ pc P rg rmv rx T bs ea) :
    ∃ md s n sb, md < 3 ∧ n ≤ 4 ∧
      σ.mem[memKey (pc + BitVec.ofNat 64 P.length)]? = some (Enc.modrm md rg rmv).toBitVec ∧
      ((s = 0 ∧ x86_decode_sib_p (Enc.modrm md rg rmv).toBitVec false = false ∧ sb = 0#8) ∨
        (s = 1 ∧ x86_decode_sib_p (Enc.modrm md rg rmv).toBitVec false = true ∧
          σ.mem[memKey (pc + BitVec.ofNat 64 (P.length + 1))]? = some sb)) ∧
      _get_modr_m_mod (Enc.modrm md rg rmv).toBitVec ≠ 3#2 ∧
      (_get_modr_m_mod (Enc.modrm md rg rmv).toBitVec = 0#2 →
        _get_modr_m_r_m (Enc.modrm md rg rmv).toBitVec ≠ 5#3) ∧
      _get_modr_m_reg (Enc.modrm md rg rmv).toBitVec = BitVec.ofNat 3 rg ∧
      bs.length = P.length + 1 + s + n + T.length ∧
      ∀ M, M = P.length + 1 + s →
      (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 M).setWidth 48)
        rx (_get_modr_m_r_m (Enc.modrm md rg rmv).toBitVec)
        (_get_modr_m_mod (Enc.modrm md rg rmv).toBitVec) sb 0#3).run σ =
          .ok ((ea.setWidth 32).setWidth 64, (n : Int)) σ := by
  obtain ⟨md, s, n, sb, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨md, s, n, sb, h1, h2, h3, h4, h5, h6, h7, h8, fun M hM => effaddr_p4_run (h9 M hM)⟩

end KrakenRefinement.Sim.Addr32
