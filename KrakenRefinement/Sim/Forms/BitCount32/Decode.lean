import KrakenRefinement.Sim.Forms.BitCount.MemForms
import KrakenRefinement.Model.Forms.BitCount.Exec67
import KrakenRefinement.Model.Forms.Addr32.Movzx

/-!
# Stage T5 (pass 3): decode of the bit-count memory forms at address size 32

The memory forms of `tzcnt`, `lzcnt`, `popcnt` and `bsr` at address size 32 are
`67 pre [REX] 0F op ModRM [SIB] [disp]` with `pre` one of none, `F3`, `66`, `66 F3` (`PreOk`).
`pfAll67` is the model's prefix vector for each, `scan_pre67` the prefix scan, `decode_mem67`
the decode up to `two_byte_opcode_execute` (`decode_mem` of `Sim/Forms/BitCount/MemDecode.lean`
after `67`), `operand_mem_bytes67` the memory read at `p4 = true`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Sse
open KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.NopAlign
open KrakenRefinement.Model.BitCount KrakenRefinement.Model.Addr32
open KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.BitCount

/-- The prefix vector after the scan of `67 pre` (`pre` none, `F3`, `66` or `66 F3`) before
`0F`. -/
def pfAll67 : List UInt8 → BitVec 4 → BitVec 52
  | [] => pfA 0x0F#8
  | [0xF3] => pfAF3 0x0F#8
  | [0x66] => pfA66 0x0F#8
  | _ => pfA66F3 0x0F#8

theorem pfAll67_fields {pre : List UInt8} (hpre : PreOk pre) (n : BitVec 4) :
    _get_prefixes_seg (pfAll67 pre n) = 0 ∧ _get_prefixes_adr (pfAll67 pre n) = 0x67#8 ∧
      _get_prefixes_lck (pfAll67 pre n) = 0 ∧ _get_prefixes_num (pfAll67 pre n) = n ∧
      _get_prefixes_nxt (pfAll67 pre n) = 0x0F#8 ∧
      _get_prefixes_opr (pfAll67 pre n) = (if 0x66 ∈ pre then 0x66#8 else 0) := by
  rcases hpre with rfl | rfl | rfl | rfl
  · exact ⟨pfA_seg _ _, pfA_adr _ _, pfA_lck _ _, pfA_num _ _, pfA_nxt _ _, pfA_opr _ _⟩
  · exact ⟨pfAF3_seg _ _, pfAF3_adr _ _, pfAF3_lck _ _, pfAF3_num _ _, pfAF3_nxt _ _,
      pfAF3_opr _ _⟩
  · exact ⟨pfA66_seg _ _, pfA66_adr _ _, pfA66_lck _ _, pfA66_num _ _, pfA66_nxt _ _,
      pfA66_opr _ _⟩
  · exact ⟨pfA66F3_seg _ _, pfA66F3_adr _ _, pfA66F3_lck _ _, pfA66F3_num _ _, pfA66F3_nxt _ _,
      pfA66F3_opr _ _⟩

variable [SailChoice]

/-- The prefix scan of `67 ++ pre ++ rx` before `0F`. -/
theorem scan_pre67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {pre rx : List UInt8} (hpre : PreOk pre)
    (hrx : rx = [] ∨ ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F)
    (hb : ∀ j (hj : j < ([0x67] ++ pre ++ rx ++ [0x0F]).length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (([0x67] ++ pre ++ rx ++ [0x0F])[j]).toBitVec)
    (hc : ∀ j ≤ ([0x67] ++ pre ++ rx).length, Canonical (pc + BitVec.ofNat 64 j)) :
    (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ =
      .ok (pfAll67 pre (BitVec.ofNat 4 ([0x67] ++ pre ++ rx).length), rxv rx) σ := by
  have hb' : ∀ j (hj : j < ([0x67] ++ pre ++ rx ++ [0x0F]).length) (v : UInt8),
      ([(0x67 : UInt8)] ++ pre ++ rx ++ [(0x0F : UInt8)])[j] = v →
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some v.toBitVec := fun j hj v hv => by
    rw [hb j hj, hv]
  have h0 : σ.mem[memKey pc]? = some 0x67#8 := by simpa using hb' 0 (by simp) 0x67 rfl
  rcases hpre with rfl | rfl | rfl | rfl <;> rcases hrx with rfl | ⟨y, rfl, hy1, hy2⟩
  · exact pre67_run h hrip (fun k hk => hc k (by simp; omega)) h0
      (hb' 1 (by simp) 0x0F rfl) (by decide) (by decide)
  · exact pre67_rex_run h hrip (fun k hk => hc k (by simp; omega)) h0
      (hb' 1 (by simp) y rfl) (hb' 2 (by simp) 0x0F rfl) hy1 hy2 (by decide) (by decide)
  · exact pre67_F3_run h hrip (fun k hk => hc k (by simp; omega)) h0
      (hb' 1 (by simp) 0xF3 rfl) (hb' 2 (by simp) 0x0F rfl) (by decide) (by decide)
  · exact pre67_F3_rex_run h hrip (fun k hk => hc k (by simp; omega)) h0
      (hb' 1 (by simp) 0xF3 rfl) (hb' 2 (by simp) y rfl) (hb' 3 (by simp) 0x0F rfl) hy1 hy2
      (by decide) (by decide)
  · exact pre67_66_run h hrip (fun k hk => hc k (by simp; omega)) h0
      (hb' 1 (by simp) 0x66 rfl) (hb' 2 (by simp) 0x0F rfl) (by decide) (by decide)
  · exact pre67_66_rex_run h hrip (fun k hk => hc k (by simp; omega)) h0
      (hb' 1 (by simp) 0x66 rfl) (hb' 2 (by simp) y rfl) (hb' 3 (by simp) 0x0F rfl) hy1 hy2
      (by decide) (by decide)
  · exact pre67_66_F3_run h hrip (fun k hk => hc k (by simp; omega)) h0
      (hb' 1 (by simp) 0x66 rfl) (hb' 2 (by simp) 0xF3 rfl) (hb' 3 (by simp) 0x0F rfl)
      (by decide) (by decide)
  · exact pre67_66_F3_rex_run h hrip (fun k hk => hc k (by simp; omega)) h0
      (hb' 1 (by simp) 0x66 rfl) (hb' 2 (by simp) 0xF3 rfl) (hb' 3 (by simp) y rfl)
      (hb' 4 (by simp) 0x0F rfl) hy1 hy2 (by decide) (by decide)

/-- The decode of `67 pre [REX] 0F op ModRM [SIB] …` up to `two_byte_opcode_execute`, with the
mandatory prefix `mp` (`hok`, for every prefix count). -/
theorem decode_mem67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {pre rx : List UInt8} {op : UInt8} {bs : List UInt8}
    (hpre : PreOk pre)
    (hrx : rx = [] ∨ ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F)
    (hbs : ∃ t, bs = [0x67] ++ pre ++ rx ++ [0x0F, op] ++ t)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (s : Nat) (hp : ([0x67] ++ pre ++ rx ++ [0x0F, op]).length + 1 + s ≤ 15)
    (hc : ∀ j ≤ ([(0x67 : UInt8)] ++ pre ++ rx ++ [(0x0F : UInt8), op]).length + 1 + s,
      Canonical (pc + BitVec.ofNat 64 j)) (mp : BitVec 8)
    (hok : ∀ n, compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op.toBitVec
      (pfAll67 pre n) = mp ∧ two_byte_opcode_modr_m_p .Mode_64bit mp op.toBitVec = true)
    (hcr : (op.toBitVec == 32#8 || (op.toBitVec == 33#8 || (op.toBitVec == 34#8 ||
      op.toBitVec == 35#8))) = false) {modrm sb : BitVec 8}
    (hm : σ.mem[memKey (pc + BitVec.ofNat 64
      ([(0x67 : UInt8)] ++ pre ++ rx ++ [(0x0F : UInt8), op]).length)]? = some modrm)
    (hs : (s = 0 ∧ x86_decode_sib_p modrm false = false ∧ sb = 0#8) ∨
      (s = 1 ∧ x86_decode_sib_p modrm false = true ∧
        σ.mem[memKey (pc + BitVec.ofNat 64
          (([(0x67 : UInt8)] ++ pre ++ rx ++ [(0x0F : UInt8), op]).length + 1))]? = some sb))
    (M : Nat) (hM : M = ([(0x67 : UInt8)] ++ pre ++ rx ++ [(0x0F : UInt8), op]).length + 1 + s) :
    ∃ pn, (x86_fetch_decode_execute ()).run σ =
      (two_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 M).setWidth 48)
        (pfAll67 pre pn) mp (rxv rx) op.toBitVec modrm sb).run σ := by
  subst hM
  obtain ⟨t, rfl⟩ := hbs
  have hpl : pre.length ≤ 2 := by rcases hpre with rfl | rfl | rfl | rfl <;> simp
  have hrl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  have hl : ([(0x67 : UInt8)] ++ pre ++ rx ++ [(0x0F : UInt8), op]).length =
      ([(0x67 : UInt8)] ++ pre ++ rx).length + 2 := by simp; omega
  rw [hl] at hm hs hc hp ⊢
  have hget : ∀ j (hj : j < ([(0x67 : UInt8)] ++ pre ++ rx).length + 2),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? =
      some (([(0x67 : UInt8)] ++ pre ++ rx ++ [(0x0F : UInt8), op])[j]'(by
        simp at hj ⊢; omega)).toBitVec :=
    fun j hj => by
      rw [hb j (by simp at hj ⊢; omega)]
      congr 2
      rw [List.getElem_append_left (by simp at hj ⊢; omega)]
  have e : [(0x67 : UInt8)] ++ pre ++ rx ++ [(0x0F : UInt8), op] =
      ([0x67] ++ pre ++ rx ++ [0x0F]) ++ [op] := by simp
  have hscan := scan_pre67 h hrip hpre hrx (fun j hj => by
      rw [hget j (by simp at hj ⊢; omega)]
      congr 2
      rw [List.getElem_of_eq e, List.getElem_append_left hj])
    (fun j hj => hc j (by omega))
  obtain ⟨-, hadr, -, hnum, hnxt, -⟩ :=
    pfAll67_fields hpre (BitVec.ofNat 4 ([(0x67 : UInt8)] ++ pre ++ rx).length)
  have hf := fde_pre67_plain_run h hrip ([(0x67 : UInt8)] ++ pre ++ rx).length (by omega)
    (fun k hk => hc k (by omega)) hscan hnum hnxt hadr (by decide) (by decide) (by decide)
  refine ⟨BitVec.ofNat 4 ([(0x67 : UInt8)] ++ pre ++ rx).length, ?_⟩
  rw [hf, dispatch_0F]
  have h1 : σ.mem[memKey (pc + BitVec.ofNat 64 (([(0x67 : UInt8)] ++ pre ++ rx).length + 1))]? =
      some op.toBitVec := by
    rw [hget _ (by omega)]
    congr 2
    rw [List.getElem_append_right (by simp)]
    simp
  have hmp := hok (BitVec.ofNat 4 ([(0x67 : UInt8)] ++ pre ++ rx).length)
  rcases hs with ⟨rfl, hns, rfl⟩ | ⟨rfl, hys, hsb⟩
  · have := twobyte67_modrm_run (rex := rxv rx) h hrip (([(0x67 : UInt8)] ++ pre ++ rx).length + 1)
      (fun k hk => hc k (by omega)) hadr h1 hm (hmp.1 ▸ hmp.2) hcr hns (pc.setWidth 48)
    rw [hmp.1] at this
    rw [show ([(0x67 : UInt8)] ++ pre ++ rx).length + 2 + 1 + 0 =
      ([(0x67 : UInt8)] ++ pre ++ rx).length + 1 + 2 by omega]
    exact this
  · have := twobyte67_modrm_sib_run (rex := rxv rx) h hrip
      (([(0x67 : UInt8)] ++ pre ++ rx).length + 1) (fun k hk => hc k (by omega))
      hadr h1 hm hsb (hmp.1 ▸ hmp.2) hcr hys (pc.setWidth 48)
    rw [hmp.1] at this
    rw [show ([(0x67 : UInt8)] ++ pre ++ rx).length + 2 + 1 + 1 =
      ([(0x67 : UInt8)] ++ pre ++ rx).length + 1 + 3 by omega]
    exact this

/-- `operand_mem_bytes` at address size 32 (`p4 = true`). -/
theorem operand_mem_bytes67 {σ : XState} (h : UserMode64 σ) (sz seg : Nat)
    (tr : BitVec 48) {rex modrm sib : BitVec 8} (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    {ea : BitVec 64} {n : Nat}
    (hea : (x86_effective_addr .Mode_64bit true tr rex (_get_modr_m_r_m modrm)
      (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ) (hsz : sz ≤ 8)
    {bs1 : List UInt8}
    (hr : (rme_size .Mode_64bit sz ea seg ":R" false { mem_ptr? := false }).run σ =
      .ok (Sail.BitVec.zeroExtend (rbAcc sz (fun j => (bs1[j]?.getD 0).toBitVec) sz) 256) σ) :
    (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 sz true false seg true tr rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ =
      .ok (Sail.BitVec.zeroExtend ((BitVec.ofInt (8 * sz) (Int.ofBytes bs1)).setWidth 64) 512,
        (n : Int), ea) σ := by
  have e : ∀ y : BitVec (8 * sz), Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend y 256) 512 =
      Sail.BitVec.zeroExtend (y.setWidth 64) 512 := fun y => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Sail.BitVec.zeroExtend, BitVec.getLsbD_setWidth]
    by_cases h8 : i < 8 * sz
    · have h1 : i < 256 := by omega
      have h2 : i < 64 := by omega
      simp [h1, h2, hi]
    · simp [BitVec.getLsbD_of_ge y i (by omega)]
  rw [Addr32.operand_mem67_run h sz seg true tr hmod3 hea hr, rbAccN_ofBytes, e]

end KrakenRefinement.Sim.BitCount
