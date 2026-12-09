import KrakenRefinement.Sim.Forms.BitCount.Forms16
import KrakenRefinement.Sim.Forms.ExtMisc.Movsx

/-!
# Stage S1 (`BitCount`): decode of the memory-source forms

The memory forms of `tzcnt`, `lzcnt`, `popcnt` and `bsr` are `pre [REX] 0F op ModRM [SIB] [disp]`
with `pre` one of none, `F3`, `66`, `66 F3` (`pfAll`: the model's prefix vector for each).
`scan_pre` is the prefix scan, `decode_mem` the decode up to `two_byte_opcode_execute`, with a
SIB byte or none (`NarrowMem.decode_two` is the case `pre` = none).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Sse
open KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.NopAlign
open KrakenRefinement.Model.BitCount
open KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.BitCount

/-- The prefix vector after the scan of `pre` (none, `F3`, `66` or `66 F3`) before `0F`. -/
def pfAll : List UInt8 → BitVec 4 → BitVec 52
  | [] => pfOf 0x0F#8
  | [0xF3] => pfF3 0x0F#8
  | [0x66] => pf66 0x0F#8
  | _ => pf66F3 0x0F#8

/-- The four prefix strings. -/
def PreOk (pre : List UInt8) : Prop :=
  pre = [] ∨ pre = [0xF3] ∨ pre = [0x66] ∨ pre = [0x66, 0xF3]

theorem pfAll_fields {pre : List UInt8} (hpre : PreOk pre) (n : BitVec 4) :
    _get_prefixes_seg (pfAll pre n) = 0 ∧ _get_prefixes_adr (pfAll pre n) = 0 ∧
      _get_prefixes_lck (pfAll pre n) = 0 ∧ _get_prefixes_num (pfAll pre n) = n ∧
      _get_prefixes_nxt (pfAll pre n) = 0x0F#8 ∧
      _get_prefixes_opr (pfAll pre n) = (if 0x66 ∈ pre then 0x66#8 else 0) := by
  rcases hpre with rfl | rfl | rfl | rfl
  · exact ⟨pfOf_seg _ _, pfOf_adr _ _, pfOf_lck _ _, pfOf_num _ _, pfOf_nxt _ _, pfOf_opr _ _⟩
  · exact ⟨pfF3_seg _ _, pfF3_adr _ _, pfF3_lck _ _, pfF3_num _ _, pfF3_nxt _ _, pfF3_opr _ _⟩
  · exact ⟨pf66_seg _ _, pf66_adr _ _, pf66_lck _ _, pf66_num _ _, pf66_nxt _ _, pf66_opr _ _⟩
  · exact ⟨pf66F3_seg _ _, pf66F3_adr _ _, pf66F3_lck _ _, pf66F3_num _ _, pf66F3_nxt _ _,
      pf66F3_opr _ _⟩

variable [SailChoice]

/-- The prefix scan of `pre ++ rx` before `0F`. -/
theorem scan_pre {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {pre rx : List UInt8} (hpre : PreOk pre)
    (hrx : rx = [] ∨ ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F)
    (hb : ∀ j (hj : j < (pre ++ rx ++ [0x0F]).length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some ((pre ++ rx ++ [0x0F])[j]).toBitVec)
    (hc : ∀ j ≤ (pre ++ rx).length, Canonical (pc + BitVec.ofNat 64 j)) :
    (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ =
      .ok (pfAll pre (BitVec.ofNat 4 (pre ++ rx).length), rxv rx) σ := by
  have hb' : ∀ j (hj : j < (pre ++ rx ++ [0x0F]).length) (v : UInt8),
      (pre ++ rx ++ [(0x0F : UInt8)])[j] = v →
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some v.toBitVec := fun j hj v hv => by
    rw [hb j hj, hv]
  have h0 : ∀ (hj : 0 < (pre ++ rx ++ [0x0F]).length) (v : UInt8),
      (pre ++ rx ++ [(0x0F : UInt8)])[0] = v →
      σ.mem[memKey pc]? = some v.toBitVec := fun hj v hv => by simpa using hb' 0 hj v hv
  rcases hpre with rfl | rfl | rfl | rfl <;> rcases hrx with rfl | ⟨y, rfl, hy1, hy2⟩
  · exact pre_none_run h hrip (h0 (by simp) 0x0F rfl) (by decide) (by decide)
  · exact pre_rex_run h hrip (fun k hk => hc k (by simp; omega)) (h0 (by simp) y rfl)
      (hb' 1 (by simp) 0x0F rfl) hy1 hy2 (by decide) (by decide)
  · exact pre_F3_run h hrip (fun k hk => hc k (by simp; omega)) (h0 (by simp) 0xF3 rfl)
      (hb' 1 (by simp) 0x0F rfl) (by decide) (by decide)
  · exact pre_F3_rex_run h hrip (fun k hk => hc k (by simp; omega)) (h0 (by simp) 0xF3 rfl)
      (hb' 1 (by simp) y rfl) (hb' 2 (by simp) 0x0F rfl) hy1 hy2 (by decide) (by decide)
  · exact pre1_run h hrip (fun k hk => hc k (by simp; omega)) (h0 (by simp) 0x66 rfl)
      (hb' 1 (by simp) 0x0F rfl) (by decide) (by decide)
  · exact pre_66_rex_run h hrip (fun k hk => hc k (by simp; omega)) (h0 (by simp) 0x66 rfl)
      (hb' 1 (by simp) y rfl) (hb' 2 (by simp) 0x0F rfl) hy1 hy2 (by decide) (by decide)
  · exact pre_66_F3_run h hrip (fun k hk => hc k (by simp; omega)) (h0 (by simp) 0x66 rfl)
      (hb' 1 (by simp) 0xF3 rfl) (hb' 2 (by simp) 0x0F rfl) (by decide) (by decide)
  · exact pre_66_F3_rex_run h hrip (fun k hk => hc k (by simp; omega)) (h0 (by simp) 0x66 rfl)
      (hb' 1 (by simp) 0xF3 rfl) (hb' 2 (by simp) y rfl) (hb' 3 (by simp) 0x0F rfl) hy1 hy2
      (by decide) (by decide)

/-- The decode of `pre [REX] 0F op ModRM [SIB] …` up to `two_byte_opcode_execute`, with the
mandatory prefix `mp` (`hok`, for every prefix count). -/
theorem decode_mem {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {pre rx : List UInt8} {op : UInt8} {bs : List UInt8}
    (hpre : PreOk pre)
    (hrx : rx = [] ∨ ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F)
    (hbs : ∃ t, bs = pre ++ rx ++ [0x0F, op] ++ t)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (s : Nat) (hp : (pre ++ rx ++ [0x0F, op]).length + 1 + s ≤ 15)
    (hc : ∀ j ≤ (pre ++ rx ++ [(0x0F : UInt8), op]).length + 1 + s,
      Canonical (pc + BitVec.ofNat 64 j)) (mp : BitVec 8)
    (hok : ∀ n, compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op.toBitVec
      (pfAll pre n) = mp ∧ two_byte_opcode_modr_m_p .Mode_64bit mp op.toBitVec = true)
    (hcr : (op.toBitVec == 32#8 || (op.toBitVec == 33#8 || (op.toBitVec == 34#8 ||
      op.toBitVec == 35#8))) = false) {modrm sb : BitVec 8}
    (hm : σ.mem[memKey (pc + BitVec.ofNat 64 (pre ++ rx ++ [(0x0F : UInt8), op]).length)]? =
      some modrm)
    (hs : (s = 0 ∧ x86_decode_sib_p modrm false = false ∧ sb = 0#8) ∨
      (s = 1 ∧ x86_decode_sib_p modrm false = true ∧
        σ.mem[memKey (pc + BitVec.ofNat 64 ((pre ++ rx ++ [(0x0F : UInt8), op]).length + 1))]? =
          some sb))
    (M : Nat) (hM : M = (pre ++ rx ++ [(0x0F : UInt8), op]).length + 1 + s) :
    ∃ pn, (x86_fetch_decode_execute ()).run σ =
      (two_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 M).setWidth 48)
        (pfAll pre pn) mp (rxv rx) op.toBitVec modrm sb).run σ := by
  subst hM
  obtain ⟨t, rfl⟩ := hbs
  have hpl : pre.length ≤ 2 := by rcases hpre with rfl | rfl | rfl | rfl <;> simp
  have hrl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  have hl : (pre ++ rx ++ [(0x0F : UInt8), op]).length = (pre ++ rx).length + 2 := by simp; omega
  rw [hl] at hm hs hc hp ⊢
  have hget : ∀ j (hj : j < (pre ++ rx).length + 2), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? =
      some ((pre ++ rx ++ [(0x0F : UInt8), op])[j]'(by simp at hj ⊢; omega)).toBitVec :=
    fun j hj => by
      rw [hb j (by simp at hj ⊢; omega)]
      congr 2
      rw [List.getElem_append_left (by simp at hj ⊢; omega)]
  have e : pre ++ rx ++ [(0x0F : UInt8), op] = (pre ++ rx ++ [0x0F]) ++ [op] := by simp
  have hscan := scan_pre h hrip hpre hrx (fun j hj => by
      rw [hget j (by simp at hj ⊢; omega)]
      congr 2
      rw [List.getElem_of_eq e, List.getElem_append_left hj])
    (fun j hj => hc j (by omega))
  obtain ⟨-, hadr, -, hnum, hnxt, -⟩ := pfAll_fields hpre (BitVec.ofNat 4 (pre ++ rx).length)
  have hf := fde_pre_plain_run h hrip (pre ++ rx).length (by omega)
    (fun k hk => hc k (by omega)) hscan hnum hnxt hadr (by decide) (by decide) (by decide)
  refine ⟨BitVec.ofNat 4 (pre ++ rx).length, ?_⟩
  rw [hf, dispatch_0F]
  have h1 : σ.mem[memKey (pc + BitVec.ofNat 64 ((pre ++ rx).length + 1))]? = some op.toBitVec := by
    rw [hget _ (by omega)]
    congr 2
    rw [List.getElem_append_right (by simp)]
    simp
  have hmp := hok (BitVec.ofNat 4 (pre ++ rx).length)
  rcases hs with ⟨rfl, hns, rfl⟩ | ⟨rfl, hys, hsb⟩
  · have := twobyte_modrm_run (rex := rxv rx) h hrip ((pre ++ rx).length + 1) (fun k hk => hc k (by omega)) hadr
      h1 hm (hmp.1 ▸ hmp.2) hcr hns (pc.setWidth 48)
    rw [hmp.1] at this
    rw [show (pre ++ rx).length + 2 + 1 + 0 = (pre ++ rx).length + 1 + 2 by omega]
    exact this
  · have := twobyte_modrm_sib_run (rex := rxv rx) h hrip ((pre ++ rx).length + 1) (fun k hk => hc k (by omega))
      hadr h1 hm hsb (hmp.1 ▸ hmp.2) hcr hys (pc.setWidth 48)
    rw [hmp.1] at this
    rw [show (pre ++ rx).length + 2 + 1 + 1 = (pre ++ rx).length + 1 + 3 by omega]
    exact this

end KrakenRefinement.Sim.BitCount
