import KrakenRefinement.Sim.Forms.Sse.Decode

/-!
# Legacy SSE: fetch and decode of `[pre] [REX] 0F op ModRM [SIB] …` with a memory operand

* `sse_pre_scan`: the model's prefix scan of `pre` (none, `66` or `F3`) and an optional REX byte
  up to the `0F` escape, as the prefix vector `pfPre pre n` of `Sim/Forms/Sse/Decode.lean`;
* `decode_sse_m`: the whole fetch and decode up to `two_byte_opcode_execute` for a ModRM byte
  with or without a SIB byte (`s` of them, value `sb`), so for every mod; the bytes after the
  SIB byte (displacement, immediate) are read by the handler. `decode_sse` (E10) is the
  register case.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.NopAlign
open KrakenRefinement.Model.Sse KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Sse

variable [SailChoice]

/-- The prefix scan of `pre ++ rx` followed by `0F`. -/
theorem sse_pre_scan {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {pre rx : List UInt8}
    (hpre : pre = [] ∨ pre = [0x66] ∨ pre = [0xF3])
    (hrx : rx = [] ∨ ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F)
    (hb : ∀ j (hj : j < (pre ++ rx ++ [0x0F]).length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some ((pre ++ rx ++ [(0x0F : UInt8)])[j]).toBitVec)
    (hc : ∀ j ≤ (pre ++ rx).length + 1, Canonical (pc + BitVec.ofNat 64 j)) :
    ∃ n, (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ =
        .ok (pfPre pre n, rxv rx) σ ∧
      _get_prefixes_num (pfPre pre n) = BitVec.ofNat 4 (pre.length + rx.length) ∧
      _get_prefixes_nxt (pfPre pre n) = 0x0F#8 ∧ _get_prefixes_adr (pfPre pre n) = 0 ∧
      _get_prefixes_seg (pfPre pre n) = 0 ∧ _get_prefixes_lck (pfPre pre n) = 0 := by
  have hb' : ∀ j (hj : j < (pre ++ rx ++ [0x0F]).length) (v : UInt8),
      (pre ++ rx ++ [(0x0F : UInt8)])[j] = v →
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some v.toBitVec := fun j hj v hv => by
    rw [hb j hj, hv]
  have h0 : ∀ (hj : 0 < (pre ++ rx ++ [0x0F]).length) (v : UInt8),
      (pre ++ rx ++ [(0x0F : UInt8)])[0] = v → σ.mem[memKey pc]? = some v.toBitVec :=
    fun hj v hv => by simpa using hb' 0 hj v hv
  rcases hpre with rfl | rfl | rfl <;> rcases hrx with rfl | ⟨y, rfl, hy1, hy2⟩
  · exact ⟨0#4, pre_none_run h hrip (op := 0x0F#8) (h0 (by simp) 0x0F rfl) (by decide)
      (by decide), pfOf_num _ _, pfOf_nxt _ _, pfOf_adr _ _, pfOf_seg _ _, pfOf_lck _ _⟩
  · exact ⟨1#4, pre_rex_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (h0 (by simp) y rfl) (hb' 1 (by simp) 0x0F rfl) hy1 hy2 (by decide) (by decide),
      pfOf_num _ _, pfOf_nxt _ _, pfOf_adr _ _, pfOf_seg _ _, pfOf_lck _ _⟩
  · exact ⟨1#4, pre1_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (h0 (by simp) 0x66 rfl) (hb' 1 (by simp) 0x0F rfl) (by decide) (by decide),
      pf66_num _ _, pf66_nxt _ _, pf66_adr _ _, pf66_seg _ _, pf66_lck _ _⟩
  · exact ⟨2#4, pre_66_rex_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (h0 (by simp) 0x66 rfl) (hb' 1 (by simp) y rfl) (hb' 2 (by simp) 0x0F rfl) hy1 hy2
      (by decide) (by decide), pf66_num _ _, pf66_nxt _ _, pf66_adr _ _, pf66_seg _ _,
      pf66_lck _ _⟩
  · exact ⟨1#4, pre_F3_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (h0 (by simp) 0xF3 rfl) (hb' 1 (by simp) 0x0F rfl) (by decide) (by decide),
      pfF3_num _ _, pfF3_nxt _ _, pfF3_adr _ _, pfF3_seg _ _, pfF3_lck _ _⟩
  · exact ⟨2#4, pre_F3_rex_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (h0 (by simp) 0xF3 rfl) (hb' 1 (by simp) y rfl) (hb' 2 (by simp) 0x0F rfl) hy1 hy2
      (by decide) (by decide), pfF3_num _ _, pfF3_nxt _ _, pfF3_adr _ _, pfF3_seg _ _,
      pfF3_lck _ _⟩

/-- Fetch and decode of `pre ++ rx ++ [0F, op] ++ ModRM (++ SIB) ++ …`: `s` SIB bytes of value
`sb`; `M` bytes are consumed before the handler. -/
theorem decode_sse_m {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {pre rx : List UInt8} {op : UInt8} {bs : List UInt8}
    (hpre : pre = [] ∨ pre = [0x66] ∨ pre = [0xF3])
    (hrx : rx = [] ∨ ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F)
    (hbs : ∃ t, bs = pre ++ rx ++ [0x0F, op] ++ t)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (s : Nat) (hp : (pre ++ rx ++ [0x0F, op]).length + 1 + s ≤ 15)
    (hc : ∀ j ≤ (pre ++ rx ++ [(0x0F : UInt8), op]).length + 1 + s,
      Canonical (pc + BitVec.ofNat 64 j))
    (mp : BitVec 8)
    (hok : ∀ n, compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op.toBitVec
      (pfPre pre n) = mp ∧ two_byte_opcode_modr_m_p .Mode_64bit mp op.toBitVec = true)
    (hcr : (op.toBitVec == 32#8 || (op.toBitVec == 33#8 || (op.toBitVec == 34#8 ||
      op.toBitVec == 35#8))) = false) {modrm sb : BitVec 8}
    (hm : σ.mem[memKey (pc + BitVec.ofNat 64 (pre ++ rx ++ [(0x0F : UInt8), op]).length)]? =
      some modrm)
    (hs : (s = 0 ∧ x86_decode_sib_p modrm false = false ∧ sb = 0#8) ∨
      (s = 1 ∧ x86_decode_sib_p modrm false = true ∧
        σ.mem[memKey (pc + BitVec.ofNat 64 ((pre ++ rx ++ [(0x0F : UInt8), op]).length + 1))]? =
          some sb))
    (M : Nat) (hM : M = (pre ++ rx ++ [(0x0F : UInt8), op]).length + 1 + s) :
    ∃ pf, _get_prefixes_adr pf = 0 ∧ _get_prefixes_seg pf = 0 ∧ _get_prefixes_lck pf = 0 ∧
      (x86_fetch_decode_execute ()).run σ =
        (two_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 M).setWidth 48)
          pf mp (rxv rx) op.toBitVec modrm sb).run σ := by
  subst hM
  obtain ⟨t, rfl⟩ := hbs
  have hl : (pre ++ rx ++ [(0x0F : UInt8), op]).length = pre.length + rx.length + 2 := by
    simp; omega
  have hpl : pre.length ≤ 1 := by rcases hpre with rfl | rfl | rfl <;> simp
  have hrl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  have hget : ∀ j (hj : j < pre.length + rx.length + 2), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? =
      some ((pre ++ rx ++ [(0x0F : UInt8), op])[j]'(by simp; omega)).toBitVec := fun j hj => by
    rw [hb j (by simp; omega)]
    congr 2
    rw [List.getElem_append_left (by simp; omega)]
  obtain ⟨n, hscan, hnum, hnxt, hadr, hseg, hlck⟩ := sse_pre_scan h hrip hpre hrx
    (fun j hj => by
      rw [hget j (by simp at hj; omega)]
      congr 2
      have e : pre ++ rx ++ [(0x0F : UInt8), op] = (pre ++ rx ++ [0x0F]) ++ [op] := by simp
      simp only [e, List.getElem_append_left hj])
    (fun j hj => hc j (by rw [hl]; simp at hj; omega))
  refine ⟨_, hadr, hseg, hlck, ?_⟩
  rw [hl] at hm hs hc hp ⊢
  have hf := fde_pre_plain_run h hrip (pre.length + rx.length) (by omega)
    (fun k hk => hc k (by omega)) hscan hnum hnxt hadr (by decide) (by decide) (by decide)
  rw [hf, dispatch_0F, ← (hok n).1]
  have h1 := hget (pre.length + rx.length + 1) (by omega)
  rw [show (pre ++ rx ++ [(0x0F : UInt8), op])[pre.length + rx.length + 1]'(by simp; omega) = op by
    rw [List.getElem_append_right (by simp)]; simp] at h1
  have hmp := (hok n).1 ▸ (hok n).2
  rcases hs with ⟨rfl, hns, rfl⟩ | ⟨rfl, hys, hsb⟩
  · rw [show pre.length + rx.length + 2 + 1 + 0 = pre.length + rx.length + 1 + 2 by omega]
    exact twobyte_modrm_run h hrip _ (fun k hk => hc k (by omega)) hadr h1
      (by rw [show pre.length + rx.length + 1 + 1 = pre.length + rx.length + 2 by omega]; exact hm)
      hmp hcr hns _
  · rw [show pre.length + rx.length + 2 + 1 + 1 = pre.length + rx.length + 1 + 3 by omega]
    exact twobyte_modrm_sib_run h hrip _ (fun k hk => hc k (by omega)) hadr h1
      (by rw [show pre.length + rx.length + 1 + 1 = pre.length + rx.length + 2 by omega]; exact hm)
      (by rw [show pre.length + rx.length + 1 + 2 = pre.length + rx.length + 2 + 1 by omega]
          exact hsb)
      hmp hcr hys _

end KrakenRefinement.Sim.Sse
