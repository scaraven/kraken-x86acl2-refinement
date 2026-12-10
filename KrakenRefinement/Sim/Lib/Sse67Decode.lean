import KrakenRefinement.Sim.Forms.Sse.DecodeMem
import KrakenRefinement.Model.Lib.Sse67

/-!
# Stage T2 (item 3): legacy SSE fetch and decode after the address-size prefix `67`

`sse_pre_scan67` and `decode_sse_m67` are `sse_pre_scan` and `decode_sse_m`
(`Sim/Forms/Sse/DecodeMem.lean`) for the bytes `67 pre [REX] 0F op ModRM [SIB] …` that the
encoder emits at address size 32 (`m.addrPre = [0x67]` first, `Enc.withModRM`). The prefix
vector is `pfPreA pre n` (`adr = 67`); the two-byte stage is `twobyte67_modrm(_sib)_run`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.NopAlign
open KrakenRefinement.Model.Sse KrakenRefinement.Model.Addr32 KrakenRefinement.Model.Sse67
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse

namespace KrakenRefinement.Sim.Sse67

/-- The prefix vector after `67 pre [REX] 0F`, `n` bytes scanned (`pre` = none, `66` or `F3`). -/
def pfPreA : List UInt8 → BitVec 4 → BitVec 52
  | [] => pfA 0x0F#8
  | [0x66] => pfA66 0x0F#8
  | _ => pfAF3 0x0F#8

variable [SailChoice]

/-- The prefix scan of `67 ++ pre ++ rx` followed by `0F`. -/
theorem sse_pre_scan67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {pre rx : List UInt8}
    (hpre : pre = [] ∨ pre = [0x66] ∨ pre = [0xF3])
    (hrx : rx = [] ∨ ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F)
    (hb : ∀ j (hj : j < ([0x67] ++ pre ++ rx ++ [0x0F]).length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? =
        some (([0x67] ++ pre ++ rx ++ [(0x0F : UInt8)])[j]).toBitVec)
    (hc : ∀ j ≤ (pre ++ rx).length + 2, Canonical (pc + BitVec.ofNat 64 j)) :
    ∃ n, (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ =
        .ok (pfPreA pre n, rxv rx) σ ∧
      _get_prefixes_num (pfPreA pre n) = BitVec.ofNat 4 (pre.length + rx.length + 1) ∧
      _get_prefixes_nxt (pfPreA pre n) = 0x0F#8 ∧ _get_prefixes_adr (pfPreA pre n) = 0x67#8 ∧
      _get_prefixes_seg (pfPreA pre n) = 0 ∧ _get_prefixes_lck (pfPreA pre n) = 0 := by
  have hb' : ∀ j (hj : j < ([0x67] ++ pre ++ rx ++ [0x0F]).length) (v : UInt8),
      ([0x67] ++ pre ++ rx ++ [(0x0F : UInt8)])[j] = v →
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some v.toBitVec := fun j hj v hv => by
    rw [hb j hj, hv]
  have h0 : σ.mem[memKey pc]? = some 0x67#8 := by simpa using hb' 0 (by simp) 0x67 rfl
  rcases hpre with rfl | rfl | rfl <;> rcases hrx with rfl | ⟨y, rfl, hy1, hy2⟩
  · exact ⟨1#4, pre67_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega)) h0
      (hb' 1 (by simp) 0x0F rfl) (by decide) (by decide),
      pfA_num _ _, pfA_nxt _ _, pfA_adr _ _, pfA_seg _ _, pfA_lck _ _⟩
  · exact ⟨2#4, pre67_rex_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega)) h0
      (hb' 1 (by simp) y rfl) (hb' 2 (by simp) 0x0F rfl) hy1 hy2 (by decide) (by decide),
      pfA_num _ _, pfA_nxt _ _, pfA_adr _ _, pfA_seg _ _, pfA_lck _ _⟩
  · exact ⟨2#4, pre67_66_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega)) h0
      (hb' 1 (by simp) 0x66 rfl) (hb' 2 (by simp) 0x0F rfl) (by decide) (by decide),
      pfA66_num _ _, pfA66_nxt _ _, pfA66_adr _ _, pfA66_seg _ _, pfA66_lck _ _⟩
  · exact ⟨3#4, pre67_66_rex_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega)) h0
      (hb' 1 (by simp) 0x66 rfl) (hb' 2 (by simp) y rfl) (hb' 3 (by simp) 0x0F rfl) hy1 hy2
      (by decide) (by decide),
      pfA66_num _ _, pfA66_nxt _ _, pfA66_adr _ _, pfA66_seg _ _, pfA66_lck _ _⟩
  · exact ⟨2#4, pre67_F3_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega)) h0
      (hb' 1 (by simp) 0xF3 rfl) (hb' 2 (by simp) 0x0F rfl) (by decide) (by decide),
      pfAF3_num _ _, pfAF3_nxt _ _, pfAF3_adr _ _, pfAF3_seg _ _, pfAF3_lck _ _⟩
  · exact ⟨3#4, pre67_F3_rex_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega)) h0
      (hb' 1 (by simp) 0xF3 rfl) (hb' 2 (by simp) y rfl) (hb' 3 (by simp) 0x0F rfl) hy1 hy2
      (by decide) (by decide),
      pfAF3_num _ _, pfAF3_nxt _ _, pfAF3_adr _ _, pfAF3_seg _ _, pfAF3_lck _ _⟩

/-- Fetch and decode of `67 ++ pre ++ rx ++ [0F, op] ++ ModRM (++ SIB) ++ …`: `s` SIB bytes of
value `sb`; `M` bytes are consumed before the handler. -/
theorem decode_sse_m67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {pre rx : List UInt8} {op : UInt8} {bs : List UInt8}
    (hpre : pre = [] ∨ pre = [0x66] ∨ pre = [0xF3])
    (hrx : rx = [] ∨ ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F)
    (hbs : ∃ t, bs = [0x67] ++ pre ++ rx ++ [0x0F, op] ++ t)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (s : Nat) (hp : ([0x67] ++ pre ++ rx ++ [0x0F, op]).length + 1 + s ≤ 15)
    (hc : ∀ j ≤ ([0x67] ++ pre ++ rx ++ [(0x0F : UInt8), op]).length + 1 + s,
      Canonical (pc + BitVec.ofNat 64 j))
    (mp : BitVec 8)
    (hok : ∀ n, compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op.toBitVec
      (pfPreA pre n) = mp ∧ two_byte_opcode_modr_m_p .Mode_64bit mp op.toBitVec = true)
    (hcr : (op.toBitVec == 32#8 || (op.toBitVec == 33#8 || (op.toBitVec == 34#8 ||
      op.toBitVec == 35#8))) = false) {modrm sb : BitVec 8}
    (hm : σ.mem[memKey (pc + BitVec.ofNat 64
      ([0x67] ++ pre ++ rx ++ [(0x0F : UInt8), op]).length)]? = some modrm)
    (hs : (s = 0 ∧ x86_decode_sib_p modrm false = false ∧ sb = 0#8) ∨
      (s = 1 ∧ x86_decode_sib_p modrm false = true ∧
        σ.mem[memKey (pc + BitVec.ofNat 64
          (([0x67] ++ pre ++ rx ++ [(0x0F : UInt8), op]).length + 1))]? = some sb))
    (M : Nat) (hM : M = ([0x67] ++ pre ++ rx ++ [(0x0F : UInt8), op]).length + 1 + s) :
    ∃ pf, _get_prefixes_adr pf = 0x67#8 ∧ _get_prefixes_seg pf = 0 ∧ _get_prefixes_lck pf = 0 ∧
      (x86_fetch_decode_execute ()).run σ =
        (two_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 M).setWidth 48)
          pf mp (rxv rx) op.toBitVec modrm sb).run σ := by
  subst hM
  obtain ⟨t, rfl⟩ := hbs
  have hl : ([0x67] ++ pre ++ rx ++ [(0x0F : UInt8), op]).length =
      pre.length + rx.length + 3 := by
    simp; omega
  have hpl : pre.length ≤ 1 := by rcases hpre with rfl | rfl | rfl <;> simp
  have hrl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  have hget : ∀ j (hj : j < pre.length + rx.length + 3), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? =
      some (([0x67] ++ pre ++ rx ++ [(0x0F : UInt8), op])[j]'(by simp; omega)).toBitVec :=
    fun j hj => by
      rw [hb j (by simp; omega)]
      congr 2
      rw [List.getElem_append_left (by simp; omega)]
  obtain ⟨n, hscan, hnum, hnxt, hadr, hseg, hlck⟩ := sse_pre_scan67 h hrip hpre hrx
    (fun j hj => by
      rw [hget j (by simp at hj; omega)]
      congr 2
      have e : [(0x67 : UInt8)] ++ pre ++ rx ++ [(0x0F : UInt8), op] =
          ([0x67] ++ pre ++ rx ++ [0x0F]) ++ [op] := by simp
      simp only [e, List.getElem_append_left hj])
    (fun j hj => hc j (by rw [hl]; simp at hj; omega))
  refine ⟨_, hadr, hseg, hlck, ?_⟩
  rw [hl] at hm hs hc hp ⊢
  have hf := fde_pre67_plain_run h hrip (pre.length + rx.length + 1) (by omega)
    (fun k hk => hc k (by omega)) hscan hnum hnxt hadr (by decide) (by decide) (by decide)
  rw [hf, dispatch_0F, ← (hok n).1]
  have h1 := hget (pre.length + rx.length + 2) (by omega)
  rw [show ([0x67] ++ pre ++ rx ++ [(0x0F : UInt8), op])[pre.length + rx.length + 2]'(by
      simp; omega) = op by
    rw [List.getElem_append_right (by simp)]; simp] at h1
  have hmp := (hok n).1 ▸ (hok n).2
  rcases hs with ⟨rfl, hns, rfl⟩ | ⟨rfl, hys, hsb⟩
  · rw [show pre.length + rx.length + 3 + 1 + 0 = pre.length + rx.length + 2 + 2 by omega]
    exact twobyte67_modrm_run h hrip _ (fun k hk => hc k (by omega)) hadr h1
      (by rw [show pre.length + rx.length + 2 + 1 = pre.length + rx.length + 3 by omega]; exact hm)
      hmp hcr hns _
  · rw [show pre.length + rx.length + 3 + 1 + 1 = pre.length + rx.length + 2 + 3 by omega]
    exact twobyte67_modrm_sib_run h hrip _ (fun k hk => hc k (by omega)) hadr h1
      (by rw [show pre.length + rx.length + 2 + 1 = pre.length + rx.length + 3 by omega]; exact hm)
      (by rw [show pre.length + rx.length + 2 + 2 = pre.length + rx.length + 3 + 1 by omega]
          exact hsb)
      hmp hcr hys _

end KrakenRefinement.Sim.Sse67
