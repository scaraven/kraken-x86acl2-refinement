import KrakenRefinement.Sim.Forms.NarrowMem.TwoByte
import KrakenRefinement.Model.Forms.Sse.Decode

/-!
# E10 legacy SSE: fetch and decode of `[pre] [REX] 0F op ModRM` with a register `rm` operand

`decode_sse`: for a mandatory prefix `pre` (none, `66` or `F3`), an optional REX byte and a
ModRM byte with mod = 11, the model's fetch and decode reaches `two_byte_opcode_execute` with a
prefix vector `pf` (no address-size, segment or LOCK prefix) and the mandatory prefix `mp` the
caller computes for the opcode (`hok`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.NopAlign
open KrakenRefinement.Model.Sse KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Sse

/-- The prefix vector of a scan of `pre` (none, `66` or `F3`) up to the `0F` escape. -/
def pfPre : List UInt8 → BitVec 4 → BitVec 52
  | [] => pfOf 0x0F#8
  | [0x66] => pf66 0x0F#8
  | _ => pfF3 0x0F#8

variable [SailChoice]

theorem decode_sse {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {pre rx : List UInt8} {op mb : UInt8} {bs : List UInt8}
    (hpre : pre = [] ∨ pre = [0x66] ∨ pre = [0xF3])
    (hrx : rx = [] ∨ ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F)
    (hbs : bs = pre ++ rx ++ [0x0F, op, mb])
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j))
    (hmod : _get_modr_m_mod mb.toBitVec = 3#2) (mp : BitVec 8)
    (hok : ∀ n, compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op.toBitVec
      (pfPre pre n) = mp ∧ two_byte_opcode_modr_m_p .Mode_64bit mp op.toBitVec = true)
    (hcr : (op.toBitVec == 32#8 || (op.toBitVec == 33#8 || (op.toBitVec == 34#8 ||
      op.toBitVec == 35#8))) = false) :
    ∃ pf, _get_prefixes_adr pf = 0 ∧ _get_prefixes_seg pf = 0 ∧ _get_prefixes_lck pf = 0 ∧
      (x86_fetch_decode_execute ()).run σ =
        (two_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 bs.length).setWidth 48) pf mp (rxv rx) op.toBitVec mb.toBitVec
          0#8).run σ := by
  subst hbs
  have hb' : ∀ j (hj : j < (pre ++ rx ++ [0x0F, op, mb]).length) (v : UInt8),
      (pre ++ rx ++ [(0x0F : UInt8), op, mb])[j] = v →
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some v.toBitVec := fun j hj v hv => by
    rw [hb j hj, hv]
  have hlen : (pre ++ rx ++ [(0x0F : UInt8), op, mb]).length = pre.length + rx.length + 3 := by
    simp; omega
  have h0 : ∀ (hj : 0 < (pre ++ rx ++ [0x0F, op, mb]).length) (v : UInt8),
      (pre ++ rx ++ [(0x0F : UInt8), op, mb])[0] = v →
      σ.mem[memKey pc]? = some v.toBitVec := fun hj v hv => by simpa using hb' 0 hj v hv
  rw [hlen] at hc ⊢
  have hpl : pre.length ≤ 1 := by rcases hpre with rfl | rfl | rfl <;> simp
  have hrl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  have dec := fun (pf : BitVec 52) (rex : BitVec 8) (p : Nat) (hp : p = pre.length + rx.length)
      (hpre' : (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ = .ok (pf, rex) σ)
      (hnum : _get_prefixes_num pf = BitVec.ofNat 4 p) (hnxt : _get_prefixes_nxt pf = 0x0F#8)
      (hadr : _get_prefixes_adr pf = 0#8)
      (hmp : compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op.toBitVec pf = mp) =>
    hmp ▸ sse_decode_rr h hrip p (by omega) (fun k hk => hc k (by omega)) hpre' hnum hnxt hadr
      (hb' (p + 1) (by simp; omega) op (by
        subst hp; rw [List.getElem_append_right (by simp)]; simp))
      (hb' (p + 2) (by simp; omega) mb (by
        subst hp; rw [List.getElem_append_right (by simp)]; simp))
      (hmp ▸ (hok 0).2) hcr hmod
  rcases hpre with rfl | rfl | rfl <;> rcases hrx with rfl | ⟨y, rfl, hy1, hy2⟩
  · have hp := pre_none_run h hrip (op := 0x0F#8) (h0 (by simp) 0x0F rfl) (by decide) (by decide)
    exact ⟨_, pfOf_adr _ _, pfOf_seg _ _, pfOf_lck _ _, dec _ _ 0 rfl hp (pfOf_num _ _)
      (pfOf_nxt _ _) (pfOf_adr _ _) (hok 0#4).1⟩
  · have hp := pre_rex_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (h0 (by simp) y rfl) (hb' 1 (by simp) 0x0F rfl) hy1 hy2 (by decide) (by decide)
    exact ⟨_, pfOf_adr _ _, pfOf_seg _ _, pfOf_lck _ _, dec _ _ 1 rfl hp (pfOf_num _ _)
      (pfOf_nxt _ _) (pfOf_adr _ _) (hok 1#4).1⟩
  · have hp := pre1_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (h0 (by simp) 0x66 rfl) (hb' 1 (by simp) 0x0F rfl) (by decide) (by decide)
    exact ⟨_, pf66_adr _ _, pf66_seg _ _, pf66_lck _ _, dec _ _ 1 rfl hp (pf66_num _ _)
      (pf66_nxt _ _) (pf66_adr _ _) (hok 1#4).1⟩
  · have hp := pre_66_rex_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (h0 (by simp) 0x66 rfl) (hb' 1 (by simp) y rfl) (hb' 2 (by simp) 0x0F rfl) hy1 hy2
      (by decide) (by decide)
    exact ⟨_, pf66_adr _ _, pf66_seg _ _, pf66_lck _ _, dec _ _ 2 rfl hp (pf66_num _ _)
      (pf66_nxt _ _) (pf66_adr _ _) (hok 2#4).1⟩
  · have hp := pre_F3_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (h0 (by simp) 0xF3 rfl) (hb' 1 (by simp) 0x0F rfl) (by decide) (by decide)
    exact ⟨_, pfF3_adr _ _, pfF3_seg _ _, pfF3_lck _ _, dec _ _ 1 rfl hp (pfF3_num _ _)
      (pfF3_nxt _ _) (pfF3_adr _ _) (hok 1#4).1⟩
  · have hp := pre_F3_rex_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (h0 (by simp) 0xF3 rfl) (hb' 1 (by simp) y rfl) (hb' 2 (by simp) 0x0F rfl) hy1 hy2
      (by decide) (by decide)
    exact ⟨_, pfF3_adr _ _, pfF3_seg _ _, pfF3_lck _ _, dec _ _ 2 rfl hp (pfF3_num _ _)
      (pfF3_nxt _ _) (pfF3_adr _ _) (hok 2#4).1⟩

end KrakenRefinement.Sim.Sse
