import KrakenRefinement.Sim.Forms.BitCount.MemDecode
import KrakenRefinement.Model.Forms.ExtMisc.Bswap

/-!
# Stage P5 (round 4), model side: the decode of `adcx`/`adox`

`adcx r, r/m` is `66 [REX] 0F 38 F6 /r` and `adox r, r/m` is `F3 [REX] 0F 38 F6 /r`. The model
reads the prefixes, `0F` (no ModRM), `38` (no ModRM; `two_byte_opcode_execute` hands over to
`three_byte_opcode_decode_and_execute`, `two_byte_38`), then `F6`, the ModRM byte and a SIB byte
if the ModRM asks for one (`threebyte_F6_run`), and dispatches to
`first_three_byte_opcode_execute` with the mandatory prefix `66` or `F3` (`decode_adx`). There
`F6` with `66` is `x86_adcx_adox true` and with `F3` is `x86_adcx_adox false`, after the
`LOCK` check and the ADX feature check, which `feature_flag_fn = 1` passes (`dispatch_adcx`,
`dispatch_adox`; DESIGN §4.4).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Sim.BitCount KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Model.ExtMisc KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Model.Adx
variable [SailChoice]

set_option maxRecDepth 8000 in
/-- `0F 38 F6` with the mandatory prefix `66`: the `LOCK` check, then `x86_adcx_adox true`. -/
theorem dispatch_adcx (pm sr tr pf rex modrm sib) :
    first_three_byte_opcode_execute pm sr tr pf 0x66#8 rex 0xF6#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_adcx_adox true pm sr tr pf rex 0xF6#8 modrm sib) := by
  simp +decide only [first_three_byte_opcode_execute, feature_flags_fn,
    ↓reduceIte, Int.reduceBEq, Bool.false_or]

set_option maxRecDepth 8000 in
/-- `0F 38 F6` with the mandatory prefix `F3`: the `LOCK` check, then `x86_adcx_adox false`. -/
theorem dispatch_adox (pm sr tr pf rex modrm sib) :
    first_three_byte_opcode_execute pm sr tr pf 0xF3#8 rex 0xF6#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_adcx_adox false pm sr tr pf rex 0xF6#8 modrm sib) := by
  simp +decide only [first_three_byte_opcode_execute, feature_flags_fn,
    ↓reduceIte, Int.reduceBEq, Bool.false_or]

/-- `dispatch_adcx` without a `LOCK` prefix. -/
theorem dispatch_adcx_run {pm sr tr pf rex modrm sib} (hlck : _get_prefixes_lck pf = 0)
    (σ : XState) :
    (first_three_byte_opcode_execute pm sr tr pf 0x66#8 rex 0xF6#8 modrm sib).run σ =
      (x86_adcx_adox true pm sr tr pf rex 0xF6#8 modrm sib).run σ := by
  rw [dispatch_adcx, hlck]; simp

/-- `dispatch_adox` without a `LOCK` prefix. -/
theorem dispatch_adox_run {pm sr tr pf rex modrm sib} (hlck : _get_prefixes_lck pf = 0)
    (σ : XState) :
    (first_three_byte_opcode_execute pm sr tr pf 0xF3#8 rex 0xF6#8 modrm sib).run σ =
      (x86_adcx_adox false pm sr tr pf rex 0xF6#8 modrm sib).run σ := by
  rw [dispatch_adox, hlck]; simp

omit [SailChoice] in
/-- The mandatory prefix and the ModRM tests the decoder computes for `66`/`F3` `0F 38 F6`. -/
theorem adx_decode_facts (n : BitVec 4) :
    compute_mandatory_prefix_for_three_byte_opcode .Mode_64bit 0x38#8 0xF6#8 (pfAll [0x66] n) =
      0x66#8 ∧
    compute_mandatory_prefix_for_three_byte_opcode .Mode_64bit 0x38#8 0xF6#8 (pfAll [0xF3] n) =
      0xF3#8 ∧
    three_byte_opcode_modr_m_p .Mode_64bit 0x66#8 0x38#8 0xF6#8 = true ∧
    three_byte_opcode_modr_m_p .Mode_64bit 0xF3#8 0x38#8 0xF6#8 = true ∧
    two_byte_opcode_modr_m_p .Mode_64bit
      (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit 0x38#8 (pfAll [0x66] n)) 0x38#8 =
        false ∧
    two_byte_opcode_modr_m_p .Mode_64bit
      (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit 0x38#8 (pfAll [0xF3] n)) 0x38#8 =
        false := by
  revert n; decide


/-- The three-byte stage after `0F 38`: opcode `F6` at `pc + T`, ModRM at `pc + T + 1`, `s` SIB
bytes. -/
theorem threebyte_F6_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (T s : Nat)
    (hc : ∀ k ≤ T + 2 + s, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    {rex modrm sb mp : BitVec 8}
    (hadr : _get_prefixes_adr pf = 0#8)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 T)]? = some 0xF6#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 (T + 1))]? = some modrm)
    (hmp : compute_mandatory_prefix_for_three_byte_opcode .Mode_64bit 0x38#8 0xF6#8 pf = mp)
    (hmm : three_byte_opcode_modr_m_p .Mode_64bit mp 0x38#8 0xF6#8 = true)
    (hs : (s = 0 ∧ x86_decode_sib_p modrm false = false ∧ sb = 0#8) ∨
      (s = 1 ∧ x86_decode_sib_p modrm false = true ∧
        σ.mem[memKey (pc + BitVec.ofNat 64 (T + 2))]? = some sb)) (sr : BitVec 48) :
    (three_byte_opcode_decode_and_execute .Mode_64bit sr ((pc + BitVec.ofNat 64 T).setWidth 48)
        pf rex 0x38#8).run σ =
      (first_three_byte_opcode_execute .Mode_64bit sr ((pc + BitVec.ofNat 64 (T + 2 + s)).setWidth 48)
        pf mp rex 0xF6#8 modrm sb).run σ := by
  have hcT : Canonical (pc + BitVec.ofNat 64 T) := hc T (by omega)
  have hcT1 : Canonical (pc + BitVec.ofNat 64 (T + 1)) := hc (T + 1) (by omega)
  have hcT2 : Canonical (pc + BitVec.ofNat 64 (T + 2)) := hc (T + 2) (by omega)
  rcases hs with ⟨rfl, hns, rfl⟩ | ⟨rfl, hys, hsb⟩
  · simp only [three_byte_opcode_decode_and_execute, run_bind, rme08_fetch_run h hrip _ hb1,
      add_to_iptr_off σ pc T 1 hcT (by decide) hcT1, hmp, hmm, ↓reduceIte, run_pure,
      rme08_fetch_run h hrip _ hb2, add_to_iptr_off σ pc (T + 1) 1 hcT1 (by decide) hcT2,
      Bool.true_and, select_address_size, hadr, in_64bit_mode, BitVec.reduceBEq,
      Bool.false_eq_true, Int.reduceBEq, Mk_modr_m, Mk_sib, hns, show T + 1 + 1 = T + 2 by omega,
      eq_bits_nat]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]
  · simp only [three_byte_opcode_decode_and_execute, run_bind, rme08_fetch_run h hrip _ hb1,
      add_to_iptr_off σ pc T 1 hcT (by decide) hcT1, hmp, hmm, ↓reduceIte, run_pure,
      rme08_fetch_run h hrip _ hb2, add_to_iptr_off σ pc (T + 1) 1 hcT1 (by decide) hcT2,
      Bool.true_and, select_address_size, hadr, in_64bit_mode, BitVec.reduceBEq,
      Bool.false_eq_true, Int.reduceBEq, Mk_modr_m, Mk_sib, hys, show T + 1 + 1 = T + 2 by omega,
      eq_bits_nat, rme08_fetch_run h hrip _ hsb,
      add_to_iptr_off σ pc (T + 2) 1 hcT2 (by decide) (hc (T + 2 + 1) (by omega))]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]

/-- On the escape byte `38` the two-byte dispatcher hands over to the three-byte one. -/
theorem two_byte_38 (pm sr tr pf mp rex modrm sib) :
    two_byte_opcode_execute pm sr tr pf mp rex 0x38#8 modrm sib =
      three_byte_opcode_decode_and_execute pm sr tr pf rex 0x38#8 := by
  simp +decide only [two_byte_opcode_execute, ext_two_byte_opcode_execute, Bool.false_eq_true,
    ↓reduceIte]

/-- The decode of `pre [REX] 0F 38 F6 ModRM [SIB] …` (`pre` = `66` or `F3`) up to
`first_three_byte_opcode_execute`, with the mandatory prefix `pre`. -/
theorem decode_adx {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {pre rx : List UInt8} {bs : List UInt8}
    (hpre : pre = [0x66] ∨ pre = [0xF3])
    (hrx : rx = [] ∨ ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F)
    (hbs : ∃ t, bs = pre ++ rx ++ [0x0F, 0x38, 0xF6] ++ t)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (s : Nat) (hp : (pre ++ rx).length + 4 + s ≤ 15)
    (hc : ∀ j ≤ (pre ++ rx).length + 4 + s, Canonical (pc + BitVec.ofNat 64 j))
    {modrm sb : BitVec 8}
    (hm : σ.mem[memKey (pc + BitVec.ofNat 64 ((pre ++ rx).length + 3))]? = some modrm)
    (hs : (s = 0 ∧ x86_decode_sib_p modrm false = false ∧ sb = 0#8) ∨
      (s = 1 ∧ x86_decode_sib_p modrm false = true ∧
        σ.mem[memKey (pc + BitVec.ofNat 64 ((pre ++ rx).length + 4))]? = some sb))
    (M : Nat) (hM : M = (pre ++ rx).length + 4 + s) :
    ∃ pn, (x86_fetch_decode_execute ()).run σ =
      (first_three_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 M).setWidth 48) (pfAll pre pn) (pre.headD 0).toBitVec (rxv rx)
        0xF6#8 modrm sb).run σ := by
  subst hM
  obtain ⟨t, rfl⟩ := hbs
  have hpre' : PreOk pre := by rcases hpre with rfl | rfl <;> simp [PreOk]
  have hpl : pre.length = 1 := by rcases hpre with rfl | rfl <;> simp
  have hrl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  have hget : ∀ j (hj : j < (pre ++ rx).length + 3), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? =
      some ((pre ++ rx ++ [(0x0F : UInt8), 0x38, 0xF6])[j]'(by simp at hj ⊢; omega)).toBitVec :=
    fun j hj => by
      rw [hb j (by simp at hj ⊢; omega)]
      congr 2
      rw [List.getElem_append_left (by simp at hj ⊢; omega)]
  have e : pre ++ rx ++ [(0x0F : UInt8), 0x38, 0xF6] = (pre ++ rx ++ [0x0F]) ++ [0x38, 0xF6] := by
    simp
  have hscan := scan_pre h hrip hpre' hrx (fun j hj => by
      rw [hget j (by simp at hj ⊢; omega)]
      congr 2
      rw [List.getElem_of_eq e, List.getElem_append_left hj])
    (fun j hj => hc j (by omega))
  obtain ⟨-, hadr, -, hnum, hnxt, -⟩ := pfAll_fields hpre' (BitVec.ofNat 4 (pre ++ rx).length)
  have hf := fde_pre_plain_run h hrip (pre ++ rx).length (by omega)
    (fun k hk => hc k (by omega)) hscan hnum hnxt hadr (by decide) (by decide) (by decide)
  refine ⟨BitVec.ofNat 4 (pre ++ rx).length, ?_⟩
  rw [hf, dispatch_0F]
  have h1 : σ.mem[memKey (pc + BitVec.ofNat 64 ((pre ++ rx).length + 1))]? = some 0x38#8 := by
    rw [hget _ (by omega)]
    congr 2
    rw [List.getElem_append_right (by simp)]
    simp
  have h2 : σ.mem[memKey (pc + BitVec.ofNat 64 ((pre ++ rx).length + 2))]? = some 0xF6#8 := by
    rw [hget _ (by omega)]
    congr 2
    rw [List.getElem_append_right (by simp)]
    simp
  obtain ⟨hmp1, hmp2, hmm1, hmm2, h2b1, h2b2⟩ := adx_decode_facts (BitVec.ofNat 4 (pre ++ rx).length)
  rw [twobyte_plain_run h hrip ((pre ++ rx).length + 1) (fun k hk => hc k (by omega)) hadr h1
    (by rcases hpre with rfl | rfl <;> assumption) (by decide), two_byte_38,
    show (pre ++ rx).length + 1 + 1 = (pre ++ rx).length + 2 by omega]
  rw [threebyte_F6_run h hrip ((pre ++ rx).length + 2) s (fun k hk => hc k (by omega)) hadr h2
    (by rw [show (pre ++ rx).length + 2 + 1 = (pre ++ rx).length + 3 by omega]; exact hm)
    (mp := (pre.headD 0).toBitVec)
    (by rcases hpre with rfl | rfl <;> assumption) (by rcases hpre with rfl | rfl <;> assumption)
    (by rw [show (pre ++ rx).length + 2 + 2 = (pre ++ rx).length + 4 by omega]; exact hs),
    show (pre ++ rx).length + 2 + 2 + s = (pre ++ rx).length + 4 + s by omega]

end KrakenRefinement.Model.Adx
