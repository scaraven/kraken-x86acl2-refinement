import KrakenRefinement.Manual.Sim.ExecMemRun

/-!
# Stage P3: `decodeM` and `decodeMemM` on the bytes of a memory form

On the bytes of a legacy SSE memory form (ModRM.mod ≠ 11) `decodeM` finds nothing (each of its
patterns requires mod = 11) and `decodeMemM` returns the operation, the ModRM and SIB bytes, the
REX byte and the offset of the displacement (`decode_legMem`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Manual

theorem modOf_get (x : BitVec 8) : modOf x = _get_modr_m_mod x := by
  simp [modOf, _get_modr_m_mod, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem rmOf_get (x : BitVec 8) : rmOf x = _get_modr_m_r_m x := by
  simp [rmOf, _get_modr_m_r_m, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem regOf_get (x : BitVec 8) : regOf x = _get_modr_m_reg x := by
  simp [regOf, _get_modr_m_reg, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem sib_p_rmOf {x : BitVec 8} (h : _get_modr_m_mod x ≠ 3#2) :
    x86_decode_sib_p x false = decide (rmOf x = 4) := by
  have h' : (_get_modr_m_mod x == 3#2) = false := by simpa using h
  by_cases h4 : _get_modr_m_r_m x = 4#3 <;> simp [x86_decode_sib_p, h', rmOf_get, h4]

/-- The legacy memory pattern at `p`: an optional REX byte (`rex`, else 0) and `0F esc opc ModRM
[SIB]`, ModRM.mod ≠ 11. -/
theorem decodeLegacyMem_eq {b : Nat → Option (BitVec 8)} {np : Bool} {p q : Nat}
    {rex esc opc mb sb : BitVec 8} {op : MOp} {nimm : Nat}
    (hrex : (b p = some rex ∧ rex.extractLsb' 3 5 = 0b01000#5 ∧ q = p + 1) ∨
      (b p = some 0x0F ∧ rex = 0 ∧ q = p))
    (h0f : b q = some 0x0F) (hesc : b (q + 1) = some esc) (hopc : b (q + 2) = some opc)
    (hm : b (q + 3) = some mb) (hmod : modOf mb ≠ 3)
    (hsib : rmOf mb = 4 → b (q + 4) = some sb) (hsb0 : rmOf mb ≠ 4 → sb = 0)
    (hform : (np = false ∧ esc = 0x38 ∧ opc = 0x00 ∧ op = .pshufb ∧ nimm = 0) ∨
      (np = false ∧ esc = 0x3A ∧ opc = 0x0F ∧ op = .palignr ∧ nimm = 1) ∨
      (np = false ∧ esc = 0x3A ∧ opc = 0x0E ∧ op = .pblendw ∧ nimm = 1) ∨
      (np = true ∧ esc = 0x38 ∧ opc = 0xCB ∧ op = .sha256rnds2 ∧ nimm = 0) ∨
      (np = true ∧ esc = 0x38 ∧ opc = 0xCC ∧ op = .sha256msg1 ∧ nimm = 0) ∨
      (np = true ∧ esc = 0x38 ∧ opc = 0xCD ∧ op = .sha256msg2 ∧ nimm = 0)) :
    decodeLegacyMem b np p = some (MemDec.mk op .legacy 4 (regNum false (rex.getLsbD 2) (regOf mb))
      rex mb sb (q + 4 + (if rmOf mb = 4 then 1 else 0)) nimm 0) ∧
    decodeLegacy b np p = none := by
  obtain ⟨r, hp, hif⟩ : ∃ r, b p = some r ∧
      (if r.extractLsb' 3 5 = 0b01000#5 then (r, p + 1) else (0#8, p)) = (rex, q) := by
    rcases hrex with ⟨hp, hr, rfl⟩ | ⟨hp, rfl, rfl⟩
    · exact ⟨rex, hp, by simp [hr]⟩
    · exact ⟨_, hp, by rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]; rfl⟩
  have hm3 : ¬ modOf mb = 3#2 := hmod
  unfold decodeLegacyMem decodeLegacy
  simp only [hp, Option.bind_eq_bind, Option.bind_some, hif, h0f, hesc, hopc, hm]
  by_cases h4 : rmOf mb = 4#3
  · have hs := hsib h4
    rcases hform with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
    simp [guard, hm3, h4, hs, Option.pure_def]
  · have hs := hsb0 h4
    subst hs
    rcases hform with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
    simp [guard, hm3, h4, Option.pure_def] <;> rfl

/-- The REX byte of a legacy SSE form (REX.W = 0): none, or a byte `0100 0RXB` that no other
prefix or escape byte the decoders test equals. -/
theorem rex_dec {R X B : Bool} {rx : List UInt8} (h : Enc.rex false R X B false false = some rx) :
    (rx = [] ∧ R = false ∧ rxv rx = 0#8) ∨
    ∃ y : UInt8, rx = [y] ∧ y.toBitVec.extractLsb' 3 5 = 0b01000#5 ∧
      y.toBitVec.getLsbD 2 = R ∧ rxv rx = y.toBitVec ∧ y.toBitVec ≠ 0x66#8 ∧
      y.toBitVec ≠ 0xC4#8 ∧ y.toBitVec ≠ 0xC5#8 ∧ y.toBitVec ≠ 0x62#8 := by
  cases R <;> cases X <;> cases B <;> simp [Enc.rex] at h <;> subst h <;>
    first
    | exact .inl ⟨rfl, rfl, rfl⟩
    | exact .inr ⟨_, rfl, by decide, by decide, rfl, by decide, by decide, by decide, by decide⟩

/-- `decodeM` and `decodeMemM` on the bytes `pre [REX] 0F esc opc ModRM [SIB] …` of one of the
six legacy SSE memory forms (`hform`): ModRM `mb` with mod ≠ 11, the SIB byte `sb` (0 without
one). -/
theorem decode_legMem {b : Nat → Option (BitVec 8)} {pre rx : List UInt8} {esc opc : UInt8}
    {R X B : Bool} {op : MOp} {nimm : Nat} {mb sb : BitVec 8}
    (hrx : Enc.rex false R X B false false = some rx)
    (hform : (pre = [0x66] ∧ esc = 0x38 ∧ opc = 0x00 ∧ op = .pshufb ∧ nimm = 0) ∨
      (pre = [0x66] ∧ esc = 0x3A ∧ opc = 0x0F ∧ op = .palignr ∧ nimm = 1) ∨
      (pre = [0x66] ∧ esc = 0x3A ∧ opc = 0x0E ∧ op = .pblendw ∧ nimm = 1) ∨
      (pre = [] ∧ esc = 0x38 ∧ opc = 0xCB ∧ op = .sha256rnds2 ∧ nimm = 0) ∨
      (pre = [] ∧ esc = 0x38 ∧ opc = 0xCC ∧ op = .sha256msg1 ∧ nimm = 0) ∨
      (pre = [] ∧ esc = 0x38 ∧ opc = 0xCD ∧ op = .sha256msg2 ∧ nimm = 0))
    (hP : ∀ j (hj : j < (pre ++ rx ++ [0x0f, esc, opc]).length),
      b j = some ((pre ++ rx ++ [0x0f, esc, opc])[j]).toBitVec)
    (hm : b (pre.length + rx.length + 3) = some mb) (hmod : modOf mb ≠ 3)
    (hsib : rmOf mb = 4 → b (pre.length + rx.length + 4) = some sb)
    (hsb0 : rmOf mb ≠ 4 → sb = 0) :
    decodeM b = none ∧ decodeMemM b = some (MemDec.mk op .legacy 4 (regNum false R (regOf mb))
      (rxv rx) mb sb (pre.length + rx.length + 4 + (if rmOf mb = 4 then 1 else 0)) nimm 0) := by
  have hform' : (pre = [0x66] ∧ ((false = false ∧ esc.toBitVec = 0x38 ∧ opc.toBitVec = 0x00 ∧
      op = .pshufb ∧ nimm = 0) ∨
      (false = false ∧ esc.toBitVec = 0x3A ∧ opc.toBitVec = 0x0F ∧ op = .palignr ∧ nimm = 1) ∨
      (false = false ∧ esc.toBitVec = 0x3A ∧ opc.toBitVec = 0x0E ∧ op = .pblendw ∧ nimm = 1) ∨
      (false = true ∧ esc.toBitVec = 0x38 ∧ opc.toBitVec = 0xCB ∧ op = .sha256rnds2 ∧ nimm = 0) ∨
      (false = true ∧ esc.toBitVec = 0x38 ∧ opc.toBitVec = 0xCC ∧ op = .sha256msg1 ∧ nimm = 0) ∨
      (false = true ∧ esc.toBitVec = 0x38 ∧ opc.toBitVec = 0xCD ∧ op = .sha256msg2 ∧ nimm = 0)))
      ∨ (pre = [] ∧ ((true = false ∧ esc.toBitVec = 0x38 ∧ opc.toBitVec = 0x00 ∧
      op = .pshufb ∧ nimm = 0) ∨
      (true = false ∧ esc.toBitVec = 0x3A ∧ opc.toBitVec = 0x0F ∧ op = .palignr ∧ nimm = 1) ∨
      (true = false ∧ esc.toBitVec = 0x3A ∧ opc.toBitVec = 0x0E ∧ op = .pblendw ∧ nimm = 1) ∨
      (true = true ∧ esc.toBitVec = 0x38 ∧ opc.toBitVec = 0xCB ∧ op = .sha256rnds2 ∧ nimm = 0) ∨
      (true = true ∧ esc.toBitVec = 0x38 ∧ opc.toBitVec = 0xCC ∧ op = .sha256msg1 ∧ nimm = 0) ∨
      (true = true ∧ esc.toBitVec = 0x38 ∧ opc.toBitVec = 0xCD ∧ op = .sha256msg2 ∧ nimm = 0))) := by
    rcases hform with ⟨h1, rfl, rfl, h4, h5⟩ | ⟨h1, rfl, rfl, h4, h5⟩ | ⟨h1, rfl, rfl, h4, h5⟩ |
      ⟨h1, rfl, rfl, h4, h5⟩ | ⟨h1, rfl, rfl, h4, h5⟩ | ⟨h1, rfl, rfl, h4, h5⟩ <;>
      simp [h1, h4, h5]
  rcases rex_dec hrx with ⟨rfl, rfl, hv⟩ | ⟨y, rfl, hy, rfl, hv, h66, hc4, hc5, h62⟩ <;>
  rw [hv] <;>
  rcases hform' with ⟨rfl, hf⟩ | ⟨rfl, hf⟩
  · have h0 := hP 0 (by simp)
    have h1 := hP 1 (by simp)
    have h2 := hP 2 (by simp)
    have h3 := hP 3 (by simp)
    simp at h0 h1 h2 h3 hm hsib
    obtain ⟨d1, d2⟩ := decodeLegacyMem_eq (p := 1) (q := 1) (.inr ⟨h1, rfl, rfl⟩) h1 h2
      h3 hm hmod hsib hsb0 hf
    exact ⟨by simp [decodeM, h0, d2], by simp [decodeMemM, h0, d1]⟩
  · have h0 := hP 0 (by simp)
    have h1 := hP 1 (by simp)
    have h2 := hP 2 (by simp)
    simp at h0 h1 h2 hm hsib
    obtain ⟨d1, d2⟩ := decodeLegacyMem_eq (p := 0) (q := 0) (.inr ⟨h0, rfl, rfl⟩) h0 h1
      h2 hm hmod hsib hsb0 hf
    exact ⟨by simp [decodeM, h0, d2], by simp [decodeMemM, h0, d1]⟩
  · have h0 := hP 0 (by simp)
    have h1 := hP 1 (by simp)
    have h2 := hP 2 (by simp)
    have h3 := hP 3 (by simp)
    have h4 := hP 4 (by simp)
    simp at h0 h1 h2 h3 h4 hm hsib
    obtain ⟨d1, d2⟩ := decodeLegacyMem_eq (p := 1) (q := 2) (.inl ⟨h1, hy, rfl⟩) h2 h3
      h4 hm hmod hsib hsb0 hf
    exact ⟨by simp [decodeM, h0, d2], by simp [decodeMemM, h0, d1]⟩
  · have h0 := hP 0 (by simp)
    have h1 := hP 1 (by simp)
    have h2 := hP 2 (by simp)
    have h3 := hP 3 (by simp)
    simp at h0 h1 h2 h3 hm hsib
    obtain ⟨d1, d2⟩ := decodeLegacyMem_eq (p := 0) (q := 1) (.inl ⟨h0, hy, rfl⟩) h1 h2
      h3 hm hmod hsib hsb0 hf
    exact ⟨by simp [decodeM, h0, h66, hc4, hc5, h62, d2],
      by simp [decodeMemM, h0, h66, hc4, hc5, h62, d1]⟩

end KrakenRefinement.Manual
