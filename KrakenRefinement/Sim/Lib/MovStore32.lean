import KrakenRefinement.Sim.Lib.Store32
import KrakenRefinement.Sim.Forms.MovStore

/-!
# Layer (b), Stage C1 library use: 4-byte stores, `mov [b + e], r32`

Representative form for the 4-byte store bridge (`Sim/Lib/Store32.lean`, `Model/Lib/MovStore32.lean`)
and a second user of the optional-REX memory operand `memOperandAt` (`Sim/Lib/MovLoad32.lean`):
* `enc_mov_store32`: the bytes of `mov [b + e], r32` (address size 64, no index) as a `MemShape`
  after `rex32 r b ++ [89]`, every hint;
* `MovStore32`, `instrSim_movStore32`: Kraken stores the low half of `r` (`Mem.storeInt _ _ 4`), the
  model writes it with `wr32` (`mov_store32_exec_run`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

/-! ## Encoder side -/

theorem enc_mov_store32 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {r b : Reg64}
    {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 .W32
      (.mov (.mem ⟨some (.reg b), none, e⟩) (.regOrMem (.reg (.low r .W32))))) = some bs) :
    n = bs.length ∧ MemShape L a (rex32 r b ++ [0x89]) r b e bs := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.movOp, Enc.memMod, Enc.withModRM,
    Enc.regCode, Enc.opsz, Enc.lits, Enc.byteOr, Enc.dispCands, Bool.false_or] at he
  simp at he
  rw [rexOpt_eq] at he
  unfold MemShape sibOf rmOf
  have e1 : ∀ x : Reg64, @decide (8 ≤ Enc.regNum x) (Nat.decLe 8 (Enc.regCode (Reg.low x .W32)).num)
      = decide (8 ≤ Enc.regNum x) := fun _ => rfl
  simp only [e1] at he
  simp only [rex32, rexOpt, Bool.or_eq_true, decide_eq_true_eq] at he ⊢
  by_cases hxy : 8 ≤ Enc.regNum r ∨ 8 ≤ Enc.regNum b <;> simp only [hxy, ↓reduceIte] at he ⊢
  · by_cases h4 : Enc.regNum b % 8 = 4
    · have h5 : Enc.regNum b % 8 ≠ 5 := by omega
      by_cases c0 : (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt = 0 <;>
      by_cases c8 : Enc.inS 8 (@ConstExpr.interp! L e ⟨a, a + 5⟩).toInt <;>
      by_cases c32 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 8⟩).toInt <;>
      cases hd : h.disp <;>
      simp [hd, h4, c0, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.dispVal,
        Enc.dispFits] at he <;>
      obtain ⟨rfl, rfl⟩ := he <;>
      simp [h4, c0, c8, c32] <;>
      first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
        exact Or.inl rfl
    · by_cases h5 : Enc.regNum b % 8 = 5
      · by_cases c8 : Enc.inS 8 (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt <;>
        by_cases c32 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 7⟩).toInt <;>
        cases hd : h.disp <;>
        simp [hd, h5, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.dispVal,
          Enc.dispFits] at he <;>
        obtain ⟨rfl, rfl⟩ := he <;>
        simp [h5, c8, c32] <;>
        first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
          exact Or.inl rfl | exact Or.inr rfl
      · by_cases c0 : (@ConstExpr.interp! L e ⟨a, a + 3⟩).toInt = 0 <;>
        by_cases c8 : Enc.inS 8 (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt <;>
        by_cases c32 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 7⟩).toInt <;>
        cases hd : h.disp <;>
        simp [hd, h4, h5, c0, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.dispVal,
          Enc.dispFits] at he <;>
        obtain ⟨rfl, rfl⟩ := he <;>
        simp [h4, h5, c0, c8, c32] <;>
        first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
          exact Or.inl rfl | exact Or.inr rfl
  · by_cases h4 : Enc.regNum b % 8 = 4
    · have h5 : Enc.regNum b % 8 ≠ 5 := by omega
      by_cases c0 : (@ConstExpr.interp! L e ⟨a, a + 3⟩).toInt = 0 <;>
      by_cases c8 : Enc.inS 8 (@ConstExpr.interp! L e ⟨a, a + 4⟩).toInt <;>
      by_cases c32 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 7⟩).toInt <;>
      cases hd : h.disp <;>
      simp [hd, h4, c0, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.dispVal,
        Enc.dispFits] at he <;>
      obtain ⟨rfl, rfl⟩ := he <;>
      simp [h4, c0, c8, c32] <;>
      first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
        exact Or.inl rfl
    · by_cases h5 : Enc.regNum b % 8 = 5
      · by_cases c8 : Enc.inS 8 (@ConstExpr.interp! L e ⟨a, a + 3⟩).toInt <;>
        by_cases c32 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 6⟩).toInt <;>
        cases hd : h.disp <;>
        simp [hd, h5, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.dispVal,
          Enc.dispFits] at he <;>
        obtain ⟨rfl, rfl⟩ := he <;>
        simp [h5, c8, c32] <;>
        first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
          exact Or.inl rfl | exact Or.inr rfl
      · by_cases c0 : (@ConstExpr.interp! L e ⟨a, a + 2⟩).toInt = 0 <;>
        by_cases c8 : Enc.inS 8 (@ConstExpr.interp! L e ⟨a, a + 3⟩).toInt <;>
        by_cases c32 : Enc.inS 32 (@ConstExpr.interp! L e ⟨a, a + 6⟩).toInt <;>
        cases hd : h.disp <;>
        simp [hd, h4, h5, c0, c8, c32, Enc.firstFit, Enc.resolve, Enc.Piece.len, Enc.dispVal,
          Enc.dispFits] at he <;>
        obtain ⟨rfl, rfl⟩ := he <;>
        simp [h4, h5, c0, c8, c32] <;>
        first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
          exact Or.inl rfl | exact Or.inr rfl

/-- `mov [b + e], r32`: a 4-byte store of the low half of `r`, address size 64, no index
register, any displacement expression `e`. -/
def MovStore32 (i : Instr) : Prop :=
  ∃ r b e, i = .regular .W64 .W32 (.mov (.mem ⟨some (.reg b), none, e⟩)
    (.regOrMem (.reg (.low r .W32))))

/-- Kraken's step of `mov [b + e], r32` at directive `k`. -/
theorem movStore32_instrEffect [Host] (k : Nat) (r b : Reg64) (e : ConstExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W32 (.mov (.mem ⟨some (.reg b), none, e⟩)
        (.regOrMem (.reg (.low r .W32))))) dat).All P ↔
    (dat.store (krAddr dat.regs b e
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)
      (w := .W32) ((dat.regs.get64 r).setWidth 32) (fun d' => .done ⟨d',
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := by
  rw [← get_low32]; exact Iff.rfl

section Sim
variable [SailChoice] {σ : XState}

/-- The last part of the model step of `[REX] 89 /r` with a memory operand (cf.
`mov_load32_finish`). -/
theorem mov_store32_finish (hm : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {r b : Reg64} {md : Nat} (hmd : md < 3) {L n len : Nat}
    (hn : n ≤ 4) (hlen : L + n = len) (hlen15 : len ≤ 15)
    (hc : ∀ j ≤ len, Canonical (pc + BitVec.ofNat 64 j)) (pn : BitVec 4) (sib : BitVec 8)
    (hmod3 : _get_modr_m_mod (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec ≠ 3#2)
    (hfde : (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0x89#8 pn) (rx32 r b) 0x89#8 (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec
        sib).run σ)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) (rx32 r b)
      (_get_modr_m_r_m (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec)
      (_get_modr_m_mod (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec) sib 0#3).run σ =
        .ok (ea, (n : Int)) σ)
    (hcea : ∀ k ≤ 3, Canonical (ea + BitVec.ofNat 64 k)) {v : BitVec 64}
    (hsrc : gprGet? σ.regs r = some v) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 len),
               mem := wr32 σ.mem ea (v.setWidth 32) } := by
  rw [hfde, mov_store32_exec_run hm hrip L n hn (by omega) (fun j hj => hc j (by omega)) pn
    (rx32_facts r b).1 hmod3 hea hcea (by rw [modrm_reg32 md hmd r b]; exact hsrc), hlen]

end Sim

theorem instrSim_movStore32 : InstrSimFor Enc.enc MovStore32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨r, b, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨-, hshape⟩ := enc_mov_store32 (h := hints k) hbs
  rw [movStore32_instrEffect, krAddr_eq] at hstep
  obtain ⟨⟨bs4, hl4⟩, hQ, hC⟩ := store32_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytes4 hl4
  obtain ⟨hcw, -⟩ := MemAgree.load4 hR.dmem hl4
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨-, hno, hyes⟩ := rx32_facts r b
  obtain ⟨md, n, hmd, hn, hb2, hmod3, hcase⟩ :=
    memOperandAt hm hrip hshape hbytes hcan (rx32 r b) (hR.regs.1 b) (modrm_rm32 r b)
      (modrm_sib32 r b)
  obtain ⟨tl, htl⟩ := memShape_append hshape
  have hsrc := hR.regs.1 r
  have hb0 := bytes_getD hbytes 0
  have hb1 := bytes_getD hbytes 1
  have h15 : bs.length ≤ 15 := by
    rcases hcase with ⟨-, hl, -⟩ | ⟨-, hl, -, -⟩ <;> rw [hl] <;>
      rcases rex32_cases r b with hx | hx <;> simp [hx] <;> omega
  have hnoS : Enc.regNum b % 8 ≠ 4 →
      x86_decode_sib_p (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec false = false := by
    intro h4
    simp [x86_decode_sib_p, (modrm_rm32 r b h4 md hmd).1]
  have hyesS : Enc.regNum b % 8 = 4 →
      x86_decode_sib_p (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec false = true := by
    intro h4
    have : (_get_modr_m_mod (Enc.modrm md (Enc.regNum r) (rmOf b)).toBitVec == 3#2) = false := by
      simpa using hmod3
    simp [x86_decode_sib_p, (modrm_sib32 r b h4 md hmd).1, this]
  obtain ⟨hrun⟩ : Nonempty ((x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip (s.pc.toBitVec + BitVec.ofNat 64 bs.length),
               mem := wr32 σ.mem (s.data.regs.get64 b +
                 (e.interp! ⟨Host.addrOf k, Host.addrOf k + .ofNat bs.length⟩).toBitVec)
                 ((s.data.regs.get64 r).setWidth 32) }) := by
    rcases rex32_cases r b with hx | hx
    · have hpl : (rex32 r b ++ [0x89]).length = 1 := by rw [hx]; rfl
      rw [hx] at htl
      subst htl
      have hb0' : σ.mem[memKey s.pc.toBitVec]? = some (0x89#8) := by
        simpa using hb0 (by simp)
      rw [hpl] at hb2 hcase
      rw [hno hx] at hcase
      rcases hcase with ⟨h4, hl, hea⟩ | ⟨h4, hl, hb3, hea⟩
      · refine ⟨mov_store32_finish hm hrip hmd hn hl.symm h15 hcan 0#4 0#8 hmod3 ?_
          (by rw [hno hx]; exact hea) (fun j hj => hcw j hj) hsrc⟩
        rw [hno hx]
        exact fde_modrm_run hm hrip (fun j hj => hcan j (by omega)) hb0' hb2 (by decide)
          (by decide) (by decide) (by decide) (by decide) (hnoS h4)
      · refine ⟨mov_store32_finish hm hrip hmd hn hl.symm h15 hcan 0#4 _ hmod3 ?_
          (by rw [hno hx]; exact hea) (fun j hj => hcw j hj) hsrc⟩
        rw [hno hx]
        exact fde_modrm_sib_run hm hrip (fun j hj => hcan j (by omega)) hb0' hb2 hb3 (by decide)
          (by decide) (by decide) (by decide) (by decide) (hyesS h4)
    · have hpl : (rex32 r b ++ [0x89]).length = 2 := by rw [hx]; rfl
      obtain ⟨hrx, hr1, hr2⟩ := hyes hx
      rw [hx] at htl
      subst htl
      have hb0' : σ.mem[memKey s.pc.toBitVec]? = some (rex32b r b).toBitVec := by
        simpa using hb0 (by simp)
      have hb1' : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 1)]? = some (0x89#8) := by
        simpa using hb1 (by simp)
      rw [hpl] at hb2 hcase
      rw [hrx] at hcase
      rcases hcase with ⟨h4, hl, hea⟩ | ⟨h4, hl, hb3, hea⟩
      · refine ⟨mov_store32_finish hm hrip hmd hn hl.symm h15 hcan 1#4 0#8 hmod3 ?_
          (by rw [hrx]; exact hea) (fun j hj => hcw j hj) hsrc⟩
        rw [hrx]
        exact fde_rex_modrm_run hm hrip (fun j hj => hcan j (by omega)) hb0' hb1' hb2 hr1 hr2
          (by decide) (by decide) (by decide) (by decide) (by decide) (hnoS h4)
      · refine ⟨mov_store32_finish hm hrip hmd hn hl.symm h15 hcan 1#4 _ hmod3 ?_
          (by rw [hrx]; exact hea) (fun j hj => hcw j hj) hsrc⟩
        rw [hrx]
        exact fde_rex_modrm_sib_run hm hrip (fun j hj => hcan j (by omega)) hb0' hb1' hb2 hb3 hr1
          hr2 (by decide) (by decide) (by decide) (by decide) (by decide) (hyesS h4)
  exact sim_store4_rip hR he hwin hrun hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim
