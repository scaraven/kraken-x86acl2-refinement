import KrakenRefinement.Sim.Forms.ExtMisc.Movsx
import KrakenRefinement.Model.Forms.ExtMisc.Bswap

/-!
# E4 `ExtMisc`: `bswap r32` and `bswap r64` (EXTEND-ABC §1.1, A-7)

`Bswap32`, `Bswap64`: `bswap` of any 32- or 64-bit register, any address size. The encoder emits
`0F C8+r`, with REX.W for 64 bits and REX.B for r8..r15. Kraken concatenates the bytes in
reverse order; the model rebuilds the integer with `logapp`/`logtail_int`
(`Model/Forms/ExtMisc/Bswap.lean`, `bswap64_val`, `bswap32_val`). The 32-bit form writes the
result zero-extended in both. (`bswap r16` is undefined in Kraken and the encoder rejects it.)
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.ExtMisc
open KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.ExtMisc

/-- `bswap r64`. -/
def Bswap64 (i : Instr) : Prop := ∃ aw r, i = .regular aw .W64 (.bswap (.low r .W64))

/-- `bswap r32`. -/
def Bswap32 (i : Instr) : Prop := ∃ aw r, i = .regular aw .W32 (.bswap (.low r .W32))

section Kraken
variable [Host] (k : Nat) (dat : MachineData) (P : MachineState → Prop)

theorem bswap64_instrEffect (aw : Width) (r : Reg64) :
    (instrEffect k (.regular aw .W64 (.bswap (.low r .W64))) dat).All P ↔
    P ⟨{ dat with regs := dat.regs.set64 r (bswapK64 (dat.regs.get64 r)) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64 dat.regs r]
  exact Iff.rfl

theorem bswap32_instrEffect (aw : Width) (r : Reg64) :
    (instrEffect k (.regular aw .W32 (.bswap (.low r .W32))) dat).All P ↔
    P ⟨{ dat with
        regs := dat.regs.set64 r ((bswapK32 ((dat.regs.get64 r).setWidth 32)).zeroExtend 64) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_lowW dat.regs r .W32]
  exact Iff.rfl

end Kraken

/-- The encoder's bytes for `bswap r` at width 64 (`W`) or 32. -/
theorem enc_bswap {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width} {r : Reg64}
    {bs : List UInt8} (W : Bool)
    (he : Enc.encode L a n h (.regular aw (if W then .W64 else .W32)
      (.bswap (.low r (if W then .W64 else .W32)))) = some bs) :
    ∃ rx, Enc.rex W false false (decide (8 ≤ Enc.regNum r)) false false = some rx ∧
      bs = rx ++ [0x0F, UInt8.ofNat (0xC8 + Enc.regNum r % 8)] := by
  cases W <;> cases r <;>
  · simp [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.withOpReg, Enc.opsz, Enc.regCode,
      Enc.rex, Enc.regNum, Enc.lits, Enc.firstFit, Enc.resolve] at he ⊢
    try exact he.2.symm

/-- Decode of `[REX] 0F op` with `op` in `C8`..`CF` (no ModRM): the step is `x86_bswap` after
`rx.length + 2` bytes, for a prefix vector without lock, address-size or operand-size override. -/
theorem decode_bswap [SailChoice] {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {rx : List UInt8} {op : UInt8} {bs : List UInt8}
    (hrx : rx = [] ∨ ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F)
    (hbs : bs = rx ++ [0x0F, op])
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j))
    (h1 : 0xC8 ≤ op.toBitVec.toNat) (h2 : op.toBitVec.toNat ≤ 0xCF) :
    ∃ pf, (x86_fetch_decode_execute ()).run σ =
      (x86_bswap .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 bs.length).setWidth 48) pf
        (rxv rx) op.toBitVec 0#8 0#8).run σ ∧ _get_prefixes_opr pf = 0 := by
  subst hbs
  have hl : (rx ++ [(0x0F : UInt8), op]).length = rx.length + 2 := by simp
  rw [hl] at hc ⊢
  have hb' : ∀ j (hj : j < rx.length + 2), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? =
      some ((rx ++ [(0x0F : UInt8), op])[j]'(by simp; omega)).toBitVec := fun j hj =>
    hb j (by simp; omega)
  have hdf := bswap_decode_facts h1 h2
  have tail : ∀ (p : Nat) (pn : BitVec 4), p + 2 = rx.length + 2 →
      (x86_fetch_decode_execute ()).run σ = (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 (p + 1)).setWidth 48) (pfOf 0x0F#8 pn) (rxv rx) 0x0F#8 0#8
          0#8).run σ →
      σ.mem[memKey (pc + BitVec.ofNat 64 (p + 1))]? = some op.toBitVec →
      (x86_fetch_decode_execute ()).run σ =
        (x86_bswap .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 (rx.length + 2)).setWidth 48)
          (pfOf 0x0F#8 pn) (rxv rx) op.toBitVec 0#8 0#8).run σ := by
    intro p pn hp hf hop
    rw [hf, dispatch_0F, twobyte_plain_run h hrip (p + 1) (fun k hk => hc k (by omega))
      (pfOf_adr _ _) hop (hdf pn).1 (hdf pn).2, dispatch_bswap _ _ _ _ _ _ _ _ h1 h2]
    simp only [pfOf_lck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      show p + 1 + 1 = rx.length + 2 by omega]
  rcases hrx with rfl | ⟨y, rfl, hy1, hy2⟩
  · have hpre := pre_none_run h hrip (op := 0x0F#8) (by simpa using hb' 0 (by simp))
      (by decide) (by decide)
    have hf := fde_pre_plain_run h hrip 0 (by omega) (fun k hk => hc k (by simp at hk ⊢; omega))
      hpre (pfOf_num _ _) (pfOf_nxt _ _) (pfOf_adr _ _) (by decide) (by decide) (by decide)
    exact ⟨_, tail 0 0#4 (by simp) hf (by simpa using hb' 1 (by simp)), pfOf_opr _ _⟩
  · have hpre := pre_rex_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (by simpa using hb' 0 (by simp)) (by simpa using hb' 1 (by simp)) hy1 hy2
      (by decide) (by decide)
    have hf := fde_pre_plain_run h hrip 1 (by omega) (fun k hk => hc k (by simp at hk ⊢; omega))
      hpre (pfOf_num _ _) (pfOf_nxt _ _) (pfOf_adr _ _) (by decide) (by decide) (by decide)
    exact ⟨_, tail 1 1#4 (by simp) hf (by simpa using hb' 2 (by simp)), pfOf_opr _ _⟩

theorem bswapReg_enc {rex : BitVec 8} (r : Reg64)
    (hB : logbitp_bits 0 rex = decide (8 ≤ Enc.regNum r)) :
    bswapReg rex (UInt8.ofNat (0xC8 + Enc.regNum r % 8)).toBitVec = r := by
  unfold bswapReg reg_index
  rw [show BitVec.toNatInt (0#2) = 0 from rfl, hB]
  cases r <;> decide

/-- `bswap` at width 64 (`W`) or 32. -/
def BswapW (W : Bool) (i : Instr) : Prop :=
  ∃ aw r, i = .regular aw (if W then .W64 else .W32) (.bswap (.low r (if W then .W64 else .W32)))

theorem instrSim_bswapW (W : Bool) : InstrSimFor Enc.enc (BswapW W) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨rx, hrex, hbs'⟩ := enc_bswap W hbs
  have hrxl := rx_len hrex
  obtain ⟨hW, -, -, hB, -, hrx⟩ := rex_rxv hrex
  have hm := hR.mode
  have hrip := hR.pc.1
  have hr8 : Enc.regNum r % 8 < 8 := Nat.mod_lt _ (by decide)
  have hop : (UInt8.ofNat (0xC8 + Enc.regNum r % 8)).toBitVec.toNat = 0xC8 + Enc.regNum r % 8 := by
    show (0xC8 + Enc.regNum r % 8) % 256 = _
    omega
  obtain ⟨pf, hfde, hopr⟩ := decode_bswap hm hrip hrx hbs' hbytes hcan (by omega) (by omega)
  have hreg := bswapReg_enc (rex := rxv rx) r hB
  have hL : bs.length ≤ 15 := by rw [hbs']; simp; omega
  have hrun := bswap_exec_run hm bs.length hL hcan hopr hW (a := s.data.regs.get64 r)
    (by rw [hreg]; exact hR.regs.1 r)
  rw [hreg] at hrun
  have hrun' := hfde.trans hrun
  cases W
  · rw [show (if false = true then Width.W64 else Width.W32) = .W32 from rfl,
      bswap32_instrEffect, ← hlen] at hstep
    obtain ⟨hQ, hC⟩ := hstep
    exact sim_gpr_rip hR r hrun' hQ rfl rfl rfl rfl rfl (by simp [← hpc]) hC.1
  · rw [show (if true = true then Width.W64 else Width.W32) = .W64 from rfl,
      bswap64_instrEffect, ← hlen] at hstep
    obtain ⟨hQ, hC⟩ := hstep
    exact sim_gpr_rip hR r hrun' hQ rfl rfl rfl rfl rfl (by simp [← hpc]) hC.1

theorem instrSim_bswap64 : InstrSimFor Enc.enc Bswap64 := instrSim_bswapW true

theorem instrSim_bswap32 : InstrSimFor Enc.enc Bswap32 := instrSim_bswapW false

end KrakenRefinement.Sim.ExtMisc
