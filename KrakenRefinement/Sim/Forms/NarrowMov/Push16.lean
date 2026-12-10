import KrakenRefinement.Sim.Forms.NarrowMov.SetccMem
import KrakenRefinement.Sim.Lib.Push
import KrakenRefinement.Model.Forms.NarrowMov.Push16

/-!
# Stage T3: `push r16`

`Push16`: `push r` with a 16-bit register (any address size). The encoder emits `66 50+r` for
ax..di and `66 41 50+r` (REX.B) for r8w..r15w. Kraken (`Sem:613`) reads the low word of the
register, sets `rsp := rsp - 2` (all 64 bits) and stores the word there, so `push sp` stores the
old `sp`; the model (`push16_exec_run`) reads the register before `write_sptr` and does the
same. The two-byte stack window must lie in Kraken's data memory.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMov KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.NarrowMov

/-- `push r16`. -/
def Push16 (i : Instr) : Prop :=
  ∃ aw r, i = .regular aw .W16 (.push (.regOrMem (.reg (.low r .W16))))

theorem bytesv_W16 : Width.W16.bytesv = 2#64 := rfl

theorem push16_instrEffect [Host] (k : Nat) (aw : Width) (r : Reg64) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W16 (.push (.regOrMem (.reg (.low r .W16))))) dat).All P ↔
    ({ dat with regs := dat.regs.set64 .rsp (dat.regs.get64 .rsp - Width.W16.bytesv) }.store
      (dat.regs.get64 .rsp - Width.W16.bytesv) (w := .W16) ((dat.regs.get64 r).setWidth 16)
      (fun d' => Effects.done ⟨d', Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All
      P := by
  rw [← NarrowMem.get_low16 dat.regs r]
  exact Iff.rfl

/-- The encoder's bytes for `push r16`. -/
theorem enc_push16 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width} {r : Reg64}
    {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw .W16 (.push (.regOrMem (.reg (.low r .W16))))) =
      some bs) :
    bs = if 8 ≤ Enc.regNum r then [0x66, 0x41, UInt8.ofNat (0x50 + Enc.regNum r % 8)]
      else [0x66, UInt8.ofNat (0x50 + Enc.regNum r % 8)] := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.pushOp, Enc.withOpReg, Enc.regCode,
    Enc.lits] at he
  cases r <;> simp [Enc.rex, Enc.regNum, Enc.firstFit, Enc.resolve] at he ⊢ <;> exact he.2.symm

section Decode
variable [SailChoice]

/-- Fetch and decode of `pre ++ rx ++ [op]`, `op` in `50..57` (no ModRM). -/
theorem decode_push {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {pre rx : List UInt8} {op : UInt8} {bs : List UInt8}
    (hpre : pre = [] ∨ pre = [0x66])
    (hrx : rx = [] ∨ ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F)
    (hbs : bs = pre ++ rx ++ [op])
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) (hl : bs.length ≤ 15)
    (h1 : 0x50 ≤ op.toBitVec.toNat) (h2 : op.toBitVec.toNat ≤ 0x57) :
    ∃ pf, (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 bs.length).setWidth 48) pf (rxv rx) op.toBitVec 0#8 0#8).run σ ∧
      _get_prefixes_lck pf = 0 ∧
      _get_prefixes_opr pf = (if pre = [] then 0#8 else 0x66#8) := by
  obtain ⟨hcode, hnrex, hvex, hevex, hmp⟩ := push_op_facts h1 h2
  obtain ⟨pf, hpf, hnum, hnxt, hlck, hadr, -, hopr⟩ := pre_scan h hrip hpre hrx
    (fun j hj => by rw [hb j (by rw [hbs]; exact hj)]; congr 2; subst hbs; rfl)
    (fun j hj => hc j (by rw [hbs]; exact hj)) hcode hnrex
  have hl1 : bs.length = (pre ++ rx).length + 1 := by subst hbs; simp; omega
  refine ⟨pf, ?_, hlck, hopr⟩
  rw [hl1]
  exact fde_pre_plain_run h hrip _ (by omega) (fun k hk => hc k (by omega)) hpf hnum hnxt hadr
    hvex hevex hmp

end Decode

/-- Decode facts of the pushed register, for every register. -/
theorem push16_decode (r : Reg64) :
    0x50 ≤ (UInt8.ofNat (0x50 + Enc.regNum r % 8)).toBitVec.toNat ∧
    (UInt8.ofNat (0x50 + Enc.regNum r % 8)).toBitVec.toNat ≤ 0x57 ∧
    (Enc.regNum r < 8 → regOfIdx (reg_index (loghead_bits 3
      (UInt8.ofNat (0x50 + Enc.regNum r % 8)).toBitVec) 0#8 0b00#2) = r) ∧
    (8 ≤ Enc.regNum r → regOfIdx (reg_index (loghead_bits 3
      (UInt8.ofNat (0x50 + Enc.regNum r % 8)).toBitVec) 0x41#8 0b00#2) = r) := by
  cases r <;> decide

theorem instrSim_push16 : InstrSimFor Enc.enc Push16 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hshape := enc_push16 hbs
  rw [push16_instrEffect] at hstep
  obtain ⟨⟨bs2, hl2⟩, hQ, hC⟩ := store16_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hwin := mem_of_loadBytesN hl2
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl2
  have hs : ∀ j ≤ 1, Canonical (s.data.regs.get64 .rsp - 2#64 + BitVec.ofNat 64 j) :=
    fun j hj => by rw [← bytesv_W16]; exact hcw j (by omega)
  have hpc' : s.pc.toBitVec = (Host.addrOf k).toBitVec := by rw [hpc]
  have hnext : s.pc.toBitVec + BitVec.ofNat 64 bs.length =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [toBitVec_add_ofNat, hpc', hlen]
  obtain ⟨ho1, ho2, hplain, hrex⟩ := push16_decode r
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := gprSet (σ.regs.insert .rip (s.pc.toBitVec + BitVec.ofNat 64 bs.length)) .rsp
          (s.data.regs.get64 .rsp - 2#64)
        mem := wrN 2 σ.mem (s.data.regs.get64 .rsp - 2#64) ((s.data.regs.get64 r).setWidth 16) } := by
    by_cases h8 : 8 ≤ Enc.regNum r
    · simp only [h8, ↓reduceIte] at hshape
      obtain ⟨pf, hfde, hlck, hopr⟩ := decode_push hm hrip (pre := [0x66]) (rx := [0x41])
        (.inr rfl) (.inr ⟨_, rfl, by decide, by decide⟩) hshape hbytes hcan
        (by rw [hshape]; simp) ho1 ho2
      rw [hfde]
      exact push16_exec_run hm hrip _ (by rw [hshape]; simp) (canonical_of_offsets hcan)
        (hcan _ (Nat.le_refl _)) hlck (by simpa using hopr) (by decide) ho1 ho2 (hR.regs.1 .rsp)
        hs (by rw [show rxv [0x41] = 0x41#8 from rfl, hrex h8]; exact hR.regs.1 r)
    · simp only [h8, ↓reduceIte] at hshape
      obtain ⟨pf, hfde, hlck, hopr⟩ := decode_push hm hrip (pre := [0x66]) (rx := [])
        (.inr rfl) (.inl rfl) hshape hbytes hcan (by rw [hshape]; simp) ho1 ho2
      rw [hfde]
      exact push16_exec_run hm hrip _ (by rw [hshape]; simp) (canonical_of_offsets hcan)
        (hcan _ (Nat.le_refl _)) hlck (by simpa using hopr) (by decide) ho1 ho2 (hR.regs.1 .rsp)
        hs (by rw [show rxv [] = 0#8 from rfl, hplain (by omega)]; exact hR.regs.1 r)
  rw [hnext, ← bytesv_W16] at hrun
  refine ⟨1, _, _, runN_one hrun, hQ, ?_, ?_, sameDom_storeN hwin rfl⟩
  · refine R.of_storeN (n := 2) (by decide) hR he hwin rfl rfl ?_
      (FlagsAgree.keep hR.flags rfl rfl ?_) ⟨?_, hC.1⟩ ?_
    · refine RegsAgree.set hR.regs .rsp _ rfl rfl (fun q => ?_) ?_
      · by_cases hq : Reg64.rsp = q
        · subst hq; rw [gprGet?_gprSet_self, gprGet?_gprSet_self]
        · rw [gprGet?_gprSet_ne _ _ hq, gprGet?_gprSet_ne _ _ hq, gprGet?_insert_rip]
      · rw [get?_zmms_gprSet, get?_insert_ne (by decide)]
    · rw [rflags_gprSet, get?_insert_ne (by decide)]
    · rw [get?_gprSet_ne_gpr _ _ _ (by decide), Std.ExtDHashMap.get?_insert_self]
    · exact userMode64_rip_gpr hm .rsp _ _ rfl
  · exact frame_of_storeN hwin rfl (fun q hq => frame_rip_gpr _ .rsp _ _
      (gpr_ne_of_not_tracked hq .rsp).symm (Model.not_tracked_ne hq).2) hf
      (by rw [rflags_gprSet, get?_insert_ne (by decide)]; exact hf) rfl

end KrakenRefinement.Sim.NarrowMov
