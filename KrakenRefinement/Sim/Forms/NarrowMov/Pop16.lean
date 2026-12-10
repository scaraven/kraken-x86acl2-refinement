import KrakenRefinement.Sim.Forms.NarrowMov.Push16
import KrakenRefinement.Sim.Lib.Pop
import KrakenRefinement.Model.Forms.NarrowMov.Pop16

/-!
# Stage T3: `pop r16`

`Pop16`: `pop r` into a 16-bit register (any address size). The encoder emits `66 58+r` for
ax..di and `66 41 58+r` (REX.B) for r8w..r15w. `pop sp` is excluded by `¬ PopToRsp` (part of
`InstrSimFor`, which excludes a `pop` into any register whose base is `rsp`), so the destination
differs from `rsp` and the canonicity of `rsp + 2`, which the model checks, is `CanonSucc`'s rsp
conjunct for Kraken's successor. Kraken (`Sem:617`) loads the word at `rsp`, sets
`rsp := rsp + 2` (all 64 bits) and writes the word into the low word of the destination; the model
(`pop16_exec_run`) does the same in the same order.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMov KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Narrow

namespace KrakenRefinement.Sim.NarrowMov

/-- `pop r16`. -/
def Pop16 (i : Instr) : Prop := ∃ aw r, i = .regular aw .W16 (.pop (.reg (.low r .W16)))

theorem pop16_instrEffect [Host] (k : Nat) (aw : Width) (r : Reg64) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W16 (.pop (.reg (.low r .W16)))) dat).All P ↔
    (dat.load (dat.regs.get64 .rsp) .W16 (fun v d' => Effects.done
      ⟨{ d' with regs := (d'.regs.set64 .rsp (dat.regs.get64 .rsp + 2)).set (.low r .W16) v },
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := Iff.rfl

/-- The encoder's bytes for `pop r16`. -/
theorem enc_pop16 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width} {r : Reg64}
    {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw .W16 (.pop (.reg (.low r .W16)))) = some bs) :
    bs = if 8 ≤ Enc.regNum r then [0x66, 0x41, UInt8.ofNat (0x58 + Enc.regNum r % 8)]
      else [0x66, UInt8.ofNat (0x58 + Enc.regNum r % 8)] := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.popOp, Enc.withOpReg, Enc.regCode,
    Enc.lits] at he
  cases r <;> simp [Enc.rex, Enc.regNum, Enc.firstFit, Enc.resolve] at he ⊢ <;> exact he.2.symm

section Decode
variable [SailChoice]

/-- Fetch and decode of `pre ++ rx ++ [op]`, `op` in `58..5F` (no ModRM). -/
theorem decode_pop {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {pre rx : List UInt8} {op : UInt8} {bs : List UInt8}
    (hpre : pre = [] ∨ pre = [0x66])
    (hrx : rx = [] ∨ ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F)
    (hbs : bs = pre ++ rx ++ [op])
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) (hl : bs.length ≤ 15)
    (h1 : 0x58 ≤ op.toBitVec.toNat) (h2 : op.toBitVec.toNat ≤ 0x5F) :
    ∃ pf, (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 bs.length).setWidth 48) pf (rxv rx) op.toBitVec 0#8 0#8).run σ ∧
      _get_prefixes_lck pf = 0 ∧
      _get_prefixes_opr pf = (if pre = [] then 0#8 else 0x66#8) := by
  obtain ⟨hcode, hnrex, hvex, hevex, hmp⟩ := pop_op_facts h1 h2
  obtain ⟨pf, hpf, hnum, hnxt, hlck, hadr, -, hopr⟩ := pre_scan h hrip hpre hrx
    (fun j hj => by rw [hb j (by rw [hbs]; exact hj)]; congr 2; subst hbs; rfl)
    (fun j hj => hc j (by rw [hbs]; exact hj)) hcode hnrex
  have hl1 : bs.length = (pre ++ rx).length + 1 := by subst hbs; simp; omega
  refine ⟨pf, ?_, hlck, hopr⟩
  rw [hl1]
  exact fde_pre_plain_run h hrip _ (by omega) (fun k hk => hc k (by omega)) hpf hnum hnxt hadr
    hvex hevex hmp

end Decode

theorem instrSim_pop16 : InstrSimFor Enc.enc Pop16 := by
  intro _ _ hints k i s σ Q hk hS hnp hpc he hR hstep
  obtain ⟨aw, r, rfl⟩ := hS
  have hr : r ≠ .rsp := fun h => hnp (by simp [PopToRsp, h, Reg.base])
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hshape := enc_pop16 hbs
  rw [pop16_instrEffect] at hstep
  obtain ⟨bs2, hl2, hQ, hC⟩ := load16_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hlog := hm.log_register_writes
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl2
  have hsp2 : Canonical (s.data.regs.get64 .rsp + 2#64) := by
    have := hC.2
    rw [rspOf, set_narrow (.inr rfl), Reg.base, get64_set64_ne _ _ hr, get64_set64_self] at this
    exact this
  have hs : ∀ j ≤ 2, Canonical (s.data.regs.get64 .rsp + BitVec.ofNat 64 j) := fun j hj => by
    rcases Nat.lt_or_ge j 2 with hj' | hj'
    · exact hcw j (by omega)
    · rw [show j = 2 by omega]; exact hsp2
  obtain ⟨ho1, ho2, hplain, hrex⟩ := pop_decode r
  have hpc' : s.pc.toBitVec = (Host.addrOf k).toBitVec := by rw [hpc]
  have hnext : s.pc.toBitVec + BitVec.ofNat 64 bs.length =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [toBitVec_add_ofNat, hpc', hlen]
  -- the destination write, after `rsp := rsp + 2` on both sides
  have hwrite : ∀ rex : BitVec 8, popReg (UInt8.ofNat (0x58 + Enc.regNum r % 8)).toBitVec rex = r →
      (write_rgfi_size (bits_of_int 2 4) (reg_index (Sail.BitVec.truncate
        ((UInt8.ofNat (0x58 + Enc.regNum r % 8)).toBitVec &&& 0x07#8) 3) rex 0b00#2)
        ((rbAcc 2 (fun j => (bs2[j]?.getD 0).toBitVec) 2).setWidth 64) rex).run
        { σ with regs := gprSet σ.regs .rsp (s.data.regs.get64 .rsp + 2#64) } =
      .ok () { σ with regs := (gprSet (gprSet σ.regs .rsp (s.data.regs.get64 .rsp + 2#64)) r
        (nmerge (s.data.regs.set64 .rsp (s.data.regs.get64 .rsp + 2#64)) (.low r .W16)
          (((rbAcc 2 (fun j => (bs2[j]?.getD 0).toBitVec) 2).setWidth 64).setWidth 16))) } :=
    fun rex hpr => (ncorr_16 r hpr).write _ _ _
      (by rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)
      (by simp only [Reg.base]
          rw [gprGet?_gprSet_ne _ _ (Ne.symm hr), get64_set64_ne _ _ (Ne.symm hr)]; exact hR.regs.1 r)
  have hlog2 : ∀ v : BitVec 64, (gprSet (gprSet σ.regs .rsp (s.data.regs.get64 .rsp + 2#64)) r
      v).get? .log_register_writes = some false := fun v => by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide),
      get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (gprSet (gprSet σ.regs .rsp (s.data.regs.get64 .rsp + 2#64)) r
          (nmerge (s.data.regs.set64 .rsp (s.data.regs.get64 .rsp + 2#64)) (.low r .W16)
          (((rbAcc 2 (fun j => (bs2[j]?.getD 0).toBitVec) 2).setWidth 64).setWidth 16))).insert
          .rip (s.pc.toBitVec + BitVec.ofNat 64 bs.length) } := by
    by_cases h8 : 8 ≤ Enc.regNum r
    · simp only [h8, ↓reduceIte] at hshape
      obtain ⟨pf, hfde, hlck, hopr⟩ := decode_pop hm hrip (pre := [0x66]) (rx := [0x41])
        (.inr rfl) (.inr ⟨_, rfl, by decide, by decide⟩) hshape hbytes hcan
        (by rw [hshape]; simp) ho1 ho2
      rw [hfde]
      exact pop16_exec_run hm hrip _ (by rw [hshape]; simp) (canonical_of_offsets hcan)
        (hcan _ (Nat.le_refl _)) hlck (by simpa using hopr) (by decide) ho1 ho2 (hR.regs.1 .rsp)
        hs _ hmb (hwrite _ (hrex h8)) (hlog2 _)
    · simp only [h8, ↓reduceIte] at hshape
      obtain ⟨pf, hfde, hlck, hopr⟩ := decode_pop hm hrip (pre := [0x66]) (rx := [])
        (.inr rfl) (.inl rfl) hshape hbytes hcan (by rw [hshape]; simp) ho1 ho2
      rw [hfde]
      exact pop16_exec_run hm hrip _ (by rw [hshape]; simp) (canonical_of_offsets hcan)
        (hcan _ (Nat.le_refl _)) hlck (by simpa using hopr) (by decide) ho1 ho2 (hR.regs.1 .rsp)
        hs _ hmb (hwrite _ (hplain (by omega))) (hlog2 _)
  refine sim_gpr2_rip hR .rsp r hrun hQ ?_ rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1
  simp only
  rw [set_narrow (.inr rfl), rbAccN_ofBytes]
  congr 2
  apply BitVec.eq_of_toNat_eq; simp

end KrakenRefinement.Sim.NarrowMov
