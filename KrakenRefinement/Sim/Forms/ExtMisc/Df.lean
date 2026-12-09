import KrakenRefinement.Sim.Lib.Post
import KrakenRefinement.Model.Forms.ExtMisc.Df

/-!
# E4 `ExtMisc`: `cld` and `std` (EXTEND-ABC §1.1, A-9)

`Cld`, `Std`: `.cld`/`.std` at any address and operand size (the encoder emits `FC`/`FD` for
every one). Kraken sets `df`; the model sets rflags bit 10, which `FlagsAgree` relates to `df`.
Nothing else changes on either side.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.ExtMisc

namespace KrakenRefinement.Sim.ExtMisc

/-- `cld`. -/
def Cld (i : Instr) : Prop := ∃ aw w, i = .regular aw w .cld

/-- `std`. -/
def Std (i : Instr) : Prop := ∃ aw w, i = .regular aw w .std

theorem df_instrEffect [Host] (k : Nat) (aw w : Width) (op : Operation w) (b : Bool)
    (hop : op = .cld ∧ b = false ∨ op = .std ∧ b = true) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw w op) dat).All P ↔
    P ⟨{ dat with df := b }, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Iff.rfl

theorem update_df_mask (f : BitVec 32) (x : BitVec 1) :
    _update_rflagsbits_df f x &&& ~~~flagMask = f &&& ~~~flagMask := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, _update_rflagsbits_df]
  by_cases h10 : i = 10
  · subst h10; simp [flagMask]
  · rw [getLsbD_update_bit_ne f h10]

theorem FlagsAgree.df [SailChoice] {d d' : MachineData} {σ σ' : XState} (h : FlagsAgree d σ)
    {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) (b : Bool)
    (hf' : σ'.regs.get? .rflags = some (_update_rflagsbits_df f (bool_to_bits b)))
    (hs : d'.status = d.status) (hdf : d'.df = b) : FlagsAgree d' σ' := by
  obtain ⟨g, hg, h0, h2, h4, h6, h7, h11, -⟩ := h
  rw [hf] at hg; cases hg
  refine ⟨_, hf', ?_⟩
  simp only [← BitVec.getLsbD_eq_getElem, _update_rflagsbits_df, hs, hdf]
    at h0 h2 h4 h6 h7 h11 ⊢
  simp (disch := decide) only [getLsbD_update_bit_ne, getLsbD_update_bit_same,
    getLsbD_bool_to_bits]
  exact ⟨h0, h2, h4, h6, h7, h11, trivial⟩

section Post
variable [Host] [SailChoice] {E : Encoder} {hints : Nat → E.Hint} {s s' : MachineState}
  {σ : XState} {Q : MachineState → Prop}

/-- One model step writing rflags with DF set to `b` and `rip`; Kraken sets `df := b`. -/
theorem sim_df_rip (hR : R E hints s σ) {pc : BitVec 64} {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) (b : Bool)
    (hrun : (x86_fetch_decode_execute ()).run σ =
      .ok () { σ with regs := (σ.regs.insert .rflags
        (_update_rflagsbits_df f (bool_to_bits b))).insert .rip pc })
    (hQ : Q s') (hregs : s'.data.regs = s.data.regs) (hz : s'.data.zmms = s.data.zmms)
    (hs : s'.data.status = s.data.status) (hdf : s'.data.df = b)
    (hdmem : s'.data.dmem = s.data.dmem) (hpc : pc = s'.pc.toBitVec)
    (hcan : Canonical s'.pc.toBitVec) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧
      SameDom s s' := by
  have hfl' : ((σ.regs.insert .rflags (_update_rflagsbits_df f (bool_to_bits b))).insert
      .rip pc).get? .rflags = some (_update_rflagsbits_df f (bool_to_bits b)) := by
    rw [get?_insert_ne (by decide), Std.ExtDHashMap.get?_insert_self]
  have hfr : ∀ q, ¬ Tracked q → ((σ.regs.insert .rflags
      (_update_rflagsbits_df f (bool_to_bits b))).insert .rip pc).get? q = σ.regs.get? q :=
    fun q hq => by
      rw [get?_insert_ne (Model.not_tracked_ne hq).2.symm,
        get?_insert_ne (Model.not_tracked_ne hq).1.symm]
  refine ⟨1, _, _, runN_one hrun, hQ, ?_,
    frame_of_regs rfl hfr hf hfl' (update_df_mask ..).symm, fun a => by rw [hdmem]⟩
  refine R.of_regs hR ?_ ?_ ⟨?_, hcan⟩ hdmem rfl ?_
  · refine RegsAgree.keep hR.regs hregs hz (fun q => ?_) ?_
    · simp only [gprGet?_insert_rip, gprGet?_insert_rflags]
    · rw [get?_insert_ne (by decide), get?_insert_ne (by decide)]
  · exact FlagsAgree.df hR.flags hf b hfl' hs hdf
  · rw [Std.ExtDHashMap.get?_insert_self, hpc]
  · exact UserMode64.of_regs hR.mode hfr hf hfl' (update_df_mask ..).symm

end Post

theorem enc_df {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw w : Width} {op : Operation w}
    {byte : UInt8} (hop : op = .cld ∧ byte = 0xFC ∨ op = .std ∧ byte = 0xFD)
    {bs : List UInt8} (he : Enc.encode L a n h (.regular aw w op) = some bs) :
    n = bs.length ∧ bs = [byte] := by
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.lits] at he
    simp [Enc.firstFit, Enc.resolve] at he
    obtain ⟨rfl, rfl⟩ := he
    simp

theorem bool_to_bits_df (b : Bool) :
    bool_to_bits b = if (if b then 0xFD#8 else 0xFC#8) = 0xFC#8 then 0#1 else 1#1 := by
  cases b <;> rfl

/-- `cld` (`b = false`) and `std` (`b = true`) together. -/
theorem instrSim_dfOp (b : Bool) :
    InstrSimFor Enc.enc (fun i => ∃ aw w, i = .regular aw w (if b then .std else .cld)) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, w, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨-, rfl⟩ := enc_df (L := inferInstance) (a := Host.addrOf k) (h := hints k) (aw := aw)
    (w := w) (byte := if b then 0xFD else 0xFC) (by cases b <;> simp) hbs
  rw [df_instrEffect k aw w _ b (by cases b <;> simp)] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have h0 := hbytes 0 (by simp)
  simp only [BitVec.add_zero, List.getElem_cons_zero] at h0
  have hrun := df_step hm hrip (fun j hj => hcan j (by simp; omega))
    (op := if b then 0xFD#8 else 0xFC#8) (by cases b <;> simp)
    (by rw [h0]; cases b <;> rfl) hf
  rw [← bool_to_bits_df] at hrun
  exact sim_df_rip hR hf b hrun hQ rfl rfl rfl rfl rfl (by simp [← hlen, ← hpc]) hC.1

theorem instrSim_cld : InstrSimFor Enc.enc Cld := instrSim_dfOp false

theorem instrSim_std : InstrSimFor Enc.enc Std := instrSim_dfOp true

end KrakenRefinement.Sim.ExtMisc
