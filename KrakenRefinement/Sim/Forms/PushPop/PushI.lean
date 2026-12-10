import KrakenRefinement.Sim.Forms.PushPop.Imm
import KrakenRefinement.Sim.Forms.PushPop.PushM

/-!
# Round 4 stage P1: `push imm` at W64 and W16

`PushI64`, `PushI16`: `push` of an immediate at W64 (`6A ib`, `68 id`) and W16 (`66 6A ib`,
`66 68 iw`), any address size (no memory operand), every immediate the encoder admits
(`enc_pushi64`, `enc_pushi16`). Kraken (`Sem:613`) truncates the immediate's 64-bit value to
the width, sets `rsp := rsp - 8` (or `- 2`) and stores it there. The model (`pushi64_exec_run`,
`pushi16_exec_run`) reads the immediate sign-extended and stores its low 8 (or 2) bytes; the two
agree because the encoder admits at W64 only values in `[-2^31, 2^31)` (a byte for `6A`), and
at W16 the low 16 bits are all that is stored (`pushi64_val`, `pushi16_val`). The stack slot must
lie in Kraken's data memory.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.PushPop
open KrakenRefinement.Model.NarrowMov KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Narrow
open KrakenRefinement.Sim.NarrowMov (bytesv_W16)

namespace KrakenRefinement.Sim.PushPop

/-- `push imm` at W64 (any address size). -/
def PushI64 (i : Instr) : Prop := ∃ aw e, i = .regular aw .W64 (.push (.imm e))

/-- `push imm` at W16 (any address size). -/
def PushI16 (i : Instr) : Prop := ∃ aw e, i = .regular aw .W16 (.push (.imm e))

section Kraken
variable [Host] (k : Nat) (dat : MachineData) (P : MachineState → Prop)

theorem pushI64_instrEffect (aw : Width) (e : ConstExpr) :
    (instrEffect k (.regular aw .W64 (.push (.imm e))) dat).All P ↔
    ({ dat with regs := dat.regs.set64 .rsp (dat.regs.get64 .rsp - Width.W64.bytesv) }.store
      (dat.regs.get64 .rsp - Width.W64.bytesv) (w := .W64)
      ((e.interp! ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 64)
      (fun d' => Effects.done ⟨d', Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem pushI16_instrEffect (aw : Width) (e : ConstExpr) :
    (instrEffect k (.regular aw .W16 (.push (.imm e))) dat).All P ↔
    ({ dat with regs := dat.regs.set64 .rsp (dat.regs.get64 .rsp - Width.W16.bytesv) }.store
      (dat.regs.get64 .rsp - Width.W16.bytesv) (w := .W16)
      ((e.interp! ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 16)
      (fun d' => Effects.done ⟨d', Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

end Kraken

section Decode
variable [SailChoice]

/-- Fetch and decode of `pre ++ [op] ++ T`, `op` = `68` or `6A`, no REX: the handler starts at
the immediate. -/
theorem decode_pushi {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {pre : List UInt8} {op : UInt8} {T bs : List UInt8}
    (hpre : pre = [] ∨ pre = [0x66]) (hbs : bs = pre ++ [op] ++ T)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) (hl : bs.length ≤ 15)
    (hop : op.toBitVec = 0x68#8 ∨ op.toBitVec = 0x6A#8) :
    ∃ pf, (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 (pre.length + 1)).setWidth 48) pf 0#8 op.toBitVec 0#8 0#8).run σ ∧
      _get_prefixes_lck pf = 0 ∧
      _get_prefixes_opr pf = (if pre = [] then 0#8 else 0x66#8) := by
  obtain ⟨hcode, hnrex, hvex, hevex, hmp⟩ := pushi_op_facts hop
  have hlen : (pre ++ [] ++ [op]).length ≤ bs.length := by subst hbs; simp
  obtain ⟨pf, hpf, hnum, hnxt, hlck, hadr, -, hopr⟩ := pre_scan h hrip (rx := []) hpre (.inl rfl)
    (fun j hj => by
      rw [hb j (by omega)]; congr 2; subst hbs
      simp only [List.append_nil] at hj ⊢
      rw [List.getElem_append_left hj])
    (fun j hj => hc j (by omega)) hcode hnrex
  refine ⟨pf, ?_, hlck, hopr⟩
  have hpl : pre.length < 15 := by subst hbs; simp at hl; omega
  exact fde_pre_plain_run h hrip pre.length hpl (fun k hk => hc k (by subst hbs; simp; omega))
    hpf (by simpa using hnum) hnxt hadr hvex hevex hmp

end Decode

theorem inS_8_32 {v : Int} (h : Enc.inS 8 v = true) : Enc.inS 32 v = true := by
  simp only [Enc.inS, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  have : -128 ≤ v ∧ v < 128 := by simpa using h
  constructor <;> simp <;> omega

theorem instrSim_pushI64 : InstrSimFor Enc.enc PushI64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hshape := enc_pushi64 hbs
  rw [pushI64_instrEffect] at hstep
  obtain ⟨⟨bsw, hlw⟩, hQ, hC⟩ := store64_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin : ∀ j < 8, s.data.regs.get64 .rsp - Width.W64.bytesv + BitVec.ofNat 64 j ∈
      s.data.dmem := mem_of_loadBytes hlw
  obtain ⟨hcs, -⟩ := MemAgree.load hR.dmem hlw
  have hs : ∀ j ≤ 7, Canonical (s.data.regs.get64 .rsp - 8#64 + BitVec.ofNat 64 j) :=
    fun j hj => by rw [← bytesv_W64]; exact hcs j (by omega)
  have hpc' : s.pc.toBitVec = (Host.addrOf k).toBitVec := by rw [hpc]
  -- Kraken's value is the immediate's value over the instruction's range
  have hkv : (e.interp! ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩
      ).toBitVec.truncate 64 = BitVec.ofInt 64 (immV inferInstance (ctxAt Enc.enc hints k).addr bs e) := by
    show _ = BitVec.ofInt 64 ((e.interp! ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩).toInt)
    rw [hlen, int64_toBitVec]; simp
  generalize hv : immV inferInstance (ctxAt Enc.enc hints k).addr bs e = v at hkv hshape
  have hfin : ∀ (isz : Nat), bs.length = 1 + isz →
      (x86_fetch_decode_execute ()).run σ = .ok ()
        { σ with
          regs := gprSet (σ.regs.insert .rip (s.pc.toBitVec + BitVec.ofNat 64 (1 + isz))) .rsp
            (s.data.regs.get64 .rsp - 8#64)
          mem := wr64 σ.mem (s.data.regs.get64 .rsp - 8#64) (BitVec.ofInt 64 v) } →
      ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧
        SameDom s s' := by
    intro isz hbl hrun
    have hnext : s.pc.toBitVec + BitVec.ofNat 64 (1 + isz) =
        (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
      rw [← hbl, toBitVec_add_ofNat, hpc', hlen]
    rw [hnext, ← bytesv_W64, ← hkv] at hrun
    exact sim_rsp_storeN_rip (n := 8) (by decide) hR he hwin hrun hQ rfl rfl rfl rfl rfl
      (by simp [← hpc]) hC.1
  rcases hshape with ⟨hb, hin⟩ | ⟨hb, hin⟩
  · obtain ⟨pf, hfde, hlck, hopr⟩ := decode_pushi hm hrip (pre := []) (op := 0x6a) (.inl rfl) hb
      hbytes hcan (by rw [hb]; simp) (.inr rfl)
    have hb1 : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 1)]? =
        some ((Enc.leBytes v 1)[0]?.getD 0).toBitVec := by
      have := hbytes 1 (by rw [hb]; simp); simp only [hb] at this; rw [this]; simp [Enc.leBytes]
    refine hfin 1 (by rw [hb]; simp) (hfde.trans ?_)
    exact pushi64_exec_run hm hrip 1 1 (by decide) (by decide)
      (fun j hj => hcan j (by rw [hb]; simp; omega)) hlck (by simpa using hopr) (.inr rfl)
      (by simp [select_operand_size])
      (rime_size1_run hm hrip (hcan 1 (by rw [hb]; simp)) hb1)
      (by rw [leBytes_one]; simp only [Sail.BitVec.signExtend]
          rw [signExtend_ofInt (by decide) (by decide) hin]; exact pushi64_val (inS_8_32 hin))
      (hR.regs.1 .rsp) hs
  · obtain ⟨pf, hfde, hlck, hopr⟩ := decode_pushi hm hrip (pre := []) (op := 0x68) (.inl rfl) hb
      hbytes hcan (by rw [hb]; simp) (.inl rfl)
    have hb4 : ∀ j < 4, σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 1 + BitVec.ofNat 64 j)]? =
        some ((Enc.leBytes v 4)[j]?.getD 0).toBitVec := fun j hj => by
      have := hbytes (1 + j) (by rw [hb]; simp; omega)
      simp only [hb] at this
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, this]
      simp [show 1 + j = j + 1 by omega, hj]
    refine hfin 4 (by rw [hb]; simp) (hfde.trans ?_)
    exact pushi64_exec_run hm hrip 1 4 (by decide) (by decide)
      (fun j hj => hcan j (by rw [hb]; simp; omega)) hlck (by simpa using hopr) (.inl rfl)
      (by simp [select_operand_size, in_64bit_mode, hopr])
      (rime_size4_run hm hrip (fun j hj => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcan (1 + j) (by rw [hb]; simp; omega))
        _ hb4 1 (by decide) ":X")
      (by rw [rbAcc_leBytes]; simp only [Sail.BitVec.signExtend]
          rw [signExtend_ofInt (by decide) (by decide) hin]; exact pushi64_val hin)
      (hR.regs.1 .rsp) hs

theorem instrSim_pushI16 : InstrSimFor Enc.enc PushI16 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hshape := enc_pushi16 hbs
  rw [pushI16_instrEffect] at hstep
  obtain ⟨⟨bsw, hlw⟩, hQ, hC⟩ := store16_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hlw
  obtain ⟨hcs, -⟩ := MemAgree.loadN hR.dmem hlw
  have hs : ∀ j ≤ 1, Canonical (s.data.regs.get64 .rsp - 2#64 + BitVec.ofNat 64 j) :=
    fun j hj => by rw [← bytesv_W16]; exact hcs j (by omega)
  have hpc' : s.pc.toBitVec = (Host.addrOf k).toBitVec := by rw [hpc]
  have hkv : (e.interp! ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩
      ).toBitVec.truncate 16 =
      BitVec.ofInt 16 (immV inferInstance (ctxAt Enc.enc hints k).addr bs e) := by
    show _ = BitVec.ofInt 16 ((e.interp! ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩).toInt)
    rw [hlen, int64_toBitVec]
    exact setWidth16_ofInt64 _
  generalize hv : immV inferInstance (ctxAt Enc.enc hints k).addr bs e = v at hkv hshape
  have hfin : ∀ (isz : Nat), bs.length = 2 + isz →
      (x86_fetch_decode_execute ()).run σ = .ok ()
        { σ with
          regs := gprSet (σ.regs.insert .rip (s.pc.toBitVec + BitVec.ofNat 64 (2 + isz))) .rsp
            (s.data.regs.get64 .rsp - 2#64)
          mem := wrN 2 σ.mem (s.data.regs.get64 .rsp - 2#64) (BitVec.ofInt 16 v) } →
      ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧
        SameDom s s' := by
    intro isz hbl hrun
    have hnext : s.pc.toBitVec + BitVec.ofNat 64 (2 + isz) =
        (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
      rw [← hbl, toBitVec_add_ofNat, hpc', hlen]
    rw [hnext, ← bytesv_W16, ← hkv] at hrun
    exact sim_rsp_storeN_rip (n := 2) (by decide) hR he hwin hrun hQ rfl rfl rfl rfl rfl
      (by simp [← hpc]) hC.1
  rcases hshape with ⟨hb, hin⟩ | ⟨hb, hin⟩
  · obtain ⟨pf, hfde, hlck, hopr⟩ := decode_pushi hm hrip (pre := [0x66]) (op := 0x6a) (T := _)
      (.inr rfl) hb hbytes hcan (by rw [hb]; simp) (.inr rfl)
    have hb1 : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 2)]? =
        some ((Enc.leBytes v 1)[0]?.getD 0).toBitVec := by
      have := hbytes 2 (by rw [hb]; simp); simp only [hb] at this; rw [this]; simp [Enc.leBytes]
    refine hfin 1 (by rw [hb]; simp) (hfde.trans ?_)
    exact pushi16_exec_run hm hrip 2 1 (by decide) (by decide)
      (fun j hj => hcan j (by rw [hb]; simp; omega)) hlck (by simpa using hopr) (by decide)
      (.inr rfl) (by simp [select_operand_size])
      (rime_size1_run hm hrip (hcan 2 (by rw [hb]; simp)) hb1)
      (by rw [pushi16_val, leBytes_one]; simp only [Sail.BitVec.signExtend]
          exact signExtend_byte16 hin)
      (hR.regs.1 .rsp) hs
  · obtain ⟨pf, hfde, hlck, hopr⟩ := decode_pushi hm hrip (pre := [0x66]) (op := 0x68) (T := _)
      (.inr rfl) hb hbytes hcan (by rw [hb]; simp) (.inl rfl)
    have hb2 : ∀ j < 2, σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 2 + BitVec.ofNat 64 j)]? =
        some ((Enc.leBytes v 2)[j]?.getD 0).toBitVec := fun j hj => by
      have := hbytes (2 + j) (by rw [hb]; simp; omega)
      simp only [hb] at this
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, this]
      simp [show 2 + j = j + 1 + 1 by omega, hj]
    refine hfin 2 (by rw [hb]; simp) (hfde.trans ?_)
    exact pushi16_exec_run hm hrip 2 2 (by decide) (by decide)
      (fun j hj => hcan j (by rw [hb]; simp; omega)) hlck (by simpa using hopr) (by decide)
      (.inl rfl) (by simp [select_operand_size, in_64bit_mode, hopr,
        show logbitp_bits 3 0#8 = false by decide])
      (rime_size2_run hm hrip (fun j hj => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcan (2 + j) (by rw [hb]; simp; omega))
        _ hb2 1 (by decide) ":X")
      (by rw [pushi16_val, rbAcc_leBytes]; simp only [Sail.BitVec.signExtend]
          exact signExtend_setWidth16 _)
      (hR.regs.1 .rsp) hs

end KrakenRefinement.Sim.PushPop
