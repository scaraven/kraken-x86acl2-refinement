import KrakenRefinement.Sim.Forms.AluImm.Unary64
import KrakenRefinement.Sim.Forms.AluImm.AluRI32
import KrakenRefinement.Sim.Lib.Pop

/-!
# Stage E2 (`Unary2`): shared library

* `enc_unary32`: the encoder's bytes for a 32-bit unary group operation on a register,
  `[REX.B] op ModRM(3, digit, r)` (`unaryOp`, `KR/Encoder/Core.lean:382`);
* `unary32_fetch`: their decode, up to `one_byte_opcode_execute` (from `ri32_fetch`);
* `sim_gpr2_flags_rip`: the conclusion of `InstrSimFor` for a one-step model run that writes GPR
  `a`, then GPR `d`, rflags (`updFlags`) and `rip` (`mul`, one-operand `imul`): `sim_gpr2_rip`
  with flags.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim.Unary2

/-- The encoder's bytes for a 32-bit unary group operation on a register. -/
theorem enc_unary32 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {i : Instr} (op8 op : UInt8) (dg : Nat) (hdg : dg < 8) {d : Reg64} {bs : List UInt8}
    (hop : ∀ L a h, Enc.encodeAt L a h i = Enc.unaryOp op8 op dg aw h (.reg (.low d .W32)) >>=
      Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    bs = rex32 .rax d ++ [op, Enc.modrm 3 dg (Enc.regNum d)] := by
  have hdg' : ¬ 8 ≤ dg := by omega
  simp only [Enc.encode, hop L a h, Enc.unaryOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode,
    Enc.regMod, Enc.opsz, Enc.lits] at he
  cases d <;>
  · simp [Enc.rex, Enc.regNum, hdg', Enc.firstFit, Enc.resolve, Enc.Piece.len] at he
    obtain ⟨-, rfl⟩ := he
    simp [rexOpt, Enc.regNum, rexB]

section Fetch
variable [SailChoice] {σ : XState}

/-- The decode of `[REX.B] op ModRM(3, dg, y)`: some prefix length `L ≤ 3` equal to the length of
the bytes, a REX value `rx` without REX.W that, with the ModRM byte, names `y`, and a prefix
count `pn`. -/
theorem unary32_fetch (hm : UserMode64 σ) {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc)
    {dg : Nat} (hdg : dg < 8) {y : Reg64} {opb : UInt8} {bs : List UInt8}
    (hbs : bs = rex32 .rax y ++ [opb, Enc.modrm 3 dg (Enc.regNum y)])
    (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? =
      some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j))
    (hcode : get_one_byte_prefix_array_code opb.toBitVec = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt opb.toBitVec) (-4)) 4 == 4#4) = false)
    (hvex : (opb.toBitVec == 0xC5#8 || opb.toBitVec == 0xC4#8) = false)
    (hevex : (opb.toBitVec == 0x62#8) = false)
    (hmp : one_byte_opcode_modr_m_p .Mode_64bit opb.toBitVec = true) :
    ∃ (rx : BitVec 8) (pn : BitVec 4), bs.length ≤ 3 ∧
      logbitp_bits 3 rx = false ∧
      regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 dg (Enc.regNum y)).toBitVec) rx 0#2) = y ∧
      (x86_fetch_decode_execute ()).run σ =
        (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 bs.length).setWidth 48) (pfOf opb.toBitVec pn) rx opb.toBitVec
          (Enc.modrm 3 dg (Enc.regNum y)).toBitVec 0#8).run σ := by
  obtain ⟨L, rx, pn, hl, hL, hw, hy, -, hrun⟩ := AluImm.ri32_fetch (tl := []) hm hrip hdg
    (by rw [hbs, List.append_nil]) hb hc hcode hnrex hvex hevex hmp
  simp only [List.length_nil, Nat.add_zero] at hl
  exact ⟨rx, pn, by omega, hw, hy, by rw [hl]; exact hrun⟩

end Fetch

section Post
variable [Host] [SailChoice] {E : Encoder} {hints : Nat → E.Hint} {s s' : MachineState}
  {σ : XState} {Q : MachineState → Prop}

/-- One model step writing GPR `a` with `va`, then GPR `d` with `vd`, rflags with `updFlags` of
six Booleans, and `rip`; Kraken writes the same two registers in the same order and the same
status. -/
theorem sim_gpr2_flags_rip (hR : R E hints s σ) (a d : Reg64) {va vd pc : BitVec 64}
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) (c p af z sf o : Bool)
    (cs : SailChoice.src.α)
    (hrun : (x86_fetch_decode_execute ()).run σ =
      .ok () { σ with
        regs := ((gprSet (gprSet σ.regs a va) d vd).insert .rflags (updFlags f (bool_to_bits c)
          (bool_to_bits p) (bool_to_bits af) (bool_to_bits z) (bool_to_bits sf)
          (bool_to_bits o))).insert .rip pc
        choiceState := cs })
    (hQ : Q s') (hregs : s'.data.regs = (s.data.regs.set64 a va).set64 d vd)
    (hz : s'.data.zmms = s.data.zmms)
    (hs : s'.data.status = ⟨c, p, af, z, sf, o⟩) (hdf : s'.data.df = s.data.df)
    (hdmem : s'.data.dmem = s.data.dmem) (hpc : pc = s'.pc.toBitVec)
    (hcan : Canonical s'.pc.toBitVec) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧
      SameDom s s' := by
  have hfl' : (((gprSet (gprSet σ.regs a va) d vd).insert .rflags (updFlags f (bool_to_bits c)
      (bool_to_bits p) (bool_to_bits af) (bool_to_bits z) (bool_to_bits sf)
      (bool_to_bits o))).insert .rip pc).get? .rflags = some (updFlags f (bool_to_bits c)
      (bool_to_bits p) (bool_to_bits af) (bool_to_bits z) (bool_to_bits sf) (bool_to_bits o)) := by
    rw [get?_insert_ne (by decide), Std.ExtDHashMap.get?_insert_self]
  have hfr : ∀ q, ¬ Tracked q → (((gprSet (gprSet σ.regs a va) d vd).insert .rflags
      (updFlags f (bool_to_bits c) (bool_to_bits p) (bool_to_bits af) (bool_to_bits z)
        (bool_to_bits sf) (bool_to_bits o))).insert .rip pc).get? q = σ.regs.get? q :=
      fun q hq => by
    rw [get?_insert_ne (Model.not_tracked_ne hq).2.symm,
      get?_insert_ne (Model.not_tracked_ne hq).1.symm,
      get?_gprSet_ne_gpr _ _ _ (gpr_ne_of_not_tracked hq d).symm,
      get?_gprSet_ne_gpr _ _ _ (gpr_ne_of_not_tracked hq a).symm]
  have h1 : RegsAgree { s.data with regs := s.data.regs.set64 a va }
      ({ σ with regs := gprSet σ.regs a va } : XState) :=
    RegsAgree.set hR.regs a va rfl rfl (fun _ => rfl) (get?_zmms_gprSet _ _ _)
  refine ⟨1, _, _, runN_one hrun, hQ, ?_, frame_of_regs rfl hfr hf hfl' (updFlags_mask ..).symm,
    fun a => by rw [hdmem]⟩
  refine R.of_regs hR ?_ ?_ ⟨?_, hcan⟩ hdmem rfl ?_
  · refine RegsAgree.set h1 d vd hregs hz (fun q => ?_) ?_
    · simp only [gprGet?_insert_rip, gprGet?_insert_rflags]
    · rw [get?_insert_ne (by decide), get?_insert_ne (by decide), get?_zmms_gprSet]
  · exact FlagsAgree.upd hR.flags hf c p af z sf o hfl' hs hdf
  · rw [Std.ExtDHashMap.get?_insert_self, hpc]
  · exact UserMode64.of_regs hR.mode hfr hf hfl' (updFlags_mask ..).symm

end Post

end KrakenRefinement.Sim.Unary2
