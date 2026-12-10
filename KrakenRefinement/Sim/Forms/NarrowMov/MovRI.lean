import KrakenRefinement.Sim.Forms.NarrowMov.Forms
import KrakenRefinement.Sim.Forms.NarrowRI.RI
import KrakenRefinement.Model.Forms.NarrowMov.MovOI

/-!
# Stage T3 (`NarrowMov`): `mov r, imm` at widths 8 and 16

`NarrowMovRI w`: `mov d, imm` into a register `d` of width `w` = 8 (`al`..`r15b` and `ah`..`bh`)
or 16, any address-size tag, every immediate the encoder accepts (`[-2^(w-1), 2^w)`). The encoder
emits `[REX] B0+r ib` (width 8) or `66 [REX] B8+r iw` (width 16), the register in the opcode's
low three bits and REX.B (`enc_mov_ri`). The model's `x86_mov_op_en_oi` (`nmovoi_exec_run`) reads
`wsz w` immediate bytes and writes them at operand size 1 or 2, through `NCorr` into the low
byte, high byte or low word, as Kraken's `Reg64s.set` of the truncated immediate does. No flag is
read or written.
-/

open Kraken (Labels)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.NarrowMov
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Narrow

namespace KrakenRefinement.Sim.NarrowMov

/-- `mov d, imm` into a register of width `w`. -/
def NarrowMovRI (w : Width) (i : Instr) : Prop :=
  ∃ (aw : Width) (d : Reg w) (e : ConstExpr), i = .regular aw w (.mov (.reg d) (.imm e))

theorem movRI_instrEffect [Host] (k : Nat) (dat : MachineData) (P : MachineState → Prop)
    (aw : Width) {w : Width} (d : Reg w) (e : ConstExpr) :
    (instrEffect k (.regular aw w (.mov (.reg d) (.imm e))) dat).All P ↔
    P ⟨{ dat with regs := dat.regs.set d ((e.interp! ⟨Host.addrOf k,
          Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate w.bits) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

/-! ## Encoder -/

/-- The opcode base of `mov r, imm` at width `w` (`B0` at width 8, else `B8`). -/
def riBase (w : Width) : Nat := if w = .W8 then 0xb0 else 0xb8

/-- The encoder's bytes for `mov d, imm` at width 8 or 16: `[66] [REX] (riBase w + d) imm`. -/
theorem enc_mov_ri {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {w : Width} (hw : Narrow w)
    {aw : Width} {d : Reg w} {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw w (.mov (.reg d) (.imm e))) = some bs) :
    ∃ rx, rexOf d = some rx ∧
      bs = (Enc.opsz w).1 ++ rx ++ [UInt8.ofNat (riBase w + (Enc.regCode d).num % 8)] ++
        Enc.leBytes (immV L a bs e) (wsz w) := by
  obtain ⟨rx, hrx⟩ := rex_reg_some d
  have hf : Enc.encodeAt L a h (.regular aw w (.mov (.reg d) (.imm e))) =
      Enc.firstFit L a [Enc.lits ((Enc.opsz w).1 ++ rx ++
        [UInt8.ofNat (riBase w + (Enc.regCode d).num % 8)]) ++
        [.num e (wsz w) (Enc.inSU w.bits)]] := by
    simp only [rexOf] at hrx
    rcases hw with rfl | rfl <;>
      simp [Enc.encodeAt, Enc.operationForms, Enc.movOp, Enc.opsz, Enc.withOpReg, hrx, riBase,
        Enc.immFull, wsz, Enc.lits]
  simp only [Enc.encode, hf] at he
  split at he
  · rename_i bs' hff
    split at he
    · cases he
      obtain ⟨c, hc, hres⟩ := firstFit_mem hff
      simp only [List.mem_singleton] at hc
      subst hc
      exact ⟨rx, hrx, (resolve_imm hres).1⟩
    · cases he
  · cases he

/-! ## Decode -/

variable [SailChoice]

omit [SailChoice] in
theorem riOp_facts {w : Width} (hw : Narrow w) (m : Nat) :
    0xB0 ≤ (UInt8.ofNat (riBase w + m % 8)).toBitVec.toNat ∧
    (UInt8.ofNat (riBase w + m % 8)).toBitVec.toNat ≤ 0xBF ∧
    Sail.BitVec.truncate (0x07#8 &&& (UInt8.ofNat (riBase w + m % 8)).toBitVec) 3 =
      BitVec.ofNat 3 m ∧
    ((176 ≤b BitVec.toNatInt (UInt8.ofNat (riBase w + m % 8)).toBitVec) &&
      (BitVec.toNatInt (UInt8.ofNat (riBase w + m % 8)).toBitVec ≤b 183)) = decide (w = .W8) := by
  have e3 : BitVec.ofNat 3 m = BitVec.ofNat 3 (m % 8) := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e3]
  have hm : m % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize m % 8 = j at hm ⊢
  rcases hw with rfl | rfl <;> simp only [riBase] <;> revert j <;> decide

/-- Fetch and decode of `pre ++ rx ++ [op] ++ T`, `op` in `B0..BF` (no ModRM). -/
theorem decode_oi {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {pre rx T : List UInt8} {op : UInt8} {bs : List UInt8}
    (hpre : pre = [] ∨ pre = [0x66])
    (hrx : rx = [] ∨ ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F)
    (hbs : bs = pre ++ rx ++ [op] ++ T)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) (hl : bs.length ≤ 15)
    (h1 : 0xB0 ≤ op.toBitVec.toNat) (h2 : op.toBitVec.toNat ≤ 0xBF) :
    ∃ pf, (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 (pre ++ rx ++ [op]).length).setWidth 48) pf (rxv rx)
        op.toBitVec 0#8 0#8).run σ ∧
      _get_prefixes_lck pf = 0 ∧
      _get_prefixes_opr pf = (if pre = [] then 0#8 else 0x66#8) := by
  obtain ⟨hcode, hnrex, hvex, hevex, hmp⟩ := movoi_facts h1 h2
  have hlen : (pre ++ rx ++ [op]).length ≤ bs.length := by subst hbs; simp
  obtain ⟨pf, hpf, hnum, hnxt, hlck, hadr, -, hopr⟩ := pre_scan h hrip hpre hrx
    (fun j hj => by
      have := hb j (by omega)
      rw [this]; congr 2; subst hbs; exact List.getElem_append_left hj)
    (fun j hj => hc j (by omega)) hcode hnrex
  have hl1 : (pre ++ rx ++ [op]).length = (pre ++ rx).length + 1 := by simp; omega
  refine ⟨pf, ?_, hlck, hopr⟩
  rw [hl1]
  exact fde_pre_plain_run h hrip _ (by omega) (fun k hk => hc k (by omega)) hpf hnum hnxt hadr
    hvex hevex hmp

/-- The model's read of the `wsz w`-byte immediate. -/
theorem imm_read {w : Width} (hw : Narrow w) {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) {x : BitVec 64}
    (hc : ∀ k ≤ 1, Canonical (x + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < wsz w, σ.mem[memKey (x + BitVec.ofNat 64 k)]? = some (f k)) :
    (rme_size .Mode_64bit (wsz w) x 1 ":X" false { mem_ptr? := false }).run σ =
      .ok (Sail.BitVec.zeroExtend (rbAcc (wsz w) f (wsz w)) 256) σ := by
  rcases hw with rfl | rfl
  · have := hmem 0 (by decide)
    simp only [BitVec.add_zero] at this
    exact rme_size1_run h hrip (by simpa using hc 0 (by decide)) f this 1 (by decide) _ _ _
  · exact rme_size2_run h hrip hc f hmem 1 (by decide) _ _

omit [SailChoice] in
theorem imm_val {w : Width} (hw : Narrow w) (v : Int) :
    (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (BitVec.ofInt (8 * wsz w) v) 256)
      64).setWidth w.bits = BitVec.ofInt w.bits v := by
  rcases hw with rfl | rfl <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, wsz, Width.bits] at hi ⊢

/-- The operand size the model selects for `B0+r` (width 8) and `66 B8+r` (width 16). -/
theorem ri_size {w : Width} (hw : Narrow w) (m : Nat) {rex : BitVec 8}
    (hW : logbitp_bits 3 rex = false) {pf : BitVec 52}
    (hopr : _get_prefixes_opr pf = if (Enc.opsz w).1 = [] then 0#8 else 0x66#8) (σ : XState) :
    (select_operand_size .Mode_64bit
      ((176 ≤b BitVec.toNatInt (UInt8.ofNat (riBase w + m % 8)).toBitVec) &&
        (BitVec.toNatInt (UInt8.ofNat (riBase w + m % 8)).toBitVec ≤b 183)) rex false pf false
      false false).run σ = .ok ((wsz w : Nat) : Int) σ := by
  rw [(riOp_facts hw m).2.2.2]
  rcases hw with rfl | rfl <;>
    simp [select_operand_size, in_64bit_mode, hW, hopr, Enc.opsz, wsz] <;> rfl

omit [SailChoice] in
theorem instrSim_movRI {w : Width} (hw : Narrow w) : InstrSimFor Enc.enc (NarrowMovRI w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  rw [movRI_instrEffect, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hlog := hm.log_register_writes
  obtain ⟨rx, hrex, hbsq⟩ := enc_mov_ri hw hbs
  have hrxl : rx.length ≤ 1 := rx_len hrex
  obtain ⟨hW, -, -, hB, hnd, hrx⟩ := rex_rxv hrex
  obtain ⟨ho1, ho2, hreg, -⟩ := riOp_facts hw (Enc.regCode d).num
  have hpre : (Enc.opsz w).1 = [] ∨ (Enc.opsz w).1 = [0x66] := by
    rcases hw with rfl | rfl <;> simp [Enc.opsz]
  have hpl : (Enc.opsz w).1.length ≤ 1 := by rcases hpre with h | h <;> simp [h]
  have hsz2 : 1 ≤ wsz w ∧ wsz w ≤ 2 := by rcases hw with rfl | rfl <;> decide
  generalize hvv : immV _ _ bs e = v at hbsq
  generalize hop : UInt8.ofNat (riBase w + (Enc.regCode d).num % 8) = op at hbsq ho1 ho2 hreg
  have hl : bs.length = (Enc.opsz w).1.length + rx.length + 1 + wsz w := by
    rw [hbsq]; simp [Enc.leBytes]; omega
  obtain ⟨pf, hfde, hlck, hopr⟩ :=
    decode_oi hm hrip hpre hrx (T := Enc.leBytes v (wsz w)) hbsq hbytes hcan (by omega) ho1 ho2
  obtain ⟨M, hM⟩ : ∃ M, M = ((Enc.opsz w).1 ++ rx ++ [op]).length := ⟨_, rfl⟩
  have hMl : M = (Enc.opsz w).1.length + rx.length + 1 := by simp [hM]; omega
  rw [← hM] at hfde
  have hmem : ∀ j < wsz w, σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 M + BitVec.ofNat 64 j)]? =
      some (((Enc.leBytes v (wsz w))[j]?.getD 0).toBitVec) := fun j hj => by
    rw [hM]; exact bytes_tail hbsq hbytes j (by simp [Enc.leBytes]; omega)
  have hrd := imm_read hw hm hrip (x := s.pc.toBitVec + BitVec.ofNat 64 M)
    (fun j hj => by rw [add_ofNat_add_ofNat]; exact hcan _ (by omega)) _ hmem
  have hcd : NCorr w d (reg_index (BitVec.ofNat 3 (Enc.regCode d).num) (rxv rx) 0#2) (rxv rx) :=
    ncorr_enc hw d (by rw [show BitVec.toNatInt (0#2) = 0 from rfl]; exact hB)
      (fun h => hnd (by simp [h])) (fun h => rex_noforbid hrex (by simp [h]))
  have hrun := nmovoi_exec_run M (wsz w) (by omega) (by omega)
    (fun j hj => hcan j (by omega)) hlck ho1 ho2
    (by rw [← hop]; exact ri_size hw _ hW hopr) hrd
    (by rw [hreg]; exact hcd.write σ s.data.regs _ hlog (hR.regs.1 _))
    (by rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hlog)
  have hrun' := hfde.trans hrun
  rw [show M + wsz w = bs.length by omega] at hrun'
  refine sim_gpr_rip hR d.base hrun' hQ ?_ rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1
  simp only
  rw [set_narrow hw, rbAcc_leBytes, imm_val hw, ← hvv, int64_toBitVec, ofInt64_truncate hw]
  rfl

end KrakenRefinement.Sim.NarrowMov
