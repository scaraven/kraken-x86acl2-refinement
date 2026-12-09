import KrakenRefinement.Sim.Forms.Sse.Decode
import KrakenRefinement.Sim.Forms.Bt.Forms
import KrakenRefinement.Model.Forms.BitCount.Exec

/-!
# Stage S1 (`BitCount`): `tzcnt`, `lzcnt`, `popcnt`, `bsr` with register operands, 32 and 64 bits

`[F3] [REX] 0F BC|BD|B8 /r` (`tzcnt`, `lzcnt`, `popcnt`) and `[REX] 0F BD /r` (`bsr`), the
destination in ModRM `reg` and the source register in `rm` (mod = 11), at operand size 8
(REX.W) and 4, every destination and source register and every address-size tag.

Kraken (`Semantics.lean`, `.tzcnt` … `.popcnt`) and the model agree:
* `tzcnt`/`lzcnt`: the result `ctz`/`clz` (the model's `tzcnt`/`lzcnt` recursions, related to
  them in `Model/Forms/BitCount/Spec.lean`); CF = source zero, ZF = result zero; PF AF SF OF are
  undefined in Kraken (∀ status) and drawn by the model;
* `popcnt`: the result `cpop`; ZF = source zero; CF PF AF SF OF cleared in both;
* `bsr`: for a nonzero source the index of its highest set bit; for a zero source both leave
  the destination unchanged (`test/hw/s1`: so does this machine's CPU); ZF = source zero; the other
  flags undefined in Kraken and drawn by the model.
A 32-bit result is zero-extended to 64 bits in both.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Sse
open KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.NopAlign
open KrakenRefinement.Model.BitCount
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse

namespace KrakenRefinement.Sim.BitCount

variable [SailChoice] in
/-- `decode_sse` for the mandatory prefix none or `F3`, with the prefix vector named: it is
`pfPre pre pn` for a prefix count `pn`, which has no operand-size override. -/
theorem decode_pre {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {pre rx : List UInt8} {op mb : UInt8} {bs : List UInt8}
    (hpre : pre = [] ∨ pre = [0xF3])
    (hrx : rx = [] ∨ ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F)
    (hbs : bs = pre ++ rx ++ [0x0F, op, mb])
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j))
    (hmod : _get_modr_m_mod mb.toBitVec = 3#2) (mp : BitVec 8)
    (hok : ∀ n, compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op.toBitVec
      (pfPre pre n) = mp ∧ two_byte_opcode_modr_m_p .Mode_64bit mp op.toBitVec = true)
    (hcr : (op.toBitVec == 32#8 || (op.toBitVec == 33#8 || (op.toBitVec == 34#8 ||
      op.toBitVec == 35#8))) = false) :
    ∃ pn, (x86_fetch_decode_execute ()).run σ =
        (two_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 bs.length).setWidth 48) (pfPre pre pn) mp (rxv rx) op.toBitVec
          mb.toBitVec 0#8).run σ := by
  subst hbs
  have hb' : ∀ j (hj : j < (pre ++ rx ++ [0x0F, op, mb]).length) (v : UInt8),
      (pre ++ rx ++ [(0x0F : UInt8), op, mb])[j] = v →
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some v.toBitVec := fun j hj v hv => by
    rw [hb j hj, hv]
  have hlen : (pre ++ rx ++ [(0x0F : UInt8), op, mb]).length = pre.length + rx.length + 3 := by
    simp; omega
  have h0 : ∀ (hj : 0 < (pre ++ rx ++ [0x0F, op, mb]).length) (v : UInt8),
      (pre ++ rx ++ [(0x0F : UInt8), op, mb])[0] = v →
      σ.mem[memKey pc]? = some v.toBitVec := fun hj v hv => by simpa using hb' 0 hj v hv
  rw [hlen] at hc ⊢
  have hpl : pre.length ≤ 1 := by rcases hpre with rfl | rfl <;> simp
  have hrl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  have dec := fun (pf : BitVec 52) (rex : BitVec 8) (p : Nat) (hp : p = pre.length + rx.length)
      (hpre' : (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ = .ok (pf, rex) σ)
      (hnum : _get_prefixes_num pf = BitVec.ofNat 4 p) (hnxt : _get_prefixes_nxt pf = 0x0F#8)
      (hadr : _get_prefixes_adr pf = 0#8)
      (hmp : compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op.toBitVec pf = mp) =>
    hmp ▸ sse_decode_rr h hrip p (by omega) (fun k hk => hc k (by omega)) hpre' hnum hnxt hadr
      (hb' (p + 1) (by simp; omega) op (by
        subst hp; rw [List.getElem_append_right (by simp)]; simp))
      (hb' (p + 2) (by simp; omega) mb (by
        subst hp; rw [List.getElem_append_right (by simp)]; simp))
      (hmp ▸ (hok 0).2) hcr hmod
  rcases hpre with rfl | rfl <;> rcases hrx with rfl | ⟨y, rfl, hy1, hy2⟩
  · have hp := pre_none_run h hrip (op := 0x0F#8) (h0 (by simp) 0x0F rfl) (by decide) (by decide)
    exact ⟨0#4, dec _ _ 0 rfl hp (pfOf_num _ _) (pfOf_nxt _ _) (pfOf_adr _ _) (hok 0#4).1⟩
  · have hp := pre_rex_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (h0 (by simp) y rfl) (hb' 1 (by simp) 0x0F rfl) hy1 hy2 (by decide) (by decide)
    exact ⟨1#4, dec _ _ 1 rfl hp (pfOf_num _ _) (pfOf_nxt _ _) (pfOf_adr _ _) (hok 1#4).1⟩
  · have hp := pre_F3_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (h0 (by simp) 0xF3 rfl) (hb' 1 (by simp) 0x0F rfl) (by decide) (by decide)
    exact ⟨1#4, dec _ _ 1 rfl hp (pfF3_num _ _) (pfF3_nxt _ _) (pfF3_adr _ _) (hok 1#4).1⟩
  · have hp := pre_F3_rex_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (h0 (by simp) 0xF3 rfl) (hb' 1 (by simp) y rfl) (hb' 2 (by simp) 0x0F rfl) hy1 hy2
      (by decide) (by decide)
    exact ⟨2#4, dec _ _ 2 rfl hp (pfF3_num _ _) (pfF3_nxt _ _) (pfF3_adr _ _) (hok 2#4).1⟩

theorem pfPre_fields (pre : List UInt8) (hpre : pre = [] ∨ pre = [0xF3]) (n : BitVec 4) :
    _get_prefixes_seg (pfPre pre n) = 0 ∧ _get_prefixes_adr (pfPre pre n) = 0 ∧
      _get_prefixes_opr (pfPre pre n) = 0 ∧ _get_prefixes_lck (pfPre pre n) = 0 := by
  rcases hpre with rfl | rfl
  · exact ⟨pfOf_seg _ _, pfOf_adr _ _, pfOf_opr _ _, pfOf_lck _ _⟩
  · exact ⟨pfF3_seg _ _, pfF3_adr _ _, pfF3_opr _ _, pfF3_lck _ _⟩

section Kraken
variable [Host] (k : Nat) (aw : Width) (d r : Reg64) (dat : MachineData) (P : MachineState → Prop)

theorem tzcnt64_instrEffect :
    (instrEffect k (.regular aw .W64 (.tzcnt (.low d .W64) (.reg (.low r .W64)))) dat).All P ↔
    ∀ st : StatusFlags, P ⟨{ dat with
        regs := dat.regs.set64 d (dat.regs.get64 r).ctz
        status := { st with cf := dat.regs.get64 r == 0, zf := (dat.regs.get64 r).ctz == 0 } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64]
  exact Iff.rfl

theorem tzcnt32_instrEffect :
    (instrEffect k (.regular aw .W32 (.tzcnt (.low d .W32) (.reg (.low r .W32)))) dat).All P ↔
    ∀ st : StatusFlags, P ⟨{ dat with
        regs := dat.regs.set64 d (((dat.regs.get64 r).setWidth 32).ctz.setWidth 64)
        status := { st with
          cf := (dat.regs.get64 r).setWidth 32 == 0
          zf := ((dat.regs.get64 r).setWidth 32).ctz == 0 } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low32]
  exact Iff.rfl

theorem lzcnt64_instrEffect :
    (instrEffect k (.regular aw .W64 (.lzcnt (.low d .W64) (.reg (.low r .W64)))) dat).All P ↔
    ∀ st : StatusFlags, P ⟨{ dat with
        regs := dat.regs.set64 d (dat.regs.get64 r).clz
        status := { st with cf := dat.regs.get64 r == 0, zf := (dat.regs.get64 r).clz == 0 } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64]
  exact Iff.rfl

theorem lzcnt32_instrEffect :
    (instrEffect k (.regular aw .W32 (.lzcnt (.low d .W32) (.reg (.low r .W32)))) dat).All P ↔
    ∀ st : StatusFlags, P ⟨{ dat with
        regs := dat.regs.set64 d (((dat.regs.get64 r).setWidth 32).clz.setWidth 64)
        status := { st with
          cf := (dat.regs.get64 r).setWidth 32 == 0
          zf := ((dat.regs.get64 r).setWidth 32).clz == 0 } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low32]
  exact Iff.rfl

theorem popcnt64_instrEffect :
    (instrEffect k (.regular aw .W64 (.popcnt (.low d .W64) (.reg (.low r .W64)))) dat).All P ↔
    P ⟨{ dat with
        regs := dat.regs.set64 d (dat.regs.get64 r).cpop
        status := ⟨false, false, false, dat.regs.get64 r == 0, false, false⟩ },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64]
  exact Iff.rfl

theorem popcnt32_instrEffect :
    (instrEffect k (.regular aw .W32 (.popcnt (.low d .W32) (.reg (.low r .W32)))) dat).All P ↔
    P ⟨{ dat with
        regs := dat.regs.set64 d (((dat.regs.get64 r).setWidth 32).cpop.setWidth 64)
        status := ⟨false, false, false, (dat.regs.get64 r).setWidth 32 == 0, false, false⟩ },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low32]
  exact Iff.rfl

theorem bsr64_instrEffect :
    (instrEffect k (.regular aw .W64 (.bsr (.low d .W64) (.reg (.low r .W64)))) dat).All P ↔
    ∀ st : StatusFlags, P ⟨{ (if dat.regs.get64 r == 0 then dat else { dat with
          regs := dat.regs.set64 d (BitVec.ofNat 64 (64 - 1) - (dat.regs.get64 r).clz) }) with
        status := { st with zf := dat.regs.get64 r == 0 } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64]
  exact Iff.rfl

theorem bsr32_instrEffect :
    (instrEffect k (.regular aw .W32 (.bsr (.low d .W32) (.reg (.low r .W32)))) dat).All P ↔
    ∀ st : StatusFlags, P ⟨{ (if (dat.regs.get64 r).setWidth 32 == 0 then dat else { dat with
          regs := dat.regs.set64 d ((BitVec.ofNat 32 (32 - 1) -
            ((dat.regs.get64 r).setWidth 32).clz).setWidth 64) }) with
        status := { st with zf := (dat.regs.get64 r).setWidth 32 == 0 } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low32]
  exact Iff.rfl

end Kraken

/-! ## Values -/

theorem beq_zero_toNat {w : Nat} (x : BitVec w) : (x.toNat == 0) = (x == 0) := by
  cases h : x == 0
  · simp only [beq_eq_false_iff_ne, ne_eq] at h ⊢
    intro h'; exact h (BitVec.eq_of_toNat_eq (by simpa using h'))
  · simp only [beq_iff_eq] at h ⊢; subst h; simp

theorem zext_beq_zero (y : BitVec 32) : (y.setWidth 64 == 0) = (y == 0) := by
  rw [← beq_zero_toNat, ← beq_zero_toNat y]
  have : y.toNat < 2 ^ 64 := by have := y.isLt; omega
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt this]

theorem toNat_zext32 (a : BitVec 64) :
    ((a.setWidth 32).setWidth 64).toNat = (a.setWidth 32).toNat := by
  simp [BitVec.toNat_setWidth]; omega

theorem ofNat_toNat32 (y : BitVec 32) :
    ((BitVec.ofNat 64 y.toNat).setWidth 32).setWidth 64 = y.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have := y.isLt
  simp [BitVec.toNat_setWidth]

/-! ## The forms -/

set_option hygiene false in
/-- The common part of the register-form proofs, up to the decode: `pre` the mandatory prefix
(`hpre` that it is none or `F3`, `mp` the model's mandatory-prefix value), `W` REX.W, `w` the
width, `opc` the opcode byte, `eff` the Kraken effect lemma. Leaves `hfde` (the decode),
`hreg`/`hrm` (the ModRM fields), `hbi`/`hri` (the register indices) and the prefix fields. -/
local macro "bc_sim_pre" pre:term:max hpre:term:max mp:term:max W:term:max w:term:max
    opc:term:max eff:ident : tactic => `(tactic| (
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨rx, hrex, hbs'⟩ := enc_rr (pre := $pre) (W := $W) (opc := [0x0f, $opc])
    (rc := Enc.regCode (.low d $w)) (r := Reg.low r $w)
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.bitCountOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change bs = $pre ++ rx ++ [0x0f, $opc] ++ [Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)] at hbs'
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, -, hB, -, hrx⟩ := rex_rxv hrex
  rw [$eff:ident, ← hlen] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hmd3, hreg, hrm⟩ := modrm_fields_any 3 (Enc.regNum d) (Enc.regNum r) (by decide)
  obtain ⟨pn, hfde⟩ := decode_pre (op := $opc)
    (mb := Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)) hm hrip $hpre hrx
    (by rw [hbs']; simp) hbytes hcan (by rw [hmd3]) $mp (fun n => by revert n; decide)
    (by decide)
  obtain ⟨hs0, ha0, ho0, hl0⟩ := pfPre_fields $pre $hpre pn
  have hbi := regIdx_bit (k := 0#2) r hB
  have hri := regIdx_bit (k := 2#2) d hRb
  have hLen : bs.length ≤ 15 := by rw [hbs']; simp; omega
  have hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m
      (Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)).toBitVec) (rxv rx) 0#2)) =
      some (s.data.regs.get64 r) := by
    rw [hrm, hbi.1]; exact hR.regs.1 r))

/-- `tzcnt r64, r64`. -/
def TzcntRR64 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W64 (.tzcnt (.low d .W64) (.reg (.low r .W64)))

theorem instrSim_tzcntRR64 : InstrSimFor Enc.enc TzcntRR64 := by
  bc_sim_pre [0xf3] (Or.inr rfl) 0xF3#8 true .W64 0xbc tzcnt64_instrEffect
  obtain ⟨p, ac, sg, o, cs, hexec⟩ := tzcnt_exec_run (sib := 0#8) hm bs.length hLen hcan hs0 ha0
      ho0 hW
    hmd3 hf hsrc
  have hrun := hfde.trans ((dispatch_BC_F3 hl0 σ).trans hexec)
  rw [hreg, hri.1, ← toNat_ctz, BitVec.ofNat_toNat, BitVec.setWidth_eq, beq_zero_toNat,
    zcFlags_eq, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD ac,
    ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o] at hrun
  obtain ⟨hQ, hC⟩ := hstep ⟨false, p.getLsbD 0, ac.getLsbD 0, false, sg.getLsbD 0, o.getLsbD 0⟩
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

/-- `tzcnt r32, r32`. -/
def TzcntRR32 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W32 (.tzcnt (.low d .W32) (.reg (.low r .W32)))

theorem instrSim_tzcntRR32 : InstrSimFor Enc.enc TzcntRR32 := by
  bc_sim_pre [0xf3] (Or.inr rfl) 0xF3#8 false .W32 0xbc tzcnt32_instrEffect
  obtain ⟨p, ac, sg, o, cs, hexec⟩ := tzcnt32_exec_run (sib := 0#8) hm bs.length hLen hcan hs0 ha0
      ho0 hW
    hmd3 hf hsrc
  have hrun := hfde.trans ((dispatch_BC_F3 hl0 σ).trans hexec)
  rw [hreg, hri.1, toNat_zext32, ← toNat_ctz, ofNat_toNat32, zext_beq_zero, beq_zero_toNat,
    zcFlags_eq, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD ac,
    ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o] at hrun
  obtain ⟨hQ, hC⟩ := hstep ⟨false, p.getLsbD 0, ac.getLsbD 0, false, sg.getLsbD 0, o.getLsbD 0⟩
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

/-- `lzcnt r64, r64`. -/
def LzcntRR64 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W64 (.lzcnt (.low d .W64) (.reg (.low r .W64)))

theorem instrSim_lzcntRR64 : InstrSimFor Enc.enc LzcntRR64 := by
  bc_sim_pre [0xf3] (Or.inr rfl) 0xF3#8 true .W64 0xbd lzcnt64_instrEffect
  obtain ⟨p, ac, sg, o, cs, hexec⟩ := lzcnt_exec_run (sib := 0#8) hm bs.length hLen hcan hs0 ha0
      ho0 hW
    hmd3 hf hsrc
  have hrun := hfde.trans ((dispatch_BD_F3 hl0 σ).trans hexec)
  rw [hreg, hri.1, ← toNat_clz, BitVec.ofNat_toNat, BitVec.setWidth_eq, beq_zero_toNat,
    zcFlags_eq, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD ac,
    ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o] at hrun
  obtain ⟨hQ, hC⟩ := hstep ⟨false, p.getLsbD 0, ac.getLsbD 0, false, sg.getLsbD 0, o.getLsbD 0⟩
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

/-- `lzcnt r32, r32`. -/
def LzcntRR32 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W32 (.lzcnt (.low d .W32) (.reg (.low r .W32)))

theorem instrSim_lzcntRR32 : InstrSimFor Enc.enc LzcntRR32 := by
  bc_sim_pre [0xf3] (Or.inr rfl) 0xF3#8 false .W32 0xbd lzcnt32_instrEffect
  obtain ⟨p, ac, sg, o, cs, hexec⟩ := lzcnt32_exec_run (sib := 0#8) hm bs.length hLen hcan hs0 ha0
      ho0 hW
    hmd3 hf hsrc
  have hrun := hfde.trans ((dispatch_BD_F3 hl0 σ).trans hexec)
  rw [hreg, hri.1, toNat_zext32, ← toNat_clz, ofNat_toNat32, zext_beq_zero, beq_zero_toNat,
    zcFlags_eq, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD ac,
    ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o] at hrun
  obtain ⟨hQ, hC⟩ := hstep ⟨false, p.getLsbD 0, ac.getLsbD 0, false, sg.getLsbD 0, o.getLsbD 0⟩
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

/-- `popcnt r64, r64`. -/
def PopcntRR64 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W64 (.popcnt (.low d .W64) (.reg (.low r .W64)))

theorem instrSim_popcntRR64 : InstrSimFor Enc.enc PopcntRR64 := by
  bc_sim_pre [0xf3] (Or.inr rfl) 0xF3#8 true .W64 0xb8 popcnt64_instrEffect
  have hexec := popcnt_exec_run (sib := 0#8) hm bs.length hLen hcan hs0 ha0 ho0 hW hmd3 hf hsrc
  have hrun := hfde.trans ((dispatch_B8_F3 hl0 σ).trans hexec)
  rw [hreg, hri.1, ← toNat_cpop', BitVec.ofNat_toNat, BitVec.setWidth_eq] at hrun
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr_flags_rip hR d hf false false false _ false false σ.choiceState hrun hQ rfl rfl rfl
    rfl rfl (by simp [hlen, ← hpc]) hC.1

/-- `popcnt r32, r32`. -/
def PopcntRR32 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W32 (.popcnt (.low d .W32) (.reg (.low r .W32)))

theorem instrSim_popcntRR32 : InstrSimFor Enc.enc PopcntRR32 := by
  bc_sim_pre [0xf3] (Or.inr rfl) 0xF3#8 false .W32 0xb8 popcnt32_instrEffect
  have hexec := popcnt32_exec_run (sib := 0#8) hm bs.length hLen hcan hs0 ha0 ho0 hW hmd3 hf hsrc
  have hrun := hfde.trans ((dispatch_B8_F3 hl0 σ).trans hexec)
  rw [hreg, hri.1, toNat_zext32, ← toNat_cpop', ofNat_toNat32, zext_beq_zero] at hrun
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr_flags_rip hR d hf false false false _ false false σ.choiceState hrun hQ rfl rfl rfl
    rfl rfl (by simp [hlen, ← hpc]) hC.1

/-- `bsr r64, r64`. -/
def BsrRR64 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W64 (.bsr (.low d .W64) (.reg (.low r .W64)))

theorem instrSim_bsrRR64 : InstrSimFor Enc.enc BsrRR64 := by
  bc_sim_pre [] (Or.inl rfl) 0x00#8 true .W64 0xbd bsr64_instrEffect
  by_cases hz : s.data.regs.get64 r = 0
  · obtain ⟨c, p, ac, sg, o, cs, hexec⟩ := bsr_zero_exec_run (sib := 0#8) hm bs.length hLen hcan
      hs0 ha0 ho0 hW hmd3 hf hsrc hz
    have hrun := hfde.trans ((dispatch_BD_none hl0 σ).trans hexec)
    rw [zcFlags_eq, ← bool_to_bits_getLsbD c, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD ac,
      ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o] at hrun
    obtain ⟨hQ, hC⟩ := hstep ⟨c.getLsbD 0, p.getLsbD 0, ac.getLsbD 0, false, sg.getLsbD 0,
      o.getLsbD 0⟩
    simp only [hz, beq_self_eq_true, ↓reduceIte] at hQ hC
    exact sim_flags_rip hR hf _ _ _ true _ _ cs hrun hQ rfl rfl rfl rfl rfl
      (by simp [hlen, ← hpc]) hC.1
  · obtain ⟨c, p, ac, sg, o, cs, hexec⟩ := bsr_exec_run (sib := 0#8) hm bs.length hLen hcan
      hs0 ha0 ho0 hW hmd3 hf hsrc hz
    have hrun := hfde.trans ((dispatch_BD_none hl0 σ).trans hexec)
    rw [hreg, hri.1, ← toNat_bsr _ hz, BitVec.ofNat_toNat, BitVec.setWidth_eq, zcFlags_eq,
      ← bool_to_bits_getLsbD c, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD ac, ←
          bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o] at hrun
    obtain ⟨hQ, hC⟩ := hstep ⟨c.getLsbD 0, p.getLsbD 0, ac.getLsbD 0, false, sg.getLsbD 0,
      o.getLsbD 0⟩
    simp only [show (s.data.regs.get64 r == 0) = false by simpa using hz, Bool.false_eq_true,
        ↓reduceIte]
      at hQ hC
    exact sim_gpr_flags_rip hR d hf _ _ _ false _ _ cs hrun hQ rfl rfl rfl rfl rfl
      (by simp [hlen, ← hpc]) hC.1

/-- `bsr r32, r32`. -/
def BsrRR32 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W32 (.bsr (.low d .W32) (.reg (.low r .W32)))

theorem instrSim_bsrRR32 : InstrSimFor Enc.enc BsrRR32 := by
  bc_sim_pre [] (Or.inl rfl) 0x00#8 false .W32 0xbd bsr32_instrEffect
  by_cases hz : (s.data.regs.get64 r).setWidth 32 = 0
  · obtain ⟨c, p, ac, sg, o, cs, hexec⟩ := bsr32_zero_exec_run (sib := 0#8) hm bs.length hLen hcan
      hs0 ha0 ho0 hW hmd3 hf hsrc (by rw [hz]; rfl)
    have hrun := hfde.trans ((dispatch_BD_none hl0 σ).trans hexec)
    rw [zcFlags_eq, ← bool_to_bits_getLsbD c, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD ac,
      ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o] at hrun
    obtain ⟨hQ, hC⟩ := hstep ⟨c.getLsbD 0, p.getLsbD 0, ac.getLsbD 0, false, sg.getLsbD 0,
      o.getLsbD 0⟩
    simp only [hz, beq_self_eq_true, ↓reduceIte] at hQ hC
    exact sim_flags_rip hR hf _ _ _ true _ _ cs hrun hQ rfl rfl rfl rfl rfl
      (by simp [hlen, ← hpc]) hC.1
  · obtain ⟨c, p, ac, sg, o, cs, hexec⟩ := bsr32_exec_run (sib := 0#8) hm bs.length hLen hcan
      hs0 ha0 ho0 hW hmd3 hf hsrc (fun h0 => hz (by
        have e := zext_beq_zero ((s.data.regs.get64 r).setWidth 32)
        rw [h0] at e; simpa using e.symm))
    have hrun := hfde.trans ((dispatch_BD_none hl0 σ).trans hexec)
    rw [hreg, hri.1, toNat_zext32, ← toNat_bsr _ hz, ofNat_toNat32, zcFlags_eq,
      ← bool_to_bits_getLsbD c, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD ac, ←
          bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o] at hrun
    obtain ⟨hQ, hC⟩ := hstep ⟨c.getLsbD 0, p.getLsbD 0, ac.getLsbD 0, false, sg.getLsbD 0,
      o.getLsbD 0⟩
    simp only [show ((s.data.regs.get64 r).setWidth 32 == 0) = false by simpa using hz,
        Bool.false_eq_true, ↓reduceIte]
      at hQ hC
    exact sim_gpr_flags_rip hR d hf _ _ _ false _ _ cs hrun hQ rfl rfl rfl rfl rfl
      (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.BitCount
