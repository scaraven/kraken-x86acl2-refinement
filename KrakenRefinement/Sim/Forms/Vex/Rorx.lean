import KrakenRefinement.Sim.Forms.Vex.Shx
import KrakenRefinement.Sim.Forms.Sse.Arith
import KrakenRefinement.Model.Forms.Vex.Rorx

/-!
# Stage S1: `rorx` with a register source

`rorx d, src, imm` at 64 bits (`VEX.LZ.F2.0F3A.W1 F0 /r ib`) and 32 bits (`.W0`), with `d` in
ModRM.reg, a register `src` in ModRM.rm and the immediate byte last, under `Enc.encX` (always
the `C4` prefix: map `0F3A`). Kraken (`Semantics.lean`, `.rorx`) rotates `src` right by the low
byte of the immediate masked to 6 (64 bits) or 5 (32 bits) bits, writes `d` (32-bit writes
zero-extend) and writes no flag. The model (`x86_rorx`) rotates by the encoded byte with the
same mask (`rorx64_run`, `rorx32_run`); the encoded byte is the low byte of the immediate's value
(`Sse.immByte`, as for `pshufd`).

`RorxRR64`, `RorxRR32`: every register pair (`d = src` included), every immediate expression the
encoder admits, every address size and hint.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse

namespace KrakenRefinement.Sim.Vex

/-! ## The forms -/

/-- `rorx r64, r64, imm`. -/
def RorxRR64 (i : Instr) : Prop :=
  ∃ (aw : Width) (d s : Reg64) (e : ConstExpr),
    i = .regular aw .W64 (.rorx (.low d .W64) (.reg (.low s .W64)) e)

/-- `rorx r32, r32, imm`. -/
def RorxRR32 (i : Instr) : Prop :=
  ∃ (aw : Width) (d s : Reg64) (e : ConstExpr),
    i = .regular aw .W32 (.rorx (.low d .W32) (.reg (.low s .W32)) e)

/-! ## Encoding -/

theorem lits_tail (P : List UInt8) (a m : UInt8) (x : Enc.Piece) :
    Enc.lits ([] ++ P ++ [a]) ++ [Enc.Piece.lit m] ++ [x] = Enc.lits (P ++ [a, m]) ++ [x] := by
  simp [Enc.lits]

theorem regCode_low_num {w : Width} (hw : w = .W64 ∨ w = .W32) (r : Reg64) :
    (Enc.regCode (Reg.low r w)).num = Enc.regNum r := by
  rcases hw with rfl | rfl <;> cases r <;> rfl

/-- The bytes of `rorx d, s, e` at width `w` (32 or 64; VEX.W = `W`): the immediate byte is
`e`'s value over the instruction's range. -/
theorem encX_rorx {w : Width} {W : Bool} (hW : w = .W64 ∧ W = true ∨ w = .W32 ∧ W = false)
    (L : Labels) (c : EncCtx Enc.encX.Hint) (aw : Width) (d s : Reg64) (e : ConstExpr)
    (bs : List UInt8)
    (he : Enc.encX.encode L c (.regular aw w (.rorx (.low d w) (.reg (.low s w)) e)) = some bs) :
    bs = Enc.vexPrefix c.hint.2.vex3 (decide (8 ≤ Enc.regNum d)) false (decide (8 ≤ Enc.regNum s))
      3 W 0 false 3 ++ [0xf0, Enc.modrm 3 (Enc.regNum d) (Enc.regNum s)] ++
      Enc.leBytes (Narrow.immV L c.addr bs e) 1 := by
  have hW' : w = .W64 ∨ w = .W32 := by rcases hW with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  simp only [Enc.encX, Enc.encodeX, Enc.encodeAtX] at he
  rcases hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [Enc.isVexB, ↓reduceIte, Enc.encodeAtVex] at he
    split at he
    · rename_i bs' hbs'
      split at he
      · cases he
        simp only [Enc.bmi2Forms, Enc.rmMod, Option.bind_eq_bind, Option.bind_some,
          Enc.vexForms, Enc.regMod] at hbs'
        obtain ⟨cand, hc, hres⟩ := firstFit_mem hbs'
        simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
          List.append_nil, List.mem_singleton] at hc
        subst hc
        rw [lits_tail, regCode_low_num hW', regCode_low_num hW'] at hres
        exact (Narrow.resolve_imm hres).1
      · cases he
    · cases he

/-! ## Kraken side -/

section Kraken
variable [Host] (k : Nat) (aw : Width) (d s : Reg64) (e : ConstExpr) (dat : MachineData)
  (P : MachineState → Prop)

theorem rorx64_instrEffect :
    (instrEffect k (.regular aw .W64 (.rorx (.low d .W64) (.reg (.low s .W64)) e)) dat).All P ↔
    P ⟨{ dat with regs := (dat.regs.set64 d
          ((dat.regs.get64 s).rotateRight ((immByte k e).toNat % 64))) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64, mod64_and]
  exact Iff.rfl

theorem rorx32_instrEffect :
    (instrEffect k (.regular aw .W32 (.rorx (.low d .W32) (.reg (.low s .W32)) e)) dat).All P ↔
    P ⟨{ dat with regs := (dat.regs.set64 d
          (((dat.regs.get (.low s .W32)).rotateRight ((immByte k e).toNat % 32)).zeroExtend 64)) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [mod32_and]
  exact Iff.rfl

end Kraken

/-! ## Fetch and decode (map `0F3A`) -/

theorem vex3b_fields3 (r x b w l : Bool) (vvvv pp : Nat) (hv : vvvv < 16) (hp : pp < 4) :
    let d := dec3 (vex3b1 r x b 3).toBitVec (vex3b2 w vvvv l pp).toBitVec
    _get_vex3_byte1_m_mmmm (vex3b1 r x b 3).toBitVec = 3#5 ∧
    d.r = vbit (!r) ∧ d.x = vbit (!x) ∧ d.b = vbit (!b) ∧ d.w = vbit w ∧
      d.vvvv = BitVec.ofNat 4 (15 - vvvv) ∧ d.l = vbit l ∧ d.pp = BitVec.ofNat 2 pp := by
  obtain ⟨g0, -, -, -, g4, g5, g6, g7⟩ := vex3b_fields r x b w l 1 vvvv pp (.inl rfl) hv hp
  have h1 : ∀ r x b : Bool,
      _get_vex3_byte1_m_mmmm (vex3b1 r x b 3).toBitVec = 3#5 ∧
      _get_vex3_byte1_r (vex3b1 r x b 3).toBitVec = vbit (!r) ∧
      _get_vex3_byte1_x (vex3b1 r x b 3).toBitVec = vbit (!x) ∧
      _get_vex3_byte1_b (vex3b1 r x b 3).toBitVec = vbit (!b) := by decide
  obtain ⟨a1, a2, a3, a4⟩ := h1 r x b
  exact ⟨a1, a2, a3, a4, g4, g5, g6, g7⟩

variable [SailChoice]

/-- For the bytes `H = Enc.vexPrefix … 3 … ++ [opc, ModRM]` with mod = 11 (no legacy prefix, no
SIB), fetch and decode reach `vex_0f3a_execute` after `H`. -/
theorem decode_vex3a {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {vex3 r x b w : Bool} {vvvv : Nat} {l : Bool} {pp : Nat}
    (hv : vvvv < 16) (hp : pp < 4) {opc mb : UInt8} {H : List UInt8}
    (hH : H = Enc.vexPrefix vex3 r x b 3 w vvvv l pp ++ [opc, mb])
    (hb : ∀ j (hj : j < H.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (H[j]).toBitVec)
    (hc : ∀ j ≤ H.length, Canonical (pc + BitVec.ofNat 64 j))
    (hmod : _get_modr_m_mod mb.toBitVec = 3#2) (hmp : ∀ vp, vex_opcode_modr_m_p vp opc.toBitVec = true) :
    ∃ pf vp d, _get_prefixes_adr pf = 0 ∧ _get_prefixes_seg pf = 0 ∧ _get_prefixes_lck pf = 0 ∧
      d.Holds vp ∧ DecOf d r x b w vvvv l pp ∧
      (x86_fetch_decode_execute ()).run σ =
        (vex_0f3a_execute .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 H.length).setWidth 48) pf 0#8 vp opc.toBitVec mb.toBitVec
          0#8).run σ := by
  have hns : x86_decode_sib_p mb.toBitVec false = false := by
    simp [x86_decode_sib_p, hmod]
  rw [vexPrefix_eq] at hH
  simp only [show (3 == 1) = false from rfl, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte] at hH
  subst hH
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := vex3b_fields3 r x b w l vvvv pp hv hp
  have hpre := pre_none_run h hrip (op := 0xC4#8) (by simpa using hb 0 (by simp)) (by decide)
    (by decide)
  have hfde := fde_vex_run h hrip 0 (by omega) (fun k hk => hc k (by simp; omega)) hpre
    (pfOf_num _ _) (pfOf_nxt _ _) (by decide) (b1 := (vex3b1 r x b 3).toBitVec)
    (by simpa using hb 1 (by simp))
  have hdec := vex3_decode_run3 h hrip 2 (fun k hk => hc k (by simp; omega))
    (pfOf_lck 0xC4#8 0#4) (pfOf_rep _ _) (pfOf_opr _ _) (pfOf_adr _ _) g0
    (b2 := (vex3b2 w vvvv l pp).toBitVec)
    (by simpa using hb 2 (by simp)) (by simpa using hb 3 (by simp))
    (by simpa using hb 4 (by simp)) (hmp _) hns (pc.setWidth 48)
  refine ⟨pfOf 0xC4#8 0#4, _, _, pfOf_adr _ _, pfOf_seg _ _, pfOf_lck _ _, dec3_holds _ _,
    ⟨g1, g2, g3, g4, g5, g6, g7⟩, ?_⟩
  rw [hfde, hdec]
  rfl

omit [SailChoice] in
theorem instrSim_rorxRR64 : InstrSimFor Enc.encX RorxRR64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := encX_rorx (.inl ⟨rfl, rfl⟩) _ _ aw d r e bs hbs
  generalize hvv : Narrow.immV _ _ bs e = v at hbs'
  rw [rorx64_instrEffect] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  obtain ⟨H, hH⟩ : ∃ H, H = Enc.vexPrefix (ctxAt Enc.encX hints k).hint.2.vex3
      (decide (8 ≤ Enc.regNum d)) false (decide (8 ≤ Enc.regNum r)) 3 true 0 false 3 ++
      [0xf0, Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)] := ⟨_, rfl⟩
  rw [← hH] at hbs'
  have hHl : H.length ≤ 5 := by rw [hH, vexPrefix_eq]; split <;> simp
  have hbl : bs.length = H.length + 1 := by rw [hbs']; simp [Enc.leBytes]
  have hL : H.length + 1 ≤ 15 := by omega
  have hbH : ∀ j (hj : j < H.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (H[j]).toBitVec := fun j hj => by
    rw [hbytes j (by omega)]; congr 2; simp only [hbs']; exact List.getElem_append_left hj
  have hib : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 H.length)]? =
      some (BitVec.ofInt 8 v) := by
    rw [hbytes H.length (by omega), ← leBytes_one]
    congr 2
    simp [hbs', Enc.leBytes]
  obtain ⟨hmd3, hregf, hrmf⟩ := modrm_fields_any 3 (Enc.regNum d) (Enc.regNum r) (by decide)
  obtain ⟨pf, vp, dc, hadr, hseg, -, hd, hdo, hfde⟩ := decode_vex3a hR.mode hR.pc.1
    (by decide) (by decide) hH hbH (fun j hj => hcan j (by omega)) (by rw [hmd3])
    (fun _ => by simp [vex_opcode_modr_m_p])
  obtain ⟨iR, iB⟩ := vex_regIdx hdo.r hdo.b (regNum_lt d) (regNum_lt r) rfl rfl
  have himm : BitVec.ofInt 8 v = immByte k e := by
    rw [← hvv, Narrow.immV, Int64.toInt, ofInt8_toInt_take, hlen]
    rfl
  have hrun := (hfde.trans (by
    rw [show (0xf0 : UInt8).toBitVec = 0xF0#8 from rfl,
      dispatch_rorx _ _ _ _ _ _ _ _ hd (by rw [hdo.vvvv]; try rfl) (by rw [hdo.l]; try rfl)
        (by rw [hdo.pp]; try rfl), run_bind, chk_exc_type13_run])).trans
    (rorx64_run hR.mode hR.pc.1 H.length hL (fun j hj => hcan j (by omega)) hadr hseg hd hdo.w
      (by rw [hmd3]) hib (by rw [hrmf, iB, regOfIdx_ofNat_regNum]; exact hR.regs.1 r))
  rw [hregf, iR, regOfIdx_ofNat_regNum, himm] at hrun
  exact sim_gpr_rip hR d hrun hQ rfl rfl rfl rfl rfl (by simp [← hbl, hlen, ← hpc]) hC.1

omit [SailChoice] in
theorem instrSim_rorxRR32 : InstrSimFor Enc.encX RorxRR32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := encX_rorx (.inr ⟨rfl, rfl⟩) _ _ aw d r e bs hbs
  generalize hvv : Narrow.immV _ _ bs e = v at hbs'
  rw [rorx32_instrEffect, get_low32] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  obtain ⟨H, hH⟩ : ∃ H, H = Enc.vexPrefix (ctxAt Enc.encX hints k).hint.2.vex3
      (decide (8 ≤ Enc.regNum d)) false (decide (8 ≤ Enc.regNum r)) 3 false 0 false 3 ++
      [0xf0, Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)] := ⟨_, rfl⟩
  rw [← hH] at hbs'
  have hHl : H.length ≤ 5 := by rw [hH, vexPrefix_eq]; split <;> simp
  have hbl : bs.length = H.length + 1 := by rw [hbs']; simp [Enc.leBytes]
  have hL : H.length + 1 ≤ 15 := by omega
  have hbH : ∀ j (hj : j < H.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (H[j]).toBitVec := fun j hj => by
    rw [hbytes j (by omega)]; congr 2; simp only [hbs']; exact List.getElem_append_left hj
  have hib : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 H.length)]? =
      some (BitVec.ofInt 8 v) := by
    rw [hbytes H.length (by omega), ← leBytes_one]
    congr 2
    simp [hbs', Enc.leBytes]
  obtain ⟨hmd3, hregf, hrmf⟩ := modrm_fields_any 3 (Enc.regNum d) (Enc.regNum r) (by decide)
  obtain ⟨pf, vp, dc, hadr, hseg, -, hd, hdo, hfde⟩ := decode_vex3a hR.mode hR.pc.1
    (by decide) (by decide) hH hbH (fun j hj => hcan j (by omega)) (by rw [hmd3])
    (fun _ => by simp [vex_opcode_modr_m_p])
  obtain ⟨iR, iB⟩ := vex_regIdx hdo.r hdo.b (regNum_lt d) (regNum_lt r) rfl rfl
  have himm : BitVec.ofInt 8 v = immByte k e := by
    rw [← hvv, Narrow.immV, Int64.toInt, ofInt8_toInt_take, hlen]
    rfl
  have hrun := (hfde.trans (by
    rw [show (0xf0 : UInt8).toBitVec = 0xF0#8 from rfl,
      dispatch_rorx _ _ _ _ _ _ _ _ hd (by rw [hdo.vvvv]; try rfl) (by rw [hdo.l]; try rfl)
        (by rw [hdo.pp]; try rfl), run_bind, chk_exc_type13_run])).trans
    (rorx32_run hR.mode hR.pc.1 H.length hL (fun j hj => hcan j (by omega)) hadr hseg hd hdo.w
      (by rw [hmd3]) hib (by rw [hrmf, iB, regOfIdx_ofNat_regNum]; exact hR.regs.1 r))
  rw [hregf, iR, regOfIdx_ofNat_regNum, himm] at hrun
  exact sim_gpr_rip hR d hrun hQ rfl rfl rfl rfl rfl (by simp [← hbl, hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.Vex
