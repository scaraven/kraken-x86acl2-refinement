import KrakenRefinement.Sim.Forms.AddrAny.Mulx
import KrakenRefinement.Sim.Forms.Vex.Rorx
import KrakenRefinement.Sim.Forms.VexA.EncT
import KrakenRefinement.Model.Forms.Vex.ShxMem
import KrakenRefinement.Model.Lib.AddrAnyImm

/-!
# Stage T2: `shlx`/`sarx`/`shrx`/`rorx` with a memory source at address size 64

`ShxMAny p w`: `shxOp p d, [mA], c` (`p` = 1 `shlx`, 2 `sarx`, 3 `shrx`) at `w` = 64 or 32;
`RorxMAny w`: `rorx d, [mA], e`. `mA` is any address-size-64 operand (base and index, no base,
rip-relative). These are E12's/S1's register forms (`Sim/Forms/Vex/Shx.lean`,
`Sim/Forms/Vex/Rorx.lean`) with S7's memory machinery (`enc_vexMemAny`, `operand_any`,
`gshape_split`; `Sim/Forms/AddrAny/Mulx.lean` is the template).

Kraken loads the source (`src.interp`, no alignment check), then shifts or rotates as for a
register; the model (`x86_sarx_shlx_shrx`, `x86_rorx`) reads it with `inst_ac? = true`, which
checks nothing at `rflags.AC = 0` (`UserMode64`). `rorx`'s immediate follows the displacement:
the model takes the effective address at immediate length `1#3` (`OperandRead1`), and map `0F3A`
needs its own memory decode (`rorxMem_frontAny`, from `vex3_decode_run3` and
`vex3_decode_sib_run3`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex
open KrakenRefinement.Model.Unary2 KrakenRefinement.Model.MemSrc KrakenRefinement.Model.AddrAny
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse KrakenRefinement.Sim.Unary2
open KrakenRefinement.Sim.Vex KrakenRefinement.Sim.MemSrc KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Sim.VexA

/-! ## The forms -/

/-- `shlx`/`sarx`/`shrx` (by `p`) at width `w` with a memory source (address size 64). -/
def ShxMAny (p : Nat) (w : Width) (i : Instr) : Prop :=
  ∃ (d c : Reg64) (mA : AddrExpr), i = .regular .W64 w (shxOp p (.low d w) (.mem mA) (.low c w))

/-- `rorx` at width `w` with a memory source (address size 64). -/
def RorxMAny (w : Width) (i : Instr) : Prop :=
  ∃ (d : Reg64) (mA : AddrExpr) (e : ConstExpr),
    i = .regular .W64 w (.rorx (.low d w) (.mem mA) e)

/-! ## Encoding -/

/-- The bytes of `shxOp p d, [mA], r` at width `w` (VEX.W = `W`). -/
theorem encX_shxMemAny {p : Nat} (hp : p = 1 ∨ p = 2 ∨ p = 3) {w : Width} {W : Bool}
    (hW : w = .W64 ∧ W = true ∨ w = .W32 ∧ W = false)
    {L : Labels} {c : EncCtx Enc.encX.Hint} {d r : Reg64} {mA : AddrExpr} {bs : List UInt8}
    (he : Enc.encX.encode L c
      (.regular .W64 w (shxOp p (.low d w) (.mem mA) (.low r w))) = some bs) :
    AOk mA ∧ GShape L c.addr (Enc.vexPrefix c.hint.2.vex3 (decide (8 ≤ Enc.regNum d))
      (ixX mA.idx) (baseB mA) 2 W (Enc.regNum r) false p ++ [0xf7]) (Enc.regNum d) mA [] bs := by
  simp only [Enc.encX, Enc.encodeX, Enc.encodeAtX] at he
  rcases hp with rfl | rfl | rfl <;> rcases hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [shxOp, Enc.isVexB, ↓reduceIte, Enc.encodeAtVex] at he
    split at he
    · rename_i bs' hbs'
      split at he
      · cases he
        simp only [Enc.bmi2Forms, Enc.bmi2Forms.shxForms, Enc.rmMod, Option.bind_eq_bind,
          Option.bind_some] at hbs'
        exact enc_vexMemAny hbs'
      · cases he
    · cases he

/-- The bytes of `rorx d, [mA], e` at width `w` (VEX.W = `W`): the immediate byte is last. -/
theorem encX_rorxMemAny {w : Width} {W : Bool} (hW : w = .W64 ∧ W = true ∨ w = .W32 ∧ W = false)
    {L : Labels} {c : EncCtx Enc.encX.Hint} {d : Reg64} {mA : AddrExpr} {e : ConstExpr}
    {bs : List UInt8}
    (he : Enc.encX.encode L c (.regular .W64 w (.rorx (.low d w) (.mem mA) e)) = some bs) :
    AOk mA ∧ GShape L c.addr (Enc.vexPrefix c.hint.2.vex3 (decide (8 ≤ Enc.regNum d))
      (ixX mA.idx) (baseB mA) 3 W 0 false 3 ++ [0xf0]) (Enc.regNum d) mA
      (Enc.leBytes (Narrow.immV L c.addr bs e) 1) bs := by
  have hW' : w = .W64 ∨ w = .W32 := by rcases hW with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  simp only [Enc.encX, Enc.encodeX, Enc.encodeAtX] at he
  rcases hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [Enc.isVexB, ↓reduceIte, Enc.encodeAtVex] at he
    split at he
    · rename_i bs' hbs'
      split at he
      · cases he
        simp only [Enc.bmi2Forms, Enc.rmMod, Option.bind_eq_bind, Option.bind_some] at hbs'
        obtain ⟨hok, T, hT, hsh⟩ := enc_vexMemAnyT hbs'
        obtain ⟨rfl, -⟩ := tail_num hT
        rw [regCode_low_num hW'] at hsh
        exact ⟨hok, hsh⟩
      · cases he
    · cases he

/-! ## Kraken side -/

section Kraken
variable [Host] (k : Nat) (d c : Reg64) (mA : AddrExpr) (e : ConstExpr) (dat : MachineData)
  (P : MachineState → Prop)

theorem shxM64Any_instrEffect {p : Nat} (hp : p = 1 ∨ p = 2 ∨ p = 3) :
    (instrEffect k (.regular .W64 .W64 (shxOp p (.low d .W64) (.mem mA) (.low c .W64)))
      dat).All P ↔
    (dat.load (addrMA k mA dat) .W64 (fun v d' => .done ⟨{ d' with
        regs := d'.regs.set64 d (shxRes p v ((d'.regs.get (.low c .W64)).toNat % 64)) },
       nextPc k⟩)).All P := by
  simp only [mod64_and]
  rcases hp with rfl | rfl | rfl <;> exact Iff.rfl

theorem shxM32Any_instrEffect {p : Nat} (hp : p = 1 ∨ p = 2 ∨ p = 3) :
    (instrEffect k (.regular .W64 .W32 (shxOp p (.low d .W32) (.mem mA) (.low c .W32)))
      dat).All P ↔
    (dat.load (addrMA k mA dat) .W32 (fun v d' => .done ⟨{ d' with
        regs := d'.regs.set64 d
          ((shxRes p v ((d'.regs.get (.low c .W32)).toNat % 32)).zeroExtend 64) },
       nextPc k⟩)).All P := by
  simp only [mod32_and]
  rcases hp with rfl | rfl | rfl <;> exact Iff.rfl

theorem rorxM64Any_instrEffect :
    (instrEffect k (.regular .W64 .W64 (.rorx (.low d .W64) (.mem mA) e)) dat).All P ↔
    (dat.load (addrMA k mA dat) .W64 (fun v d' => .done ⟨{ d' with
        regs := d'.regs.set64 d (v.rotateRight ((immByte k e).toNat % 64)) },
       nextPc k⟩)).All P := by
  rw [mod64_and]
  exact Iff.rfl

theorem rorxM32Any_instrEffect :
    (instrEffect k (.regular .W64 .W32 (.rorx (.low d .W32) (.mem mA) e)) dat).All P ↔
    (dat.load (addrMA k mA dat) .W32 (fun v d' => .done ⟨{ d' with
        regs := d'.regs.set64 d ((v.rotateRight ((immByte k e).toNat % 32)).zeroExtend 64) },
       nextPc k⟩)).All P := by
  rw [mod32_and]
  exact Iff.rfl

end Kraken

/-! ## Fetch, decode and dispatch -/

/-- Fetch, VEX decode (map `0F38`), dispatch and the TYPE-13 check of `shxOp p d, [A], r`, up to
the handler, with the operand's effective address. -/
theorem shxMem_frontAny [SailChoice] {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {p : Nat} (hp : p = 1 ∨ p = 2 ∨ p = 3) {L : Labels}
    {ad : Int64} {vex3 W : Bool} {d r : Reg64} {A : AddrExpr} {bs : List UInt8} (hok : AOk A)
    (hsh : GShape L ad (Enc.vexPrefix vex3 (decide (8 ≤ Enc.regNum d)) (ixX A.idx)
      (baseB A) 2 W (Enc.regNum r) false p ++ [0xf7]) (Enc.regNum d) A [] bs)
    (hpa : ad.toBitVec = pc)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) {kr : Reg64s}
    (hregs : ∀ q, gprGet? σ.regs q = some (kr.get64 q)) :
    ∃ (M n : Nat) (pf : BitVec 52) (vp : BitVec 24) (dc : VexDec) (modrm sb : BitVec 8),
      n ≤ 4 ∧ M + n = bs.length ∧ M + n ≤ 15 ∧
      _get_prefixes_adr pf = 0 ∧ _get_prefixes_seg pf = 0 ∧ dc.Holds vp ∧ dc.w = vbit W ∧
      dc.pp = BitVec.ofNat 2 p ∧
      vex_vvvv_reg_index .Mode_64bit dc.vvvv = BitVec.ofNat 4 (Enc.regNum r) ∧
      reg_index (_get_modr_m_reg modrm) (bits_of_int dc.rex 8) 2#2 =
        BitVec.ofNat 4 (Enc.regNum d) ∧
      _get_modr_m_mod modrm ≠ 3#2 ∧
      (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 M).setWidth 48)
        (bits_of_int dc.rex 8) (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sb 0#3).run σ =
        .ok (@krAddrAny L kr A ⟨ad, ad + Int64.ofNat bs.length⟩, (n : Int)) σ ∧
      (x86_fetch_decode_execute ()).run σ =
        (x86_sarx_shlx_shrx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 M).setWidth 48)
          pf 0#8 vp 0xF7#8 modrm sb).run σ := by
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hPl : (Enc.vexPrefix vex3 (decide (8 ≤ Enc.regNum d)) (ixX A.idx)
      (baseB A) 2 W (Enc.regNum r) false p ++ [0xf7]).length ≤ 4 := by
    rw [vexPrefix_eq]; split <;> simp
  have hbl : (Enc.vexPrefix vex3 (decide (8 ≤ Enc.regNum d)) (ixX A.idx)
      (baseB A) 2 W (Enc.regNum r) false p ++ [0xf7]).length ≤ bs.length := by
    rw [ht]; simp
  have hp4 : p < 4 := by omega
  obtain ⟨pf, vp, dc, hadr, hseg, -, hd, hdo, hdec⟩ := decode_vex_m h hrip (.inr rfl)
    (regNum_lt r) hp4 ⟨t, by rw [ht]⟩ hb (fun j hj => hc j (by omega)) (by decide)
  obtain ⟨-, hR2, hX1, hB0⟩ := rex_bits dc
  have hB : logbitp_bits 0 (bits_of_int dc.rex 8) = baseB A := by
    rw [hB0, hdo.b, vbit_not_beq]
  have hX : logbitp_bits 1 (bits_of_int dc.rex 8) = ixX A.idx := by
    rw [hX1, hdo.x, vbit_not_beq]
  obtain ⟨md, sN, n, sb, -, hn, hmbm, hsib, hmod3, hregf, hl, hea⟩ :=
    operand_any h hrip hpa hsh hb hc (bits_of_int dc.rex 8) hB hX hok hregs
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  simp only [List.length_nil, Nat.add_zero] at hl
  have hfde := hdec sN (fun j hj => hc j (by omega)) hmbm hsib
  have hpp : dc.pp = 1#2 ∨ dc.pp = 2#2 ∨ dc.pp = 3#2 := by
    rw [hdo.pp]; rcases hp with rfl | rfl | rfl <;> simp
  rw [ite_eq_right_of_eq_false _ _ (by decide), show (0xf7 : UInt8).toBitVec = 0xF7#8 from rfl,
    dispatch_shx _ _ _ _ _ _ _ _ hd (by rw [hdo.l]; rfl) hpp, run_bind,
    chk_exc_type13_run] at hfde
  refine ⟨_, n, pf, vp, dc, _, sb, hn, hl.symm, by omega, hadr, hseg, hd, hdo.w, hdo.pp,
    by rw [hdo.vvvv, vvvv_index _ (regNum_lt r)], ?_, hmod3, hea _ 0#3 rfl rfl, hfde⟩
  rw [hregf]
  exact regIdx_vec _ (regNum_lt d) (by
    rw [show BitVec.toNatInt (2#2) = 2 from rfl, hR2, hdo.r, vbit_not_beq])

/-- Fetch, VEX decode (map `0F3A`, always the `C4` prefix), dispatch and the TYPE-13 check of
`rorx d, [A], v`, up to the handler, with the operand's effective address at immediate length
`1#3` and the immediate byte after the displacement. -/
theorem rorxMem_frontAny [SailChoice] {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L : Labels} {ad : Int64} {vex3 W : Bool} {d : Reg64}
    {A : AddrExpr} {v : Int} {bs : List UInt8} (hok : AOk A)
    (hsh : GShape L ad (Enc.vexPrefix vex3 (decide (8 ≤ Enc.regNum d)) (ixX A.idx)
      (baseB A) 3 W 0 false 3 ++ [0xf0]) (Enc.regNum d) A (Enc.leBytes v 1) bs)
    (hpa : ad.toBitVec = pc)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) {kr : Reg64s}
    (hregs : ∀ q, gprGet? σ.regs q = some (kr.get64 q)) :
    ∃ (M n : Nat) (pf : BitVec 52) (vp : BitVec 24) (dc : VexDec) (modrm sb : BitVec 8),
      n ≤ 4 ∧ M + n + 1 = bs.length ∧ M + n + 1 ≤ 15 ∧
      _get_prefixes_adr pf = 0 ∧ _get_prefixes_seg pf = 0 ∧ dc.Holds vp ∧ dc.w = vbit W ∧
      reg_index (_get_modr_m_reg modrm) (bits_of_int dc.rex 8) 2#2 =
        BitVec.ofNat 4 (Enc.regNum d) ∧
      _get_modr_m_mod modrm ≠ 3#2 ∧
      (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 M).setWidth 48)
        (bits_of_int dc.rex 8) (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sb 1#3).run σ =
        .ok (@krAddrAny L kr A ⟨ad, ad + Int64.ofNat bs.length⟩, (n : Int)) σ ∧
      σ.mem[memKey (pc + BitVec.ofNat 64 (M + n))]? = some (BitVec.ofInt 8 v) ∧
      (x86_fetch_decode_execute ()).run σ =
        (x86_rorx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 M).setWidth 48)
          pf 0#8 vp 0xF0#8 modrm sb).run σ := by
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := gshape_split hsh
  have hPl : (Enc.vexPrefix vex3 (decide (8 ≤ Enc.regNum d)) (ixX A.idx)
      (baseB A) 3 W 0 false 3 ++ [0xf0]).length = 4 := by
    rw [vexPrefix_eq]; simp
  have hT1 : (Enc.leBytes v 1).length = 1 := by simp [Enc.leBytes]
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ :=
    vex3b_fields3 (decide (8 ≤ Enc.regNum d)) (ixX A.idx) (baseB A) W false 0 3 (by decide)
      (by decide)
  generalize hdc : dec3 (vex3b1 (decide (8 ≤ Enc.regNum d)) (ixX A.idx) (baseB A) 3).toBitVec
    (vex3b2 W 0 false 3).toBitVec = dc at g1 g2 g3 g4 g5 g6 g7
  obtain ⟨-, hR2, hX1, hB0⟩ := rex_bits dc
  have hB : logbitp_bits 0 (bits_of_int dc.rex 8) = baseB A := by
    rw [hB0, g3, vbit_not_beq]
  have hX : logbitp_bits 1 (bits_of_int dc.rex 8) = ixX A.idx := by
    rw [hX1, g2, vbit_not_beq]
  obtain ⟨md, sN, n, sb, -, hn, hmbm, hsib, hmod3, hregf, hl, hea⟩ :=
    operand_any h hrip hpa hsh hb hc (bits_of_int dc.rex 8) hB hX hok hregs
  rw [hPl] at hmbm hsib hl hea
  rw [hT1] at hl
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hXl : X.length = 4 + 1 + sN + n := by
    have := congrArg List.length hXT
    rw [List.length_append, hT1] at this; omega
  have hib : σ.mem[memKey (pc + BitVec.ofNat 64 (4 + 1 + sN + n))]? = some (BitVec.ofInt 8 v) := by
    rw [hb (4 + 1 + sN + n) (by omega), ← leBytes_one]
    congr 2
    simp only [hXT]
    rw [List.getElem_append_right (by omega)]
    simp [hXl, Enc.leBytes]
  rw [vexPrefix_eq] at ht
  simp only [show (3 == 1) = false from rfl, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte] at ht
  have hbj : ∀ j (hj : j < 4), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? =
      some (([(0xc4 : UInt8), vex3b1 (decide (8 ≤ Enc.regNum d)) (ixX A.idx) (baseB A) 3,
        vex3b2 W 0 false 3, 0xf0][j]'(by simpa using hj)).toBitVec) := by
    intro j hj
    rw [hb j (by omega)]
    congr 2
    simp only [ht, List.cons_append, List.nil_append]
    obtain _ | _ | _ | _ | j := j <;> first | rfl | omega
  have hpre := pre_none_run h hrip (op := 0xC4#8) (by simpa using hbj 0 (by omega)) (by decide)
    (by decide)
  have hfde := fde_vex_run h hrip 0 (by omega) (fun k hk => hc k (by omega)) hpre
    (pfOf_num _ _) (pfOf_nxt _ _) (by decide)
    (b1 := (vex3b1 (decide (8 ≤ Enc.regNum d)) (ixX A.idx) (baseB A) 3).toBitVec)
    (by simpa using hbj 1 (by omega))
  have hmp : vex_opcode_modr_m_p (vp3 (vex3b1 (decide (8 ≤ Enc.regNum d)) (ixX A.idx)
      (baseB A) 3).toBitVec (vex3b2 W 0 false 3).toBitVec) 0xF0#8 = true := by
    simp [vex_opcode_modr_m_p]
  have hdec : (x86_fetch_decode_execute ()).run σ =
      (vex_0f3a_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 (4 + 1 + sN)).setWidth 48) (pfOf 0xC4#8 0#4) 0#8
        (vp3 (vex3b1 (decide (8 ≤ Enc.regNum d)) (ixX A.idx) (baseB A) 3).toBitVec
          (vex3b2 W 0 false 3).toBitVec) 0xF0#8
        (Enc.modrm md (Enc.regNum d) (rmG A)).toBitVec sb).run σ := by
    rw [hfde]
    rcases hsib with ⟨rfl, hns, rfl⟩ | ⟨rfl, hys, hsb⟩
    · exact vex3_decode_run3 h hrip 2 (fun k hk => hc k (by omega)) (pfOf_lck 0xC4#8 0#4)
        (pfOf_rep _ _) (pfOf_opr _ _) (pfOf_adr _ _) g0 (by simpa using hbj 2 (by omega))
        (by simpa using hbj 3 (by omega)) hmbm hmp hns (pc.setWidth 48)
    · exact vex3_decode_sib_run3 h hrip 2 (fun k hk => hc k (by omega)) (pfOf_lck 0xC4#8 0#4)
        (pfOf_rep _ _) (pfOf_opr _ _) (pfOf_adr _ _) g0 (by simpa using hbj 2 (by omega))
        (by simpa using hbj 3 (by omega)) hmbm hsb hmp hys (pc.setWidth 48)
  have hd : dc.Holds (vp3 (vex3b1 (decide (8 ≤ Enc.regNum d)) (ixX A.idx) (baseB A) 3).toBitVec
      (vex3b2 W 0 false 3).toBitVec) := hdc ▸ dec3_holds _ _
  rw [dispatch_rorx _ _ _ _ _ _ _ _ hd (by rw [g5]; try rfl) (by rw [g6]; try rfl) (by rw [g7]; try rfl),
    run_bind, chk_exc_type13_run] at hdec
  refine ⟨4 + 1 + sN, n, pfOf 0xC4#8 0#4, _, dc, _, sb, hn, by omega, by omega,
    pfOf_adr _ _, pfOf_seg _ _, hd, g4, ?_, hmod3, hea _ 1#3 rfl (by rw [hT1]; rfl), hib, hdec⟩
  rw [hregf]
  exact regIdx_vec _ (regNum_lt d) (by
    rw [show BitVec.toNatInt (2#2) = 2 from rfl, hR2, g1, vbit_not_beq])

/-! ## The forms' simulations -/

theorem instrSim_shxM64Any {p : Nat} (hp : p = 1 ∨ p = 2 ∨ p = 3) :
    InstrSimFor Enc.encX (ShxMAny p .W64) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, r, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hsh⟩ := encX_shxMemAny hp (.inl ⟨rfl, rfl⟩) hbs
  rw [shxM64Any_instrEffect _ _ _ _ _ _ hp] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load64_all hstep
  simp only [addrMA, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, dc, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hw, hpp, iV, iR, hmod3,
    hea, hfde⟩ := shxMem_frontAny hm hrip hp hok hsh (by rw [hpc]; rfl) hbytes hcan hR.regs.1
  have hrun := hfde.trans (shx64_exec_run hm M n hn hM15 (fun j hj => hcan j (by omega)) hadr
    hseg hd (by rw [hw]; rfl) hp hpp
    (fun seg hs => operand_mem_run hm 8 seg true _ hmod3 hea
      (rme_size8_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _)) (zx_mem64_self _)
    (by rw [iV, regOfIdx_ofNat_regNum]; exact hR.regs.1 r))
  rw [iR, regOfIdx_ofNat_regNum, rbAcc8_ofBytes, hMn] at hrun
  rw [get_low64] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr_rip hR d hrun hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_shxM32Any {p : Nat} (hp : p = 1 ∨ p = 2 ∨ p = 3) :
    InstrSimFor Enc.encX (ShxMAny p .W32) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, r, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hsh⟩ := encX_shxMemAny hp (.inr ⟨rfl, rfl⟩) hbs
  rw [shxM32Any_instrEffect _ _ _ _ _ _ hp] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load32_all hstep
  simp only [addrMA, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, dc, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hw, hpp, iV, iR, hmod3,
    hea, hfde⟩ := shxMem_frontAny hm hrip hp hok hsh (by rw [hpc]; rfl) hbytes hcan hR.regs.1
  have hrun := hfde.trans (shx32_exec_run hm M n hn hM15 (fun j hj => hcan j (by omega)) hadr
    hseg hd (by rw [hw]; rfl) hp hpp
    (fun seg hs => operand_mem_run hm 4 seg true _ hmod3 hea
      (rme_size4_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _)) (zx_mem64 (by decide) _)
    (by rw [iV, regOfIdx_ofNat_regNum]; exact hR.regs.1 r))
  rw [iR, regOfIdx_ofNat_regNum, rbAccN_ofBytes, hMn] at hrun
  have e : ∀ x : BitVec 64, (x.setWidth 32).toNat % 32 = x.toNat % 32 := fun x => by
    simp
  rw [get_low32, e] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr_rip hR d hrun hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_rorxM64Any : InstrSimFor Enc.encX (RorxMAny .W64) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, mA, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hsh⟩ := encX_rorxMemAny (.inl ⟨rfl, rfl⟩) hbs
  generalize hvv : Narrow.immV _ _ bs e = v at hsh
  rw [rorxM64Any_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load64_all hstep
  simp only [addrMA, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, dc, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hw, iR, hmod3,
    hea, hib, hfde⟩ := rorxMem_frontAny hm hrip hok hsh (by rw [hpc]; rfl) hbytes hcan hR.regs.1
  have hrun := hfde.trans (rorx64_exec_run hm hrip M n hn hM15 (fun j hj => hcan j (by omega))
    hadr hseg hd (by rw [hw]; rfl)
    (fun seg hs => operand_mem_run_k hm 8 seg true _ hmod3 _ hea
      (rme_size8_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _)) (zx_mem64_self _) hib)
  have himm : BitVec.ofInt 8 v = immByte k e := by
    rw [← hvv, Narrow.immV, Int64.toInt, ofInt8_toInt_take, hlen]
    rfl
  rw [iR, regOfIdx_ofNat_regNum, rbAcc8_ofBytes, hMn, himm] at hrun
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr_rip hR d hrun hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_rorxM32Any : InstrSimFor Enc.encX (RorxMAny .W32) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, mA, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hsh⟩ := encX_rorxMemAny (.inr ⟨rfl, rfl⟩) hbs
  generalize hvv : Narrow.immV _ _ bs e = v at hsh
  rw [rorxM32Any_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load32_all hstep
  simp only [addrMA, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, dc, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hw, iR, hmod3,
    hea, hib, hfde⟩ := rorxMem_frontAny hm hrip hok hsh (by rw [hpc]; rfl) hbytes hcan hR.regs.1
  have hrun := hfde.trans (rorx32_exec_run hm hrip M n hn hM15 (fun j hj => hcan j (by omega))
    hadr hseg hd (by rw [hw]; rfl)
    (fun seg hs => operand_mem_run_k hm 4 seg true _ hmod3 _ hea
      (rme_size4_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _)) (zx_mem64 (by decide) _) hib)
  have himm : BitVec.ofInt 8 v = immByte k e := by
    rw [← hvv, Narrow.immV, Int64.toInt, ofInt8_toInt_take, hlen]
    rfl
  rw [iR, regOfIdx_ofNat_regNum, rbAccN_ofBytes, hMn, himm] at hrun
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr_rip hR d hrun hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

/-! ## The batch -/

/-- The eight BMI2 memory-source forms at address size 64: `shlx`/`sarx`/`shrx`/`rorx` at 64
and 32 bits. -/
def Bmi2MAny (i : Instr) : Prop :=
  ShxMAny 1 .W64 i ∨ ShxMAny 2 .W64 i ∨ ShxMAny 3 .W64 i ∨ ShxMAny 1 .W32 i ∨
    ShxMAny 2 .W32 i ∨ ShxMAny 3 .W32 i ∨ RorxMAny .W64 i ∨ RorxMAny .W32 i

theorem instrSim_bmi2MAny : InstrSimFor Enc.encX Bmi2MAny :=
  instrSim_or (instrSim_shxM64Any (.inl rfl)) <|
    instrSim_or (instrSim_shxM64Any (.inr (.inl rfl))) <|
    instrSim_or (instrSim_shxM64Any (.inr (.inr rfl))) <|
    instrSim_or (instrSim_shxM32Any (.inl rfl)) <|
    instrSim_or (instrSim_shxM32Any (.inr (.inl rfl))) <|
    instrSim_or (instrSim_shxM32Any (.inr (.inr rfl))) <|
    instrSim_or instrSim_rorxM64Any instrSim_rorxM32Any

end KrakenRefinement.Sim.VexA
