import KrakenRefinement.Sim.Forms.AddrAny.Mulx
import KrakenRefinement.Sim.Forms.Vex.Rorx
import KrakenRefinement.Sim.Forms.VexA.EncT
import KrakenRefinement.Model.Forms.Vex.ShxMem
import KrakenRefinement.Model.Lib.AddrAnyImm
import KrakenRefinement.Model.Lib.AddrAny32Imm
import KrakenRefinement.Model.Forms.Addr32.Movzx
import KrakenRefinement.Sim.Lib.AddrAny32X
import KrakenRefinement.Sim.Lib.Vec67Decode
import KrakenRefinement.Sim.Forms.VexA.Bmi2Mem

/-!
# Stage T2 (item 3): `shlx`/`sarx`/`shrx`/`rorx` with a memory source at address size 32

`ShxMA32 p w`, `RorxMA32 w`: `ShxMAny`, `RorxMAny` (`Sim/Forms/VexA/Bmi2Mem.lean`) at address size
32 (`67 VEX …`), a base register or none. Drafted by `test/hw/t2/tools/conv32.py` from that file;
`rorxMem_front32` is `rorxMem_frontAny` with the `67` byte before the `C4` prefix (`pre67_run`,
`vex3_decode_run367`). At address size 32 there is no rip-relative operand, so the immediate's
length does not enter the effective address (`operand_mem67_run_nib`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex
open KrakenRefinement.Model.Unary2 KrakenRefinement.Model.MemSrc KrakenRefinement.Model.AddrAny
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse KrakenRefinement.Sim.Unary2
open KrakenRefinement.Sim.Vex KrakenRefinement.Sim.MemSrc KrakenRefinement.Sim.AddrAny

open KrakenRefinement.Model.Vec67 KrakenRefinement.Model.Addr32 KrakenRefinement.Sim.VexA

namespace KrakenRefinement.Sim.AddrAny32X

/-! ## The forms -/

/-- `shlx`/`sarx`/`shrx` (by `p`) at width `w` with a memory source at address size 32 (no
`rip` base). -/
def ShxMA32 (p : Nat) (w : Width) (i : Instr) : Prop :=
  ∃ (d c : Reg64) (bo : Option Reg64) (ix : Option AddrIndex) (e : ConstExpr),
    i = .regular .W32 w (shxOp p (.low d w) (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩) (.low c w))

/-- `rorx` at width `w` with a memory source at address size 32 (no `rip` base). -/
def RorxMA32 (w : Width) (i : Instr) : Prop :=
  ∃ (d : Reg64) (bo : Option Reg64) (ix : Option AddrIndex) (e v : ConstExpr),
    i = .regular .W32 w (.rorx (.low d w) (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩) v)

/-- `ShxMA32` over any operand (`rip` has no encoding at address size 32). -/
def ShxM32 (p : Nat) (w : Width) (i : Instr) : Prop :=
  ∃ (d c : Reg64) (mA : AddrExpr), i = .regular .W32 w (shxOp p (.low d w) (.mem mA) (.low c w))

/-- `RorxMA32` over any operand. -/
def RorxM32 (w : Width) (i : Instr) : Prop :=
  ∃ (d : Reg64) (mA : AddrExpr) (e : ConstExpr),
    i = .regular .W32 w (.rorx (.low d w) (.mem mA) e)

/-! ## Encoding -/

/-- The bytes of `shxOp p d, [mA], r` at width `w` (VEX.W = `W`). -/
theorem encX_shxMem32 {p : Nat} (hp : p = 1 ∨ p = 2 ∨ p = 3) {w : Width} {W : Bool}
    (hW : w = .W64 ∧ W = true ∨ w = .W32 ∧ W = false)
    {L : Labels} {c : EncCtx Enc.encX.Hint} {d r : Reg64} {mA : AddrExpr} {bs : List UInt8}
    (he : Enc.encX.encode L c
      (.regular .W32 w (shxOp p (.low d w) (.mem mA) (.low r w))) = some bs) :
    AOk mA ∧ mA.base ≠ some .rip ∧ GShape L c.addr ([0x67] ++ Enc.vexPrefix c.hint.2.vex3
      (decide (8 ≤ Enc.regNum d)) (ixX mA.idx) (baseB mA) 2 W (Enc.regNum r) false p ++ [0xf7])
      (Enc.regNum d)
      (dispA32 mA (@ConstExpr.interp! L mA.disp ⟨c.addr, c.addr + Int64.ofNat bs.length⟩).toInt)
      [] bs := by
  simp only [Enc.encX, Enc.encodeX, Enc.encodeAtX] at he
  rcases hp with rfl | rfl | rfl <;> rcases hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [shxOp, Enc.isVexB, ↓reduceIte, Enc.encodeAtVex] at he
    split at he
    · rename_i bs' hbs'
      split at he
      · cases he
        simp only [Enc.bmi2Forms, Enc.bmi2Forms.shxForms, Enc.rmMod, Option.bind_eq_bind,
          Option.bind_some] at hbs'
        obtain ⟨hok, hnr, T, hT, hs⟩ := enc_vexMemAny32 (tl := []) hbs'
        obtain rfl := tail_nil hT
        exact ⟨hok, hnr, hs⟩
      · cases he
    · cases he

/-- The bytes of `rorx d, [mA], e` at width `w` (VEX.W = `W`): the immediate byte is last. -/
theorem encX_rorxMem32 {w : Width} {W : Bool} (hW : w = .W64 ∧ W = true ∨ w = .W32 ∧ W = false)
    {L : Labels} {c : EncCtx Enc.encX.Hint} {d : Reg64} {mA : AddrExpr} {e : ConstExpr}
    {bs : List UInt8}
    (he : Enc.encX.encode L c (.regular .W32 w (.rorx (.low d w) (.mem mA) e)) = some bs) :
    AOk mA ∧ mA.base ≠ some .rip ∧ GShape L c.addr ([0x67] ++ Enc.vexPrefix c.hint.2.vex3
      (decide (8 ≤ Enc.regNum d)) (ixX mA.idx) (baseB mA) 3 W 0 false 3 ++ [0xf0]) (Enc.regNum d)
      (dispA32 mA (@ConstExpr.interp! L mA.disp ⟨c.addr, c.addr + Int64.ofNat bs.length⟩).toInt)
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
        obtain ⟨hok, hnr, T, hT, hsh⟩ := enc_vexMemAny32 hbs'
        obtain ⟨rfl, -⟩ := tail_num hT
        rw [regCode_low_num hW'] at hsh
        exact ⟨hok, hnr, hsh⟩
      · cases he
    · cases he

/-! ## Kraken side -/

section Kraken
variable [Host] (k : Nat) (d c : Reg64) (mA : AddrExpr) (e : ConstExpr) (dat : MachineData)
  (P : MachineState → Prop)

theorem shxM64A32_instrEffect {p : Nat} (hp : p = 1 ∨ p = 2 ∨ p = 3) :
    (instrEffect k (.regular .W32 .W64 (shxOp p (.low d .W64) (.mem mA) (.low c .W64)))
      dat).All P ↔
    (dat.load (addrMA32A k mA dat) .W64 (fun v d' => .done ⟨{ d' with
        regs := d'.regs.set64 d (shxRes p v ((d'.regs.get (.low c .W64)).toNat % 64)) },
       nextPc k⟩)).All P := by
  simp only [mod64_and]
  rcases hp with rfl | rfl | rfl <;> exact Iff.rfl

theorem shxM32A32_instrEffect {p : Nat} (hp : p = 1 ∨ p = 2 ∨ p = 3) :
    (instrEffect k (.regular .W32 .W32 (shxOp p (.low d .W32) (.mem mA) (.low c .W32)))
      dat).All P ↔
    (dat.load (addrMA32A k mA dat) .W32 (fun v d' => .done ⟨{ d' with
        regs := d'.regs.set64 d
          ((shxRes p v ((d'.regs.get (.low c .W32)).toNat % 32)).zeroExtend 64) },
       nextPc k⟩)).All P := by
  simp only [mod32_and]
  rcases hp with rfl | rfl | rfl <;> exact Iff.rfl

theorem rorxM64A32_instrEffect :
    (instrEffect k (.regular .W32 .W64 (.rorx (.low d .W64) (.mem mA) e)) dat).All P ↔
    (dat.load (addrMA32A k mA dat) .W64 (fun v d' => .done ⟨{ d' with
        regs := d'.regs.set64 d (v.rotateRight ((immByte k e).toNat % 64)) },
       nextPc k⟩)).All P := by
  rw [mod64_and]
  exact Iff.rfl

theorem rorxM32A32_instrEffect :
    (instrEffect k (.regular .W32 .W32 (.rorx (.low d .W32) (.mem mA) e)) dat).All P ↔
    (dat.load (addrMA32A k mA dat) .W32 (fun v d' => .done ⟨{ d' with
        regs := d'.regs.set64 d ((v.rotateRight ((immByte k e).toNat % 32)).zeroExtend 64) },
       nextPc k⟩)).All P := by
  rw [mod32_and]
  exact Iff.rfl

end Kraken

/-! ## Fetch, decode and dispatch -/

/-- Fetch, VEX decode (map `0F38`), dispatch and the TYPE-13 check of `shxOp p d, [A], r`, up to
the handler, with the operand's effective address. -/
theorem shxMem_front32 [SailChoice] {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {p : Nat} (hp : p = 1 ∨ p = 2 ∨ p = 3) {L : Labels}
    {ad : Int64} {vex3 W : Bool} {d r : Reg64} {A : AddrExpr} {bs : List UInt8} (hok : AOk A)
    (hnr : A.base ≠ some .rip)
    (hsh : GShape L ad ([0x67] ++ Enc.vexPrefix vex3 (decide (8 ≤ Enc.regNum d)) (ixX A.idx)
      (baseB A) 2 W (Enc.regNum r) false p ++ [0xf7]) (Enc.regNum d)
      (dispA32 A (@ConstExpr.interp! L A.disp ⟨ad, ad + Int64.ofNat bs.length⟩).toInt) [] bs)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) {kr : Reg64s}
    (hregs : ∀ q, gprGet? σ.regs q = some (kr.get64 q)) :
    ∃ (M n : Nat) (pf : BitVec 52) (vp : BitVec 24) (dc : VexDec) (modrm sb : BitVec 8),
      n ≤ 4 ∧ M + n = bs.length ∧ M + n ≤ 15 ∧
      _get_prefixes_adr pf = 0x67#8 ∧ _get_prefixes_seg pf = 0 ∧ dc.Holds vp ∧ dc.w = vbit W ∧
      dc.pp = BitVec.ofNat 2 p ∧
      vex_vvvv_reg_index .Mode_64bit dc.vvvv = BitVec.ofNat 4 (Enc.regNum r) ∧
      reg_index (_get_modr_m_reg modrm) (bits_of_int dc.rex 8) 2#2 =
        BitVec.ofNat 4 (Enc.regNum d) ∧
      _get_modr_m_mod modrm ≠ 3#2 ∧
      (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 M).setWidth 48)
        (bits_of_int dc.rex 8) (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sb 0#3).run σ =
        .ok (@krAddrAny32 L kr A ⟨ad, ad + Int64.ofNat bs.length⟩, (n : Int)) σ ∧
      (x86_fetch_decode_execute ()).run σ =
        (x86_sarx_shlx_shrx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 M).setWidth 48)
          pf 0#8 vp 0xF7#8 modrm sb).run σ := by
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hPl : ([0x67] ++ Enc.vexPrefix vex3 (decide (8 ≤ Enc.regNum d)) (ixX A.idx)
      (baseB A) 2 W (Enc.regNum r) false p ++ [0xf7]).length ≤ 5 := by
    rw [vexPrefix_eq]; split <;> simp
  have hbl : ([0x67] ++ Enc.vexPrefix vex3 (decide (8 ≤ Enc.regNum d)) (ixX A.idx)
      (baseB A) 2 W (Enc.regNum r) false p ++ [0xf7]).length ≤ bs.length := by
    rw [ht]; simp
  have hp4 : p < 4 := by omega
  obtain ⟨pf, vp, dc, hadr, hseg, -, hd, hdo, hdec⟩ := decode_vex_m67 h hrip (.inr rfl)
    (regNum_lt r) hp4 ⟨t, by rw [ht]⟩ hb (fun j hj => hc j (by omega)) (by decide)
  obtain ⟨-, hR2, hX1, hB0⟩ := rex_bits dc
  have hB : logbitp_bits 0 (bits_of_int dc.rex 8) = baseB A := by
    rw [hB0, hdo.b, vbit_not_beq]
  have hX : logbitp_bits 1 (bits_of_int dc.rex 8) = ixX A.idx := by
    rw [hX1, hdo.x, vbit_not_beq]
  obtain ⟨md, sN, n, sb, -, hn, hmbm, hsib, hmod3, -, hregf, hl, hea⟩ :=
    operand_any32 h hrip hsh hb hc (bits_of_int dc.rex 8) hB hX hok hnr hregs
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  simp only [List.length_nil, Nat.add_zero] at hl
  have hfde := hdec sN (fun j hj => hc j (by omega)) hmbm hsib
  have hpp : dc.pp = 1#2 ∨ dc.pp = 2#2 ∨ dc.pp = 3#2 := by
    rw [hdo.pp]; rcases hp with rfl | rfl | rfl <;> simp
  rw [ite_eq_right_of_eq_false _ _ (by decide), show (0xf7 : UInt8).toBitVec = 0xF7#8 from rfl,
    dispatch_shx _ _ _ _ _ _ _ _ hd (by rw [hdo.l]; rfl) hpp, run_bind,
    chk_exc_type13_run] at hfde
  refine ⟨_, n, pf, vp, dc, _, sb, hn, hl.symm, by omega, hadr, hseg, hd, hdo.w, hdo.pp,
    by rw [hdo.vvvv, vvvv_index _ (regNum_lt r)], ?_, hmod3, hea _ rfl, hfde⟩
  rw [hregf]
  exact regIdx_vec _ (regNum_lt d) (by
    rw [show BitVec.toNatInt (2#2) = 2 from rfl, hR2, hdo.r, vbit_not_beq])

/-- Fetch, VEX decode (map `0F3A`, always the `C4` prefix), dispatch and the TYPE-13 check of
`rorx d, [A], v`, up to the handler, with the operand's effective address at immediate length
`1#3` and the immediate byte after the displacement. -/
theorem rorxMem_front32 [SailChoice] {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L : Labels} {ad : Int64} {vex3 W : Bool} {d : Reg64}
    {A : AddrExpr} {v : Int} {bs : List UInt8} (hok : AOk A)
    (hnr : A.base ≠ some .rip)
    (hsh : GShape L ad ([0x67] ++ Enc.vexPrefix vex3 (decide (8 ≤ Enc.regNum d)) (ixX A.idx)
      (baseB A) 3 W 0 false 3 ++ [0xf0]) (Enc.regNum d)
      (dispA32 A (@ConstExpr.interp! L A.disp ⟨ad, ad + Int64.ofNat bs.length⟩).toInt)
      (Enc.leBytes v 1) bs)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) {kr : Reg64s}
    (hregs : ∀ q, gprGet? σ.regs q = some (kr.get64 q)) :
    ∃ (M n : Nat) (pf : BitVec 52) (vp : BitVec 24) (dc : VexDec) (modrm sb : BitVec 8),
      n ≤ 4 ∧ M + n + 1 = bs.length ∧ M + n + 1 ≤ 15 ∧
      _get_prefixes_adr pf = 0x67#8 ∧ _get_prefixes_seg pf = 0 ∧ dc.Holds vp ∧ dc.w = vbit W ∧
      reg_index (_get_modr_m_reg modrm) (bits_of_int dc.rex 8) 2#2 =
        BitVec.ofNat 4 (Enc.regNum d) ∧
      _get_modr_m_mod modrm ≠ 3#2 ∧
      (_get_modr_m_mod modrm = 0#2 → _get_modr_m_r_m modrm ≠ 5#3) ∧
      (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 M).setWidth 48)
        (bits_of_int dc.rex 8) (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sb 0#3).run σ =
        .ok (@krAddrAny32 L kr A ⟨ad, ad + Int64.ofNat bs.length⟩, (n : Int)) σ ∧
      σ.mem[memKey (pc + BitVec.ofNat 64 (M + n))]? = some (BitVec.ofInt 8 v) ∧
      (x86_fetch_decode_execute ()).run σ =
        (x86_rorx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 M).setWidth 48)
          pf 0#8 vp 0xF0#8 modrm sb).run σ := by
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := gshape_split hsh
  have hPl : ([0x67] ++ Enc.vexPrefix vex3 (decide (8 ≤ Enc.regNum d)) (ixX A.idx)
      (baseB A) 3 W 0 false 3 ++ [0xf0]).length = 5 := by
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
  obtain ⟨md, sN, n, sb, -, hn, hmbm, hsib, hmod3, hnr5, hregf, hl, hea⟩ :=
    operand_any32 h hrip hsh hb hc (bits_of_int dc.rex 8) hB hX hok hnr hregs
  rw [hPl] at hmbm hsib hl hea
  rw [hT1] at hl
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hXl : X.length = 5 + 1 + sN + n := by
    have := congrArg List.length hXT
    rw [List.length_append, hT1] at this; omega
  have hib : σ.mem[memKey (pc + BitVec.ofNat 64 (5 + 1 + sN + n))]? = some (BitVec.ofInt 8 v) := by
    rw [hb (5 + 1 + sN + n) (by omega), ← leBytes_one]
    congr 2
    simp only [hXT]
    rw [List.getElem_append_right (by omega)]
    simp [hXl, Enc.leBytes]
  rw [vexPrefix_eq] at ht
  simp only [show (3 == 1) = false from rfl, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte] at ht
  have hbj : ∀ j (hj : j < 5), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? =
      some (([(0x67 : UInt8), 0xc4, vex3b1 (decide (8 ≤ Enc.regNum d)) (ixX A.idx) (baseB A) 3,
        vex3b2 W 0 false 3, 0xf0][j]'(by simpa using hj)).toBitVec) := by
    intro j hj
    rw [hb j (by omega)]
    congr 2
    simp only [ht, List.cons_append, List.nil_append]
    obtain _ | _ | _ | _ | _ | j := j <;> first | rfl | omega
  have hpre := pre67_run h hrip (op := 0xC4#8) (fun k hk => hc k (by omega))
    (by simpa using hbj 0 (by omega)) (by simpa using hbj 1 (by omega)) (by decide) (by decide)
  have hfde := fde_vex_run h hrip 1 (by omega) (fun k hk => hc k (by omega)) hpre
    (pfA_num _ _) (pfA_nxt _ _) (by decide)
    (b1 := (vex3b1 (decide (8 ≤ Enc.regNum d)) (ixX A.idx) (baseB A) 3).toBitVec)
    (by simpa using hbj 2 (by omega))
  have hmp : vex_opcode_modr_m_p (vp3 (vex3b1 (decide (8 ≤ Enc.regNum d)) (ixX A.idx)
      (baseB A) 3).toBitVec (vex3b2 W 0 false 3).toBitVec) 0xF0#8 = true := by
    simp [vex_opcode_modr_m_p]
  have hdec : (x86_fetch_decode_execute ()).run σ =
      (vex_0f3a_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 (5 + 1 + sN)).setWidth 48) (pfA 0xC4#8 1#4) 0#8
        (vp3 (vex3b1 (decide (8 ≤ Enc.regNum d)) (ixX A.idx) (baseB A) 3).toBitVec
          (vex3b2 W 0 false 3).toBitVec) 0xF0#8
        (Enc.modrm md (Enc.regNum d) (rmG A)).toBitVec sb).run σ := by
    rw [hfde]
    rcases hsib with ⟨rfl, hns, rfl⟩ | ⟨rfl, hys, hsb⟩
    · exact vex3_decode_run367 h hrip 3 (fun k hk => hc k (by omega)) (pfA_lck 0xC4#8 1#4)
        (pfA_rep _ _) (pfA_opr _ _) (pfA_adr _ _) g0 (by simpa using hbj 3 (by omega))
        (by simpa using hbj 4 (by omega)) hmbm hmp hns (pc.setWidth 48)
    · exact vex3_decode_sib_run367 h hrip 3 (fun k hk => hc k (by omega)) (pfA_lck 0xC4#8 1#4)
        (pfA_rep _ _) (pfA_opr _ _) (pfA_adr _ _) g0 (by simpa using hbj 3 (by omega))
        (by simpa using hbj 4 (by omega)) hmbm hsb hmp hys (pc.setWidth 48)
  have hd : dc.Holds (vp3 (vex3b1 (decide (8 ≤ Enc.regNum d)) (ixX A.idx) (baseB A) 3).toBitVec
      (vex3b2 W 0 false 3).toBitVec) := hdc ▸ dec3_holds _ _
  rw [dispatch_rorx _ _ _ _ _ _ _ _ hd (by rw [g5]; try rfl) (by rw [g6]; try rfl)
      (by rw [g7]; try rfl), run_bind, chk_exc_type13_run] at hdec
  refine ⟨5 + 1 + sN, n, pfA 0xC4#8 1#4, _, dc, _, sb, hn, by omega, by omega,
    pfA_adr _ _, pfA_seg _ _, hd, g4, ?_, hmod3, hnr5, hea _ rfl, hib, hdec⟩
  rw [hregf]
  exact regIdx_vec _ (regNum_lt d) (by
    rw [show BitVec.toNatInt (2#2) = 2 from rfl, hR2, g1, vbit_not_beq])

/-! ## The forms' simulations -/

theorem instrSim_shxM64A32Any {p : Nat} (hp : p = 1 ∨ p = 2 ∨ p = 3) :
    InstrSimFor Enc.encX (ShxM32 p .W64) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, r, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnr, hsh⟩ := encX_shxMem32 hp (.inl ⟨rfl, rfl⟩) hbs
  rw [shxM64A32_instrEffect _ _ _ _ _ _ hp] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load64_all hstep
  simp only [addrMA32A, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, dc, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hw, hpp, iV, iR, hmod3,
    hea, hfde⟩ := shxMem_front32 hm hrip hp hok hnr hsh hbytes hcan hR.regs.1
  have hrun := hfde.trans (shx64_exec_run67 hm M n hn hM15 (fun j hj => hcan j (by omega)) hadr
    hseg hd (by rw [hw]; rfl) hp hpp
    (fun seg hs => operand_mem67_run hm 8 seg true _ hmod3 hea
      (rme_size8_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _)) (zx_mem64_self _)
    (by rw [iV, regOfIdx_ofNat_regNum]; exact hR.regs.1 r))
  rw [iR, regOfIdx_ofNat_regNum, rbAcc8_ofBytes, hMn] at hrun
  rw [get_low64] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr_rip hR d hrun hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_shxM32A32Any {p : Nat} (hp : p = 1 ∨ p = 2 ∨ p = 3) :
    InstrSimFor Enc.encX (ShxM32 p .W32) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, r, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnr, hsh⟩ := encX_shxMem32 hp (.inr ⟨rfl, rfl⟩) hbs
  rw [shxM32A32_instrEffect _ _ _ _ _ _ hp] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load32_all hstep
  simp only [addrMA32A, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, dc, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hw, hpp, iV, iR, hmod3,
    hea, hfde⟩ := shxMem_front32 hm hrip hp hok hnr hsh hbytes hcan hR.regs.1
  have hrun := hfde.trans (shx32_exec_run67 hm M n hn hM15 (fun j hj => hcan j (by omega)) hadr
    hseg hd (by rw [hw]; rfl) hp hpp
    (fun seg hs => operand_mem67_run hm 4 seg true _ hmod3 hea
      (rme_size4_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _)) (zx_mem64 (by decide) _)
    (by rw [iV, regOfIdx_ofNat_regNum]; exact hR.regs.1 r))
  rw [iR, regOfIdx_ofNat_regNum, rbAccN_ofBytes, hMn] at hrun
  have e : ∀ x : BitVec 64, (x.setWidth 32).toNat % 32 = x.toNat % 32 := fun x => by
    simp
  rw [get_low32, e] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr_rip hR d hrun hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_rorxM64A32Any : InstrSimFor Enc.encX (RorxM32 .W64) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, mA, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnr, hsh⟩ := encX_rorxMem32 (.inl ⟨rfl, rfl⟩) hbs
  generalize hvv : Narrow.immV _ _ bs e = v at hsh
  rw [rorxM64A32_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load64_all hstep
  simp only [addrMA32A, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, dc, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hw, iR, hmod3,
    hnr5, hea, hib, hfde⟩ := rorxMem_front32 hm hrip hok hnr hsh hbytes hcan hR.regs.1
  have hrun := hfde.trans (rorx64_exec_run67 hm hrip M n hn hM15 (fun j hj => hcan j (by omega))
    hadr hseg hd (by rw [hw]; rfl)
    (fun seg hs => operand_mem67_run_nib hm 8 seg true _ hmod3 hnr5 _ hea
      (rme_size8_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _)) (zx_mem64_self _) hib)
  have himm : BitVec.ofInt 8 v = immByte k e := by
    rw [← hvv, Narrow.immV, Int64.toInt, ofInt8_toInt_take, hlen]
    rfl
  rw [iR, regOfIdx_ofNat_regNum, rbAcc8_ofBytes, hMn, himm] at hrun
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr_rip hR d hrun hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_rorxM32A32Any : InstrSimFor Enc.encX (RorxM32 .W32) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, mA, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnr, hsh⟩ := encX_rorxMem32 (.inr ⟨rfl, rfl⟩) hbs
  generalize hvv : Narrow.immV _ _ bs e = v at hsh
  rw [rorxM32A32_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load32_all hstep
  simp only [addrMA32A, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, dc, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hw, iR, hmod3,
    hnr5, hea, hib, hfde⟩ := rorxMem_front32 hm hrip hok hnr hsh hbytes hcan hR.regs.1
  have hrun := hfde.trans (rorx32_exec_run67 hm hrip M n hn hM15 (fun j hj => hcan j (by omega))
    hadr hseg hd (by rw [hw]; rfl)
    (fun seg hs => operand_mem67_run_nib hm 4 seg true _ hmod3 hnr5 _ hea
      (rme_size4_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _)) (zx_mem64 (by decide) _) hib)
  have himm : BitVec.ofInt 8 v = immByte k e := by
    rw [← hvv, Narrow.immV, Int64.toInt, ofInt8_toInt_take, hlen]
    rfl
  rw [iR, regOfIdx_ofNat_regNum, rbAccN_ofBytes, hMn, himm] at hrun
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr_rip hR d hrun hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

/-! ## The batch -/

theorem instrSim_shxMA32 {p : Nat} (hp : p = 1 ∨ p = 2 ∨ p = 3) {w : Width}
    (hw : w = .W64 ∨ w = .W32) : InstrSimFor Enc.encX (ShxMA32 p w) := by
  rcases hw with rfl | rfl
  · exact instrSim_mono (fun _ ⟨d, c, _, _, _, h⟩ => ⟨d, c, _, h⟩) (instrSim_shxM64A32Any hp)
  · exact instrSim_mono (fun _ ⟨d, c, _, _, _, h⟩ => ⟨d, c, _, h⟩) (instrSim_shxM32A32Any hp)

theorem instrSim_rorxMA32 {w : Width} (hw : w = .W64 ∨ w = .W32) :
    InstrSimFor Enc.encX (RorxMA32 w) := by
  rcases hw with rfl | rfl
  · exact instrSim_mono (fun _ ⟨d, _, _, _, v, h⟩ => ⟨d, _, v, h⟩) instrSim_rorxM64A32Any
  · exact instrSim_mono (fun _ ⟨d, _, _, _, v, h⟩ => ⟨d, _, v, h⟩) instrSim_rorxM32A32Any

/-- The eight BMI2 memory-source forms at address size 32: `shlx`/`sarx`/`shrx`/`rorx` at 64
and 32 bits. -/
def Bmi2MA32 (i : Instr) : Prop :=
  ShxMA32 1 .W64 i ∨ ShxMA32 2 .W64 i ∨ ShxMA32 3 .W64 i ∨ ShxMA32 1 .W32 i ∨
    ShxMA32 2 .W32 i ∨ ShxMA32 3 .W32 i ∨ RorxMA32 .W64 i ∨ RorxMA32 .W32 i

theorem instrSim_bmi2MA32 : InstrSimFor Enc.encX Bmi2MA32 :=
  instrSim_or (instrSim_shxMA32 (.inl rfl) (.inl rfl)) <|
    instrSim_or (instrSim_shxMA32 (.inr (.inl rfl)) (.inl rfl)) <|
    instrSim_or (instrSim_shxMA32 (.inr (.inr rfl)) (.inl rfl)) <|
    instrSim_or (instrSim_shxMA32 (.inl rfl) (.inr rfl)) <|
    instrSim_or (instrSim_shxMA32 (.inr (.inl rfl)) (.inr rfl)) <|
    instrSim_or (instrSim_shxMA32 (.inr (.inr rfl)) (.inr rfl)) <|
    instrSim_or (instrSim_rorxMA32 (.inl rfl)) (instrSim_rorxMA32 (.inr rfl))

end KrakenRefinement.Sim.AddrAny32X
