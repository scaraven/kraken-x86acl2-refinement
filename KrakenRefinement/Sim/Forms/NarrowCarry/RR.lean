import KrakenRefinement.Sim.Forms.Narrow.RR
import KrakenRefinement.Sim.Forms.AluCarry.Status
import KrakenRefinement.Model.Forms.NarrowCarry.Dispatch

/-!
# Stage S6 (`NarrowCarry`): `adc`/`sbb r, r` at widths 8 and 16

`NarrowCRR o w`: `op d, s` with `op` one of `adc sbb` (`COp`) and `d`, `s` any registers of width
`w` = 8 (`al`..`r15b` and `ah ch dh bh`) or 16. `instrSim_crr o hw` proves the four forms the way
E8's `instrSim_rr` proves `add`..`test`:
* the encoder emits the E-G form (`10 11 18 19`) or under `swap` the G-E form (`12 13 1A 1B`),
  with the operand-size prefix at width 16 and the REX byte the two register codes ask for
  (`enc_cop_rr`); E8's `rr_decode` decodes both;
* the model's handler (`nalu_eg_exec_run`, `nalu_ge_exec_run`) computes `gpr_arith_logic_spec`
  with operation number 2 (`adc`) or 6 (`sbb`), whose carry-in is rflags bit 0 (`cfIn`), and
  writes the destination and the six flags, none undefined (`cop_spec`);
* Kraken's step (`crr_instrEffect`) reads its carry flag, which `R` ties to rflags bit 0
  (`cfIn_eq`), and its result and status are the model's (`kres_eq`, `kst_flags`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Narrow KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Model.AluCarry KrakenRefinement.Model.NarrowCarry
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.AluCarry
open Kraken (Labels)

namespace KrakenRefinement.Sim.NarrowCarry

/-- The two carry operations. -/
inductive COp | adc | sbb
  deriving DecidableEq, Repr

/-- The Kraken operation `op dst, src`. -/
def COp.mk {w : Width} : COp → RegOrMem w → Operand w → Operation w
  | .adc, d, s => .adc d s
  | .sbb, d, s => .sbb d s

/-- The model's operation number (`gpr_arith_logic_spec`). -/
def COp.n : COp → Nat
  | .adc => 2 | .sbb => 6

/-- The base opcode (`10`, `18`). -/
def COp.base : COp → Nat
  | .adc => 0x10 | .sbb => 0x18

/-- The model's result, from the destination `x`, the source `y` and the carry-in `c`. -/
def COp.res {k : Nat} : COp → BitVec k → BitVec k → Nat → BitVec k
  | .adc, x, y, c => adcRes x y c
  | .sbb, x, y, c => sbbRes x y c

/-- The model's rflags word after the operation. -/
def COp.flags {k : Nat} : COp → BitVec k → BitVec k → Nat → BitVec 32 → BitVec 32
  | .adc, x, y, c, f => adcFlags x y c f
  | .sbb, x, y, c, f => sbbFlags x y c f

/-- Kraken's result (`Operation.interp`), with `c` its carry flag. -/
def COp.kres {k : Nat} : COp → BitVec k → BitVec k → Bool → BitVec k
  | .adc, x, y, c => y + x + BitVec.ofNat k c.toNat
  | .sbb, x, y, c => x - y - BitVec.ofNat k c.toNat

/-- Kraken's status flags after the operation (`Operation.interp`). -/
def COp.kst {k : Nat} : COp → BitVec k → BitVec k → Bool → StatusFlags
  | .adc, x, y, c => .from_result (y + x + BitVec.ofNat k c.toNat) {
      cf := (y + x + BitVec.ofNat k c.toNat).unsigned != y.unsigned + x.unsigned + (c.toNat : Int)
      af := ((y + x + BitVec.ofNat k c.toNat).take 4).unsigned !=
        (y.take 4).unsigned + (x.take 4).unsigned + (c.toNat : Int),
      of := (y + x + BitVec.ofNat k c.toNat).signed != y.signed + x.signed + (c.toNat : Int) }
  | .sbb, x, y, c => .from_result (x - y - BitVec.ofNat k c.toNat) {
      cf := (x - y - BitVec.ofNat k c.toNat).unsigned != x.unsigned - y.unsigned - (c.toNat : Int)
      af := ((x - y - BitVec.ofNat k c.toNat).take 4).unsigned !=
        (x.take 4).unsigned - (y.take 4).unsigned - (c.toNat : Int),
      of := (x - y - BitVec.ofNat k c.toNat).signed != x.signed - y.signed - (c.toNat : Int) }

/-- `op d, s` on two registers of width `w`. -/
def NarrowCRR (o : COp) (w : Width) (i : Instr) : Prop :=
  ∃ (aw : Width) (d s : Reg w), i = .regular aw w (o.mk (.reg d) (.regOrMem (.reg s)))

section Kraken
variable [Host]

/-- Kraken's successor of `op d, src` at directive `k`, with source value `y`. -/
def cNext {w : Width} (k : Nat) (o : COp) (d : Reg w) (y : BitVec w.bits) (dat : MachineData) :
    MachineState :=
  ⟨{ dat with
      status := o.kst (dat.regs.get d) y dat.status.cf
      regs := dat.regs.set d (o.kres (dat.regs.get d) y dat.status.cf) },
    Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩

theorem crr_instrEffect (k : Nat) (aw : Width) {w : Width} (o : COp) (d r : Reg w)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular aw w (o.mk (.reg d) (.regOrMem (.reg r)))) dat).All P ↔
      P (cNext k o d (dat.regs.get r) dat) := by
  cases o <;> exact Iff.rfl

end Kraken

theorem kres_eq (o : COp) {k : Nat} (x y : BitVec k) (c : Bool) :
    o.kres x y c = o.res x y c.toNat := by
  cases o
  · exact adc_res_comm x y c.toNat
  · rfl

theorem kst_flags (o : COp) {w : Width} (hw : Narrow w) (x y : BitVec w.bits) (c : Bool)
    (f : BitVec 32) : stUpd f (o.kst x y c) = o.flags x y c.toNat f := by
  have := Bool.toNat_le c
  cases o
  · simp only [COp.kst, COp.flags, adc_res_comm, status_from_result_narrow hw, stUpd, adcFlags]
    simp only [BitVec.unsigned, BitVec.signed, BitVec.take, BitVec.extractLsb'_toNat,
      Nat.shiftRight_zero]
    have e1 : (((adcRes x y c.toNat).toNat : Int) != (y.toNat : Int) + x.toNat + c.toNat) =
        ((adcRes x y c.toNat).toNat != x.toNat + y.toNat + c.toNat) := by
      rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]; omega
    have e2 : ((((adcRes x y c.toNat).toNat % 2 ^ 4 : Nat) : Int) != ((y.toNat % 2 ^ 4 : Nat) : Int)
        + ((x.toNat % 2 ^ 4 : Nat) : Int) + c.toNat) =
        ((adcRes x y c.toNat).toNat % 16 != x.toNat % 16 + y.toNat % 16 + c.toNat) := by
      rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]; omega
    rw [e1, e2, Int.add_comm y.toInt]
  · simp only [COp.kst, COp.flags, status_from_result_narrow hw, stUpd, sbbFlags, sbbRes,
      BitVec.unsigned, BitVec.signed, BitVec.take, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

/-- The E-G opcode (`op r/m, reg`). -/
def cegOpc (o : COp) (w : Width) : UInt8 := UInt8.ofNat (if w = .W8 then o.base else o.base + 1)

/-- The G-E opcode (`op reg, r/m`). -/
def cgeOpc (o : COp) (w : Width) : UInt8 :=
  UInt8.ofNat (if w = .W8 then o.base + 2 else o.base + 3)

theorem enc_cop_rr {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} (o : COp) {w : Width}
    (hw : Narrow w) {aw : Width} {d s : Reg w} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw w (o.mk (.reg d) (.regOrMem (.reg s)))) = some bs) :
    (∃ rx, Enc.rex false (decide (8 ≤ (Enc.regCode s).num)) false
        (decide (8 ≤ (Enc.regCode d).num)) ((Enc.regCode s).needRex || (Enc.regCode d).needRex)
        ((Enc.regCode s).noRex || (Enc.regCode d).noRex) = some rx ∧
      bs = (Enc.opsz w).1 ++ rx ++ [cegOpc o w] ++
        [Enc.modrm 3 (Enc.regCode s).num (Enc.regCode d).num]) ∨
    (∃ rx, Enc.rex false (decide (8 ≤ (Enc.regCode d).num)) false
        (decide (8 ≤ (Enc.regCode s).num)) ((Enc.regCode d).needRex || (Enc.regCode s).needRex)
        ((Enc.regCode d).noRex || (Enc.regCode s).noRex) = some rx ∧
      bs = (Enc.opsz w).1 ++ rx ++ [cgeOpc o w] ++
        [Enc.modrm 3 (Enc.regCode d).num (Enc.regCode s).num]) := by
  cases hsw : h.swap
  · left
    refine enc_rr ?_ he
    rcases hw with rfl | rfl <;> cases o <;>
      simp [Enc.encodeAt, Enc.operationForms, COp.mk, Enc.aluOp, hsw, Enc.opsz,
        Enc.byteOr, cegOpc, COp.base]
  · right
    refine enc_rr ?_ he
    rcases hw with rfl | rfl <;> cases o <;>
      simp [Enc.encodeAt, Enc.operationForms, COp.mk, Enc.aluOp, hsw, Enc.opsz,
        Enc.byteOr, cgeOpc, COp.base]

theorem cegOpc_facts (o : COp) {w : Width} (hw : Narrow w) :
    OpFacts (cegOpc o w) ∧ IsEGc (cegOpc o w).toBitVec ∧ egcNum (cegOpc o w).toBitVec = o.n ∧
      ByteFlag (cegOpc o w) w := by
  rcases hw with rfl | rfl <;> cases o <;>
    exact ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by unfold IsEGc; decide,
      by decide, by unfold ByteFlag; decide⟩

theorem cgeOpc_facts (o : COp) {w : Width} (hw : Narrow w) :
    OpFacts (cgeOpc o w) ∧ IsGEc (cgeOpc o w).toBitVec ∧ gecNum (cgeOpc o w).toBitVec = o.n ∧
      ByteFlag (cgeOpc o w) w := by
  rcases hw with rfl | rfl <;> cases o <;>
    exact ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by unfold IsGEc; decide,
      by decide, by unfold ByteFlag; decide⟩

variable [SailChoice]

theorem cop_spec (o : COp) {w : Width} (hw : Narrow w) (x y : BitVec w.bits) (f : BitVec 32)
    (σ : XState) :
    (gpr_arith_logic_spec (wsz w) o.n (x.setWidth 64) (y.setWidth 64) f).run σ =
      .ok ((o.res x y (cfIn f)).setWidth 64, o.flags x y (cfIn f) f, 0#32) σ := by
  rcases hw with rfl | rfl <;> cases o
  · exact adc1_run x y f σ
  · exact sbb1_run x y f σ
  · exact adc2_run x y f σ
  · exact sbb2_run x y f σ

/-- The common end of the carry forms: the model reached its flags write after writing the
destination with `o.res`, and Kraken's step is `cNext` with source value `y`. -/
theorem c_finish [Host] {hints : Nat → Enc.enc.Hint} {s : MachineState} {σ : XState}
    {Q : MachineState → Prop} (hR : R Enc.enc hints s σ) (o : COp) {w : Width} (hw : Narrow w)
    (k : Nat) (d : Reg w) (y : BitVec w.bits) {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (h0 : cfIn f = s.data.status.cf.toNat) {L : Nat} (hL : L = Host.layout.instrSize k)
    (hcanL : Canonical (s.pc.toBitVec + BitVec.ofNat 64 L)) (hpc : s.pc = Host.addrOf k)
    (hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (o.flags (s.data.regs.get d) y (cfIn f) f) 0#32
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 L).setWidth 48)).run
        { σ with regs := gprSet σ.regs d.base (nmerge s.data.regs d
            (o.res (s.data.regs.get d) y (cfIn f))) })
    (hstep : Q (cNext k o d y s.data) ∧ CanonSucc (cNext k o d y s.data)) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧
      SameDom s s' := by
  have hlog := hR.mode.log_register_writes
  rw [h0, ← kst_flags o hw] at hpre
  obtain ⟨hQ, hC⟩ := hstep
  have hfW : (gprSet σ.regs d.base (nmerge s.data.regs d (o.res (s.data.regs.get d)
      y s.data.status.cf.toNat))).get? .rflags = some f := by
    rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hf
  have hlog1 : (gprSet σ.regs d.base (nmerge s.data.regs d (o.res (s.data.regs.get d)
      y s.data.status.cf.toNat))).get? .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hlog
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d.base (nmerge s.data.regs d (o.res (s.data.regs.get d)
          y s.data.status.cf.toNat))).insert .rflags
          (stUpd f (o.kst (s.data.regs.get d) y s.data.status.cf))).insert .rip
          (s.pc.toBitVec + BitVec.ofNat 64 L)
        choiceState := σ.choiceState } := by
    rw [hpre, run_bind, write_user_rflags_run _ hfW, stUpd, rflagsMerge_updFlags]
    exact write_iptr_run hcanL (by rw [get?_insert_ne (by decide)]; exact hlog1)
  exact sim_gpr_flags_rip hR d.base hf _ _ _ _ _ _ _ hrun hQ
    (by simp only [cNext, kres_eq]; exact set_narrow hw _ _ _) rfl rfl rfl rfl
    (by simp [cNext, hL, hpc]) hC.1

omit [SailChoice] in
theorem instrSim_crr (o : COp) {w : Width} (hw : Narrow w) :
    InstrSimFor Enc.enc (NarrowCRR o w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  rw [crr_instrEffect] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, h0, -⟩ := hR.flags
  have hlog := hm.log_register_writes
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  have hn38 : (o.n == 38) = false := by cases o <;> rfl
  have hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (o.flags (s.data.regs.get d) (s.data.regs.get r) (cfIn f) f) 0#32
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
        { σ with regs := gprSet σ.regs d.base (nmerge s.data.regs d
            (o.res (s.data.regs.get d) (s.data.regs.get r) (cfIn f))) } := by
    rcases enc_cop_rr o hw hbs with ⟨rx, hrex, hbsq⟩ | ⟨rx, hrex, hbsq⟩
    · obtain ⟨hfa, hisEG, hnum, hbf⟩ := cegOpc_facts o hw
      obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, hW, hmod, hcg, hce, hL⟩ :=
        rr_decode hm hrip hw r d hfa hrex hbsq hbytes hcan
      rw [hfde]
      refine nalu_eg_exec_run hm bs.length hL hcan hseg hadr (wsz w) (select_size hw hbf hW hopr)
        hmod o.n hn38 (fun sr tr => by rw [dispatchC_eg _ _ _ _ _ _ _ hisEG hlck, hnum]) hf
        (hce.read σ s.data.regs (hA _)) (hcg.read σ s.data.regs (hA _)) (cop_spec o hw _ _ f) ?_
      have : (o.n == 8 || o.n == 7) = false := by cases o <;> rfl
      rw [this]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hce.write σ s.data.regs _ hlog (hA _), setWidth_res hw]
    · obtain ⟨hfa, hisGE, hnum, hbf⟩ := cgeOpc_facts o hw
      obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, hW, hmod, hcg, hce, hL⟩ :=
        rr_decode hm hrip hw d r hfa hrex hbsq hbytes hcan
      rw [hfde]
      refine nalu_ge_exec_run hm bs.length hL hcan hseg hadr (wsz w) (select_size hw hbf hW hopr)
        hmod o.n (fun sr tr => by rw [dispatchC_ge _ _ _ _ _ _ _ hisGE hlck, hnum]) hf
        (hcg.read σ s.data.regs (hA _)) (hce.read σ s.data.regs (hA _)) (cop_spec o hw _ _ f) ?_
      have : (o.n == 8) = false := by cases o <;> rfl
      rw [this]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hcg.write σ s.data.regs _ hlog (hA _), setWidth_res hw]
  exact c_finish hR o hw k d _ hf (cfIn_eq h0) hlen (hcan _ (Nat.le_refl _)) hpc hpre hstep

end KrakenRefinement.Sim.NarrowCarry
